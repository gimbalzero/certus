//! Type inference, reduction and definitional equality.
//!
//! This follows the design of Lean 4's C++ kernel (and of nanoda and
//! Lean4Lean): weak-head normalisation with beta, zeta, delta, iota and
//! projection reduction; lazy delta reduction guided by definitional heights;
//! proof irrelevance; eta for functions and structures; unit-like types; and
//! GMP-style acceleration of `Nat` operations on literals.

use crate::env::{ConstInfo, Hints, KEnv, Kind, NatOp, QuotKind};
use crate::term::{E, L, Level, Node, Store};
use certus_core::export::NameId;
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

pub type R<T> = Result<T, KError>;

/// Why checking stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KError {
    /// The input is not a valid proof: it is ill-typed or malformed.
    Invalid(String),
    /// Checking ran out of a resource (work budget or stack) before reaching a
    /// verdict. Nothing is accepted, but nothing is shown to be wrong either.
    Resource(String),
}

impl KError {
    pub fn msg(&self) -> &str {
        match self {
            KError::Invalid(m) | KError::Resource(m) => m,
        }
    }

    pub fn is_resource(&self) -> bool {
        matches!(self, KError::Resource(_))
    }
}

impl std::fmt::Display for KError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.msg())
    }
}

impl From<&str> for KError {
    fn from(m: &str) -> Self {
        KError::Invalid(m.to_string())
    }
}

impl From<String> for KError {
    fn from(m: String) -> Self {
        KError::Invalid(m)
    }
}

/// The value of a theorem whose proof was not kept (see `TC::unfold`).
pub const DROPPED: E = E(u32::MAX);

/// Work allowed for comparing the arguments of two applications of the same
/// abbreviation before unfolding it instead (see `TC::lazy_delta`).
const ABBREV_ARGS_BUDGET: u64 = 1 << 10;

thread_local! {
    /// The last theorem this thread could not unfold because its proof was not
    /// kept (see `TC::unfold`).
    pub static MISSED_PROOF: std::cell::Cell<Option<NameId>> = const { std::cell::Cell::new(None) };
}

fn trace_defeq_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("CERTUS_TRACE_DEFEQ").is_some())
}

thread_local! {
    static DEFEQ_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Debugging aid (`CERTUS_TRACE_UNFOLD`): every 4M unfoldings, print the
/// constants this thread unfolded most (by name id).
fn trace_unfold(n: NameId) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*ON.get_or_init(|| std::env::var_os("CERTUS_TRACE_UNFOLD").is_some()) {
        return;
    }
    thread_local! {
        static COUNTS: std::cell::RefCell<(u64, FxHashMap<NameId, u64>)> = Default::default();
    }
    COUNTS.with(|c| {
        let mut c = c.borrow_mut();
        c.0 += 1;
        *c.1.entry(n).or_default() += 1;
        if c.0 % (1 << 22) == 0 {
            let mut v: Vec<(NameId, u64)> = c.1.iter().map(|(k, v)| (*k, *v)).collect();
            v.sort_by_key(|x| std::cmp::Reverse(x.1));
            v.truncate(12);
            eprintln!("certus: unfold trace {:?}: {} unfoldings, top {v:?}", std::thread::current().name(), c.0);
            c.1.clear();
        }
    });
}

/// `r`, except that a rejection after a missed proof (see `TC::unfold`) is
/// a resource error: the proof might have made the check succeed. Resets the
/// thread's note.
pub fn unless_missed_proof<T>(r: R<T>) -> R<T> {
    let missed = MISSED_PROOF.with(|m| m.take());
    match (r, missed) {
        (Err(KError::Invalid(msg)), Some(n)) => Err(KError::Resource(format!(
            "a proof that was not kept may be needed (theorem #{n} was left folded; without it: {msg})"
        ))),
        (r, _) => r,
    }
}

/// Default work budget per declaration. Exceeding it is an error, so a
/// hostile proof can make Certus give up, but never make it accept.
pub const DEFAULT_FUEL: u64 = 200_000_000;

/// Stack size of the thread that `check` runs the kernel on. Only the pages
/// actually used are committed, so this is an upper bound, not a cost.
pub const STACK_SIZE: usize = 1 << 30;

/// Stack kept free below the guard for recursion that does not pass through a
/// guarded function (term traversals in `Store`, level normalisation).
const STACK_RESERVE: usize = 64 << 20;

/// Stack budget assumed when `TC` runs on a thread whose stack base was not
/// recorded by `set_stack_base` (any thread has at least this much).
const UNKNOWN_STACK_BUDGET: usize = 512 << 10;

thread_local! {
    /// Lowest stack address the kernel may recurse to on this thread (0: unset).
    static STACK_LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The current stack position (stacks grow downwards on every supported target).
#[inline(always)]
fn stack_pos() -> usize {
    let marker = 0u8;
    std::hint::black_box(&marker) as *const u8 as usize
}

/// Record that the current thread was started with `STACK_SIZE` bytes of stack.
pub(crate) fn set_stack_base() {
    let limit = stack_pos().saturating_sub(STACK_SIZE - STACK_RESERVE);
    STACK_LIMIT.with(|l| l.set(limit));
}

/// A constant, from the environment or from the block being checked. The
/// environment may be shared by several threads, so its constants are
/// borrowed, not reference-counted.
pub enum CRef<'a> {
    Env(&'a ConstInfo),
    Local(Arc<ConstInfo>),
}

impl std::ops::Deref for CRef<'_> {
    type Target = ConstInfo;
    fn deref(&self) -> &ConstInfo {
        match self {
            CRef::Env(c) => c,
            CRef::Local(c) => c,
        }
    }
}

pub struct TC<'a> {
    pub st: &'a mut Store,
    pub env: &'a KEnv,
    /// Constants added temporarily while checking an inductive block.
    pub local: FxHashMap<NameId, Arc<ConstInfo>>,
    /// Universe parameters of the declaration being checked.
    pub lparams: Vec<NameId>,
    /// Free variables: type and optional let-value.
    pub lctx: Vec<(E, Option<E>)>,
    /// Id of the free variable `lctx[0]` (see [`Carry`]).
    fvar_base: u32,
    infer_cache: FxHashMap<E, E>,
    check_cache: FxHashMap<E, E>,
    whnf_core_cache: FxHashMap<E, E>,
    whnf_cache: FxHashMap<E, E>,
    /// Recursion past this stack address is refused as a resource error.
    stack_limit: usize,
    eq_cache: FxHashSet<(E, E)>,
    neq_cache: FxHashSet<(E, E)>,
    /// Pairs of applications of the same definition whose arguments were found
    /// not to be all equal (see `lazy_delta`).
    head_args_fail: FxHashSet<(E, E)>,
    /// A heuristic attempt (see `try_with_budget`) stops when `fuel` falls to
    /// this; `attempt_aborted` says that is why an error was raised.
    attempt_floor: u64,
    attempt_aborted: bool,
    /// `nat_lit_value` of open terms: their literal, or `None`.
    nat_open_cache: FxHashMap<E, Option<E>>,
    fuel: u64,
    /// Terms kept by all collections so far, and the collection threshold
    /// (see `end_region`).
    gc_kept: usize,
    gc_min: usize,
}

/// A reduction that creates at least this many terms has the ones nothing
/// needs forgotten when it ends (see `TC::end_region`).
pub const GC_MIN: usize = 1 << 21;

/// `GC_MIN`, or `CERTUS_GC_MIN` from the environment (for experiments).
fn gc_min_default() -> usize {
    static V: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var("CERTUS_GC_MIN").ok().and_then(|s| s.parse().ok()).unwrap_or(GC_MIN))
}

/// Threshold used instead of `GC_MIN` (0: none). For tests only: a small
/// threshold makes collections happen on small inputs, so that tests can
/// check that they never change a verdict.
static GC_MIN_OVERRIDE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[doc(hidden)]
pub fn set_collect_threshold_for_tests(n: usize) {
    GC_MIN_OVERRIDE.store(n, std::sync::atomic::Ordering::Relaxed);
}

/// `default`, or the threshold tests set with [`set_collect_threshold_for_tests`].
pub(crate) fn collect_threshold(default: usize) -> usize {
    match GC_MIN_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        0 => default,
        n => n,
    }
}

/// What a worker carries from one declaration's check to the next (see
/// `TC::with_carry`): its cached results. Results about one check's free
/// variables never match in another, since free variable ids are not reused.
///
/// Soundness: such a result holds in every later declaration's environment.
/// Workers check declarations in increasing order, so every constant a
/// carried result was computed with stays visible; constants never change;
/// and universe parameters are checked against the declaration's own, so
/// results about terms with universe parameters are only carried to a
/// declaration with the same parameters. Results computed while a proof
/// that was not kept was left folded are not carried at all (see
/// `crate::check::run_worker`): they could be weaker than the truth, and a
/// later failure built on them would not be reported as a resource error.
/// Only positive equality results are carried.
#[derive(Default)]
pub struct Carry {
    lparams: Vec<NameId>,
    /// The next free variable id: a worker never reuses one, so cached
    /// results about one check's free variables never match another's.
    next_fvar: u32,
    infer: FxHashMap<E, E>,
    check: FxHashMap<E, E>,
    whnf_core: FxHashMap<E, E>,
    whnf: FxHashMap<E, E>,
    eq: FxHashSet<(E, E)>,
}

impl Carry {
    /// Forget every entry that mentions a term from `w` on (those terms are
    /// about to be collected).
    pub fn forget_from(&mut self, w: E) {
        for m in [&mut self.infer, &mut self.check, &mut self.whnf_core, &mut self.whnf] {
            m.retain(|&k, &mut v| k < w && v < w);
        }
        self.eq.retain(|&(a, b)| a < w && b < w);
    }
}

/// Where a reduction started (see `TC::region`).
#[derive(Clone, Copy)]
struct Region {
    nodes: usize,
    kept: usize,
    lctx: usize,
    local: usize,
}

impl<'a> TC<'a> {
    pub fn new(st: &'a mut Store, env: &'a KEnv, lparams: Vec<NameId>) -> Self {
        TC {
            st,
            env,
            local: FxHashMap::default(),
            lparams,
            lctx: Vec::new(),
            fvar_base: 0,
            infer_cache: FxHashMap::default(),
            check_cache: FxHashMap::default(),
            whnf_core_cache: FxHashMap::default(),
            whnf_cache: FxHashMap::default(),
            stack_limit: match STACK_LIMIT.with(|l| l.get()) {
                0 => stack_pos().saturating_sub(UNKNOWN_STACK_BUDGET),
                l => l,
            },
            eq_cache: FxHashSet::default(),
            neq_cache: FxHashSet::default(),
            nat_open_cache: FxHashMap::default(),
            head_args_fail: FxHashSet::default(),
            attempt_floor: 0,
            attempt_aborted: false,
            fuel: DEFAULT_FUEL,
            gc_kept: 0,
            gc_min: match GC_MIN_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
                0 => gc_min_default(),
                n => n,
            },
        }
    }

    /// A type checker that starts with the results `carry` holds (see
    /// [`Carry`]).
    pub fn with_carry(st: &'a mut Store, env: &'a KEnv, lparams: Vec<NameId>, carry: Carry) -> Self {
        // Results about terms with universe parameters were checked against
        // the previous declaration's parameters.
        let carry =
            if carry.lparams == lparams { carry } else { Carry { next_fvar: carry.next_fvar, ..Carry::default() } };
        let mut tc = TC::new(st, env, lparams);
        tc.fvar_base = carry.next_fvar;
        tc.infer_cache = carry.infer;
        tc.check_cache = carry.check;
        tc.whnf_core_cache = carry.whnf_core;
        tc.whnf_cache = carry.whnf;
        tc.eq_cache = carry.eq;
        tc
    }

    /// What to carry to the next declaration's check (see [`Carry`]).
    pub fn into_carry(self) -> Carry {
        Carry {
            next_fvar: self.fvar_base + self.lctx.len() as u32,
            lparams: self.lparams,
            infer: self.infer_cache,
            check: self.check_cache,
            whnf_core: self.whnf_core_cache,
            whnf: self.whnf_cache,
            eq: self.eq_cache,
        }
    }

    /// The type and value of free variable `id`.
    pub fn local_decl(&self, id: u32) -> &(E, Option<E>) {
        &self.lctx[(id - self.fvar_base) as usize]
    }

    pub fn get_const(&self, n: NameId) -> Option<CRef<'a>> {
        if let Some(c) = self.local.get(&n) {
            return Some(CRef::Local(c.clone()));
        }
        let env: &'a KEnv = self.env;
        env.get(n).map(CRef::Env)
    }

    /// One unit of work. Every recursive step of inference, reduction and
    /// definitional equality goes through here, so this also guards the stack:
    /// recursion that gets too deep is a resource error, never an overflow.
    pub(crate) fn burn(&mut self) -> R<()> {
        if stack_pos() < self.stack_limit {
            return Err(KError::Resource(
                "out of stack (term or definitional-equality check nested too deeply)".into(),
            ));
        }
        if self.fuel == 0 {
            return Err(KError::Resource(
                "work budget exhausted (proof too expensive to check, or non-terminating)".into(),
            ));
        }
        if self.fuel <= self.attempt_floor {
            self.attempt_aborted = true;
            return Err(KError::Resource("budget of a heuristic attempt exhausted".into()));
        }
        self.fuel -= 1;
        Ok(())
    }

    /// Strip `optParam T d`, `autoParam T t`, `outParam T` and `semiOutParam T` down to `T`,
    /// as Lean's kernel does when it introduces binders of inductive types.
    pub fn consume_annotations(&self, mut e: E) -> E {
        let b = &self.env.builtins;
        loop {
            let (h, args) = self.st.spine(e);
            let Node::Const(n, _) = self.st.node(h) else { return e };
            let n = Some(n);
            if ((n == b.opt_param || n == b.auto_param) && args.len() == 2)
                || ((n == b.out_param || n == b.semi_out_param) && args.len() == 1)
            {
                e = args[0];
            } else {
                return e;
            }
        }
    }

    pub fn fresh_fvar(&mut self, ty: E, val: Option<E>) -> E {
        let id = self.fvar_base + self.lctx.len() as u32;
        self.lctx.push((ty, val));
        self.st.mk(Node::FVar(id))
    }

    fn fvar_id(&self, e: E) -> u32 {
        match self.st.node(e) {
            Node::FVar(i) => i,
            _ => unreachable!("not a free variable"),
        }
    }

    /// Build `Π/λ (fvars), body` by abstracting the free variables.
    pub fn bind(&mut self, pi: bool, fvars: &[E], body: E) -> E {
        let ids: Vec<u32> = fvars.iter().map(|&f| self.fvar_id(f)).collect();
        let mut r = self.st.abstract_fvars(body, &ids);
        for k in (0..ids.len()).rev() {
            let ty = self.local_decl(ids[k]).0;
            let d = self.st.abstract_fvars(ty, &ids[..k]);
            r = self.st.mk(if pi { Node::Pi(d, r) } else { Node::Lam(d, r) });
        }
        r
    }

    // ------------------------------------------------------------------
    // Type inference
    // ------------------------------------------------------------------

    /// Infer the type of `e`. With `check`, also verify that `e` is well typed.
    pub fn infer(&mut self, e: E, check: bool) -> R<E> {
        if let Some(&t) = self.check_cache.get(&e) {
            return Ok(t);
        }
        if !check && let Some(&t) = self.infer_cache.get(&e) {
            return Ok(t);
        }
        self.burn()?;
        let t = match self.st.node(e) {
            Node::BVar(_) => return Err("unexpected loose bound variable".into()),
            Node::FVar(i) => self.local_decl(i).0,
            Node::Sort(l) => {
                self.check_level(l)?;
                let s = self.st.succ(l);
                self.st.sort(s)
            }
            Node::Const(n, ls) => {
                let c = self.get_const(n).ok_or_else(|| format!("unknown constant (name id {n})"))?;
                let ls: Vec<L> = self.st.list_of(ls).to_vec();
                if ls.len() != c.lparams.len() {
                    return Err("wrong number of universe arguments".into());
                }
                for &l in &ls {
                    self.check_level(l)?;
                }
                self.st.instantiate_lparams(c.ty, &c.lparams, &ls)
            }
            Node::App(..) => self.infer_app(e, check)?,
            Node::Lam(..) => self.infer_lambda(e, check)?,
            Node::Pi(..) => self.infer_pi(e, check)?,
            Node::Let(t, v, b) => {
                if check {
                    let s = self.infer(t, true)?;
                    self.ensure_sort(s)?;
                    let vt = self.infer(v, true)?;
                    if !self.is_def_eq(vt, t)? {
                        return Err("let value does not match its declared type".into());
                    }
                }
                let body = self.st.instantiate_rev(b, &[v]);
                self.infer(body, check)?
            }
            Node::Nat(_) => {
                let n = self.env.builtins.nat.ok_or("natural-number literal, but no Nat in the environment")?;
                self.get_const(n).ok_or("natural-number literal before Nat is declared")?;
                self.st.cnst(n, &[])
            }
            Node::Str(_) => {
                let n = self.env.builtins.string.ok_or(
                    "string literal, but String, String.ofList (or String.mk), Char, Char.ofNat, List.nil and List.cons are not all declared with their standard types",
                )?;
                self.get_const(n).ok_or("string literal before String is declared")?;
                self.st.cnst(n, &[])
            }
            Node::Proj(s, i, x) => self.infer_proj(s, i, x, check)?,
        };
        if check {
            self.check_cache.insert(e, t);
        }
        self.infer_cache.insert(e, t);
        Ok(t)
    }

    fn check_level(&self, l: L) -> R<()> {
        let mut ps = Vec::new();
        self.st.level_params(l, &mut ps);
        match ps.iter().find(|p| !self.lparams.contains(p)) {
            Some(p) => Err(format!("undeclared universe parameter (name id {p})").into()),
            None => Ok(()),
        }
    }

    fn infer_app(&mut self, e: E, check: bool) -> R<E> {
        let (f, args) = self.st.spine(e);
        let mut ft = self.infer(f, check)?;
        let mut j = 0;
        for i in 0..args.len() {
            loop {
                if let Node::Pi(dom, body) = self.st.node(ft) {
                    if check {
                        let dom = self.st.instantiate_rev(dom, &args[j..i]);
                        let at = self.infer(args[i], true)?;
                        if !self.is_def_eq(at, dom)? {
                            return Err("application type mismatch".into());
                        }
                    }
                    ft = body;
                    break;
                }
                let t = self.st.instantiate_rev(ft, &args[j..i]);
                let t = self.whnf(t)?;
                if !matches!(self.st.node(t), Node::Pi(..)) {
                    return Err("function expected".into());
                }
                ft = t;
                j = i;
            }
        }
        Ok(self.st.instantiate_rev(ft, &args[j..]))
    }

    fn infer_lambda(&mut self, e: E, check: bool) -> R<E> {
        let mut fvars = Vec::new();
        let mut cur = e;
        while let Node::Lam(d, b) = self.st.node(cur) {
            let d = self.st.instantiate_rev(d, &fvars);
            if check {
                let s = self.infer(d, true)?;
                self.ensure_sort(s)?;
            }
            fvars.push(self.fresh_fvar(d, None));
            cur = b;
        }
        let body = self.st.instantiate_rev(cur, &fvars);
        let bt = self.infer(body, check)?;
        Ok(self.bind(true, &fvars, bt))
    }

    fn infer_pi(&mut self, e: E, check: bool) -> R<E> {
        let mut fvars = Vec::new();
        let mut levels = Vec::new();
        let mut cur = e;
        while let Node::Pi(d, b) = self.st.node(cur) {
            let d = self.st.instantiate_rev(d, &fvars);
            let s = self.infer(d, check)?;
            levels.push(self.ensure_sort(s)?);
            fvars.push(self.fresh_fvar(d, None));
            cur = b;
        }
        let body = self.st.instantiate_rev(cur, &fvars);
        let s = self.infer(body, check)?;
        let mut r = self.ensure_sort(s)?;
        for &l in levels.iter().rev() {
            r = self.st.imax(l, r);
        }
        Ok(self.st.sort(r))
    }

    fn infer_proj(&mut self, sname: NameId, idx: u32, x: E, check: bool) -> R<E> {
        let xt = self.infer(x, check)?;
        let xt = self.whnf(xt)?;
        let (h, args) = self.st.spine(xt);
        let Node::Const(iname, ls) = self.st.node(h) else {
            return Err("projection of a value whose type is not an inductive".into());
        };
        if iname != sname {
            return Err("projection names the wrong structure".into());
        }
        let ind = self.get_const(iname).ok_or("projection of an unknown type")?;
        let Kind::Induct { num_params, num_indices, ctors, .. } = &ind.kind else {
            return Err("projection of a non-inductive type".into());
        };
        if ctors.len() != 1 || *num_indices != 0 || args.len() != *num_params as usize {
            return Err("projection of a type that is not a structure".into());
        }
        let ctor = self.get_const(ctors[0]).ok_or("structure constructor missing")?;
        let ls: Vec<L> = self.st.list_of(ls).to_vec();
        let mut r = self.st.instantiate_lparams(ctor.ty, &ctor.lparams, &ls);
        for &a in &args {
            r = self.whnf(r)?;
            let Node::Pi(_, b) = self.st.node(r) else { return Err("malformed structure constructor".into()) };
            r = self.st.instantiate_rev(b, &[a]);
        }
        let is_prop_struct = self.is_proof_type(xt)?;
        for i in 0..idx {
            r = self.whnf(r)?;
            let Node::Pi(d, b) = self.st.node(r) else { return Err("projection index out of range".into()) };
            if self.st.info(b).lbr > 0 {
                if is_prop_struct && !self.is_proof_type(d)? {
                    return Err("cannot project data out of a proof".into());
                }
                let p = self.st.mk(Node::Proj(sname, i, x));
                r = self.st.instantiate_rev(b, &[p]);
            } else {
                r = b;
            }
        }
        r = self.whnf(r)?;
        let Node::Pi(d, _) = self.st.node(r) else { return Err("projection index out of range".into()) };
        if is_prop_struct && !self.is_proof_type(d)? {
            return Err("cannot project data out of a proof".into());
        }
        Ok(d)
    }

    pub fn ensure_sort(&mut self, t: E) -> R<L> {
        if let Node::Sort(l) = self.st.node(t) {
            return Ok(l);
        }
        let t = self.whnf(t)?;
        match self.st.node(t) {
            Node::Sort(l) => Ok(l),
            _ => Err("type expected".into()),
        }
    }

    /// The universe level of a type `t` (so `t : Sort l`).
    pub fn sort_of(&mut self, t: E) -> R<L> {
        let s = self.infer(t, false)?;
        self.ensure_sort(s)
    }

    /// Is `t` a proposition, i.e. `t : Prop`?
    ///
    /// The type of `t` must reduce to a sort; otherwise `t` is not a type and
    /// this fails with "type expected". It must never answer "not a
    /// proposition" for a type whose sort is stuck: callers such as
    /// `infer_proj` would then treat a proof as data and allow projecting data
    /// out of it, which together with proof irrelevance proves `False`
    /// (issue #17; Lean fixed the same hole in leanprover/lean4#14807).
    pub fn is_proof_type(&mut self, t: E) -> R<bool> {
        let s = self.infer(t, false)?;
        let l = self.ensure_sort(s)?;
        Ok(self.st.is_zero(l))
    }

    // ------------------------------------------------------------------
    // Reduction
    // ------------------------------------------------------------------

    /// Weak-head normal form without unfolding definitions.
    pub fn whnf_core(&mut self, e: E) -> R<E> {
        match self.st.node(e) {
            Node::BVar(_) | Node::Sort(_) | Node::Pi(..) | Node::Lam(..) | Node::Nat(_) | Node::Str(_) => {
                return Ok(e);
            }
            Node::Const(..) => return Ok(e),
            Node::FVar(i) => {
                return match self.local_decl(i).1 {
                    Some(v) => self.whnf_core(v),
                    None => Ok(e),
                };
            }
            _ => {}
        }
        if let Some(&r) = self.whnf_core_cache.get(&e) {
            return Ok(r);
        }
        self.burn()?;
        let r = match self.st.node(e) {
            Node::Let(_, v, b) => {
                let x = self.st.instantiate_rev(b, &[v]);
                self.whnf_core(x)?
            }
            Node::App(..) => {
                let (f, args) = self.st.spine(e);
                let f2 = self.whnf_core(f)?;
                if let Node::Lam(..) = self.st.node(f2) {
                    let mut m = 0;
                    let mut cur = f2;
                    while m < args.len() {
                        match self.st.node(cur) {
                            Node::Lam(_, b) => {
                                cur = b;
                                m += 1;
                            }
                            _ => break,
                        }
                    }
                    let body = self.st.instantiate_rev(cur, &args[..m]);
                    let r = self.st.apps(body, &args[m..]);
                    self.whnf_core(r)?
                } else if f2 == f {
                    match self.reduce_rec(e)? {
                        Some(r) => self.whnf_core(r)?,
                        None => e,
                    }
                } else {
                    let r = self.st.apps(f2, &args);
                    self.whnf_core(r)?
                }
            }
            Node::Proj(_, idx, s) => match self.reduce_proj(idx, s)? {
                Some(r) => self.whnf_core(r)?,
                None => e,
            },
            _ => unreachable!(),
        };
        self.whnf_core_cache.insert(e, r);
        Ok(r)
    }

    fn region(&self) -> Region {
        Region { nodes: self.st.num_nodes(), kept: self.gc_kept, lctx: self.lctx.len(), local: self.local.len() }
    }

    /// End a reduction that started at `reg` and produced `r`: if it created
    /// many terms, forget all of them except those `r` is built from and the
    /// cached `whnf` results of terms that stay, and return `r`'s new id.
    ///
    /// Soundness: every term that existed when the reduction started keeps
    /// its id, so whatever the callers hold stays valid. Terms created since
    /// can only have escaped through `r`, the caches and the local context.
    /// `r` is kept, cache entries are moved to the new ids or dropped, and
    /// nothing is collected if the local context or the local constants grew
    /// (their entries could mention new terms).
    fn end_region(&mut self, reg: Region, r: E) -> E {
        let n = self.st.num_nodes();
        // Terms that collections inside this reduction already kept count as
        // live, so that nested reductions do not each copy the same result.
        let fresh = (n - reg.nodes).saturating_sub(self.gc_kept - reg.kept);
        if fresh < self.gc_min || self.lctx.len() != reg.lctx || self.local.len() != reg.local {
            return r;
        }
        let w = E(reg.nodes as u32);
        // Also keep the cached `whnf` result of every term that stays (older
        // terms all stay): without them, reductions that share work (such as
        // the branches of an `ite` on a large computation) redo it after every
        // collection. The other caches' results are cheaper to recompute.
        let mut stack = vec![r];
        let mut later: FxHashMap<E, E> = FxHashMap::default();
        for (&k, &v) in &self.whnf_cache {
            if v >= w {
                if k < w {
                    stack.push(v);
                } else {
                    later.insert(k, v);
                }
            }
        }
        let mut live: Vec<E> = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = stack.pop() {
            if x < w || !seen.insert(x) {
                continue;
            }
            live.push(x);
            match self.st.node(x) {
                Node::App(f, a) | Node::Lam(f, a) | Node::Pi(f, a) => stack.extend([f, a]),
                Node::Let(t, v, b) => stack.extend([t, v, b]),
                Node::Proj(_, _, y) => stack.push(y),
                _ => {}
            }
            if let Some(v) = later.remove(&x) {
                stack.push(v);
            }
        }
        drop((later, seen));
        let moved = self.st.collect(w, &live);
        self.nat_open_cache.retain(|&k, v| k < w && v.is_none_or(|l| l < w));
        let fix = |e: E| if e < w { Some(e) } else { moved.get(&e).copied() };
        // Fix the caches in place (copying them would double their memory at
        // the moment memory is tightest). Entries whose key was kept get new
        // keys; there are few of them, so they are removed and put back.
        let mut rekeyed: Vec<(E, E)> = Vec::new();
        for c in [&mut self.infer_cache, &mut self.check_cache, &mut self.whnf_core_cache, &mut self.whnf_cache] {
            c.retain(|&k, v| match (fix(k), fix(*v)) {
                (Some(k2), Some(v2)) if k2 == k => {
                    *v = v2;
                    true
                }
                (Some(k2), Some(v2)) => {
                    rekeyed.push((k2, v2));
                    false
                }
                _ => false,
            });
            c.extend(rekeyed.drain(..));
        }
        for c in [&mut self.eq_cache, &mut self.neq_cache, &mut self.head_args_fail] {
            c.retain(|&(a, b)| match (fix(a), fix(b)) {
                (Some(a2), Some(b2)) if (a2, b2) == (a, b) => true,
                (Some(a2), Some(b2)) => {
                    rekeyed.push((a2, b2));
                    false
                }
                _ => false,
            });
            c.extend(rekeyed.drain(..));
        }
        self.gc_kept += moved.len();
        fix(r).expect("the result is kept")
    }

    /// Full weak-head normal form.
    pub fn whnf(&mut self, e: E) -> R<E> {
        match self.st.node(e) {
            Node::BVar(_) | Node::Sort(_) | Node::Pi(..) | Node::Lam(..) | Node::Nat(_) | Node::Str(_) => {
                return Ok(e);
            }
            _ => {}
        }
        if let Some(&r) = self.whnf_cache.get(&e) {
            return Ok(r);
        }
        let reg = self.region();
        let mut t = e;
        loop {
            self.burn()?;
            let t1 = self.whnf_core(t)?;
            if let Some(v) = self.reduce_nat(t1)? {
                t = v;
                break;
            }
            match self.unfold(t1)? {
                Some(u) => t = u,
                None => {
                    t = t1;
                    break;
                }
            }
        }
        let t = self.end_region(reg, t);
        self.whnf_cache.insert(e, t);
        Ok(t)
    }

    /// Unfold the head constant if it is a definition or theorem.
    /// `e` with its head constant unfolded, if it is a definition or a theorem.
    /// A theorem whose proof was not kept (`crate::stream` forgets proofs
    /// once checked) is left folded, as if it were an axiom, and the thread
    /// notes it (`MISSED_PROOF`). That can only make checks fail, never
    /// succeed wrongly: an acceptance stands, and a failure after a missed
    /// proof is reported as a resource error, never a rejection.
    fn unfold(&mut self, e: E) -> R<Option<E>> {
        let (f, args) = self.st.spine(e);
        let Node::Const(n, ls) = self.st.node(f) else { return Ok(None) };
        let Some(c) = self.get_const(n) else { return Ok(None) };
        let val = match c.kind {
            Kind::Def { val, .. } | Kind::Thm { val } => val,
            _ => return Ok(None),
        };
        if val == DROPPED {
            MISSED_PROOF.with(|m| m.set(Some(n)));
            return Ok(None);
        }
        trace_unfold(n);
        let ls: Vec<L> = self.st.list_of(ls).to_vec();
        if ls.len() != c.lparams.len() {
            return Ok(None);
        }
        let v = self.st.instantiate_lparams(val, &c.lparams, &ls);
        Ok(Some(self.st.apps(v, &args)))
    }

    /// Definitional height of the head constant, if it can be unfolded.
    fn delta_rank(&self, e: E) -> Option<(NameId, u64)> {
        let Node::Const(n, _) = self.st.node(self.st.head(e)) else { return None };
        match self.get_const(n)?.kind {
            Kind::Def { hints, .. } => Some((
                n,
                match hints {
                    Hints::Abbrev => u64::MAX,
                    Hints::Regular(h) => h as u64 + 1,
                    Hints::Opaque => 0,
                },
            )),
            Kind::Thm { .. } => Some((n, 0)),
            _ => None,
        }
    }

    /// `e` reduced, if it is a projection applied to arguments that reduces
    /// (without unfolding `e`'s head, which is not a definition).
    fn reduce_proj_app(&mut self, e: E) -> R<Option<E>> {
        if !matches!(self.st.node(self.st.head(e)), Node::Proj(..)) {
            return Ok(None);
        }
        let r = self.whnf_core(e)?;
        Ok((r != e).then_some(r))
    }

    fn reduce_proj(&mut self, idx: u32, s: E) -> R<Option<E>> {
        let mut w = self.whnf(s)?;
        if let Node::Str(_) = self.st.node(w) {
            // The expansion's head may be a definition (`String.ofList`).
            let c = self.str_to_ctor(w)?;
            w = self.whnf(c)?;
        }
        let (h, args) = self.st.spine(w);
        let Node::Const(c, _) = self.st.node(h) else { return Ok(None) };
        match self.get_const(c).map(|c| c.kind.clone()) {
            Some(Kind::Ctor { num_params, .. }) => Ok(args.get((num_params + idx) as usize).copied()),
            _ => Ok(None),
        }
    }

    fn reduce_rec(&mut self, e: E) -> R<Option<E>> {
        let (f, args) = self.st.spine(e);
        let Node::Const(n, ls) = self.st.node(f) else { return Ok(None) };
        let Some(c) = self.get_const(n) else { return Ok(None) };
        match &c.kind {
            Kind::Rec { major_induct, num_params, num_indices, num_motives, num_minors, rules, k } => {
                let major_idx = (num_params + num_motives + num_minors + num_indices) as usize;
                if args.len() <= major_idx {
                    return Ok(None);
                }
                let mut major = args[major_idx];
                if *k && let Some(m) = self.ctor_when_k(*major_induct, major)? {
                    major = m;
                }
                major = self.whnf(major)?;
                match self.st.node(major) {
                    Node::Nat(_) => major = self.nat_lit_to_ctor(major)?,
                    Node::Str(_) => {
                        let c = self.str_to_ctor(major)?;
                        major = self.whnf(c)?;
                    }
                    _ => major = self.ctor_when_structure(*major_induct, major)?,
                }
                let (mh, margs) = self.st.spine(major);
                let Node::Const(cn, _) = self.st.node(mh) else { return Ok(None) };
                let Some(rule) = rules.iter().find(|r| r.ctor == cn) else { return Ok(None) };
                let nf = rule.nfields as usize;
                if margs.len() < nf {
                    return Ok(None);
                }
                let ls: Vec<L> = self.st.list_of(ls).to_vec();
                if ls.len() != c.lparams.len() {
                    return Ok(None);
                }
                let mut r = self.st.instantiate_lparams(rule.rhs, &c.lparams, &ls);
                r = self.st.apps(r, &args[..(num_params + num_motives + num_minors) as usize]);
                r = self.st.apps(r, &margs[margs.len() - nf..]);
                r = self.st.apps(r, &args[major_idx + 1..]);
                Ok(Some(r))
            }
            Kind::Quot(QuotKind::Lift) => self.reduce_quot(&args, 5, 3),
            Kind::Quot(QuotKind::Ind) => self.reduce_quot(&args, 4, 3),
            _ => Ok(None),
        }
    }

    fn reduce_quot(&mut self, args: &[E], mk_pos: usize, f_pos: usize) -> R<Option<E>> {
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(args[mk_pos])?;
        let (h, margs) = self.st.spine(mk);
        let Node::Const(n, _) = self.st.node(h) else { return Ok(None) };
        let is_mk = matches!(self.get_const(n).map(|c| c.kind.clone()), Some(Kind::Quot(QuotKind::Ctor)));
        if !is_mk || margs.len() != 3 {
            return Ok(None);
        }
        let r = self.st.app(args[f_pos], margs[2]);
        Ok(Some(self.st.apps(r, &args[mk_pos + 1..])))
    }

    fn structure_like(&self, i: NameId) -> Option<(NameId, u32, u32)> {
        let c = self.get_const(i)?;
        let Kind::Induct { ctors, num_indices: 0, is_rec: false, num_params, .. } = &c.kind else { return None };
        if ctors.len() != 1 {
            return None;
        }
        let ctor = self.get_const(ctors[0])?;
        let Kind::Ctor { num_fields, .. } = ctor.kind else { return None };
        Some((ctors[0], *num_params, num_fields))
    }

    fn ctor_when_k(&mut self, induct: NameId, major: E) -> R<Option<E>> {
        let t = self.infer(major, false)?;
        let t = self.whnf(t)?;
        let (h, targs) = self.st.spine(t);
        let Node::Const(i, ls) = self.st.node(h) else { return Ok(None) };
        if i != induct {
            return Ok(None);
        }
        let Some(c) = self.get_const(i) else { return Ok(None) };
        let Kind::Induct { num_params, num_indices, ctors, .. } = &c.kind else { return Ok(None) };
        if targs.len() != (num_params + num_indices) as usize || ctors.is_empty() {
            return Ok(None);
        }
        let ctor = self.st.mk(Node::Const(ctors[0], ls));
        let new = self.st.apps(ctor, &targs[..*num_params as usize]);
        let nt = self.infer(new, false)?;
        Ok(if self.is_def_eq(t, nt)? { Some(new) } else { None })
    }

    fn ctor_when_structure(&mut self, induct: NameId, e: E) -> R<E> {
        let Some((ctor, np, nf)) = self.structure_like(induct) else { return Ok(e) };
        if let Node::Const(n, _) = self.st.node(self.st.head(e))
            && matches!(self.get_const(n).map(|c| c.kind.clone()), Some(Kind::Ctor { .. }))
        {
            return Ok(e);
        }
        let t = self.infer(e, false)?;
        let t = self.whnf(t)?;
        let (h, targs) = self.st.spine(t);
        let Node::Const(i, ls) = self.st.node(h) else { return Ok(e) };
        if i != induct || targs.len() != np as usize || self.is_proof_type(t)? {
            return Ok(e);
        }
        let mut r = self.st.mk(Node::Const(ctor, ls));
        r = self.st.apps(r, &targs);
        for k in 0..nf {
            let p = self.st.mk(Node::Proj(induct, k, e));
            r = self.st.app(r, p);
        }
        Ok(r)
    }

    fn nat_lit_to_ctor(&mut self, e: E) -> R<E> {
        let Node::Nat(i) = self.st.node(e) else { return Ok(e) };
        let v = self.st.nat_val(i).clone();
        let b = &self.env.builtins;
        if v.is_zero() {
            let z = b.nat_zero.ok_or("Nat.zero missing")?;
            Ok(self.st.cnst(z, &[]))
        } else {
            let s = b.nat_succ.ok_or("Nat.succ missing")?;
            let s = self.st.cnst(s, &[]);
            let p = self.st.nat(v - 1u32);
            Ok(self.st.app(s, p))
        }
    }

    /// `"ab"` becomes `String.ofList [Char.ofNat 97, Char.ofNat 98]` (or
    /// `String.mk …` before Lean 4.22; see `activate_string` in check.rs).
    fn str_to_ctor(&mut self, e: E) -> R<E> {
        let Node::Str(i) = self.st.node(e) else { return Ok(e) };
        let s: Vec<u32> = self.st.str_val(i).chars().map(|c| c as u32).collect();
        let b = self.env.builtins.clone();
        let miss = "string literal, but String, String.ofList (or String.mk), Char, Char.ofNat, List.nil and List.cons are not all declared with their standard types";
        let (smk, ch, ofnat, nil, cons) = (
            b.string_mk.ok_or(miss)?,
            b.char.ok_or(miss)?,
            b.char_of_nat.ok_or(miss)?,
            b.list_nil.ok_or(miss)?,
            b.list_cons.ok_or(miss)?,
        );
        let z = self.st.zero;
        let ch = self.st.cnst(ch, &[]);
        let ofnat = self.st.cnst(ofnat, &[]);
        let nil = self.st.cnst(nil, &[z]);
        let cons = self.st.cnst(cons, &[z]);
        let mut list = self.st.app(nil, ch);
        for &c in s.iter().rev() {
            let n = self.st.nat(BigUint::from(c));
            let c = self.st.app(ofnat, n);
            list = self.st.apps(cons, &[ch, c, list]);
        }
        let smk = self.st.cnst(smk, &[]);
        Ok(self.st.app(smk, list))
    }

    /// The value of `e` as a literal, for native arithmetic. A closed `e` is
    /// reduced fully. An open one (it mentions a local variable) only by head
    /// steps and by unfolding definitions at its head, and a `Nat` operation
    /// at its head is only computed natively, never unfolded: fully reducing
    /// `x + 2^31` would unfold `Nat.add` 2^31 times, while `const42 x` is
    /// just `42`. Anything else is not a literal (`None`), so the caller
    /// falls back to ordinary reduction, exactly as without native arithmetic.
    fn nat_lit_value(&mut self, e: E) -> R<Option<BigUint>> {
        if !self.st.info(e).has_fvar {
            return self.closed_nat_lit_value(e);
        }
        // Each open term is probed once: a nested open computation would
        // otherwise probe the same arguments again at every level.
        if let Some(&r) = self.nat_open_cache.get(&e) {
            return Ok(r.map(|l| match self.st.node(l) {
                Node::Nat(i) => self.st.nat_val(i).clone(),
                _ => BigUint::zero(),
            }));
        }
        let v = self.probe_open_nat(e)?;
        let lit = v.as_ref().map(|v| self.st.nat(v.clone()));
        self.nat_open_cache.insert(e, lit);
        Ok(v)
    }

    fn probe_open_nat(&mut self, e: E) -> R<Option<BigUint>> {
        let mut t = e;
        loop {
            if !self.st.info(t).has_fvar {
                return self.closed_nat_lit_value(t);
            }
            self.burn()?;
            let t1 = self.whnf_core(t)?;
            if !self.st.info(t1).has_fvar {
                return self.closed_nat_lit_value(t1);
            }
            if let Node::Const(n, _) = self.st.node(self.st.head(t1)) {
                let b = &self.env.builtins;
                if Some(n) == b.nat_succ || b.nat_ops.iter().any(|(m, _)| *m == n) {
                    return Ok(match self.reduce_nat(t1)? {
                        Some(v) => match self.st.node(v) {
                            Node::Nat(i) => Some(self.st.nat_val(i).clone()),
                            _ => None,
                        },
                        None => None,
                    });
                }
            }
            match self.unfold(t1)? {
                Some(u) => t = u,
                None => return Ok(None),
            }
        }
    }

    /// Debugging aid (`CERTUS_TRACE_NAT`): why a `Nat` operation could not be
    /// computed natively: the head of the argument that is not a literal.
    fn trace_nat(&mut self, arg: E) {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if !*ON.get_or_init(|| std::env::var_os("CERTUS_TRACE_NAT").is_some()) {
            return;
        }
        thread_local! {
            static COUNTS: std::cell::RefCell<(u64, FxHashMap<String, u64>)> = Default::default();
        }
        let w = self.whnf_core(arg).unwrap_or(arg);
        let key = match self.st.node(self.st.head(w)) {
            Node::Const(n, _) => format!("const #{n}{}", if self.st.info(w).has_fvar { " (open)" } else { "" }),
            Node::FVar(_) => "free variable".to_string(),
            Node::BVar(_) => "bound variable".to_string(),
            Node::Proj(s, i, _) => format!("projection #{s}.{i}"),
            Node::Lam(..) => "lambda".to_string(),
            n => format!("{n:?}").chars().take(20).collect(),
        };
        COUNTS.with(|c| {
            let mut c = c.borrow_mut();
            c.0 += 1;
            *c.1.entry(key).or_default() += 1;
            if c.0 % (1 << 20) == 0 {
                let mut v: Vec<(String, u64)> = c.1.iter().map(|(k, v)| (k.clone(), *v)).collect();
                v.sort_by_key(|x| std::cmp::Reverse(x.1));
                v.truncate(10);
                eprintln!(
                    "certus: nat trace {:?}: {} non-literal arguments, top {v:?}",
                    std::thread::current().name(),
                    c.0
                );
                c.1.clear();
            }
        });
    }

    fn closed_nat_lit_value(&mut self, e: E) -> R<Option<BigUint>> {
        let w = self.whnf(e)?;
        Ok(match self.st.node(w) {
            Node::Nat(i) => Some(self.st.nat_val(i).clone()),
            Node::Const(n, _) if Some(n) == self.env.builtins.nat_zero => Some(BigUint::zero()),
            _ => None,
        })
    }

    /// Accelerated `Nat` arithmetic on literals. The arguments may be open
    /// terms (`const42 x`), as long as they reduce to literals: only those
    /// values are computed with.
    fn reduce_nat(&mut self, e: E) -> R<Option<E>> {
        let (f, args) = self.st.spine(e);
        let Node::Const(n, _) = self.st.node(f) else { return Ok(None) };
        if args.len() == 1 && Some(n) == self.env.builtins.nat_succ {
            return Ok(match self.nat_lit_value(args[0])? {
                Some(v) => Some(self.st.nat(v + 1u32)),
                None => None,
            });
        }
        let Some(&(_, op)) = self.env.builtins.nat_ops.iter().find(|(m, _)| *m == n) else { return Ok(None) };
        if op == NatOp::Log2 {
            if args.len() != 1 {
                return Ok(None);
            }
            let Some(a) = self.nat_lit_value(args[0])? else { return Ok(None) };
            let r = if a.is_zero() { BigUint::zero() } else { BigUint::from(a.bits() - 1) };
            return Ok(Some(self.st.nat(r)));
        }
        if args.len() != 2 {
            return Ok(None);
        }
        let Some(a) = self.nat_lit_value(args[0])? else {
            self.trace_nat(args[0]);
            return Ok(None);
        };
        let Some(b) = self.nat_lit_value(args[1])? else {
            self.trace_nat(args[1]);
            return Ok(None);
        };
        let small = |x: &BigUint| x.to_u64().filter(|&v| v <= 1 << 24);
        let r = match op {
            NatOp::Add => a + b,
            NatOp::Sub => {
                if a > b {
                    a - b
                } else {
                    BigUint::zero()
                }
            }
            NatOp::Mul => a * b,
            NatOp::Div => {
                if b.is_zero() {
                    BigUint::zero()
                } else {
                    a / b
                }
            }
            NatOp::Mod => {
                if b.is_zero() {
                    a
                } else {
                    a % b
                }
            }
            NatOp::Gcd => a.gcd(&b),
            NatOp::Land => a & b,
            NatOp::Lor => a | b,
            NatOp::Xor => a ^ b,
            // `0 <<< n` is 0 for every `n`; otherwise a huge shift would need a
            // huge number, so it is left to unfolding.
            NatOp::ShiftLeft if a.is_zero() => BigUint::zero(),
            NatOp::ShiftLeft => match small(&b) {
                Some(s) => a << s,
                None => return Ok(None),
            },
            NatOp::ShiftRight => match b.to_u64() {
                Some(s) => a >> s,
                None => BigUint::zero(),
            },
            // `0 ^ n` and `1 ^ n` are small for every `n`.
            NatOp::Pow if a.is_zero() => {
                if b.is_zero() {
                    BigUint::one()
                } else {
                    BigUint::zero()
                }
            }
            NatOp::Pow if a.is_one() => BigUint::one(),
            NatOp::Pow => match small(&b) {
                Some(s) => num_traits::pow(a, s as usize),
                None => return Ok(None),
            },
            NatOp::Beq | NatOp::Ble => {
                let truth = if op == NatOp::Beq { a == b } else { a <= b };
                let bl = &self.env.builtins;
                let name = if truth { bl.bool_true } else { bl.bool_false };
                let name = name.ok_or("Bool.true/Bool.false missing")?;
                return Ok(Some(self.st.cnst(name, &[])));
            }
            NatOp::Log2 => unreachable!(),
        };
        Ok(Some(self.st.nat(r)))
    }

    // ------------------------------------------------------------------
    // Definitional equality
    // ------------------------------------------------------------------

    pub fn is_def_eq(&mut self, a: E, b: E) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if self.eq_cache.contains(&key) {
            return Ok(true);
        }
        if self.neq_cache.contains(&key) {
            return Ok(false);
        }
        let traced = trace_defeq_on();
        let t0 = traced.then(std::time::Instant::now);
        if traced {
            DEFEQ_DEPTH.with(|d| d.set(d.get() + 1));
        }
        let r = self.is_def_eq_core(a, b);
        if let Some(t0) = t0 {
            let depth = DEFEQ_DEPTH.with(|d| {
                d.set(d.get() - 1);
                d.get()
            });
            let secs = t0.elapsed().as_secs_f64();
            if secs > 2.0 {
                let head = |e: E| match self.st.node(self.st.head(e)) {
                    Node::Const(n, _) => format!("#{n}"),
                    n => format!("{n:?}").chars().take(12).collect(),
                };
                eprintln!(
                    "certus: defeq depth {depth}: {} =?= {} took {secs:.1} s -> {:?}",
                    head(a),
                    head(b),
                    r.as_ref().ok()
                );
            }
        }
        let r = r?;
        if r {
            self.eq_cache.insert(key);
        } else {
            self.neq_cache.insert(key);
        }
        Ok(r)
    }

    fn quick_def_eq(&mut self, a: E, b: E) -> R<Option<bool>> {
        if a == b {
            return Ok(Some(true));
        }
        Ok(match (self.st.node(a), self.st.node(b)) {
            (Node::Lam(..), Node::Lam(..)) | (Node::Pi(..), Node::Pi(..)) => Some(self.def_eq_binding(a, b)?),
            (Node::Sort(x), Node::Sort(y)) => Some(self.st.level_eq(x, y)),
            (Node::Nat(_), Node::Nat(_)) | (Node::Str(_), Node::Str(_)) => Some(false),
            _ => None,
        })
    }

    fn def_eq_binding(&mut self, a: E, b: E) -> R<bool> {
        let mut fvars = Vec::new();
        let (mut x, mut y) = (a, b);
        while let (Node::Lam(d1, b1), Node::Lam(d2, b2)) | (Node::Pi(d1, b1), Node::Pi(d2, b2)) =
            (self.st.node(x), self.st.node(y))
        {
            let d1 = self.st.instantiate_rev(d1, &fvars);
            let d2 = self.st.instantiate_rev(d2, &fvars);
            if !self.is_def_eq(d1, d2)? {
                return Ok(false);
            }
            fvars.push(self.fresh_fvar(d1, None));
            x = b1;
            y = b2;
        }
        let x = self.st.instantiate_rev(x, &fvars);
        let y = self.st.instantiate_rev(y, &fvars);
        self.is_def_eq(x, y)
    }

    fn levels_eq(&mut self, a: crate::term::Ls, b: crate::term::Ls) -> bool {
        let (x, y) = (self.st.list_of(a).to_vec(), self.st.list_of(b).to_vec());
        x.len() == y.len() && x.iter().zip(&y).all(|(&p, &q)| self.st.level_eq(p, q))
    }

    fn is_def_eq_core(&mut self, a: E, b: E) -> R<bool> {
        self.burn()?;
        if let Some(r) = self.quick_def_eq(a, b)? {
            return Ok(r);
        }
        // Proof irrelevance: any two proofs of the same proposition are equal.
        let ta = self.infer(a, false)?;
        if self.is_proof_type(ta)? {
            let tb = self.infer(b, false)?;
            return self.is_def_eq(ta, tb);
        }
        let a1 = self.whnf_core(a)?;
        let b1 = self.whnf_core(b)?;
        if (a1 != a || b1 != b)
            && let Some(r) = self.quick_def_eq(a1, b1)?
        {
            return Ok(r);
        }
        let (t, s) = match self.lazy_delta(a1, b1)? {
            Lazy::Done(r) => return Ok(r),
            Lazy::Stuck(t, s) => (t, s),
        };
        match (self.st.node(t), self.st.node(s)) {
            (Node::Const(n1, l1), Node::Const(n2, l2)) if n1 == n2 && self.levels_eq(l1, l2) => return Ok(true),
            (Node::FVar(i), Node::FVar(j)) if i == j => return Ok(true),
            (Node::Proj(_, i1, s1), Node::Proj(_, i2, s2)) if i1 == i2 && self.is_def_eq(s1, s2)? => {
                return Ok(true);
            }
            _ => {}
        }
        if self.def_eq_app(t, s)? {
            return Ok(true);
        }
        if self.try_eta(t, s)? || self.try_eta(s, t)? {
            return Ok(true);
        }
        if self.try_eta_struct(t, s)? || self.try_eta_struct(s, t)? {
            return Ok(true);
        }
        if let Some(r) = self.lit_vs_ctor(t, s)? {
            return Ok(r);
        }
        if let Some(r) = self.lit_vs_ctor(s, t)? {
            return Ok(r);
        }
        self.def_eq_unit_like(t, s)
    }

    fn lazy_delta(&mut self, mut t: E, mut s: E) -> R<Lazy> {
        loop {
            self.burn()?;
            // Native arithmetic only on closed terms here, as Lean and nanoda
            // do: probing open ones at every unfolding step costs far more
            // than it finds (`whnf` still computes open ones that reduce).
            if !self.st.info(t).has_fvar && !self.st.info(s).has_fvar {
                if let Some(t2) = self.reduce_nat(t)? {
                    return Ok(Lazy::Done(self.is_def_eq(t2, s)?));
                }
                if let Some(s2) = self.reduce_nat(s)? {
                    return Ok(Lazy::Done(self.is_def_eq(t, s2)?));
                }
            }
            match (self.delta_rank(t), self.delta_rank(s)) {
                (None, None) => return Ok(Lazy::Stuck(t, s)),
                // A projection application on the other side is reduced first
                // (as Lean and nanoda do): that is usually far cheaper than
                // unfolding the definition.
                (Some(_), None) => match self.reduce_proj_app(s)? {
                    Some(s2) => s = s2,
                    None => t = self.unfold(t)?.expect("delta"),
                },
                (None, Some(_)) => match self.reduce_proj_app(t)? {
                    Some(t2) => t = t2,
                    None => s = self.unfold(s)?.expect("delta"),
                },
                (Some((n1, r1)), Some((n2, r2))) => {
                    if r1 > r2 {
                        t = self.unfold(t)?.expect("delta");
                    } else if r2 > r1 {
                        s = self.unfold(s)?.expect("delta");
                    } else {
                        // Same definition on both sides: compare the arguments
                        // before unfolding, as Lean and nanoda do, but never
                        // twice for the same pair. Otherwise a failing
                        // comparison, then unfolding, then the same at every
                        // level below, is exponential.
                        if n1 == n2 && !self.head_args_fail.contains(&(t, s)) {
                            // For a regular definition, as Lean and nanoda do.
                            // For an abbreviation, only within a small budget:
                            // comparing its arguments is usually much cheaper
                            // than unfolding it, but can be hopeless.
                            let eq = if r1 != u64::MAX {
                                self.same_head_args_eq(t, s)?
                            } else {
                                self.try_with_budget(ABBREV_ARGS_BUDGET, |tc| tc.same_head_args_eq(t, s))?
                                    .unwrap_or(false)
                            };
                            if eq {
                                return Ok(Lazy::Done(true));
                            }
                            self.head_args_fail.insert((t, s));
                        }
                        t = self.unfold(t)?.expect("delta");
                        s = self.unfold(s)?.expect("delta");
                    }
                }
            }
            t = self.whnf_core(t)?;
            s = self.whnf_core(s)?;
            if let Some(r) = self.quick_def_eq(t, s)? {
                return Ok(Lazy::Done(r));
            }
        }
    }

    /// `f.{ls} as =?= f.{ls'} bs` by comparing levels and arguments only.
    /// Run `f` with at most `budget` units of work. If it runs out, the work
    /// is abandoned and `None` returned; any other error is passed on. Only for
    /// heuristics whose failure the caller handles by doing the full work.
    fn try_with_budget<T>(&mut self, budget: u64, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        let old = self.attempt_floor;
        self.attempt_floor = old.max(self.fuel.saturating_sub(budget));
        let r = f(self);
        self.attempt_floor = old;
        match r {
            Err(KError::Resource(_)) if self.attempt_aborted && self.fuel > old => {
                self.attempt_aborted = false;
                Ok(None)
            }
            Err(e) => Err(e),
            Ok(v) => Ok(Some(v)),
        }
    }

    fn same_head_args_eq(&mut self, t: E, s: E) -> R<bool> {
        let (f, xs) = self.st.spine(t);
        let (g, ys) = self.st.spine(s);
        let (Node::Const(_, l1), Node::Const(_, l2)) = (self.st.node(f), self.st.node(g)) else { return Ok(false) };
        if xs.len() != ys.len() || !self.levels_eq(l1, l2) {
            return Ok(false);
        }
        for (x, y) in xs.into_iter().zip(ys) {
            if !self.is_def_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn def_eq_app(&mut self, t: E, s: E) -> R<bool> {
        if !matches!(self.st.node(t), Node::App(..)) || !matches!(self.st.node(s), Node::App(..)) {
            return Ok(false);
        }
        let (f, xs) = self.st.spine(t);
        let (g, ys) = self.st.spine(s);
        if xs.len() != ys.len() || !self.is_def_eq(f, g)? {
            return Ok(false);
        }
        for (x, y) in xs.into_iter().zip(ys) {
            if !self.is_def_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Eta for functions: `λx. f x =?= f`.
    fn try_eta(&mut self, t: E, s: E) -> R<bool> {
        if !matches!(self.st.node(t), Node::Lam(..)) || matches!(self.st.node(s), Node::Lam(..)) {
            return Ok(false);
        }
        let st = self.infer(s, false)?;
        let st = self.whnf(st)?;
        let Node::Pi(d, _) = self.st.node(st) else { return Ok(false) };
        let b0 = self.st.bvar(0);
        let body = self.st.app(s, b0);
        let lam = self.st.mk(Node::Lam(d, body));
        self.is_def_eq(t, lam)
    }

    /// Eta for structures: `⟨s.1, …, s.n⟩ =?= s`.
    fn try_eta_struct(&mut self, t: E, s: E) -> R<bool> {
        let (h, args) = self.st.spine(s);
        let Node::Const(c, _) = self.st.node(h) else { return Ok(false) };
        let Some(Kind::Ctor { induct, num_params, num_fields, .. }) = self.get_const(c).map(|c| c.kind.clone()) else {
            return Ok(false);
        };
        if args.len() != (num_params + num_fields) as usize || self.structure_like(induct).is_none() {
            return Ok(false);
        }
        let tt = self.infer(t, false)?;
        let ts = self.infer(s, false)?;
        if !self.is_def_eq(tt, ts)? {
            return Ok(false);
        }
        for i in 0..num_fields {
            let p = self.st.mk(Node::Proj(induct, i, t));
            if !self.is_def_eq(p, args[(num_params + i) as usize])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Any two values of a type with one constructor and no fields are equal.
    fn def_eq_unit_like(&mut self, t: E, s: E) -> R<bool> {
        let tt = self.infer(t, false)?;
        let tt = self.whnf(tt)?;
        let Node::Const(i, _) = self.st.node(self.st.head(tt)) else { return Ok(false) };
        match self.structure_like(i) {
            Some((_, _, 0)) => {
                let ts = self.infer(s, false)?;
                self.is_def_eq(tt, ts)
            }
            _ => Ok(false),
        }
    }

    /// A literal against a constructor form: `3 =?= Nat.succ x`, `"a" =?= String.mk l`.
    fn lit_vs_ctor(&mut self, t: E, s: E) -> R<Option<bool>> {
        let head = self.st.head(s);
        let head_name = match self.st.node(head) {
            Node::Const(n, _) => Some(n),
            _ => None,
        };
        let b = &self.env.builtins;
        match self.st.node(t) {
            Node::Nat(i) if head_name.is_some() && (head_name == b.nat_succ || head_name == b.nat_zero) => {
                // Compare structurally, one constructor at a time. (Rebuilding
                // `Nat.succ (n-1)` would just be folded back into `n`.)
                let v = self.st.nat_val(i).clone();
                let (_, args) = self.st.spine(s);
                if head_name == b.nat_zero {
                    return Ok(Some(v.is_zero() && args.is_empty()));
                }
                if v.is_zero() || args.len() != 1 {
                    return Ok(Some(false));
                }
                let pred = self.st.nat(v - 1u32);
                Ok(Some(self.is_def_eq(pred, args[0])?))
            }
            // Against the expansion function, or (once lazy delta has unfolded
            // `String.ofList`) against a constructor of `String`.
            Node::Str(_)
                if head_name.is_some()
                    && b.string.is_some()
                    && (head_name == b.string_mk
                        || matches!(
                            head_name.and_then(|n| self.get_const(n)).map(|c| c.kind.clone()),
                            Some(Kind::Ctor { induct, .. }) if Some(induct) == b.string
                        )) =>
            {
                let c = self.str_to_ctor(t)?;
                Ok(Some(self.is_def_eq(c, s)?))
            }
            _ => Ok(None),
        }
    }
}

enum Lazy {
    Done(bool),
    Stuck(E, E),
}

/// Is `l` syntactically a universe parameter?
pub fn level_param(st: &Store, l: L) -> Option<NameId> {
    match st.lnode(l) {
        Level::Param(p) => Some(p),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `s (s (… (s x)))` with `n` applications.
    fn tower(tc: &mut TC, s: E, x: E, n: usize) -> E {
        (0..n).fold(x, |e, _| tc.st.app(s, e))
    }

    fn deep_def_eq(n: usize) -> R<bool> {
        let mut st = Store::new();
        let env = KEnv::default();
        let mut tc = TC::new(&mut st, &env, Vec::new());
        let prop = tc.st.sort(tc.st.zero);
        let p_to_p = tc.st.mk(Node::Pi(prop, prop));
        let s = tc.fresh_fvar(p_to_p, None);
        let x = tc.fresh_fvar(prop, None);
        let y = tc.fresh_fvar(prop, None);
        let a = tower(&mut tc, s, x, n);
        let b = tower(&mut tc, s, y, n);
        tc.is_def_eq(a, b)
    }

    #[test]
    fn deep_def_eq_is_a_resource_error_not_an_overflow() {
        // Off the `check` thread, `TC` assumes a small stack budget, so a deep
        // enough comparison must stop with a resource error, not overflow.
        let r =
            std::thread::Builder::new().stack_size(16 << 20).spawn(|| deep_def_eq(100_000)).unwrap().join().unwrap();
        match r {
            Err(e) => assert!(e.is_resource(), "expected a resource error, got: {e}"),
            Ok(v) => panic!("expected a resource error, got a verdict: {v}"),
        }
    }

    #[test]
    fn deep_def_eq_decides_on_the_checker_stack() {
        // The stack `check` runs on is deep enough for a long comparison.
        let r = std::thread::Builder::new()
            .stack_size(STACK_SIZE)
            .spawn(|| {
                set_stack_base();
                deep_def_eq(100_000)
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(r, Ok(false));
    }

    #[test]
    fn shallow_def_eq_still_decides() {
        assert_eq!(deep_def_eq(100), Ok(false));
    }
}
