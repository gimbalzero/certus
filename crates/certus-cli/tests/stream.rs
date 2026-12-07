use std::path::Path;
use std::process::{Command, Output};

const CERTIFICATE: &str = "../certus-kernel/tests/fixtures/sum_explicit.cert.ndjson";

fn check_stream(path: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_certus"))
        .arg("check")
        .arg(path)
        .args(["--stream", "--jobs", "4"])
        .env("CERTUS_STREAM_BATCH", "1")
        .env_remove("CERTUS_PROGRESS")
        .env_remove("CERTUS_EXTRACT")
        .output()
        .expect("run certus")
}

#[test]
fn checks_plain_and_zstd_exports_in_streaming_mode() {
    let input = Path::new(CERTIFICATE);
    let compressed = std::env::temp_dir().join(format!("certus-stream-{}.ndjson.zst", std::process::id()));
    let bytes = std::fs::read(input).unwrap();
    std::fs::write(&compressed, zstd::encode_all(bytes.as_slice(), 1).unwrap()).unwrap();

    let plain = check_stream(input);
    let zipped = check_stream(&compressed);
    let _ = std::fs::remove_file(compressed);

    for output in [plain, zipped] {
        assert_eq!(output.status.code(), Some(0), "{}", String::from_utf8_lossy(&output.stderr));
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            stdout.starts_with("OK: 83 declarations type-checked") && stdout.contains("on 1 thread, streaming"),
            "{stdout}"
        );
    }
}
