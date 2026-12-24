use std::process::Command;

fn rejects(args: &[&str], message: &str) {
    let output = Command::new(env!("CARGO_BIN_EXE_pqai-tests"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
        .args(args)
        .output()
        .unwrap();
    assert!(!output.status.success(), "{args:?} unexpectedly succeeded");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(message), "{args:?}: {stderr}");
}

#[test]
fn rejects_unused_cases() {
    for selection in ["field-k", "field-k.add"] {
        rejects(&[selection, "--cases", "fixtures"], "--cases requires");
    }
}

#[test]
fn rejects_duplicate_cases() {
    rejects(
        &["verifier", "--cases", "first", "--cases", "second"],
        "duplicate --cases",
    );
}
