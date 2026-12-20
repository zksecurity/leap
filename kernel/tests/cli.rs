use std::process::{Command, Stdio};

fn checker() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-kernel"));
    cmd.stdin(Stdio::null()).env("KERNEL_THREADS", "1");
    cmd
}

#[test]
fn startup_error_is_not_a_verdict() {
    let result = checker().env("KERNEL_THREADS", "0").output().unwrap();
    assert_eq!(result.status.code(), Some(3));
}

#[test]
fn worker_panic_is_not_a_verdict() {
    // Writing the diagnostic to a closed pipe panics in the commit thread.
    let (reader, stderr) = std::io::pipe().unwrap();
    drop(reader);
    let result = checker().stderr(stderr).status().unwrap();
    assert_eq!(result.code(), Some(3));
}

#[cfg(feature = "fault-injection")]
#[path = "fixtures/inputs.rs"]
mod fixtures;

/// Host failures that a test build injects (`fault-injection`): a failed read of the export, a reader thread that cannot
/// start and a checking thread that cannot start are no verdict.
#[cfg(feature = "fault-injection")]
#[test]
fn a_host_failure_is_not_a_verdict() {
    use std::io::Write;
    for fault in ["read", "reader-spawn", "checker-spawn"] {
        let mut child = checker()
            .env("LEAP_KERNEL_FAULT", fault)
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let writer = std::thread::spawn(move || {
            // A process that stops reading early closes the pipe; that is its own outcome, not the test's.
            let _ = stdin.write_all(fixtures::text!("tests/nat-init").as_bytes());
        });
        let output = child.wait_with_output().unwrap();
        writer.join().unwrap();
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(3), "{fault}: {report}");
        assert!(report.contains("the host failed while checking the export"), "{fault}: {report}");
    }
}
