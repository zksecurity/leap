//! The `leap-kernel` binary: exit codes, and the kernel rules it checks every export under.
#[path = "fixtures/mod.rs"]
mod fixtures;

use std::io::Write;
use std::process::{Command, Output, Stdio};

const EXE: &str = env!("CARGO_BIN_EXE_leap-kernel");

fn checker() -> Command {
    let mut cmd = Command::new(EXE);
    cmd.stdin(Stdio::null()).env("KERNEL_THREADS", "1");
    cmd
}

/// Run `cmd` on `input`, capturing its report.
fn run(mut cmd: Command, input: &str) -> Output {
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_owned();
    let writer = std::thread::spawn(move || {
        // A process that stops reading early closes the pipe; that is its own outcome, not the test's.
        let _ = stdin.write_all(input.as_bytes());
    });
    let output = child.wait_with_output().unwrap();
    writer.join().unwrap();
    output
}

fn report(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// The export as Lean 4.37 wrote it, accepted only under 4.37's kernel rules.
fn partial_eta() -> &'static str {
    fixtures::text!("tests/cli/partial-eta")
}

#[test]
fn startup_error_is_not_a_verdict() {
    let mut cmd = checker();
    cmd.env("KERNEL_THREADS", "0");
    let result = run(cmd, partial_eta());
    assert_eq!(result.status.code(), Some(3), "{}", report(&result));
}

#[test]
fn an_argument_is_a_usage_error() {
    let mut cmd = checker();
    cmd.arg("x");
    let result = run(cmd, partial_eta());
    assert_eq!(result.status.code(), Some(3), "{}", report(&result));
    assert!(report(&result).starts_with("usage: "), "{}", report(&result));
}

#[test]
fn worker_panic_is_not_a_verdict() {
    // Writing the diagnostic to a closed pipe panics in the commit thread.
    let (reader, stderr) = std::io::pipe().unwrap();
    drop(reader);
    let mut child = checker().stdin(Stdio::piped()).stderr(stderr).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let _ = stdin.write_all(partial_eta().as_bytes());
    drop(stdin);
    assert_eq!(child.wait().unwrap().code(), Some(3));
}

#[test]
fn every_export_is_checked_under_this_releases_rules() {
    let older = partial_eta().replacen("\"version\":\"4.37.0\"", "\"version\":\"4.36.0\"", 1);
    assert_ne!(older, partial_eta());
    for (name, export) in [("4.37.0", partial_eta()), ("4.36.0", older.as_str())] {
        let result = run(checker(), export);
        assert_eq!(result.status.code(), Some(0), "{name}: {}", report(&result));
    }
}

/// Host failures that a test build injects (`fault-injection`): a failed read of the export, a reader thread that cannot
/// start and a checking thread that cannot start are no verdict.
#[cfg(feature = "fault-injection")]
#[test]
fn a_host_failure_is_not_a_verdict() {
    for fault in ["read", "reader-spawn", "checker-spawn"] {
        let mut cmd = checker();
        cmd.env("LEAP_KERNEL_FAULT", fault);
        let result = run(cmd, partial_eta());
        assert_eq!(result.status.code(), Some(3), "{fault}: {}", report(&result));
        assert!(report(&result).contains("the host failed while checking the export"), "{fault}: {}", report(&result));
    }
}
