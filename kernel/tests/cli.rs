//! The `leap-kernel` binary: exit codes, the rule set it selects from the export's `meta.lean.version`, and the
//! consensus check of an export without one.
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

/// The export as Lean 4.37 wrote it, whose verdict depends on the rules.
fn versioned() -> &'static str {
    fixtures::text!("tests/cli/partial-eta")
}

fn unversioned() -> &'static str {
    fixtures::text!("tests/cli/partial-eta-unversioned")
}

/// A one-line export whose metadata record is `meta`.
fn metadata(meta: &str) -> String {
    format!("{{\"meta\":{meta}}}\n")
}

#[test]
fn startup_error_is_not_a_verdict() {
    let mut cmd = checker();
    cmd.env("KERNEL_THREADS", "0");
    let result = run(cmd, versioned());
    assert_eq!(result.status.code(), Some(3), "{}", report(&result));
}

#[test]
fn worker_panic_is_not_a_verdict() {
    // Writing the diagnostic to a closed pipe panics in the commit thread.
    let (reader, stderr) = std::io::pipe().unwrap();
    drop(reader);
    let mut child = checker().stdin(Stdio::piped()).stderr(stderr).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let _ = stdin.write_all(versioned().as_bytes());
    drop(stdin);
    assert_eq!(child.wait().unwrap().code(), Some(3));
}

#[test]
fn the_version_selects_the_rules_and_the_report_names_them() {
    let result = run(checker(), versioned());
    assert_eq!(result.status.code(), Some(0), "{}", report(&result));
    assert!(report(&result).contains("kernel rules: Lean 4.37.0 (meta.lean.version 4.37.0)"), "{}", report(&result));
    let older = versioned().replacen("\"version\":\"4.37.0\"", "\"version\":\"4.36.0\"", 1);
    assert_ne!(older, versioned());
    let result = run(checker(), &older);
    assert_eq!(result.status.code(), Some(1), "{}", report(&result));
    assert!(report(&result).contains("kernel rules: Lean 4.36.0 (meta.lean.version 4.36.0)"), "{}", report(&result));
    assert!(report(&result).contains("etaConv"), "{}", report(&result));
}

#[test]
fn a_version_without_rules_is_declined_and_named() {
    let format = "\"format\":{\"version\":\"3.1.0\"}";
    for (lean, reason) in [
        ("{\"version\":\"4.37.0-nightly-2026-10-30\"}", "\"4.37.0-nightly-2026-10-30\" (meta.lean.version) has no kernel rule set"),
        ("{\"version\":\"4.38.0\"}", "\"4.38.0\" (meta.lean.version) has no kernel rule set"),
        ("{\"version\":null}", "meta.lean.version is not a string"),
        ("{\"version\":437}", "meta.lean.version is not a string"),
        ("\"4.37.0\"", "meta.lean is not an object"),
        ("null", "meta.lean is not an object"),
    ] {
        let result = run(checker(), &metadata(&format!("{{{format},\"lean\":{lean}}}")));
        assert_eq!(result.status.code(), Some(2), "{lean}: {}", report(&result));
        assert!(report(&result).contains(reason), "{lean}: {}", report(&result));
    }
}

#[test]
fn malformed_metadata_is_rejected_before_any_consensus_check() {
    // The two malformed format versions of the soundness-witness catalog, which have no `meta.lean` either.
    for version in ["3.1.", "3.1.bad"] {
        let result = run(checker(), &metadata(&format!("{{\"format\":{{\"version\":\"{version}\"}}}}")));
        assert_eq!(result.status.code(), Some(1), "{version}: {}", report(&result));
        assert_eq!(report(&result).trim_end(), "line 1: unsupported export format", "{version}");
    }
    let result = run(checker(), "");
    assert_eq!(result.status.code(), Some(1), "{}", report(&result));
    assert_eq!(report(&result).trim_end(), "missing metadata");
}

#[test]
fn unversioned_verdicts_that_differ_are_declined() {
    let result = run(checker(), unversioned());
    assert_eq!(result.status.code(), Some(2), "{}", report(&result));
    let text = report(&result);
    assert!(text.contains("meta.lean.version is absent and the kernel rules of Lean 4.36.0 and Lean 4.37.0 disagree"), "{text}");
    assert!(text.contains("Lean 4.36.0 rules (rejected): "), "{text}");
    assert!(text.contains("Lean 4.37.0 rules (accepted): checked "), "{text}");
}

#[test]
fn unversioned_rejections_with_different_reasons_print_both() {
    let result = run(checker(), fixtures::text!("tests/cli/partial-eta-then-mistyped-unversioned"));
    assert_eq!(result.status.code(), Some(1), "{}", report(&result));
    let text = report(&result);
    assert!(text.contains("meta.lean.version is absent; this is the verdict of the kernel rules of both Lean 4.36.0 and Lean 4.37.0"), "{text}");
    let reason = |preset: &str| {
        let label = format!("Lean {preset} rules (rejected): ");
        let start = text.find(&label).unwrap_or_else(|| panic!("{label}: {text}")) + label.len();
        text[start..].lines().next().unwrap().to_owned()
    };
    assert!(reason("4.36.0").contains("etaConv") && !reason("4.36.0").contains("etaConvMistyped"), "{text}");
    assert!(reason("4.37.0").contains("etaConvMistyped"), "{text}");
}

#[test]
fn unversioned_verdicts_that_agree_are_reported_once() {
    let format = "\"format\":{\"version\":\"3.1.0\"}";
    for meta in [format!("{{{format}}}"), format!("{{{format},\"lean\":{{\"githash\":\"\"}}}}")] {
        let result = run(checker(), &metadata(&meta));
        assert_eq!(result.status.code(), Some(0), "{meta}: {}", report(&result));
        let text = report(&result);
        assert!(text.contains("this is the verdict of the kernel rules of both"), "{text}");
        assert_eq!(text.matches("checked 0 declaration groups").count(), 1, "{text}");
    }
}

#[test]
fn a_failing_consensus_check_is_not_a_verdict() {
    // With one file descriptor beyond the standard streams, enough to load the binary, the first check cannot start.
    let mut cmd = Command::new("sh");
    cmd.args(["-c", "ulimit -n 4 && exec \"$0\"", EXE]).env("KERNEL_THREADS", "1");
    let result = run(cmd, unversioned());
    assert_eq!(result.status.code(), Some(3), "{}", report(&result));
    assert!(report(&result).contains("cannot start the check under Lean 4.36.0's rules"), "{}", report(&result));
}

#[test]
fn the_consensus_child_refuses_versioned_input() {
    let mut cmd = checker();
    cmd.arg("--consensus-child=4.37.0");
    let result = run(cmd, versioned());
    assert_eq!(result.status.code(), Some(3), "{}", report(&result));
    assert!(report(&result).contains("the consensus check takes only an export without meta.lean.version"));
}

#[test]
fn the_consensus_child_answers_outside_the_verdict_codes() {
    for (preset, code) in [("4.36.0", 11), ("4.37.0", 10)] {
        let mut cmd = checker();
        cmd.arg(format!("--consensus-child={preset}"));
        let result = run(cmd, unversioned());
        assert_eq!(result.status.code(), Some(code), "{preset}: {}", report(&result));
    }
    for args in [&["--consensus-child=4.35.0"][..], &["--consensus-child=4.37.0", "x"], &["x"]] {
        let mut cmd = checker();
        cmd.args(args);
        let result = run(cmd, unversioned());
        assert_eq!(result.status.code(), Some(3), "{args:?}: {}", report(&result));
        assert!(report(&result).starts_with("usage: "), "{args:?}: {}", report(&result));
    }
}

#[test]
fn an_early_rejection_of_a_long_unversioned_export_is_its_verdict() {
    // Past the reader's 4 MiB blocks and the two it queues, so the check stops long before the input ends.
    let head = format!("{}not a record\n", metadata("{\"format\":{\"version\":\"3.1.0\"}}"));
    let tail = "{\"in\":1,\"str\":{}}\n".repeat(32 * 1024 * 1024 / 19 + 1);
    let control = run(checker(), &head);
    assert_eq!(control.status.code(), Some(1), "{}", report(&control));
    assert!(report(&control).contains("line 2: "), "{}", report(&control));
    let long = run(checker(), &(head + &tail));
    assert_eq!(long.status.code(), Some(1), "{}", report(&long));
    assert_eq!(report(&long), report(&control));
}

/// Host failures that a test build injects (`fault-injection`): a failed read of the export, a reader thread that cannot
/// start and a checking thread that cannot start are no verdict, checked directly and through the consensus checks alike.
#[cfg(feature = "fault-injection")]
#[test]
fn a_host_failure_is_not_a_verdict() {
    for fault in ["read", "reader-spawn", "checker-spawn"] {
        let mut cmd = checker();
        cmd.env("LEAP_KERNEL_FAULT", fault);
        let direct = run(cmd, versioned());
        assert_eq!(direct.status.code(), Some(3), "{fault}: {}", report(&direct));
        assert!(report(&direct).contains("the host failed while checking the export"), "{fault}: {}", report(&direct));
        let mut cmd = checker();
        cmd.env("LEAP_KERNEL_FAULT", fault);
        let consensus = run(cmd, unversioned());
        assert_eq!(consensus.status.code(), Some(3), "{fault}: {}", report(&consensus));
        assert!(report(&consensus).contains("the check under Lean 4.36.0's rules failed"), "{fault}: {}", report(&consensus));
    }
}
