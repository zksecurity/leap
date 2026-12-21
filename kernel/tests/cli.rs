use std::io::Write;
use std::process::{Command, Output, Stdio};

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

fn check_stream(data: &[u8]) -> Output {
    let (reader, mut writer) = std::io::pipe().unwrap();
    writer.write_all(data).unwrap();
    drop(writer);
    checker().stdin(reader).output().unwrap()
}

#[test]
fn export_from_pipe_and_regular_file() {
    let data = b"{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n{\"ie\":0,\"sort\":0}";
    let piped = check_stream(data);
    let path = std::env::temp_dir().join(format!("leap-reader-{}", std::process::id()));
    let mut file = std::fs::File::create_new(&path).unwrap();
    file.write_all(data).unwrap();
    drop(file);
    let reader = std::fs::File::open(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    let regular = checker().stdin(reader).output().unwrap();
    assert!(piped.status.success(), "{}", String::from_utf8_lossy(&piped.stderr));
    assert!(regular.status.success());
    assert_eq!(regular.stderr, piped.stderr);
}

#[test]
fn export_versions_distinguish_unsupported_from_malformed() {
    for (expected, versions) in [
        (0, &["3.2.0", "3.2.12", "3.2.000", "3.2.18446744073709551616"][..]),
        (2, &["2.0.0", "3.1.0", "3.1.12", "3.3.0", "3.20.1", "4.0.0"][..]),
        (1, &["", ".2.0", "3..0", "3.2", "3.2.", "3.2.a", "3.2.+1", "3.2.1.0", "3.3.bad", "3.2.０"][..]),
    ] {
        for version in versions {
            let stream = format!(r#"{{"meta":{{"format":{{"version":"{version}"}}}}}}"#);
            assert_eq!(check_stream(stream.as_bytes()).status.code(), Some(expected), "{version}");
        }
    }
    for line in [
        r#"{"meta":{}}"#,
        r#"{"meta":{"format":{"version":3.2}}}"#,
        r#"{"meta":{"format":{"version":"3.3.0"}},"ie":0}"#,
    ] {
        assert_eq!(check_stream(line.as_bytes()).status.code(), Some(1), "{line}");
    }
}
