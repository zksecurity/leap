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

#[test]
fn export_from_pipe_and_regular_file() {
    use std::io::Write;
    let data = b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"ie\":0,\"sort\":0}";
    let (reader, mut writer) = std::io::pipe().unwrap();
    writer.write_all(data).unwrap();
    drop(writer);
    let piped = checker().stdin(reader).output().unwrap();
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
