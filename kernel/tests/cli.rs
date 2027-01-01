use std::io::Write;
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
fn standalone_cli_refuses_vlean_sound_and_certificates() {
    let sample_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/vlean-sample.ndjson");
    let sample = std::fs::read_to_string(&sample_path).unwrap();
    // Append minimal String/Char literal support, rec/rec_x/23, VLean.Accepted, VLean.sound, and
    // a valid certificate theorem (`VLean.sound "certThm" "claim" rec True.intro`).
    let stream = format!(
        "{sample}\
{{\"il\":10001,\"succ\":0}}\n\
{{\"in\":10001,\"str\":{{\"pre\":0,\"str\":\"String\"}}}}\n\
{{\"in\":10002,\"str\":{{\"pre\":0,\"str\":\"Char\"}}}}\n\
{{\"in\":10003,\"str\":{{\"pre\":10002,\"str\":\"ofNat\"}}}}\n\
{{\"in\":10004,\"str\":{{\"pre\":10001,\"str\":\"ofList\"}}}}\n\
{{\"in\":10005,\"str\":{{\"pre\":0,\"str\":\"VLean\"}}}}\n\
{{\"in\":10006,\"str\":{{\"pre\":10005,\"str\":\"Accepted\"}}}}\n\
{{\"in\":10007,\"str\":{{\"pre\":10005,\"str\":\"sound\"}}}}\n\
{{\"in\":10008,\"str\":{{\"pre\":0,\"str\":\"rec\"}}}}\n\
{{\"in\":10009,\"str\":{{\"pre\":0,\"str\":\"rec_x\"}}}}\n\
{{\"in\":10010,\"num\":{{\"pre\":0,\"i\":23}}}}\n\
{{\"in\":10011,\"str\":{{\"pre\":0,\"str\":\"certThm\"}}}}\n\
{{\"ie\":10000,\"sort\":0}}\n\
{{\"ie\":10001,\"sort\":10001}}\n\
{{\"ie\":10002,\"const\":{{\"name\":38,\"us\":[]}}}}\n\
{{\"ie\":10003,\"const\":{{\"name\":39,\"us\":[]}}}}\n\
{{\"ie\":10004,\"const\":{{\"name\":132,\"us\":[0]}}}}\n\
{{\"ie\":10005,\"const\":{{\"name\":22,\"us\":[]}}}}\n\
{{\"ie\":10006,\"const\":{{\"name\":23,\"us\":[]}}}}\n\
{{\"ie\":10007,\"const\":{{\"name\":10001,\"us\":[]}}}}\n\
{{\"ie\":10008,\"const\":{{\"name\":10002,\"us\":[]}}}}\n\
{{\"ie\":10009,\"bvar\":0}}\n\
{{\"ie\":10010,\"bvar\":1}}\n\
{{\"ie\":10011,\"bvar\":2}}\n\
{{\"ie\":10012,\"forallE\":{{\"name\":0,\"type\":10002,\"body\":10008,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10013,\"lam\":{{\"name\":0,\"type\":10002,\"body\":10009,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10014,\"app\":{{\"fn\":10004,\"arg\":10008}}}}\n\
{{\"ie\":10015,\"forallE\":{{\"name\":0,\"type\":10014,\"body\":10007,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10016,\"lam\":{{\"name\":0,\"type\":10014,\"body\":10003,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10017,\"forallE\":{{\"name\":0,\"type\":10000,\"body\":10000,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10018,\"forallE\":{{\"name\":0,\"type\":10007,\"body\":10017,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10019,\"forallE\":{{\"name\":0,\"type\":10007,\"body\":10018,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10020,\"lam\":{{\"name\":0,\"type\":10000,\"body\":10009,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10021,\"lam\":{{\"name\":0,\"type\":10007,\"body\":10020,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10022,\"lam\":{{\"name\":0,\"type\":10007,\"body\":10021,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10023,\"const\":{{\"name\":10006,\"us\":[]}}}}\n\
{{\"ie\":10024,\"app\":{{\"fn\":10023,\"arg\":10011}}}}\n\
{{\"ie\":10025,\"app\":{{\"fn\":10024,\"arg\":10010}}}}\n\
{{\"ie\":10026,\"app\":{{\"fn\":10025,\"arg\":10009}}}}\n\
{{\"ie\":10027,\"forallE\":{{\"name\":0,\"type\":10026,\"body\":10010,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10028,\"forallE\":{{\"name\":0,\"type\":10000,\"body\":10027,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10029,\"forallE\":{{\"name\":0,\"type\":10007,\"body\":10028,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10030,\"forallE\":{{\"name\":0,\"type\":10007,\"body\":10029,\"binderInfo\":\"default\"}}}}\n\
{{\"ie\":10031,\"const\":{{\"name\":10007,\"us\":[]}}}}\n\
{{\"ie\":10032,\"const\":{{\"name\":10008,\"us\":[]}}}}\n\
{{\"ie\":10035,\"strVal\":\"claim\"}}\n\
{{\"ie\":10036,\"strVal\":\"certThm\"}}\n\
{{\"ie\":10037,\"app\":{{\"fn\":10031,\"arg\":10036}}}}\n\
{{\"ie\":10038,\"app\":{{\"fn\":10037,\"arg\":10035}}}}\n\
{{\"ie\":10039,\"app\":{{\"fn\":10038,\"arg\":10032}}}}\n\
{{\"ie\":10040,\"app\":{{\"fn\":10039,\"arg\":10006}}}}\n\
{{\"def\":{{\"name\":10001,\"levelParams\":[],\"type\":10001,\"value\":10002,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10001]}}}}\n\
{{\"def\":{{\"name\":10002,\"levelParams\":[],\"type\":10001,\"value\":10002,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10002]}}}}\n\
{{\"def\":{{\"name\":10003,\"levelParams\":[],\"type\":10012,\"value\":10013,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10003]}}}}\n\
{{\"def\":{{\"name\":10004,\"levelParams\":[],\"type\":10015,\"value\":10016,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10004]}}}}\n\
{{\"def\":{{\"name\":10008,\"levelParams\":[],\"type\":10000,\"value\":10005,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10008]}}}}\n\
{{\"def\":{{\"name\":10009,\"levelParams\":[],\"type\":10000,\"value\":10005,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10009]}}}}\n\
{{\"def\":{{\"name\":10010,\"levelParams\":[],\"type\":10000,\"value\":10005,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10010]}}}}\n\
{{\"opaque\":{{\"name\":10006,\"levelParams\":[],\"type\":10019,\"value\":10022,\"isUnsafe\":false,\"all\":[10006]}}}}\n\
{{\"axiom\":{{\"name\":10007,\"levelParams\":[],\"type\":10030,\"isUnsafe\":false}}}}\n\
{{\"thm\":{{\"name\":10011,\"levelParams\":[],\"type\":10032,\"value\":10040,\"all\":[10011]}}}}\n"
    );

    let mut child = Command::new(env!("CARGO_BIN_EXE_leap-kernel"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env("KERNEL_THREADS", "1")
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(stream.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1), "standalone CLI must refuse VLean.sound; stderr={}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("VLean.sound") && stderr.contains("disabled"),
        "expected VLean.sound OFF refusal on stderr, got: {stderr}"
    );
}
