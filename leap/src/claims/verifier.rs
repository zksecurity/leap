//! The program `leap-claim-verifier` next to leap-elab, which checks the proof in a claim (`claim-verifier/`). It is a
//! process of its own so that the proof system's code and dependencies stay out of leap-elab.
use serde::Deserialize;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

/// What a claim shows once its proof is checked.
#[derive(Deserialize, Debug)]
#[serde(rename_all = "camelCase")]
pub enum Answer {
    Openings(Vec<Opening>),
    Refused { reason: Reason, detail: String },
}

#[derive(Deserialize, Clone, Copy, PartialEq, Eq, Debug)]
#[serde(rename_all = "camelCase")]
pub enum Reason {
    NotAClaim,
    OtherKind,
    OtherFormat,
    OtherVersion,
    Damaged,
    Conditional,
    Unproven,
}

/// A declaration the claim's proof covers.
#[derive(Deserialize, Debug)]
pub struct Opening {
    /// As vlean writes it.
    pub name: String,
    pub theorem: Option<Theorem>,
    /// The axioms its hidden proof may rest on: by name when the verifier knows it, else by address.
    pub axioms: Vec<String>,
}

#[derive(Deserialize, Debug)]
pub struct Theorem {
    /// The hash, as vlean writes it.
    pub statement: String,
    pub universes: u64,
}

/// The claims checked last in this process, by the hash of their bytes: an edit of a file checks its claims again.
static CHECKED: Mutex<Vec<(blake3::Hash, Arc<Answer>)>> = Mutex::new(Vec::new());
const KEPT: usize = 16;

/// The longest claim, in bytes. leap-kernel has the same bound.
pub const LONGEST: u64 = 64 << 20;
/// How long the verifier may take for a claim. It takes some hundredths of a second.
const DEADLINE: Duration = Duration::from_secs(30);

/// Why the verifier gave no answer.
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    /// There is no such program.
    Missing(String),
    Failed(String),
}

/// Why no claim can be checked on the system `os` ([`std::env::consts::OS`]), if that is so. The verifier runs only confined, with what
/// Linux has for that.
pub fn unsupported(os: &str) -> Option<String> {
    let name = match os { "linux" => return None, "macos" => "macOS", other => other };
    Some(format!("leap cannot check claims on {name} yet"))
}

/// Whether the certificate in `place`, a module or a file, can be checked on the system `os`.
pub fn checkable(place: &str, os: &str) -> Result<(), String> {
    unsupported(os).map_or(Ok(()), |why| Err(format!("{place} has a theorem that a vlean claim proves, and {why}.")))
}

/// Check the proof in `claim`, unless `cancelled` says meanwhile that nobody wants the answer.
pub fn check(claim: &[u8], cancelled: &dyn Fn() -> bool) -> Result<Arc<Answer>, Failure> {
    let key = blake3::hash(claim);
    let checked = || CHECKED.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some((_, answer)) = checked().iter().find(|(k, _)| *k == key) { return Ok(answer.clone()); }
    let program = std::env::current_exe().map_err(|e| Failure::Failed(e.to_string()))?.with_file_name("leap-claim-verifier");
    let answer = Arc::new(run(&program, claim, DEADLINE, cancelled)?);
    let mut checked = checked();
    if checked.len() == KEPT { checked.remove(0); }
    checked.push((key, answer.clone()));
    Ok(answer)
}

/// The proof systems of zero-knowledge claims that the verifier takes, by vlean's numbers.
pub fn releases() -> Result<Vec<u32>, String> {
    let program = std::env::current_exe().map_err(|e| e.to_string())?.with_file_name("leap-claim-verifier");
    let failed = |e: String| format!("{}: {e}", program.display());
    let said = Command::new(&program).arg("--releases").stdin(Stdio::null()).output().map_err(|e| failed(e.to_string()))?;
    let numbers = String::from_utf8_lossy(&said.stdout).split_whitespace().map(str::parse).collect::<Result<_, _>>();
    numbers.ok().filter(|_| said.status.success()).ok_or_else(|| failed(format!("{}", said.status)))
}

/// The number of the stand-in for tests, whose proofs hide nothing.
pub const STAND_IN: u32 = 0;

/// The answer of `program` about `claim`. A program that is not done after `deadline`, or when it is `cancelled`, is
/// killed. None is left running.
fn run(program: &Path, claim: &[u8], deadline: Duration, cancelled: &dyn Fn() -> bool) -> Result<Answer, Failure> {
    let failed = |e: String| Failure::Failed(format!("{}: {e}", program.display()));
    let mut command = Command::new(program);
    command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    leap_sys::process::die_with_parent_cmd(&mut command);
    let mut child = command.spawn().map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => Failure::Missing(program.display().to_string()),
        _ => failed(e.to_string()),
    })?;
    let mut stdin = child.stdin.take().expect("a piped stdin");
    let (stdout, stderr) = (child.stdout.take().expect("a piped stdout"), child.stderr.take().expect("a piped stderr"));
    let read = |from: Box<dyn Read + Send>| {
        let mut bytes = Vec::new();
        from.take(LONGEST).read_to_end(&mut bytes).map(|_| bytes)
    };
    // Each pipe has a thread, which ends with the program.
    let (ended, sent, out, err) = std::thread::scope(|scope| {
        let sent = scope.spawn(move || stdin.write_all(claim));
        let out = scope.spawn(move || read(Box::new(stdout)));
        let err = scope.spawn(move || read(Box::new(stderr)));
        let since = Instant::now();
        let ended = loop {
            let stop = match child.try_wait() {
                Ok(Some(status)) => break Ok(status),
                Ok(None) if cancelled() => "cancelled".to_owned(),
                Ok(None) if since.elapsed() >= deadline => format!("no answer after {} s", deadline.as_secs()),
                Ok(None) => { std::thread::sleep(Duration::from_millis(1)); continue }
                Err(e) => e.to_string(),
            };
            let _ = child.kill();
            let _ = child.wait();
            break Err(stop);
        };
        let joined = |r: std::thread::Result<_>| r.expect("a pipe's thread");
        (ended, sent.join().expect("a pipe's thread"), joined(out.join()), joined(err.join()))
    });
    let status = ended.map_err(failed)?;
    if !status.success() {
        return Err(failed(format!("{status}\n{}", String::from_utf8_lossy(&err.unwrap_or_default()).trim())));
    }
    // It reads the whole claim before it answers.
    sent.map_err(|e| failed(e.to_string()))?;
    serde_json::from_slice(&out.map_err(|e| failed(e.to_string()))?).map_err(|e| failed(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn script(name: &str, text: &str) -> std::path::PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let path = std::env::temp_dir().join(format!("leap-verifier-{name}-{}", std::process::id()));
        std::fs::write(&path, format!("#!/bin/sh\n{text}\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    /// A verifier that reads nothing, or reads all and says nothing, ends at the deadline or when it is cancelled, and
    /// takes no more of the build's time than that.
    #[test]
    fn a_stalled_verifier_is_killed() {
        let claim = vec![b'x'; 1 << 20];
        for (name, text) in [("deaf", "exec sleep 60"), ("mute", "cat > /dev/null; exec sleep 60")] {
            let program = script(name, text);
            let since = Instant::now();
            let late = run(&program, &claim, Duration::from_millis(200), &|| false).unwrap_err();
            assert!(matches!(&late, Failure::Failed(e) if e.contains("no answer")), "{late:?}");
            let stop = run(&program, &claim, DEADLINE, &|| since.elapsed() > Duration::from_millis(400)).unwrap_err();
            assert!(matches!(&stop, Failure::Failed(e) if e.contains("cancelled")), "{stop:?}");
            assert!(since.elapsed() < Duration::from_secs(20));
            std::fs::remove_file(program).unwrap();
        }
    }

    #[test]
    fn claims_are_checked_on_linux_alone() {
        assert_eq!(unsupported("linux"), None);
        assert_eq!(unsupported("macos").as_deref(), Some("leap cannot check claims on macOS yet"));
        assert!(unsupported("freebsd").is_some());
        assert_eq!(checkable("M", "linux"), Ok(()));
        assert_eq!(checkable("M", "macos").unwrap_err(), "M has a theorem that a vlean claim proves, and leap cannot check claims on macOS yet.");
    }

    #[test]
    fn a_verifiers_answer_and_failures_are_told_apart() {
        let ask = |program: &Path| run(program, b"claim", DEADLINE, &|| false);
        let says = script("says", "cat > /dev/null; echo '{\"openings\":[]}'");
        assert!(matches!(ask(&says), Ok(Answer::Openings(o)) if o.is_empty()));
        let dies = script("dies", "echo why >&2; exit 3");
        assert!(matches!(ask(&dies), Err(Failure::Failed(e)) if e.contains("why")));
        for program in [says, dies] { std::fs::remove_file(program).unwrap(); }
        assert!(matches!(ask(Path::new("/nonexistent/verifier")), Err(Failure::Missing(_))));
    }
}
