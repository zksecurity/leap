//! The machine of `--gpu HOST`, where vlean proves on a GPU. Only the proving step runs there: leap uploads what it needs, starts
//! vlean's command and fetches the extension. vlean's setup script puts the command, [`PROVE`], and the library there.
//!
//! What a job needs is in a folder of its own on the machine, by a name that no other job has, on any computer: [`HERE`] has it.
//! A file is there under its name once it is whole: before that it has the ending `.part`, and an upload goes on at its end. So does
//! the download. vlean's command does not end with the connection, and started again it goes on, or waits for the first one. So a
//! run that lost its connection goes on when the same command is given again. The folder there goes once the proof is here.
//!
//! Nothing that comes back is trusted. The extension is put together with the proof it goes on from, a claim is opened from that,
//! and leap's verifier and kernel check the claim, as for a proof made here.
use super::prover::{failure, watch};
use super::{Refusal, at, format_bytes, refuse, write_atomic};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::{BufRead, Read, Seek, Write};
use std::path::Path;
use std::process::{Command, Stdio};

/// vlean's command on the machine, from the login's home folder.
const PROVE: &str = "vlean-gpu/prove";
/// The published proof of Mathlib there.
const LIBRARY: &str = "vlean-gpu/Mathlib.vlean";
/// Where leap has the folders of its jobs there.
const JOBS: &str = "vlean-gpu/jobs";
/// In the folder of a job here: the names of its folders on machines, by the host.
const HERE: &str = "gpu.json";
/// The exit status of ssh when it has no connection, or lost it.
const NO_CONNECTION: i32 = 255;
/// That of leap's question whether the machine is ready, when it has vlean's repository without the command.
const HALF_SET_UP: i32 = 120;

pub(super) struct Machine { host: String }

/// What the machine says of itself.
#[derive(Deserialize)]
pub(super) struct Ready {
    /// The root of its library.
    library: String,
    /// The name of its GPU.
    pub device: String,
}

/// What a command on the machine came to.
struct Done { status: i32, stdout: String, stderr: String }

fn problem<T>(message: String) -> Result<T, Refusal> { refuse("gpu", message) }

fn sum(path: &Path) -> Result<String, Refusal> {
    let mut hasher = Sha256::new();
    std::fs::File::open(path).and_then(|mut f| std::io::copy(&mut f, &mut hasher)).map_err(at(path))?;
    Ok(hasher.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// The names of the folders that the job in `dir` has on machines, by the host.
fn folders(dir: &Path) -> Result<BTreeMap<String, String>, Refusal> {
    let path = dir.join(HERE);
    let text = match std::fs::read_to_string(&path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(BTreeMap::new()),
        text => text.map_err(at(&path))?,
    };
    // Folders are deleted by these names.
    let is_name = |name: &String| !name.is_empty() && name.bytes().all(|b| b.is_ascii_hexdigit() || b == b'-');
    serde_json::from_str(&text).ok().filter(|all: &BTreeMap<String, String>| all.values().all(is_name))
        .ok_or_else(|| Refusal { code: "state", message: format!("{} is damaged. Delete {}, and the work starts again.", path.display(), dir.display()), names: Vec::new() })
}

fn write_folders(dir: &Path, all: &BTreeMap<String, String>) -> Result<(), Refusal> {
    let path = dir.join(HERE);
    write_atomic(&path, serde_json::to_string(all).expect("names as JSON").as_bytes()).map_err(at(&path))
}

/// The folders that the job in `dir` still has on machines, a line for each, with the command that deletes it. Work that cannot be
/// stopped keeps its folder.
pub(super) fn left_on_machines(dir: &Path) -> Vec<String> {
    folders(dir).unwrap_or_default().into_iter().map(|(host, name)| {
        let there = format!("{JOBS}/{name}");
        format!("{host} still has work of this job. To delete it: ssh {host} '[ ! -d {there}/work ] || {PROVE} --stop {there}/work && rm -rf {there}'")
    }).collect()
}

/// The last lines of what a command said.
fn end_of(text: &str) -> String {
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    lines[lines.len().saturating_sub(6)..].join("\n")
}

impl Machine {
    /// The machine that ssh calls `host`. None when that is no name for one: ssh would take it for an option.
    pub fn new(host: &str) -> Option<Self> {
        let is_name = !host.is_empty() && !host.starts_with('-') && !host.contains(|c: char| c.is_whitespace() || c.is_control());
        is_name.then(|| Machine { host: host.to_owned() })
    }

    pub fn host(&self) -> &str { &self.host }

    /// Run `script` in a shell on the machine. It has no single quotes, and only names that leap gives, which need none.
    /// What it prints goes to `stdout`, or to the result if there is none. With `told`, its messages go to that log and to the user.
    fn run(&self, what: &str, script: &str, stdin: Stdio, stdout: Option<std::fs::File>, told: Option<&Path>) -> Result<Done, Refusal> {
        debug_assert!(!script.contains('\''));
        let mut ssh = Command::new("ssh");
        // Without a terminal, and without questions, which nobody would answer.
        ssh.args(["-T", "-o", "BatchMode=yes", "-o", "ConnectTimeout=20", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=4", "--", &self.host])
            .arg(format!("sh -c '{script}'")).stdin(stdin).stderr(Stdio::piped()).stdout(stdout.map_or_else(Stdio::piped, Stdio::from));
        super::super::prepare_managed_child(&mut ssh);
        let mut log = told.map(|path| std::fs::File::create(path).map_err(at(path))).transpose()?;
        let mut child = ssh.spawn().map_err(|e| Refusal { code: "gpu", message: format!("ssh: {e}"), names: Vec::new() })?;
        let (out, err) = (child.stdout.take(), child.stderr.take().expect("a piped stderr"));
        // Each pipe has a thread, which ends with ssh.
        let out = std::thread::spawn(move || { let mut text = Vec::new(); if let Some(mut out) = out { let _ = out.read_to_end(&mut text); } text });
        let err = std::thread::spawn(move || {
            let mut text = String::new();
            for line in std::io::BufReader::new(err).split(b'\n').map_while(Result::ok) {
                let line = String::from_utf8_lossy(&line);
                if let Some(log) = &mut log { eprintln!("{line}"); let _ = writeln!(log, "{line}"); }
                text += &format!("{line}\n");
            }
            text
        });
        let status = watch(child, what).map_err(|e| Refusal { code: "gpu", message: format!("ssh: {e}"), names: Vec::new() })?;
        Ok(Done {
            status: status.code().unwrap_or(NO_CONNECTION), stderr: err.join().expect("a pipe's thread"),
            stdout: String::from_utf8_lossy(&out.join().expect("a pipe's thread")).into_owned(),
        })
    }

    /// [`Self::run`] of one of leap's own steps, which only fails with the connection or the machine's disk.
    fn must(&self, what: &str, script: &str, stdin: Stdio, stdout: Option<std::fs::File>) -> Result<String, Refusal> {
        let done = self.run(what, script, stdin, stdout, None)?;
        match done.status {
            0 => Ok(done.stdout),
            NO_CONNECTION => self.lost(&done),
            _ => problem(format!("{what} failed on {}:\n{}", self.host, end_of(&done.stderr))),
        }
    }

    fn lost<T>(&self, done: &Done) -> Result<T, Refusal> {
        problem(format!("the connection to {} was lost. Run the same command again: it goes on from there.\n{}", self.host, end_of(&done.stderr)))
    }

    /// Whether vlean can prove there what goes on from the library with the root `library`.
    pub fn ready(&self, library: &str) -> Result<Ready, Refusal> {
        let done = self.run("asking the machine", &format!("[ -e {PROVE} ] || [ ! -d vlean ] || exit {HALF_SET_UP}; exec {PROVE} --ready"), Stdio::null(), None, None)?;
        let host = &self.host;
        let again = format!("ssh {host} 'cd vlean && git pull && scripts/gpu/setup.sh'");
        match done.status {
            0 => {}
            NO_CONNECTION => return problem(format!("{host} cannot be reached. `ssh {host} true` has to work without a question. ssh says:\n{}", end_of(&done.stderr))),
            126 | 127 => return problem(format!("{host} is not set up: `{PROVE}` cannot run there. This sets it up, on Ubuntu 24.04 or newer on x86-64, \
                with an NVIDIA GPU and its driver of version 580 or newer:\n  \
                ssh {host} 'git clone https://github.com/zksecurity/vlean && vlean/scripts/gpu/setup.sh'")),
            HALF_SET_UP => return problem(format!("{host} is not set up: it has vlean, but `{PROVE}` is not there yet. This goes on with the setup, and says what is missing:\n  {again}")),
            _ => return problem(format!("{host} is not ready:\n{}", end_of(&done.stderr))),
        }
        let update = format!("This brings it up to date:\n  {again}");
        let Ok(ready) = serde_json::from_str::<Ready>(&done.stdout) else {
            return problem(format!("`{PROVE} --ready` on {host} says something that this leap does not understand. {update}"));
        };
        if ready.library != library {
            return problem(format!("{host} has another proof of Mathlib than this computer, and what it proves would not fit. {update}"));
        }
        Ok(ready)
    }

    /// Prove on the machine what `export` has on top of `from`, or of the library, over the project's proofs `bases`, and put the
    /// extension at `to`. The work is in `dir` here.
    pub fn prove(&self, dir: &Path, export: &Path, from: Option<&Path>, bases: &[&Path], to: &Path) -> Result<(), Refusal> {
        let there = self.folder(dir)?;
        let (work, extension) = (format!("{there}/work"), format!("{there}/new.vlean"));
        let files: Vec<(&str, &Path)> = [("export", export)].into_iter().chain(from.map(|f| ("from", f))).chain(bases.iter().map(|&b| ("base", b))).collect();
        let sums = files.iter().map(|(_, file)| sum(file)).collect::<Result<Vec<_>, _>>()?;
        let names: Vec<String> = files.iter().zip(&sums).map(|((kind, _), sum)| format!("{there}/{kind}-{}", &sum[..16])).collect();
        let mut left = Vec::new();
        for (((_, file), name), sum) in files.iter().zip(&names).zip(&sums) {
            // A file that has been damaged since goes, with what has been made of it, once nothing works on that any more.
            let has = self.must("looking for files", &format!("mkdir -p {there} && if [ -f {name} ]; then \
                if [ \"$(sha256sum < {name})\" = \"{sum}  -\" ]; then echo whole; else \
                [ ! -d {work} ] || {PROVE} --stop {work} >&2 || exit 1; rm -rf {work} {extension} {name} && echo 0; fi; \
                elif [ -f {name}.part ]; then wc -c < {name}.part; else echo 0; fi"), Stdio::null(), None)?;
            if has.trim() == "whole" { continue; }
            let size = file.metadata().map_err(at(file))?.len();
            // More than the file has is of no use.
            let sent = has.trim().parse().ok().filter(|n| *n <= size).unwrap_or(0u64);
            left.push((*file, name, sum, sent, size));
        }
        if !left.is_empty() { eprintln!("Uploading {} to {}.", format_bytes(left.iter().map(|(_, _, _, sent, size)| size - sent).sum()), self.host); }
        for (file, name, sum, sent, _) in left {
            let mut rest = std::fs::File::open(file).map_err(at(file))?;
            rest.seek(std::io::SeekFrom::Start(sent)).map_err(at(file))?;
            self.must("uploading", &format!("cat {} {name}.part", if sent == 0 { ">" } else { ">>" }), rest.into(), None)?;
            // Also what an earlier run has sent is looked at.
            let is_whole = self.must("checking the upload", &format!("if [ \"$(sha256sum < {name}.part)\" = \"{sum}  -\" ]; then mv {name}.part {name} && echo whole; else rm {name}.part; fi"), Stdio::null(), None)?;
            if is_whole.trim() != "whole" { return problem(format!("{} was damaged on its way to {}. Run the same command again.", file.display(), self.host)); }
        }
        let mut names = names.into_iter();
        let export = names.next().expect("the export's name");
        let from = from.and_then(|_| names.next()).unwrap_or_else(|| LIBRARY.into());
        let bases: String = names.map(|b| format!(" --base {b}")).collect();
        eprintln!("Proving on {}, which goes on if this command ends. The same command then takes the result. To stop it: ssh {} {PROVE} --stop {work}", self.host, self.host);
        let log = dir.join("gpu.log");
        let done = self.run("proving", &format!("exec {PROVE} {export} --initial {from}{bases} --work-dir {work} -o {extension}"), Stdio::null(), None, Some(&log))?;
        match done.status {
            0 => {}
            NO_CONNECTION => return self.lost(&done),
            _ => return Err(failure(&format!("proving on {}", self.host), &log)),
        }
        self.fetch(dir, &extension, to)
    }

    /// Fetch the file `from` of the machine to `to`.
    fn fetch(&self, dir: &Path, from: &str, to: &Path) -> Result<(), Refusal> {
        let said = self.must("looking for the proof", &format!("sha256sum < {from} && wc -c < {from}"), Stdio::null(), None)?;
        let said: Vec<&str> = said.split_whitespace().collect();
        let [expected, "-", size] = said[..] else { return problem(format!("{} has no proof at {from}", self.host)) };
        // By its hash, so that the parts of two proofs do not mix. It is the name of a file here.
        let (true, Ok(size)) = (expected.len() == 64 && expected.bytes().all(|b| b.is_ascii_hexdigit()), size.parse::<u64>()) else {
            return problem(format!("{} says nothing useful about the proof at {from}", self.host));
        };
        let part = dir.join(format!("gpu-{}.part", &expected[..16]));
        let mut file = std::fs::File::options().append(true).create(true).open(&part).map_err(at(&part))?;
        let has = file.seek(std::io::SeekFrom::End(0)).map_err(at(&part))?;
        if has < size {
            eprintln!("Fetching {} from {}.", format_bytes(size - has), self.host);
            self.must("fetching the proof", &format!("tail -c +{} {from}", has + 1), Stdio::null(), Some(file))?;
        }
        if sum(&part)? != expected {
            std::fs::remove_file(&part).map_err(at(&part))?;
            return problem(format!("the proof was damaged on its way from {}. Run the same command again.", self.host));
        }
        std::fs::rename(&part, to).map_err(at(to))
    }

    /// Where the machine has the work of the job in `dir`. A new name is kept here before the machine hears of it.
    fn folder(&self, dir: &Path) -> Result<String, Refusal> {
        let mut all = folders(dir)?;
        if !all.contains_key(&self.host) {
            let mut random = [0; 8];
            let source = Path::new("/dev/urandom");
            std::fs::File::open(source).and_then(|mut f| f.read_exact(&mut random)).map_err(at(source))?;
            let name = format!("{}-{:016x}", dir.file_name().expect("a job's folder").to_string_lossy(), u64::from_le_bytes(random));
            all.insert(self.host.clone(), name);
            write_folders(dir, &all)?;
        }
        Ok(format!("{JOBS}/{}", all[&self.host]))
    }

    /// Drop the work of the job in `dir` on this machine, which has ended: the proof is here. Without a connection the name
    /// stays here, for [`left_on_machines`].
    pub fn forget(&self, dir: &Path) -> Result<(), Refusal> {
        let mut all = folders(dir)?;
        let Some(name) = all.remove(&self.host) else { return Ok(()) };
        if self.must("cleaning up", &format!("rm -rf {JOBS}/{name}"), Stdio::null(), None).is_ok() { write_folders(dir, &all)?; }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_host_is_no_option_of_ssh() {
        for host in ["box", "user@box", "10.0.0.1", "ssh://user@box:2222"] { assert!(Machine::new(host).is_some(), "{host}"); }
        for host in ["", "-oProxyCommand=x", "a b", "a\nb"] { assert!(Machine::new(host).is_none(), "{host:?}"); }
    }

    #[test]
    fn the_end_of_what_a_command_said() {
        assert_eq!(end_of("1\n2\n\n3\n4\n5\n6\n7\n\n"), "2\n3\n4\n5\n6\n7");
        assert_eq!(end_of("why\n"), "why");
    }

    #[test]
    fn a_job_has_a_name_of_its_own_on_each_machine() {
        let dir = std::env::temp_dir().join(format!("leap-succinct-machine-{}/0123456789ab-0123456789ab", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (a, b) = (Machine::new("a").unwrap(), Machine::new("b").unwrap());
        let (on_a, on_b) = (a.folder(&dir).unwrap(), b.folder(&dir).unwrap());
        assert_ne!(on_a, on_b);
        assert_eq!((a.folder(&dir).unwrap(), b.folder(&dir).unwrap()), (on_a, on_b));
        // What could delete something else is no name.
        for name in ["", "..", "x y", "a/b"] {
            write_folders(&dir, &[("a".to_owned(), name.to_owned())].into()).unwrap();
            assert_eq!(a.folder(&dir).unwrap_err().code, "state", "{name:?}");
        }
        std::fs::remove_dir_all(dir.parent().unwrap()).unwrap();
    }
}
