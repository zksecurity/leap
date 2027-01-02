//! Proofs beside a file's pass. Where a pass begins, the file's process forks copies of itself, its twins, and they all go
//! through the commands below. Each does all of every command except a theorem's proof: that is done by the one twin that
//! takes it, and the others go on behind the theorem's statement, as the file's process does. So a proof runs where it always
//! runs, in the state behind its statement, and whatever it changes is its twin's. The twin sends the proof and what the
//! client is to hear of the command to the file's process, which has the kernel check all proofs in the file's order.
#![forbid(unsafe_code)]
use crate::lsp::protocol::LeanDiagnostic;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::rc::Rc;
use std::time::Duration;

/// What a twin found out of the command of a snapshot.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Answer {
    pub(super) snapshot: usize,
    /// The proof for the kernel (`Pending::accept`), or why this process has to elaborate it itself.
    pub(super) proof: Result<Vec<u8>, String>,
    #[serde(with = "crate::branch_terms::packet_json")]
    pub(super) diagnostics: Vec<LeanDiagnostic>,
    pub(super) tokens: Option<Vec<[u32; 5]>>,
    pub(super) refs: Option<String>,
    pub(super) ms: f64,
}

struct Running {
    pid: i32,
    stream: UnixStream,
    read: Vec<u8>,
}

/// This process is a twin.
pub(super) struct Twin {
    out: UnixStream,
    marks: Rc<leap_sys::mmap::SharedMarks>,
    /// The snapshot of the first mark.
    first: usize,
    pub(super) born: std::time::Instant,
}

impl Twin {
    pub(super) fn takes(&self, snapshot: usize) -> bool { self.marks.take(snapshot - self.first) }

    pub(super) fn send(&mut self, answer: &Answer) -> std::io::Result<()> {
        let bytes = bincode::serialize(answer).expect("an answer");
        self.out.write_all(&(bytes.len() as u32).to_le_bytes())?;
        self.out.write_all(&bytes)
    }
}

#[derive(Default)]
pub(super) struct Beside {
    /// How many twins may run.
    width: usize,
    running: Vec<Running>,
    /// Whether the twins that were forked go through the command that comes now.
    pub(super) on: bool,
    /// How long the theorems took, by their text.
    times: FxHashMap<u64, f64>,
    /// The commands, by their text, that no twin runs.
    stops: FxHashSet<u64>,
    /// The commands that an edit took back, from the first to the last, as the file had them.
    ahead: Vec<u64>,
    at: usize,
}

/// Twins take at least this much work: making them costs some milliseconds here, and the pages that they then write.
const WORTH_TWINS: f64 = 100.0;

impl Beside {
    pub(super) fn of_environment() -> Option<Self> {
        let width = std::env::var("LEAP_TEST_CORES").ok()?.parse().ok()?;
        Some(Self { width, ..Self::default() })
    }

    pub(super) fn key(text: &str) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = rustc_hash::FxHasher::default();
        text.trim_end().hash(&mut h);
        h.finish()
    }

    /// The commands that an edit takes back.
    pub(super) fn taken_back(&mut self, keys: Vec<u64>) {
        if !keys.is_empty() { (self.ahead, self.at) = (keys, 0); }
    }

    pub(super) fn took(&mut self, key: u64, ms: f64) { self.times.insert(key, ms); }
    pub(super) fn stops_at(&mut self, key: u64) { self.stops.insert(key); }

    /// How many twins to fork before the command `key`, with `rest` bytes of the file from there on.
    pub(super) fn wanted(&mut self, key: u64, rest: usize) -> usize {
        self.at = self.at.min(self.ahead.len());
        // An edited command is in the place of the one that was there.
        if let Some(i) = self.ahead[self.at..].iter().position(|&k| k == key) { self.at += i; }
        let ahead = &self.ahead[self.at..];
        let work: Vec<f64> = if self.ahead.is_empty() { vec![rest as f64 * 0.03 / 4.0; 4] } else {
            ahead.iter().take_while(|k| !self.stops.contains(k)).map(|k| self.times.get(k).copied().unwrap_or(0.0)).collect()
        };
        self.at += 1;
        let (sum, longest) = work.iter().fold((0.0, 1.0f64), |(s, m), &w| (s + w, m.max(w)));
        if sum < WORTH_TWINS || self.width == 0 { return 0; }
        // More don't end sooner than the longest proof.
        self.width.min((sum / longest).ceil() as usize)
    }

    pub(super) fn started(&mut self, pid: i32, stream: UnixStream) {
        stream.set_nonblocking(true).expect("a twin's socket");
        self.running.push(Running { pid, stream, read: Vec::new() });
        self.on = true;
    }

    pub(super) fn any_running(&self) -> bool { !self.running.is_empty() }

    /// The answers that came, waiting up to `wait` for one.
    pub(super) fn collect(&mut self, wait: Duration) -> Vec<Answer> {
        let mut answers = Vec::new();
        if self.running.is_empty() { return answers; }
        if !wait.is_zero() {
            let mut fds: Vec<_> = self.running.iter()
                .map(|c| libc::pollfd { fd: std::os::fd::AsRawFd::as_raw_fd(&c.stream), events: libc::POLLIN, revents: 0 }).collect();
            let _ = leap_sys::process::poll_fds(&mut fds, wait.as_millis() as i32);
        }
        self.running.retain_mut(|twin| {
            let mut ended = false;
            let mut chunk = [0u8; 1 << 16];
            loop {
                match twin.stream.read(&mut chunk) {
                    Ok(0) => { ended = true; break; }
                    Ok(n) => twin.read.extend_from_slice(&chunk[..n]),
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(_) => { ended = true; break; }
                }
            }
            let mut at = 0;
            while let Some(len) = twin.read.get(at..at + 4) {
                let len = u32::from_le_bytes(len.try_into().unwrap()) as usize;
                let Some(bytes) = twin.read.get(at + 4..at + 4 + len) else { break };
                answers.push(bincode::deserialize(bytes).expect("a twin's answer"));
                at += 4 + len;
            }
            twin.read.drain(..at);
            if ended { let _ = leap_sys::process::wait(twin.pid); }
            !ended
        });
        answers
    }

    /// End all twins: what they work on is of no use any more.
    pub(super) fn stop(&mut self) {
        self.on = false;
        for twin in self.running.drain(..) { leap_sys::process::kill_and_reap(twin.pid); }
    }

    /// Fork `count` twins before the command of snapshot `first`, of which `commands` more can follow. In a twin, what it is.
    pub(super) fn fork(&mut self, count: usize, first: usize, commands: usize) -> Option<Twin> {
        self.stop();
        let marks = Rc::new(leap_sys::mmap::SharedMarks::new(commands));
        let parent = std::process::id() as i32;
        for _ in 0..count {
            let (ours, theirs) = UnixStream::pair().expect("a twin's socket");
            match crate::lsp::worker::quiet(leap_sys::process::fork_process).expect("fork a twin of the worker") {
                Some(pid) => self.started(pid, ours),
                None => {
                    leap_sys::process::set_pdeathsig_kill(parent);
                    self.running.clear();
                    return Some(Twin { out: theirs, marks, first, born: std::time::Instant::now() });
                }
            }
        }
        None
    }
}
