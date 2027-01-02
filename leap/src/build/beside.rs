//! Proofs beside a file's pass. The file's process elaborates of a theorem only its statement; copies of the process, forked
//! while the pass goes on, elaborate the whole theorems and send back what the client is to hear of them. A copy takes its
//! theorems from the last one to the first: it goes back to the state before each, as the process does after an edit, and
//! elaborates it as it is always elaborated. So a proof sees what was there before its theorem, without the proofs above
//! that nobody asked for, and what it changes is the copy's.
#![forbid(unsafe_code)]
use crate::lsp::protocol::LeanDiagnostic;
use rustc_hash::FxHashMap;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::time::Duration;

/// What a copy found out of the command of a snapshot.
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

/// A command whose proof waits for a copy.
pub(super) struct Waiting {
    pub(super) snapshot: usize,
    pub(super) key: u64,
    pub(super) ms: f64,
}

struct Copy {
    pid: i32,
    stream: UnixStream,
    read: Vec<u8>,
    /// The snapshots it owes an answer for.
    owes: Vec<(usize, u64)>,
}

#[derive(Default)]
pub(super) struct Beside {
    /// How many copies may run at once.
    pub(super) width: usize,
    pub(super) waiting: Vec<Waiting>,
    running: Vec<Copy>,
    /// How long the commands took, by their text.
    times: FxHashMap<u64, f64>,
}

/// A copy takes at least this much work: making one costs some milliseconds here, and the pages that both then write.
const WORTH_A_COPY: f64 = 60.0;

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

    pub(super) fn wait_for(&mut self, snapshot: usize, text: &str) {
        let key = Self::key(text);
        let ms = self.times.get(&key).copied().unwrap_or(text.len() as f64 * 0.03);
        self.waiting.push(Waiting { snapshot, key, ms });
    }

    /// The commands that the next copy takes: those that wait, once they are worth one, or at the file's `end` a share of
    /// them. None while as many copies run as may.
    pub(super) fn next(&mut self, end: bool) -> Option<Vec<Waiting>> {
        let free = self.width.saturating_sub(self.running.len());
        let ms: f64 = self.waiting.iter().map(|w| w.ms).sum();
        if free == 0 || self.waiting.is_empty() || (!end && ms < WORTH_A_COPY) { return None; }
        if !end { return Some(std::mem::take(&mut self.waiting)); }
        let share = (ms / free as f64).max(WORTH_A_COPY / 2.0);
        let (mut taken, mut sum) = (Vec::new(), 0.0);
        while let Some(w) = self.waiting.pop() {
            sum += w.ms;
            taken.push(w);
            if sum >= share { break; }
        }
        taken.reverse();
        Some(taken)
    }

    pub(super) fn started(&mut self, pid: i32, stream: UnixStream, batch: &[Waiting]) {
        stream.set_nonblocking(true).expect("a copy's socket");
        self.running.push(Copy { pid, stream, read: Vec::new(), owes: batch.iter().map(|w| (w.snapshot, w.key)).collect() });
    }

    pub(super) fn is_idle(&self) -> bool { self.running.is_empty() && self.waiting.is_empty() }

    /// The first snapshot without its answer.
    pub(super) fn first_open(&self) -> Option<usize> {
        self.waiting.iter().map(|w| w.snapshot).chain(self.running.iter().flat_map(|c| c.owes.iter().map(|o| o.0))).min()
    }

    /// The answers that came, waiting up to `wait` for one. Snapshots whose copy ended without one come back as `lost`.
    pub(super) fn collect(&mut self, wait: Duration) -> (Vec<Answer>, Vec<usize>) {
        let (mut answers, mut lost) = (Vec::new(), Vec::new());
        if self.running.is_empty() { return (answers, lost); }
        if !wait.is_zero() {
            let mut fds: Vec<_> = self.running.iter()
                .map(|c| libc::pollfd { fd: std::os::fd::AsRawFd::as_raw_fd(&c.stream), events: libc::POLLIN, revents: 0 }).collect();
            let _ = leap_sys::process::poll_fds(&mut fds, wait.as_millis() as i32);
        }
        let times = &mut self.times;
        self.running.retain_mut(|copy| {
            let mut ended = false;
            let mut chunk = [0u8; 1 << 16];
            loop {
                match copy.stream.read(&mut chunk) {
                    Ok(0) => { ended = true; break; }
                    Ok(n) => copy.read.extend_from_slice(&chunk[..n]),
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(_) => { ended = true; break; }
                }
            }
            let mut at = 0;
            while let Some(len) = copy.read.get(at..at + 4) {
                let len = u32::from_le_bytes(len.try_into().unwrap()) as usize;
                let Some(bytes) = copy.read.get(at + 4..at + 4 + len) else { break };
                let answer: Answer = bincode::deserialize(bytes).expect("a copy's answer");
                if let Some(i) = copy.owes.iter().position(|o| o.0 == answer.snapshot) {
                    times.insert(copy.owes.remove(i).1, answer.ms);
                }
                answers.push(answer);
                at += 4 + len;
            }
            copy.read.drain(..at);
            if ended {
                lost.extend(copy.owes.drain(..).map(|o| o.0));
                let _ = leap_sys::process::wait(copy.pid);
            }
            !ended
        });
        (answers, lost)
    }

    /// End all copies: what they work on is of no use any more.
    pub(super) fn stop(&mut self) {
        self.waiting.clear();
        for copy in self.running.drain(..) { leap_sys::process::kill_and_reap(copy.pid); }
    }
}

pub(super) fn send(stream: &mut UnixStream, answer: &Answer) -> std::io::Result<()> {
    let bytes = bincode::serialize(answer).expect("an answer");
    stream.write_all(&(bytes.len() as u32).to_le_bytes())?;
    stream.write_all(&bytes)
}
