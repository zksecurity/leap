//! Files, directories and processes: Lean's `runtime/io.cpp` and `runtime/uv/process.cpp`, their Linux paths.
//!
//! A handle is an external object of kind [`K_HANDLE`] owning a C stream (`FILE`), closed when the handle is
//! released; the process's standard output and error are Rust's, so that what Lean code writes to them keeps its
//! order with what the host writes. A child process is Lean's `Child`: its three handles (`Unit` when not piped), an
//! external object with its pid and shared exit status. Failures are `IO.Error`s decoded from
//! `errno` as Lean's runtime decodes them ([`io_error`]).
//!
//! The instructions of child processes (the SAT solver of `bv_decide`) are counted apart from the interpreter's (a
//! counter that follows children, from spawn to exit), so that they can be reported beside the in-process count, as
//! stock's baseline counts in-process only.
#![forbid(unsafe_code)]
use super::string::string_from_bytes;
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::containers::{External, ExternalKind};
use crate::typed::{Erased, Value};
use crate::view::IoResult;
use leap_sys::process::{Child, Exit, SpawnError};
use leap_sys::stdio::{Stream, errno};
use crate::view::Opt;
use std::ffi::CString;
use std::io::Write;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

pub const K_HANDLE: usize = 200;

/// What a handle reads or writes.
struct MemBuf {
    bytes: Vec<u8>,
    pos: usize,
}

#[cfg(test)]
thread_local! { static DROPPED_BUFFERS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

#[cfg(test)]
impl Drop for MemBuf {
    fn drop(&mut self) { DROPPED_BUFFERS.set(DROPPED_BUFFERS.get() + 1); }
}

/// Lazy snapshot state for an observed read-only regular file: bytes are read from `stream` only on the first
/// `read`/`getLine` (after any `flock`), and cleared if `flock` is acquired later, preserving exact POSIX locking
/// semantics while recording the exact bytes Lean consumed.
struct ObservedReadBuf {
    record: Arc<BufferedRead>,
    buf: Option<MemBuf>,
    /// Error from a failed post-lock refresh; cleared only if a subsequent `rewind` succeeds.
    failed: Option<i32>,
}

/// What the bucket that observes a buffered file needs of it at its end. The bytes are the handle's alone, and go with it.
struct BufferedRead {
    abs: std::path::PathBuf,
    /// Whether a digest of the bytes was recorded.
    recorded: AtomicBool,
    /// The bucket has ended, so a later read belongs to another one.
    closed: AtomicBool,
}

/// A file opened for reading, for the end of the bucket that observes it.
enum OpenedRead {
    Buffered(Arc<BufferedRead>),
    Hashed(Arc<std::sync::Mutex<ReadCapture>>),
}

impl OpenedRead {
    fn close(&self) {
        match self {
            Self::Buffered(read) => read.closed.store(true, Ordering::Relaxed),
            Self::Hashed(cap) => cap.lock().unwrap_or_else(|e| e.into_inner()).closed = true,
        }
    }
}

/// The largest file whose observed read is buffered whole ([`ObservedReadBuf`]); a larger one's bytes are hashed as Lean
/// reads them ([`ReadCapture`]).
const MAX_BUFFERED_READ: usize = 64 * 1024 * 1024;

/// The digest of a large file's bytes, hashed as Lean reads them while value-capturing observation is enabled. It stands
/// for the file's contents when each pass over the file (from its opening or a rewind) that Lean began ran to the end
/// undisturbed, and there was one: anything else leaves the observation without the contents.
struct ReadCapture {
    abs: std::path::PathBuf,
    hasher: blake3::Hasher,
    /// The digests of the complete passes before the current one.
    passes: Vec<blake3::Hash>,
    pass: Pass,
    /// Lean used bytes, or saw a failure, that no digest stands for.
    lost: bool,
    /// The bucket that observes the file has ended, so a later read belongs to another one.
    closed: bool,
}

/// How far a pass over a large file has come.
#[derive(Clone, Copy, PartialEq)]
enum Pass {
    Unread,
    Begun,
    /// A read showed where the file ended (a short read, a last line without its newline).
    End,
    /// Lean read past the last byte and got none.
    Complete,
}

impl ReadCapture {
    fn new(abs: std::path::PathBuf) -> Self {
        Self { abs, hasher: blake3::Hasher::new(), passes: Vec::new(), pass: Pass::Unread, lost: false, closed: false }
    }
    /// Lean read `bytes`, none at the end of the file; `end` when they show that the file ended after them.
    fn read(&mut self, bytes: &[u8], end: bool) {
        // Bytes after an end that Lean saw: the file grew, and a reader of the whole file would see another one.
        self.lost |= matches!(self.pass, Pass::End | Pass::Complete) && !bytes.is_empty();
        self.hasher.update(bytes);
        self.pass = if bytes.is_empty() { Pass::Complete } else if end { Pass::End } else { Pass::Begun };
    }
    /// The next read starts at the file's beginning.
    fn rewound(&mut self) {
        match self.pass {
            Pass::Unread => {}
            Pass::Complete => self.passes.push(self.hasher.finalize()),
            Pass::Begun | Pass::End => self.lost = true,
        }
        self.hasher.reset();
        self.pass = Pass::Unread;
    }
    /// The digests that stand for the contents, one for each pass, when they do.
    fn digests(&self) -> Option<Vec<blake3::Hash>> {
        let last = match self.pass {
            Pass::Unread => None,
            Pass::Complete => Some(self.hasher.finalize()),
            Pass::Begun | Pass::End => return None,
        };
        let digests: Vec<_> = self.passes.iter().copied().chain(last).collect();
        (!self.lost && !digests.is_empty()).then_some(digests)
    }
}

/// Captures a child process's stdout digest and exit status while value-capturing observation is enabled.
struct SpawnCapture {
    hasher: blake3::Hasher,
    capture_stdout: bool,
    eof: bool,
    read_err: bool,
    exit_status: Option<Option<i32>>,
}

enum Handle {
    /// The process's standard output or error (file descriptor 1 or 2), written through Rust's.
    Std(i32),
    /// A C stream: a file, a pipe to or from a child, or the process's standard input.
    File(Arc<Stream>),
    /// A read-only regular file captured lazily on first read (after any `flock`).
    ObservedRead { stream: Arc<Stream>, state: std::sync::Mutex<ObservedReadBuf> },
    /// A read-only regular file too large to buffer, hashed as Lean reads it.
    HashedRead { stream: Arc<Stream>, cap: Arc<std::sync::Mutex<ReadCapture>> },
    /// A child stdout pipe whose streamed bytes are hashed as Lean reads them.
    CapturedPipe { stream: Arc<Stream>, cap: Arc<std::sync::Mutex<SpawnCapture>> },
}

/// Run `f`, a call on stream `fp`: on this thread for a regular file, which a call blocks only briefly (stock runs it on
/// its task's thread), and for any other (a pipe, a terminal, a socket) on a worker while the other tasks run
/// ([`crate::tasks::blocking`]): starting one costs far more than a regular file's call.
fn on_stream<H: Host, T: Send + 'static>(rt: &mut Rt<H>, fp: &Stream, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    if fp.is_regular() { Ok(f()) } else { crate::tasks::blocking(rt, f) }
}

fn file_handle(stream: Stream) -> Handle {
    Handle::File(Arc::new(stream))
}


#[derive(Default)]
pub struct Io {
    /// The current standard input, output and error streams (`IO.FS.Stream`s), once Lean code has asked for or
    /// replaced one (`IO.getStdout`, `IO.setStdout`, …).
    streams: [Option<Obj>; 3],
    /// The path `IO.appPath` reports: the `lean` executable of the toolchain, next to its `cadical`.
    pub app_path: String,
    /// Instructions of child processes (the SAT solver) since the last [`Io::take_child_instructions`], and
    /// the number of runs.
    pub child_instructions: u64,
    pub child_runs: u64,
    /// Whether a panic ends the process (`Lean.Internal.setExitOnPanic`).
    pub exit_on_panic: bool,
    /// While recording, what Lean code observed of the file system, the environment and other processes: a module's
    /// build records the files its elaboration reads (`include_str` and the like), on which its cached artifact
    /// depends, and a program run what its result depends on.
    pub observed: Option<Observed>,
    /// If set, freeze [`Self::observed`] once `IO.FS.rename` atomically publishes this path, so post-publication work
    /// in the same process (such as inline native library builds after `LakeOptions meta` publishes its metadata) is
    /// excluded from the published output's dependencies.
    observed_until: Option<std::path::PathBuf>,
    observed_frozen: bool,
    /// If set, once `IO.FS.rename` atomically publishes this path (after `observed_until` froze `observed`),
    /// start recording subsequent observations into [`Self::observed_after`], so a post-build `noBuild`
    /// verification pass in the same process can seed its own cache cleanly without compiler-spawn noise.
    observed_after_rename: Option<std::path::PathBuf>,
    /// If set, each `IO.FS.rename` atomically publishing this path flushes the current `observed_after`
    /// bucket into `observed_after_segments` and opens a fresh bucket for the next item (e.g. per-library
    /// `natives-check` runs inside a single Lake process).
    observed_after_sep: Option<std::path::PathBuf>,
    pub observed_after: Option<Observed>,
    observed_after_segments: Vec<Observed>,
    /// True while builtin static-relative `include_str` is resolving and reading its file relative to `ctx.fileName`.
    source_relative_read: bool,
    /// Whether the running task is one of a module's linters.
    linting: bool,
    /// When true (set by `run_main` for resolver runs like `LakeOptions`), record the exact observed values
    /// alongside paths in [`Observed::captured`] and capture regular reads / child stdout lazily.
    capture_values: bool,
    capture_bucket_id: u64,
    after_bucket_id: u64,
    spawn_captures: Vec<(Arc<std::sync::Mutex<SpawnCapture>>, usize, u64)>,
    /// The files opened for reading while capturing, with the bucket that observes each.
    opened_reads: Vec<(OpenedRead, u64)>,
    /// Optional directory prefix redirect `(from_prefixes, to_prefix)`: paths under any `from` prefix (after
    /// lexical normalization against `current_dir`) are rewritten to `to_prefix/rel` for filesystem operations and
    /// observations. Used by `LakeOptions` so Lake's `.lake/config` cache lives under `.lake/leap/config`,
    /// completely disjoint from stock Lake's `.lake/config`.
    path_redirect: Option<(Vec<std::path::PathBuf>, std::path::PathBuf)>,
    /// Optional child-process environment overrides `(key, value)` applied to `IO.Process.spawn`
    /// only after `post_freeze_child_env_start` is renamed (inside `buildNativesLines`, after workspace
    /// loading froze `observed`) and cleared once `observed_after_rename` is renamed (before `natives-check`
    /// or inline `stock`). When no native builds run (e.g. `@STOCK`-only `meta`), the start marker is never
    /// renamed so overrides stay inactive.
    post_freeze_child_env_start: Option<std::path::PathBuf>,
    post_freeze_child_env_active: bool,
    post_freeze_child_env: Vec<(Vec<u8>, Vec<u8>)>,
}

impl Io {
    /// Whether `self` holds no startup-mutated state that a kept-initializer image would omit.
    /// Exhaustively names every field so adding new mutable IO state forces an explicit decision.
    pub(crate) fn is_clean_for_kept(&self) -> bool {
        let Self {
            streams,
            app_path: _,
            child_instructions,
            child_runs,
            exit_on_panic,
            observed,
            observed_until,
            observed_frozen,
            observed_after_rename,
            observed_after_sep,
            observed_after,
            observed_after_segments,
            source_relative_read,
            linting,
            capture_values,
            capture_bucket_id: _,
            after_bucket_id: _,
            spawn_captures,
            opened_reads,
            path_redirect,
            post_freeze_child_env_start,
            post_freeze_child_env_active,
            post_freeze_child_env,
        } = self;
        streams.iter().all(Option::is_none)
            && *child_instructions == 0
            && *child_runs == 0
            && !*exit_on_panic
            && observed.is_none()
            && observed_until.is_none()
            && !*observed_frozen
            && observed_after_rename.is_none()
            && observed_after_sep.is_none()
            && observed_after.is_none()
            && observed_after_segments.is_empty()
            && !*source_relative_read
            && !*linting
            && !*capture_values
            && spawn_captures.is_empty()
            && opened_reads.is_empty()
            && path_redirect.is_none()
            && post_freeze_child_env_start.is_none()
            && !*post_freeze_child_env_active
            && post_freeze_child_env.is_empty()
    }
}

/// One file read observed during elaboration: the raw path Lean passed to `IO.FS.Handle.mk`, its cwd-anchored
/// lexical absolute path, whether it originated from a package-relative read (`include_str` or verified
/// non-interfering `fileName`-relative read), and (when redirected through `path_redirect`) its pre-redirect
/// lexical absolute path.
#[derive(Default, Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct ObservedRead {
    pub raw: std::path::PathBuf,
    pub abs: std::path::PathBuf,
    #[serde(default)]
    pub source_relative: bool,
    #[serde(skip)]
    pub redirected_from: Option<std::path::PathBuf>,
}

/// What Lean code observed of the world outside the process, through the primitives that read it: each path made
/// absolute against the current directory as Lean code passed it, not resolved further.
#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub struct Observed {
    /// Files opened for reading (`IO.FS.Handle.mk`), whether they opened or not.
    pub read: std::collections::BTreeSet<std::path::PathBuf>,
    /// Detailed read records preserving raw vs cwd-anchored paths and builtin `include_str` provenance.
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub read_details: std::collections::BTreeSet<ObservedRead>,
    /// The files that a module's linters read ([`Io::set_linting`]), as [`Self::read_details`].
    #[serde(skip)]
    pub linter_reads: std::collections::BTreeSet<ObservedRead>,
    /// Directories listed (`System.FilePath.readDir`).
    pub listed: std::collections::BTreeSet<std::path::PathBuf>,
    /// Paths whose metadata was read following a final symbolic link (`System.FilePath.metadata`), or not
    /// (`symlinkMetadata`).
    pub stat: std::collections::BTreeSet<std::path::PathBuf>,
    pub lstat: std::collections::BTreeSet<std::path::PathBuf>,
    /// Whether a `metadata` (`follow = true`) call observed a non-regular file (directory, FIFO, etc.) or an error
    /// other than `NotFound`, which `UserCache` cannot content-hash.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub stat_untracked: bool,
    /// Paths resolved (`IO.FS.realPath`).
    pub real: std::collections::BTreeSet<std::path::PathBuf>,
    /// Environment variables read (`IO.getEnv`).
    pub env: std::collections::BTreeSet<String>,
    /// Processes started (`IO.Process.spawn`), in order.
    pub spawned: Vec<Spawn>,
    /// Unique temporary files created (`IO.FS.createTempFile`, `O_CREAT | O_EXCL`) during this observation window:
    /// self-created scratch files are not external filesystem inputs.
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub created_temps: std::collections::BTreeSet<std::path::PathBuf>,
    /// Unique temporary directories created (`IO.FS.createTempDir`) during this observation window.
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub created_temp_dirs: std::collections::BTreeSet<std::path::PathBuf>,
    /// Whether Lean code opened/modified/removed a filesystem path outside its own created temporary files.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub wrote_non_temp: bool,
    /// Whether Lean code read or set the current directory (`IO.currentDir`, `IO.Process.getCurrentDir`,
    /// `IO.Process.setCurrentDir`): the checkout path itself, outside any file it read.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub cwd: bool,
    /// Whether Lean code read a clock (`IO.monoNanosNow`, `Std.Time.Timestamp.now`) or random bytes (`IO.getRandomBytes`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub clock: bool,
    /// Exact values captured at the moment each observation occurred (populated only when value capture is active,
    /// cleared before persisting `observed.json` to disk).
    #[serde(default, skip_serializing_if = "CapturedValues::is_empty")]
    pub captured: CapturedValues,
}

/// File stamp (`len`, `modified` ns, `dev`, `ino`) matching `plan_cache::Stamp`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct CapturedStamp {
    pub len: u64,
    pub modified: i64,
    pub dev: u64,
    pub ino: u64,
}

/// Exact content captured when a file was opened for reading (`Hash` for regular files, `Kind` tag otherwise).
#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum CapturedReadContent {
    Hash(String),
    Kind(u8),
}

/// Values captured at point-of-use during an observed program run (`LakeOptions`).
/// Kind tags: 0 = Missing, 1 = File, 2 = Dir, 3 = Link, 4 = Other.
#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub struct CapturedValues {
    pub taken: i64,
    pub read: std::collections::BTreeMap<std::path::PathBuf, (Option<CapturedStamp>, CapturedReadContent)>,
    pub listed: std::collections::BTreeMap<std::path::PathBuf, Option<String>>,
    pub stat: std::collections::BTreeMap<std::path::PathBuf, u8>,
    pub lstat: std::collections::BTreeMap<std::path::PathBuf, u8>,
    /// Directories made after a single metadata probe found them missing. A second
    /// probe means the absence may also be an input to the program.
    #[serde(default, skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub created_after_probe: std::collections::BTreeSet<std::path::PathBuf>,
    #[serde(skip)]
    repeated_probe: std::collections::BTreeSet<std::path::PathBuf>,
    /// The size and modification time (nanoseconds since the epoch) that a `stat` or `lstat` of a file or link gave, or
    /// `None` when repeated ones in the same run differed.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub stat_meta: std::collections::BTreeMap<std::path::PathBuf, Option<(u64, i64)>>,
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub lstat_meta: std::collections::BTreeMap<std::path::PathBuf, Option<(u64, i64)>>,
    pub real: std::collections::BTreeMap<std::path::PathBuf, Option<std::path::PathBuf>>,
    pub env: std::collections::BTreeMap<String, Option<String>>,
    /// Captured `(exit_code, blake3_hex(stdout))` for each entry in `Observed::spawned`, in order (`None` if incomplete).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spawned: Vec<Option<(Option<i32>, String)>>,
    /// Paths whose observed value changed across repeated observations in the same run.
    pub changed_paths: std::collections::BTreeSet<std::path::PathBuf>,
    /// True if an observation occurred whose value could not be captured cleanly.
    pub incomplete: bool,
}

impl CapturedValues {
    pub fn is_empty(&self) -> bool {
        self.taken == 0
            && self.read.is_empty()
            && self.listed.is_empty()
            && self.stat.is_empty()
            && self.lstat.is_empty()
            && self.created_after_probe.is_empty()
            && self.stat_meta.is_empty()
            && self.lstat_meta.is_empty()
            && self.real.is_empty()
            && self.env.is_empty()
            && self.spawned.is_empty()
            && self.changed_paths.is_empty()
            && !self.incomplete
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    pub fn extend_from(&mut self, other: Self) {
        if other.taken != 0 {
            self.taken = if self.taken == 0 { other.taken } else { self.taken.min(other.taken) };
        }
        for (p, v) in other.read {
            if let Some(prev) = self.read.get(&p) {
                if prev.1 != v.1 {
                    self.record_change(p);
                }
            } else {
                self.read.insert(p, v);
            }
        }
        for (p, v) in other.listed {
            if let Some(prev) = self.listed.get(&p) {
                if prev != &v {
                    self.record_change(p);
                }
            } else {
                self.listed.insert(p, v);
            }
        }
        // A creation is eligible only when no other capture saw a change to that path.
        self.created_after_probe.retain(|p| !other.changed_paths.contains(p) && !other.repeated_probe.contains(p));
        self.created_after_probe.extend(other.created_after_probe.into_iter()
            .filter(|p| !self.changed_paths.contains(p) && !self.repeated_probe.contains(p)));
        self.repeated_probe.extend(other.repeated_probe);
        for (p, v) in other.stat {
            self.record_stat(p, v);
        }
        for (p, v) in other.lstat {
            if let Some(&prev) = self.lstat.get(&p) {
                if prev != v {
                    self.record_change(p);
                }
            } else {
                self.lstat.insert(p, v);
            }
        }
        for (p, v) in other.stat_meta { Self::record_meta(&mut self.stat_meta, p, v); }
        for (p, v) in other.lstat_meta { Self::record_meta(&mut self.lstat_meta, p, v); }
        for (p, v) in other.real {
            if let Some(prev) = self.real.get(&p) {
                if prev != &v {
                    self.record_change(p);
                }
            } else {
                self.real.insert(p, v);
            }
        }
        for (k, v) in other.env {
            if let Some(prev) = self.env.get(&k) {
                if prev != &v {
                    self.incomplete = true;
                }
            } else {
                self.env.insert(k, v);
            }
        }
        self.spawned.extend(other.spawned);
        self.changed_paths.extend(other.changed_paths);
        self.incomplete |= other.incomplete;
    }

    fn record_read(&mut self, abs: std::path::PathBuf, stamp: Option<CapturedStamp>, content: CapturedReadContent) {
        if let Some(prev) = self.read.get(&abs) {
            if prev.1 != content {
                self.record_change(abs);
            }
        } else {
            self.read.insert(abs, (stamp, content));
        }
    }

    fn record_listed(&mut self, abs: std::path::PathBuf, digest: Option<String>) {
        if let Some(prev) = self.listed.get(&abs) {
            if prev != &digest {
                self.record_change(abs);
            }
        } else {
            self.listed.insert(abs, digest);
        }
    }

    fn record_stat(&mut self, abs: std::path::PathBuf, kind: u8) {
        if let Some(&prev) = self.stat.get(&abs) {
            if prev == 0 || kind == 0 {
                self.repeated_probe.insert(abs.clone());
                self.created_after_probe.remove(&abs);
            }
            if prev != kind {
                self.record_change(abs);
            }
        } else {
            self.stat.insert(abs, kind);
        }
    }

    fn record_change(&mut self, abs: std::path::PathBuf) -> bool {
        self.created_after_probe.remove(&abs);
        self.changed_paths.insert(abs)
    }

    fn record_mkdir(&mut self, abs: std::path::PathBuf) {
        if self.record_change(abs.clone()) && self.stat.get(&abs) == Some(&0) && !self.repeated_probe.contains(&abs) {
            self.created_after_probe.insert(abs);
        }
    }

    fn record_lstat(&mut self, abs: std::path::PathBuf, kind: u8) {
        if let Some(&prev) = self.lstat.get(&abs) {
            if prev != kind {
                self.record_change(abs);
            }
        } else {
            self.lstat.insert(abs, kind);
        }
    }

    fn record_meta(
        metas: &mut std::collections::BTreeMap<std::path::PathBuf, Option<(u64, i64)>>,
        abs: std::path::PathBuf,
        meta: Option<(u64, i64)>,
    ) {
        metas.entry(abs).and_modify(|prev| if *prev != meta { *prev = None; }).or_insert(meta);
    }

    fn record_real(&mut self, abs: std::path::PathBuf, real: Option<std::path::PathBuf>) {
        if let Some(prev) = self.real.get(&abs) {
            if prev != &real {
                self.record_change(abs);
            }
        } else {
            self.real.insert(abs, real);
        }
    }

    fn record_env(&mut self, key: String, val: Option<String>) {
        if let Some(prev) = self.env.get(&key) {
            if prev != &val {
                self.incomplete = true;
            }
        } else {
            self.env.insert(key, val);
        }
    }
}

fn now_ns() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos() as i64)
}

fn kind_tag_of_meta(m: Result<&std::fs::Metadata, std::io::ErrorKind>) -> u8 {
    match m {
        Ok(m) if m.file_type().is_symlink() => 3,
        Ok(m) if m.is_file() => 1,
        Ok(m) if m.is_dir() => 2,
        Ok(_) => 4,
        Err(std::io::ErrorKind::NotFound) => 0,
        Err(_) => 4,
    }
}

fn default_true() -> bool {
    true
}

/// A process Lean code started: its program, arguments, absolute working directory and the variables it set or unset
/// over the environment, inherited or not.
#[derive(Clone, serde::Serialize, serde::Deserialize, PartialEq, Debug)]
pub struct Spawn {
    pub cmd: String,
    pub args: Vec<String>,
    pub cwd: std::path::PathBuf,
    pub env: Vec<(String, Option<String>)>,
    pub inherit_env: bool,
    /// Whether stdout was observed (piped/inherited) rather than redirected to `/dev/null` (all-null `testProc`).
    /// Always serialized so positional formats like `bincode` (`ObservedBin`) round-trip cleanly.
    #[serde(default = "default_true")]
    pub capture_stdout: bool,
}

/// Path `path`, absolute against the current directory.
fn absolute(path: &str) -> std::path::PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.into())
}

/// Path `path`, absolute against the current directory.
fn absolute_path(path: &std::path::Path) -> std::path::PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Path `path`, lexically normalized against the current directory (collapsing `.` and `..` without touching disk).
fn lexical_abs(path: &std::path::Path) -> std::path::PathBuf {
    use std::path::{Component, PathBuf};
    let abs = absolute_path(path);
    let mut out = PathBuf::new();
    for c in abs.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !matches!(out.components().next_back(), None | Some(Component::RootDir | Component::Prefix(_))) {
                    out.pop();
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Record with `f` what Lean code observes, while recording.
pub(super) fn observe<H: Host>(rt: &mut Rt<H>, f: impl FnOnce(&mut Observed)) {
    rt.io.record(f);
}

/// Record the read of the file `abs`, named `raw`, by the running task.
fn observe_read<H: Host>(rt: &mut Rt<H>, raw: std::path::PathBuf, abs: std::path::PathBuf, redirected_from: Option<std::path::PathBuf>) {
    let read = ObservedRead { raw, abs, source_relative: rt.io.source_relative_read, redirected_from };
    let linting = rt.io.linting;
    observe(rt, |o| { if linting { &mut o.linter_reads } else { &mut o.read_details }.insert(read); });
}

impl Observed {
    /// Merge all observations from `other` into `self`.
    pub fn extend_from(&mut self, other: Observed) {
        self.read.extend(other.read);
        self.read_details.extend(other.read_details);
        self.linter_reads.extend(other.linter_reads);
        self.listed.extend(other.listed);
        self.stat.extend(other.stat);
        self.lstat.extend(other.lstat);
        self.stat_untracked |= other.stat_untracked;
        self.real.extend(other.real);
        self.env.extend(other.env);
        self.spawned.extend(other.spawned);
        self.created_temps.extend(other.created_temps);
        self.created_temp_dirs.extend(other.created_temp_dirs);
        self.wrote_non_temp |= other.wrote_non_temp;
        self.cwd |= other.cwd;
        self.clock |= other.clock;
        self.captured.extend_from(other.captured);
    }

    /// Drop transient captured values before persisting `observed.json` to disk.
    pub fn clear_captured(&mut self) {
        self.captured.clear();
    }

    /// Whether this observation bucket has no recorded events at all.
    pub fn is_empty(&self) -> bool {
        self.read.is_empty()
            && self.read_details.is_empty()
            && self.linter_reads.is_empty()
            && self.listed.is_empty()
            && self.stat.is_empty()
            && self.lstat.is_empty()
            && !self.stat_untracked
            && self.real.is_empty()
            && self.env.is_empty()
            && self.spawned.is_empty()
            && self.created_temps.is_empty()
            && self.created_temp_dirs.is_empty()
            && !self.wrote_non_temp
            && !self.clock
            && !self.cwd
    }

    /// Whether `path` refers to a unique temporary file or directory created by this observation window itself.
    pub fn is_created_temp(&self, path: &std::path::Path) -> bool {
        if self.created_temps.is_empty() && self.created_temp_dirs.is_empty() {
            return false;
        }
        let norm = lexical_abs(path);
        self.created_temps.contains(&norm) || self.created_temp_dirs.iter().any(|dir| norm.starts_with(dir))
    }
}

impl Io {
    /// Begin recording observations into a fresh [`Observed`], optionally freezing them once `IO.FS.rename`
    /// atomically publishes `until`.
    pub fn start_observing(&mut self, until: Option<std::path::PathBuf>) {
        self.start_observing_with_after(until, None, None);
    }
    /// Like [`Self::start_observing`], additionally starting post-`after_rename` observation buckets
    /// segmented on each `IO.FS.rename` that atomically publishes `after_sep`.
    pub fn start_observing_with_after(
        &mut self,
        until: Option<std::path::PathBuf>,
        after_rename: Option<std::path::PathBuf>,
        after_sep: Option<std::path::PathBuf>,
    ) {
        self.start_observing_inner(until, after_rename, after_sep, false);
    }
    /// Like [`Self::start_observing_with_after`], additionally capturing exact observed values at point-of-use
    /// (and serving read-only regular files from snapshotted bytes) so cache snapshots cannot suffer TOCTOU races.
    pub fn start_observing_with_values(
        &mut self,
        until: Option<std::path::PathBuf>,
        after_rename: Option<std::path::PathBuf>,
        after_sep: Option<std::path::PathBuf>,
    ) {
        self.start_observing_inner(until, after_rename, after_sep, true);
    }
    /// Lean observed the file `abs` without a record of its contents in `obs`.
    fn note_unrecorded(&self, obs: &mut Observed, abs: &std::path::Path) {
        if self.is_contained_in_redirect_target(abs) {
            obs.captured.record_change(lexical_abs(abs));
        } else {
            obs.captured.incomplete = true;
        }
    }
    fn finalize_captures(&mut self, bucket_id: u64, obs: &mut Observed) {
        if bucket_id == 0 {
            return;
        }
        let mut i = 0;
        while i < self.spawn_captures.len() {
            if self.spawn_captures[i].2 == bucket_id {
                let (cap, idx, _) = self.spawn_captures.swap_remove(i);
                let guard = cap.lock().unwrap_or_else(|e| e.into_inner());
                if guard.eof
                    && !guard.read_err
                    && let Some(code) = guard.exit_status
                    && let Some(slot) = obs.captured.spawned.get_mut(idx)
                {
                    let out_hash = if guard.capture_stdout {
                        guard.hasher.finalize().to_hex().to_string()
                    } else {
                        String::new()
                    };
                    *slot = Some((code, out_hash));
                }
            } else {
                i += 1;
            }
        }
        let mut i = 0;
        while i < self.opened_reads.len() {
            if self.opened_reads[i].1 != bucket_id {
                i += 1;
                continue;
            }
            match self.opened_reads.swap_remove(i).0 {
                OpenedRead::Buffered(read) => {
                    read.closed.store(true, Ordering::Relaxed);
                    if !read.recorded.load(Ordering::Relaxed) { self.note_unrecorded(obs, &read.abs); }
                }
                OpenedRead::Hashed(cap) => {
                    let mut cap = cap.lock().unwrap_or_else(|e| e.into_inner());
                    cap.closed = true;
                    match cap.digests() {
                        Some(digests) => for hash in digests {
                            obs.captured.record_read(cap.abs.clone(), None, CapturedReadContent::Hash(hash.to_hex().to_string()));
                        },
                        None => self.note_unrecorded(obs, &cap.abs),
                    }
                }
            }
        }
    }
    /// Drop the buckets `gone` without their records: a handle still open belongs to none of the later ones.
    fn forget_reads(&mut self, gone: impl Fn(u64) -> bool) {
        self.opened_reads.retain(|(read, bucket)| {
            let gone = gone(*bucket);
            if gone { read.close(); }
            !gone
        });
    }
    fn active_bucket_id(&self) -> u64 {
        if !self.observed_frozen { self.capture_bucket_id } else { self.after_bucket_id }
    }
    fn start_observing_inner(
        &mut self,
        until: Option<std::path::PathBuf>,
        after_rename: Option<std::path::PathBuf>,
        after_sep: Option<std::path::PathBuf>,
        capture_values: bool,
    ) {
        let mut obs = Observed::default();
        if capture_values {
            obs.captured.taken = now_ns();
            self.capture_bucket_id = self.capture_bucket_id.wrapping_add(1).max(1);
        }
        self.observed = Some(obs);
        self.observed_until = until.map(|p| std::path::absolute(&p).unwrap_or(p));
        self.observed_frozen = false;
        self.observed_after_rename = after_rename.map(|p| std::path::absolute(&p).unwrap_or(p));
        self.observed_after_sep = after_sep.map(|p| std::path::absolute(&p).unwrap_or(p));
        self.observed_after = None;
        self.observed_after_segments.clear();
        self.spawn_captures.clear();
        self.forget_reads(|_| true);
        self.after_bucket_id = 0;
        self.source_relative_read = false;
        self.linting = false;
        self.capture_values = capture_values;
    }
    /// Finish recording and return the observations collected before `until`.
    pub fn take_observed(&mut self) -> Option<Observed> {
        let mut obs = self.observed.take();
        if let Some(ref mut o) = obs {
            let bid = self.capture_bucket_id;
            self.finalize_captures(bid, o);
        }
        self.observed_until = None;
        self.observed_frozen = false;
        self.observed_after_rename = None;
        self.observed_after_sep = None;
        self.source_relative_read = false;
        self.linting = false;
        self.capture_values = false;
        obs
    }
    /// Forget that a clock was read: by the build itself, not by the module's code.
    pub fn forget_clock(&mut self) {
        if let Some(o) = &mut self.observed { o.clock = false; }
    }
    /// Return the completed post-`after_rename` observation segments flushed by `after_sep`.
    pub fn take_observed_after_segments(&mut self) -> Vec<Observed> {
        self.observed_after = None;
        self.spawn_captures.clear();
        self.forget_reads(|_| true);
        std::mem::take(&mut self.observed_after_segments)
    }
    /// Mark whether subsequent `IO.FS.Handle.mk` reads originate from builtin static-relative `include_str`,
    /// returning the previous value.
    pub fn set_source_relative_read(&mut self, on: bool) -> bool {
        std::mem::replace(&mut self.source_relative_read, on)
    }
    /// Mark whether the running task's reads are a linter's ([`Observed::linter_reads`]), returning the previous value.
    pub fn set_linting(&mut self, on: bool) -> bool {
        std::mem::replace(&mut self.linting, on)
    }
    pub fn is_linting(&self) -> bool { self.linting }
    fn record(&mut self, f: impl FnOnce(&mut Observed)) {
        if !self.observed_frozen {
            if let Some(o) = &mut self.observed {
                f(o);
            }
        } else if let Some(after) = &mut self.observed_after {
            f(after);
        }
    }
    fn is_observing(&self) -> bool {
        (!self.observed_frozen && self.observed.is_some()) || self.observed_after.is_some()
    }
    fn is_capturing_values(&self) -> bool {
        self.capture_values && self.is_observing()
    }
    /// Whether the first bucket has ended and a later one can begin.
    fn is_between_buckets(&self) -> bool {
        self.capture_values && !self.is_observing()
    }
    /// Whether filesystem/world observations are currently being recorded.
    pub fn is_observing_active(&self) -> bool {
        !self.observed_frozen && self.observed.is_some()
    }
    fn note_rename(&mut self, dst: &std::path::Path) {
        let abs = absolute_path(dst);
        if self.observed_until.as_ref().is_some_and(|until| abs == *until) {
            self.observed_frozen = true;
            if let Some(mut o) = self.observed.take() {
                let bid = self.capture_bucket_id;
                self.finalize_captures(bid, &mut o);
                self.observed = Some(o);
            }
        }
        if self.observed_frozen
            && self.observed_after.is_none()
            && self.post_freeze_child_env_start.as_ref().is_some_and(|start| abs == *start)
        {
            self.post_freeze_child_env_active = true;
        }
        let fresh_after = |cap: bool| {
            let mut o = Observed::default();
            if cap {
                o.captured.taken = now_ns();
            }
            o
        };
        if self.observed_after_rename.as_ref().is_some_and(|after| abs == *after) {
            self.post_freeze_child_env_active = false;
            let kept = self.capture_bucket_id;
            self.forget_reads(|bucket| bucket != kept);
            self.after_bucket_id = self.after_bucket_id.max(self.capture_bucket_id).wrapping_add(1).max(1);
            self.observed_after = Some(fresh_after(self.capture_values));
            self.observed_after_segments.clear();
        } else if self.observed_after_sep.as_ref().is_some_and(|sep| abs == *sep) {
            if let Some(mut cur) = self.observed_after.take() {
                let bid = self.after_bucket_id;
                self.finalize_captures(bid, &mut cur);
                self.observed_after_segments.push(cur);
            }
            self.after_bucket_id = self.after_bucket_id.max(self.capture_bucket_id).wrapping_add(1).max(1);
            self.observed_after = Some(fresh_after(self.capture_values));
        }
    }
    /// Redirect filesystem paths under any prefix in `froms` to the matching path under `to`.
    pub fn set_path_redirect(&mut self, froms: Vec<std::path::PathBuf>, to: std::path::PathBuf) {
        let mut norm_froms = Vec::with_capacity(froms.len());
        for f in froms {
            let nf = lexical_abs(&f);
            if !norm_froms.contains(&nf) {
                norm_froms.push(nf);
            }
        }
        let norm_to = lexical_abs(&to);
        if norm_froms.is_empty() {
            self.path_redirect = None;
        } else {
            self.path_redirect = Some((norm_froms, norm_to));
        }
    }
    /// Remove any active filesystem path redirect.
    pub fn clear_path_redirect(&mut self) {
        self.path_redirect = None;
    }
    /// Configure child-process environment overrides activated when `start` is renamed (after `observed_until`
    /// froze workspace-load observations) and deactivated when `observed_after_rename` is renamed.
    pub fn set_post_freeze_child_env(&mut self, start: std::path::PathBuf, env: Vec<(Vec<u8>, Vec<u8>)>) {
        self.post_freeze_child_env_start = Some(absolute_path(&start));
        self.post_freeze_child_env_active = false;
        self.post_freeze_child_env = env;
    }
    /// Clear any configured post-freeze child-process environment overrides.
    pub fn clear_post_freeze_child_env(&mut self) {
        self.post_freeze_child_env_start = None;
        self.post_freeze_child_env_active = false;
        self.post_freeze_child_env.clear();
    }
    fn active_post_freeze_child_env(&self) -> &[(Vec<u8>, Vec<u8>)] {
        if self.post_freeze_child_env_active {
            &self.post_freeze_child_env
        } else {
            &[]
        }
    }
    /// Resolve `raw` through any active directory prefix redirect, returning `(resolved_path, was_redirected)`.
    pub(crate) fn resolve_path(&self, raw: &std::path::Path) -> (std::path::PathBuf, bool) {
        let Some((froms, to)) = &self.path_redirect else {
            return (raw.to_path_buf(), false);
        };
        let abs = lexical_abs(raw);
        for from in froms {
            if let Ok(rel) = abs.strip_prefix(from) {
                let target = if rel.as_os_str().is_empty() { to.clone() } else { to.join(rel) };
                return (target, true);
            }
        }
        (raw.to_path_buf(), false)
    }
    fn is_redirect_root(&self, resolved: &std::path::Path) -> bool {
        self.path_redirect.as_ref().is_some_and(|(_, to)| resolved == to)
    }
    /// Whether `resolved` is strictly contained within the active `path_redirect` target directory without
    /// `..` traversal, a symlinked redirect root, or any symlink component beneath it.
    fn is_contained_in_redirect_target(&self, resolved: &std::path::Path) -> bool {
        let Some((_, to)) = &self.path_redirect else {
            return false;
        };
        if resolved.components().any(|c| matches!(c, std::path::Component::ParentDir)) {
            return false;
        }
        let lex = lexical_abs(resolved);
        let Ok(rel) = lex.strip_prefix(to) else {
            return false;
        };
        // Require the redirect root itself to be a real directory (never a symlink).
        let Ok(root_meta) = std::fs::symlink_metadata(to) else {
            return false;
        };
        if !root_meta.is_dir() {
            return false;
        }
        let mut cur = to.clone();
        for comp in rel.components() {
            let std::path::Component::Normal(part) = comp else {
                return false;
            };
            cur.push(part);
            if std::fs::symlink_metadata(&cur).is_ok_and(|m| m.file_type().is_symlink()) {
                return false;
            }
        }
        true
    }
    /// The current standard streams, which revert to the process's.
    pub fn take_streams(&mut self) -> [Option<Obj>; 3] {
        std::mem::take(&mut self.streams)
    }
    /// Make `streams` the current standard streams.
    pub fn set_streams(&mut self, streams: [Option<Obj>; 3]) {
        self.streams = streams;
    }
    pub fn take_child_instructions(&mut self) -> (u64, u64) {
        let r = (self.child_instructions, self.child_runs);
        self.child_instructions = 0;
        self.child_runs = 0;
        r
    }
}

// Errors.

/// `IO.Error`'s constructors for operating-system errors, by tag.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    AlreadyExists = 0,
    Other = 1,
    ResourceBusy = 2,
    ResourceVanished = 3,
    UnsupportedOperation = 4,
    HardwareFault = 5,
    UnsatisfiedConstraints = 6,
    IllegalOperation = 7,
    ProtocolError = 8,
    TimeExpired = 9,
    Interrupted = 10,
    NoFileOrDirectory = 11,
    InvalidArgument = 12,
    PermissionDenied = 13,
    ResourceExhausted = 14,
    InappropriateType = 15,
    NoSuchThing = 16,
}

/// The constructor `decode_uv_error_impl` picks for libuv error `code` (a negated `errno` on Linux).
fn kind(code: i32) -> Kind {
    use libc::*;
    use Kind::*;
    match -code {
        EINTR => Interrupted,
        ELOOP | ENAMETOOLONG | EDESTADDRREQ | EBADF | EINVAL | EILSEQ | ENOTCONN | ENOTSOCK => InvalidArgument,
        ENOENT => NoFileOrDirectory,
        EACCES | EROFS | ECONNABORTED | EFBIG | EPERM => PermissionDenied,
        EMFILE | ENFILE | ENOSPC | E2BIG | EAGAIN | EMLINK | EMSGSIZE | ENOBUFS | ENOMEM => ResourceExhausted,
        EISDIR | ENOTDIR => InappropriateType,
        ENXIO | EHOSTUNREACH | ENETUNREACH | ECONNREFUSED | ENODATA | ESRCH => NoSuchThing,
        EEXIST | EISCONN => AlreadyExists,
        EIO => HardwareFault,
        ENOTEMPTY => UnsatisfiedConstraints,
        ENOTTY => IllegalOperation,
        ECONNRESET | ENETDOWN | EPIPE => ResourceVanished,
        EPROTO | EPROTONOSUPPORT | EPROTOTYPE => ProtocolError,
        ETIMEDOUT => TimeExpired,
        EADDRINUSE | EBUSY | ETXTBSY => ResourceBusy,
        EADDRNOTAVAIL | EAFNOSUPPORT | ENODEV | ENOPROTOOPT | ENOSYS | ENOTSUP | ERANGE | ESPIPE | EXDEV => UnsupportedOperation,
        _ => Other,
    }
}

/// libuv's message for error `code`.
pub fn uv_strerror(code: i32) -> String {
    leap_sys::uv::strerror(code)
}

/// `lean_crt_to_uv_err`: the libuv error for `errno` value `e`, approximated where libuv has none.
fn crt_to_uv(e: i32) -> i32 {
    use libc::*;
    -match e {
        EDEADLK => EBUSY,
        EDOM => EINVAL,
        EIDRM => EPIPE,
        EINPROGRESS => EISCONN,
        ENETRESET | ENOLINK => ECONNRESET,
        ENOLCK => EAGAIN,
        ENOSR => ENOBUFS,
        ENOSTR | ENOEXEC => EINVAL,
        ETIME => ETIMEDOUT,
        EBADMSG => EPROTO,
        ECHILD => ESRCH,
        ENOMSG => ENODATA,
        e => e,
    }
}

/// `decode_uv_error_impl`: the `IO.Error` of libuv error `code`, with `posix` as its OS code and `file` as its file
/// name where the constructor has one.
pub fn uv_error(code: i32, posix: i32, file: Option<Ref>) -> Obj {
    let k = kind(code);
    let details = Obj::string(&uv_strerror(code));
    let name = file.map(Ref::to_owned);
    let mut e = match k {
        Kind::Interrupted | Kind::NoFileOrDirectory => Obj::ctor(k as u8, [name.unwrap_or_else(|| Obj::string("")), details], 4),
        Kind::AlreadyExists | Kind::InvalidArgument | Kind::PermissionDenied | Kind::ResourceExhausted | Kind::InappropriateType | Kind::NoSuchThing => {
            let name = name.map_or_else(|| Obj::<Opt<Any>>::none(), Obj::some);
            Obj::ctor(k as u8, [name.erase(), details], 4)
        }
        _ => Obj::ctor(k as u8, [details], 4),
    };
    let n = if matches!(k, Kind::AlreadyExists | Kind::InvalidArgument | Kind::PermissionDenied | Kind::ResourceExhausted | Kind::InappropriateType | Kind::NoSuchThing | Kind::Interrupted | Kind::NoFileOrDirectory) { 2 } else { 1 };
    e.set_scalar_field(n, 0, posix as u32);
    e
}

/// The string of UTF-8 `bytes`.
fn string_bytes(bytes: &[u8]) -> Obj {
    string_from_bytes(bytes).erase()
}
/// The `ByteArray` of `bytes`.
fn byte_array(bytes: &[u8]) -> Obj {
    Obj::<crate::containers::ByteArray>::of_slice(bytes).erase()
}

/// `decode_io_error`: the `IO.Error` of `errno` value `e`.
pub fn io_error(e: i32, file: Option<Ref>) -> Obj {
    uv_error(crt_to_uv(e), e, file)
}

/// `lean_mk_io_error_*` constructor taking `(osCode, details)` with no filename field.
pub(crate) fn mk_io_error_code(tag: u8, code: u32, details: Obj) -> Obj {
    let mut e = Obj::ctor(tag, [details], 4);
    e.set_scalar_field(1, 0, code);
    e
}
/// `lean_mk_io_error_*` constructor taking `(osCode, details)` with `Option.none` filename field.
pub(crate) fn mk_io_error_opt_none(tag: u8, code: u32, details: Obj) -> Obj {
    let mut e = Obj::ctor(tag, [Obj::<Opt<Any>>::none().erase(), details], 4);
    e.set_scalar_field(2, 0, code);
    e
}
/// `lean_mk_io_error_*_file` constructor taking `(fname, osCode, details)` with `Option.some fname`.
pub(crate) fn mk_io_error_opt_file(tag: u8, fname: Obj, code: u32, details: Obj) -> Obj {
    let mut e = Obj::ctor(tag, [Obj::<Opt<Any>>::some(fname).erase(), details], 4);
    e.set_scalar_field(2, 0, code);
    e
}
/// `lean_mk_io_error_{interrupted,no_file_or_directory}` constructor taking `(fname, osCode, details)`.
pub(crate) fn mk_io_error_file(tag: u8, fname: Obj, code: u32, details: Obj) -> Obj {
    let mut e = Obj::ctor(tag, [fname, details], 4);
    e.set_scalar_field(2, 0, code);
    e
}
/// `lean_mk_io_error_eof`: `IO.Error.unexpectedEof` (tag 17).
pub(crate) fn mk_io_error_eof(_u: Obj) -> Obj {
    Obj::scalar(17)
}
/// `lean_mk_io_user_error`: `IO.Error.userError` (tag 18).
pub(crate) fn mk_io_user_error(msg: Obj) -> Obj {
    Obj::ctor(18, [msg], 0)
}
/// `lean_decode_uv_error`: `IO.Error` of libuv error code `code` and optional filename.
pub(crate) fn decode_uv_error(code: i32, file: Option<Ref>) -> Obj {
    uv_error(code, -code, file)
}

/// `Option.some v`.
pub(crate) fn some(v: Obj) -> Obj {
    Obj::ctor(1, [v], 0)
}
/// `EST.Out.ok v`.
pub(crate) fn ok(v: Obj) -> R<Obj> {
    Ok(Obj::<IoResult<Any>>::ok(v).erase_any())
}
pub(crate) fn unit() -> R<Obj> {
    ok(Obj::scalar(0))
}
/// `EST.Out.error e`.
pub(crate) fn fail(e: Obj) -> R<Obj> {
    Ok(Obj::<IoResult<Any>>::error(e).erase_any())
}
/// The error of `errno` now, about file `file`.
fn os_fail(file: Option<Ref>) -> R<Obj> {
    fail(io_error(errno(), file))
}
/// `EST.Out.error` of a user error with message `msg`: `IO.Error.userError`, constructor 18.
pub(crate) fn user_fail(msg: &str) -> R<Obj> {
    fail(Obj::ctor(18, [Obj::string(msg)], 0))
}

/// `mk_embedded_nul_error`: the error of string `s`, which has a NUL byte, as a C string.
pub(crate) fn embedded_nul_error(s: Ref) -> Obj {
    let mut e = Obj::ctor(Kind::InvalidArgument as u8, [Obj::<Opt<Any>>::some(s.to_owned()).erase(), Obj::string("string contains NUL bytes")], 4);
    e.set_scalar_field(2, 0, libc::EINVAL as u32);
    e
}

/// `s` as a file-system path, or the error `mk_embedded_nul_error` gives when it has a NUL byte.
fn fs_path(s: Ref<'_>) -> Result<&std::path::Path, R<Obj>> {
    crate::interp::observe_str_capi(s.addr());
    let text = s.str();
    if text.as_bytes().contains(&0) { Err(fail(embedded_nul_error(s))) } else { Ok(std::path::Path::new(text)) }
}
fn resolved_fs_path<H: Host>(rt: &Rt<H>, s: Ref<'_>) -> Result<(std::path::PathBuf, bool), R<Obj>> {
    let p = fs_path(s)?;
    Ok(rt.io.resolve_path(p))
}
macro_rules! fs_path {
    ($rt:expr, $s:expr) => {
        match resolved_fs_path($rt, $s) {
            Ok(p) => p,
            Err(e) => return e,
        }
    };
}
/// The `errno` value of `e`.
fn os_code(e: &std::io::Error) -> i32 {
    e.raw_os_error().unwrap_or(libc::EIO)
}
/// Success, or the error of `r`'s `errno` (as `decode_io_error` gives it) about `file`.
fn io_status(r: std::io::Result<()>, file: Option<Ref>) -> R<Obj> {
    match r {
        Ok(()) => unit(),
        Err(e) => fail(io_error(os_code(&e), file)),
    }
}
/// Success, or the error of `r`'s `errno` (as `decode_uv_error` gives it) about `file`.
fn uv_status(r: std::io::Result<()>, file: Option<Ref>) -> R<Obj> {
    match r {
        Ok(()) => unit(),
        Err(e) => {
            let e = os_code(&e);
            fail(uv_error(-e, e, file))
        }
    }
}

// Handles.

impl ExternalKind for Handle {
    const KIND: usize = K_HANDLE;
}
/// An `IO.FS.Handle`.
type HandleObj = External<Handle>;

fn wrap(h: Handle) -> Obj<HandleObj> {
    Obj::<HandleObj>::new(h)
}
fn handle<'a>(h: Ref<'a, HandleObj>) -> &'a Handle {
    h.get()
}
/// The C stream of handle `h`, or the error of a handle that has none (the standard output and error).
fn stream(h: Ref<HandleObj>) -> Result<Arc<Stream>, R<Obj>> {
    match handle(h) {
        Handle::File(fp) | Handle::ObservedRead { stream: fp, .. } | Handle::HashedRead { stream: fp, .. } | Handle::CapturedPipe { stream: fp, .. } => Ok(Arc::clone(fp)),
        Handle::Std(_) => Err(fail(io_error(libc::EBADF, None))),
    }
}
macro_rules! stream {
    ($h:expr) => {
        match stream($h) {
            Ok(fp) => fp,
            Err(e) => return e,
        }
    };
}

crate::prim! {
    pub(crate) fn app_path(rt, _w: Erased) -> Obj {
        let p = rt.io.app_path.clone();
        ok(Obj::string(&p))
    }
}
crate::prim! {
    /// `IO.FS.Handle.mk (path : @&) (mode : FS.Mode) (world)`.
    pub(crate) fn handle_mk(rt, path: Ref, mode: u8, _w: Erased) -> Obj {
        if mode == 0 { rt.host.before_effect(); } else { rt.check_reader_side_effect()?; }
        use std::os::unix::ffi::OsStrExt;
        let (resolved, redirected) = fs_path!(rt, path);
        let p = match CString::new(resolved.as_os_str().as_bytes()) {
            Ok(c) => c,
            Err(_) => return fail(embedded_nul_error(path)),
        };
        let (flags, fmode) = match mode {
            0 => (libc::O_RDONLY, c"r"),
            1 => (libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC, c"w"),
            2 => (libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_EXCL, c"w"),
            3 => (libc::O_RDWR, c"r+"),
            _ => (libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND, c"a"),
        };
        if matches!(mode, 0 | 3) {
            let raw = if redirected { resolved.clone() } else { std::path::PathBuf::from(path.str()) };
            let abs = absolute_path(&resolved);
            let redirected_from = redirected.then(|| lexical_abs(std::path::Path::new(path.str())));
            observe(rt, |o| { o.read.insert(abs.clone()); });
            observe_read(rt, raw, abs, redirected_from);
        }
        if mode != 0 {
            let abs = lexical_abs(&resolved);
            observe(rt, |o| {
                if !o.is_created_temp(&abs) {
                    o.wrote_non_temp = true;
                }
            });
        }
        // Opening a regular file, or creating one, does not wait for another process (a FIFO's open does).
        let meta_res = std::fs::metadata(&resolved);
        let regular = meta_res.as_ref().map_or(true, |m| m.is_file());
        let looked = kind_tag_of_meta(meta_res.as_ref().map_err(|e| e.kind()));
        let mut hashed = false;
        let capture_regular = if rt.io.is_capturing_values() && matches!(mode, 0 | 3) {
            let abs = absolute_path(&resolved);
            if mode == 0 {
                match meta_res {
                    Ok(ref m) if m.is_file() => {
                        hashed = m.len() > MAX_BUFFERED_READ as u64;
                        Some(abs)
                    }
                    Ok(ref m) if !m.is_dir() => {
                        unrecorded(rt, &resolved);
                        None
                    }
                    _ => {
                        observe(rt, |o| o.captured.record_read(abs, None, CapturedReadContent::Kind(looked)));
                        None
                    }
                }
            } else {
                unrecorded(rt, &resolved);
                None
            }
        } else {
            None
        };
        let open = move || Stream::open(&p, flags, fmode, regular);
        let stream = if regular { open() } else { crate::tasks::blocking(rt, open)? };
        match stream {
            Ok(stream) => {
                if mode != 0 && rt.io.is_capturing_values() {
                    let lex = lexical_abs(&resolved);
                    let abs = absolute_path(&resolved);
                    observe(rt, |o| {
                        if !o.is_created_temp(&lex) {
                            o.captured.record_change(abs);
                        }
                    });
                }
                let h = if hashed && let Some(abs) = capture_regular {
                    let cap = Arc::new(std::sync::Mutex::new(ReadCapture::new(abs)));
                    let bucket = rt.io.active_bucket_id();
                    rt.io.opened_reads.push((OpenedRead::Hashed(Arc::clone(&cap)), bucket));
                    Handle::HashedRead { stream: Arc::new(stream), cap }
                } else if let Some(abs) = capture_regular {
                    let record = Arc::new(BufferedRead { abs, recorded: AtomicBool::new(false), closed: AtomicBool::new(false) });
                    let bucket = rt.io.active_bucket_id();
                    rt.io.opened_reads.push((OpenedRead::Buffered(Arc::clone(&record)), bucket));
                    let state = std::sync::Mutex::new(ObservedReadBuf { record, buf: None, failed: None });
                    Handle::ObservedRead { stream: Arc::new(stream), state }
                } else if mode == 0 && regular && rt.io.is_between_buckets() {
                    let mut cap = ReadCapture::new(absolute_path(&resolved));
                    cap.closed = true;
                    Handle::HashedRead { stream: Arc::new(stream), cap: Arc::new(std::sync::Mutex::new(cap)) }
                } else {
                    // Only a directory opens as what the look recorded: another process can have put a file in its place.
                    if mode == 0 && rt.io.is_capturing_values() && !(looked == 2 && is_directory(&stream)) { unrecorded(rt, &resolved); }
                    Handle::File(Arc::new(stream))
                };
                ok(wrap(h).erase())
            }
            Err(error) => {
                if let Some(abs) = capture_regular {
                    let k = kind_tag_of_meta(std::fs::metadata(&resolved).as_ref().map_err(|er| er.kind()));
                    observe(rt, |o| o.captured.record_read(abs, None, CapturedReadContent::Kind(k)));
                } else if mode == 0 && rt.io.is_capturing_values() && meta_res.is_err()
                    && kind_tag_of_meta(Err(std::io::Error::from_raw_os_error(error).kind())) != looked
                {
                    // It failed for another reason than the recorded one.
                    unrecorded(rt, &resolved);
                }
                fail(io_error(error, Some(path)))
            }
        }
    }
}
/// Write `b` to handle `h`.
fn write_bytes<H: Host>(rt: &mut Rt<H>, h: Ref<HandleObj>, b: &[u8]) -> R<Obj> {
    rt.check_reader_side_effect()?;
    match handle(h) {
        Handle::Std(fd) => {
            let fd = *fd;
            let r = H::console(rt, fd, b);
            match r {
                Ok(()) => unit(),
                Err(e) => fail(io_error(e.raw_os_error().unwrap_or(libc::EIO), None)),
            }
        }
        Handle::File(fp) | Handle::ObservedRead { stream: fp, .. } | Handle::HashedRead { stream: fp, .. } | Handle::CapturedPipe { stream: fp, .. } => {
            let (fp, b) = (Arc::clone(fp), b.to_vec());
            let (all, e) = on_stream(rt, &Arc::clone(&fp), move || fp.write(&b))?;
            if all { unit() } else { fail(io_error(e, None)) }
        }
    }
}
/// Write to the process's own standard output (`fd` 1) or error (2).
pub fn write_process<H: Host>(rt: &mut Rt<H>, fd: i32, b: &[u8]) -> std::io::Result<()> {
    rt.check_reader_side_effect().map_err(|error| std::io::Error::other(error.0))?;
    let b = b.to_vec();
    crate::tasks::blocking(rt, move || {
        if fd == 1 { std::io::stdout().write_all(&b) } else { std::io::stderr().write_all(&b) }
    }).map_err(|error| std::io::Error::other(error.0))?
}
crate::prim! {
    /// `IO.FS.Handle.putStr (h : @&) (s : @&)`.
    pub(crate) fn put_str(rt, h: Ref<HandleObj>, s: Ref<crate::view::Str>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        rt.observe_str(s.addr());
        write_bytes(rt, h, s.bytes())
    }
}
crate::prim! {
    /// `IO.FS.Handle.write (h : @&) (b : @&)`.
    pub(crate) fn write(rt, h: Ref<HandleObj>, b: Ref<crate::containers::ByteArray>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        write_bytes(rt, h, b.as_slice())
    }
}
crate::prim! {
    pub(crate) fn flush(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match handle(h) {
            Handle::Std(fd) => {
                let fd = *fd;
                let r = crate::tasks::blocking(rt, move || {
                    if fd == 1 { std::io::stdout().flush() } else { std::io::stderr().flush() }
                })?;
                match r {
                    Ok(()) => unit(),
                    Err(e) => fail(io_error(e.raw_os_error().unwrap_or(libc::EIO), None)),
                }
            }
            Handle::File(fp) | Handle::ObservedRead { stream: fp, .. } | Handle::HashedRead { stream: fp, .. } | Handle::CapturedPipe { stream: fp, .. } => {
                let fp = Arc::clone(fp);
                let (r, e) = on_stream(rt, &Arc::clone(&fp), move || fp.flush())?;
                if r == 0 { unit() } else { fail(io_error(e, None)) }
            }
        }
    }
}
/// Whether `stream` is of a directory, which opens for reading like a file.
fn is_directory(stream: &Stream) -> bool {
    #[cfg(target_os = "macos")]
    let path = format!("/dev/fd/{}", stream.fileno());
    #[cfg(not(target_os = "macos"))]
    let path = format!("/proc/self/fd/{}", stream.fileno());
    std::fs::metadata(path).is_ok_and(|m| m.is_dir())
}

/// Tell the capture of handle `h`, when it is of a large file, of an operation on it. One after the bucket that observes
/// the file ended leaves the current bucket without a record of what Lean saw.
fn on_large_read<H: Host>(rt: &mut Rt<H>, h: Ref<HandleObj>, f: impl FnOnce(&mut ReadCapture)) {
    let Handle::HashedRead { cap, .. } = handle(h) else { return };
    let mut cap = cap.lock().unwrap_or_else(|e| e.into_inner());
    if cap.closed { unrecorded(rt, &cap.abs) } else { f(&mut cap) }
}

/// Lean observes the file `abs` without a record of its contents in the current bucket.
fn unrecorded<H: Host>(rt: &mut Rt<H>, abs: &std::path::Path) {
    let redirected = rt.io.is_contained_in_redirect_target(abs);
    observe(rt, |o| if redirected { o.captured.record_change(lexical_abs(abs)); } else { o.captured.incomplete = true; });
}

/// Read all bytes from `fp` (from its current position to EOF) and record their BLAKE3 digest with `stamp = None`
/// (omitting pathname stamps so a replaced pathname can never attach its stamp to an already-open descriptor's bytes).
fn read_all_observed<H: Host>(
    rt: &mut Rt<H>,
    fp: &Arc<Stream>,
    abs: &std::path::Path,
) -> Result<Vec<u8>, i32> {
    let mut bytes = Vec::new();
    let mut chunk = Vec::new();
    loop {
        let (eof, e) = fp.read(&mut chunk, 65536);
        if !chunk.is_empty() {
            if bytes.len().saturating_add(chunk.len()) > MAX_BUFFERED_READ {
                unrecorded(rt, abs);
            }
            bytes.extend_from_slice(&chunk);
            chunk.clear();
            continue;
        }
        if eof {
            break;
        }
        unrecorded(rt, abs);
        return Err(e);
    }
    let hash = blake3::hash(&bytes).to_hex().to_string();
    let abs_owned = abs.to_path_buf();
    observe(rt, |o| o.captured.record_read(abs_owned, None, CapturedReadContent::Hash(hash)));
    Ok(bytes)
}

/// Populate `state.buf` lazily from `fp` on first read (after any `flock`) and record its exact BLAKE3 digest.
fn ensure_observed_read<H: Host>(
    rt: &mut Rt<H>,
    fp: &Arc<Stream>,
    st: &mut ObservedReadBuf,
) -> Result<(), i32> {
    // The bytes stand in the bucket that ended.
    if st.record.closed.load(Ordering::Relaxed) { unrecorded(rt, &st.record.abs); }
    if let Some(e) = st.failed {
        return Err(e);
    }
    if st.buf.is_some() {
        return Ok(());
    }
    let bytes = read_all_observed(rt, fp, &st.record.abs)?;
    st.record.recorded.store(true, Ordering::Relaxed);
    st.buf = Some(MemBuf { bytes, pos: 0 });
    Ok(())
}

crate::prim! {
    /// `IO.FS.Handle.read (h : @&) (n : USize)`: at most `n` bytes, none at the end.
    pub(crate) fn read(rt, h: Ref<HandleObj>, n: usize, _w: Erased) -> Obj {
        rt.host.before_effect();
        if let Handle::ObservedRead { stream: fp, state } = handle(h) {
            if n == 0 {
                return ok(byte_array(&[]));
            }
            let fp = Arc::clone(fp);
            let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
            if let Err(e) = ensure_observed_read(rt, &fp, &mut st) {
                return fail(io_error(e, None));
            }
            let m = st.buf.as_mut().expect("populated by ensure_observed_read");
            if m.pos >= m.bytes.len() {
                return ok(byte_array(&[]));
            }
            let end = m.pos.saturating_add(n).min(m.bytes.len());
            let out = byte_array(&m.bytes[m.pos..end]);
            m.pos = end;
            return ok(out);
        }
        let pipe_cap = match handle(h) {
            Handle::CapturedPipe { cap, .. } => Some(Arc::clone(cap)),
            _ => None,
        };
        let fp = stream!(h);
        if n == 0 {
            return ok(byte_array(&[]));
        }
        // A buffer of `n` bytes that cannot be had is an out-of-memory error, as stock's allocation reports it.
        let mut buf: Vec<u8> = Vec::new();
        if buf.try_reserve_exact(n).is_err() {
            on_large_read(rt, h, |cap| cap.lost = true);
            return fail(io_error(libc::ENOMEM, None));
        }
        let (buf, eof, e) = on_stream(rt, &Arc::clone(&fp), move || {
            let (eof, e) = fp.read(&mut buf, n);
            (buf, eof, e)
        })?;
        on_large_read(rt, h, |cap| if buf.is_empty() && !eof { cap.lost = true } else { cap.read(&buf, buf.len() < n) });
        if let Some(cap) = pipe_cap {
            let mut g = cap.lock().unwrap_or_else(|e| e.into_inner());
            if !buf.is_empty() {
                g.hasher.update(&buf);
            }
            if eof {
                g.eof = true;
            } else if buf.is_empty() {
                g.read_err = true;
            }
        }
        if !buf.is_empty() || eof {
            return ok(byte_array(&buf));
        }
        fail(io_error(e, None))
    }
}
crate::prim! {
    /// `IO.FS.Handle.getLine (h : @&)`: the next line with its newline, empty at the end.
    pub(crate) fn get_line(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        rt.host.before_effect();
        if let Handle::ObservedRead { stream: fp, state } = handle(h) {
            let fp = Arc::clone(fp);
            let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
            if let Err(e) = ensure_observed_read(rt, &fp, &mut st) {
                return fail(io_error(e, None));
            }
            let m = st.buf.as_mut().expect("populated by ensure_observed_read");
            if m.pos >= m.bytes.len() {
                return ok(string_bytes(&[]));
            }
            let end = m.bytes[m.pos..]
                .iter()
                .position(|&b| b == b'\n')
                .map_or(m.bytes.len(), |i| m.pos + i + 1);
            let out = string_bytes(&m.bytes[m.pos..end]);
            m.pos = end;
            return ok(out);
        }
        let pipe_cap = match handle(h) {
            Handle::CapturedPipe { cap, .. } => Some(Arc::clone(cap)),
            _ => None,
        };
        let fp = stream!(h);
        let (bytes, failed) = on_stream(rt, &Arc::clone(&fp), move || fp.get_line())?;
        on_large_read(rt, h, |cap| if failed.is_some() { cap.lost = true } else { cap.read(&bytes, !bytes.ends_with(b"\n")) });
        if let Some(cap) = pipe_cap {
            let mut g = cap.lock().unwrap_or_else(|e| e.into_inner());
            if failed.is_some() {
                g.read_err = true;
            } else if bytes.is_empty() {
                g.eof = true;
            } else {
                g.hasher.update(&bytes);
            }
        }
        if let Some(e) = failed {
            return fail(io_error(e, None));
        }
        ok(string_bytes(&bytes))
    }
}
crate::prim! {
    pub(crate) fn is_tty(rt, h: Ref<HandleObj>, _w: Erased) -> bool {
        let fd = match handle(h) {
            Handle::Std(fd) => *fd,
            Handle::File(fp) | Handle::ObservedRead { stream: fp, .. } | Handle::HashedRead { stream: fp, .. } | Handle::CapturedPipe { stream: fp, .. } => fp.fileno(),
        };
        Ok(leap_sys::process::isatty(fd))
    }
}
crate::prim! {
    /// `IO.FS.Handle.rewind (h : @&)`.
    pub(crate) fn rewind(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        rt.host.before_effect();
        if let Handle::ObservedRead { stream: fp, state } = handle(h) {
            let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
            if st.failed.is_none()
                && let Some(m) = &mut st.buf
            {
                m.pos = 0;
                return unit();
            }
            let fp = Arc::clone(fp);
            drop(st);
            let (result, error) = on_stream(rt, &Arc::clone(&fp), move || fp.rewind())?;
            if result == 0 {
                let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
                st.buf = None;
                st.failed = None;
                return unit();
            }
            return fail(io_error(error, None));
        }
        let fp = stream!(h);
        let (result, error) = on_stream(rt, &Arc::clone(&fp), move || fp.rewind())?;
        if result == 0 { on_large_read(rt, h, ReadCapture::rewound); }
        if result == 0 { unit() } else { fail(io_error(error, None)) }
    }
}
crate::prim! {
    /// `IO.FS.Handle.truncate (h : @&)`: cut the file at the current position.
    pub(crate) fn truncate(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let fp = stream!(h);
        let (result, error) = on_stream(rt, &Arc::clone(&fp), move || fp.truncate())?;
        if result == 0 { unit() } else { fail(io_error(error, None)) }
    }
}
/// `flock` of handle `h`'s file with operation `op`: its result and `errno`.
fn flock<H: Host>(rt: &mut Rt<H>, h: Ref<HandleObj>, op: i32) -> Result<(i32, i32), R<Obj>> {
    let fp = stream(h)?;
    let apply = move || fp.flock(op);
    if op & libc::LOCK_NB != 0 || op == libc::LOCK_UN {
        return Ok(apply());
    }
    crate::tasks::blocking(rt, apply).map_err(Err)
}
/// Refresh any pre-lock buffer after acquiring `flock` while preserving the logical read offset `pos`.
fn on_lock_acquired<H: Host>(rt: &mut Rt<H>, h: Ref<HandleObj>) {
    // The file may have changed since the bytes read before the lock.
    on_large_read(rt, h, |cap| cap.lost |= cap.pass != Pass::Unread);
    if let Handle::ObservedRead { stream, state } = handle(h) {
        let mut st = state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(old) = st.buf.take() {
            let old_pos = old.pos;
            let fp = Arc::clone(stream);
            let (rew, rew_err) = fp.rewind();
            if rew == 0 {
                match read_all_observed(rt, &fp, &st.record.abs) {
                    Ok(bytes) => {
                        st.buf = Some(MemBuf { bytes, pos: old_pos });
                        st.failed = None;
                    }
                    Err(e) => {
                        st.failed = Some(if e != 0 { e } else { libc::EIO });
                        unrecorded(rt, &st.record.abs);
                    }
                }
            } else {
                st.failed = Some(if rew_err != 0 { rew_err } else { libc::EIO });
                unrecorded(rt, &st.record.abs);
            }
        }
    }
}

crate::prim! {
    /// `IO.FS.Handle.lock (h : @&) (exclusive)`.
    pub(crate) fn handle_lock(rt, h: Ref<HandleObj>, exclusive: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match flock(rt, h, if exclusive != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) {
            Ok((0, _)) => {
                on_lock_acquired(rt, h);
                unit()
            }
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}
crate::prim! {
    /// `IO.FS.Handle.tryLock (h : @&) (exclusive)`: whether the lock was taken.
    pub(crate) fn handle_try_lock(rt, h: Ref<HandleObj>, exclusive: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match flock(rt, h, (if exclusive != 0 { libc::LOCK_EX } else { libc::LOCK_SH }) | libc::LOCK_NB) {
            Ok((0, _)) => {
                on_lock_acquired(rt, h);
                ok(Obj::scalar(1))
            }
            Ok((_, e)) if e == libc::EWOULDBLOCK => ok(Obj::scalar(0)),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}
crate::prim! {
    pub(crate) fn handle_unlock(rt, h: Ref<HandleObj>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match flock(rt, h, libc::LOCK_UN) {
            Ok((0, _)) => unit(),
            Ok((_, e)) => fail(io_error(e, None)),
            Err(e) => e,
        }
    }
}

/// The current standard stream `fd` (0 input, 1 output, 2 error): at first Lean's `IO.FS.Stream.ofHandle` of the
/// process's own, as the runtime's initial streams are.
fn std_stream<H: Host>(rt: &mut Rt<H>, fd: i32) -> R<Obj> {
    // What a computation prints is an effect of it: a message computed once would be missing wherever it is due again.
    crate::obj::mark_impure();
    rt.on_std_stream()?;
    if let Some(s) = &rt.io.streams[fd as usize] {
        return Ok(s.clone());
    }
    let h = wrap(if fd == 0 { file_handle(Stream::stdin()) } else { Handle::Std(fd) }).erase();
    let of_handle = rt.find_str("IO.FS.Stream.ofHandle").ok_or_else(|| crate::interp::Trap("IO.FS.Stream.ofHandle is not loaded".into()))?;
    let s = rt.call_values(of_handle, vec![Value::Obj(h)])?;
    rt.io.streams[fd as usize] = Some(s.clone());
    Ok(s)
}

/// `IO.eprintln s`: the runtime's own messages (panics, `dbgTrace`) go to the current standard error stream, as
/// stock's `io_eprintln` sends them, so that `#eval` and `IO.FS.withIsolatedStreams` capture them.
pub fn eprintln<H: Host>(rt: &mut Rt<H>, s: &str) -> R<()> {
    rt.check_reader_side_effect()?;
    let err = std_stream(rt, 2)?;
    // `IO.FS.Stream.putStr`, the stream's field 4.
    let put = err.borrow().field(4).to_owned();
    let _: Obj = rt.apply_obj(put, [Obj::string(&format!("{s}\n")), Obj::scalar(0)])?;
    Ok(())
}

/// Make `s` the standard stream `fd`; the one it replaces.
fn set_std_stream<H: Host>(rt: &mut Rt<H>, fd: i32, s: Obj) -> R<Obj> {
    let previous = std_stream(rt, fd)?;
    rt.io.streams[fd as usize] = Some(s);
    Ok(previous)
}

crate::prim! {
    pub(crate) fn get_stdin(rt, _w: Erased) -> Obj {
        std_stream(rt, 0)
    }
}
crate::prim! {
    pub(crate) fn get_stdout(rt, _w: Erased) -> Obj {
        std_stream(rt, 1)
    }
}
crate::prim! {
    pub(crate) fn get_stderr(rt, _w: Erased) -> Obj {
        std_stream(rt, 2)
    }
}
crate::prim! {
    pub(crate) fn set_stdin(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 0, s)
    }
}
crate::prim! {
    pub(crate) fn set_stdout(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 1, s)
    }
}
crate::prim! {
    pub(crate) fn set_stderr(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 2, s)
    }
}

// Files and directories.

crate::prim! {
    /// `IO.Prim.setAccessRights (path : @&) (mode : UInt32)`.
    pub(crate) fn chmod(rt, path: Ref, mode: u32, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        use std::os::unix::fs::PermissionsExt;
        let (p, _) = fs_path!(rt, path);
        io_status(std::fs::set_permissions(&p, std::fs::Permissions::from_mode(mode)), Some(path))
    }
}
crate::prim! {
    /// `IO.FS.realPath (path)`: the canonical path, or "no such file" with no details.
    pub(crate) fn real_path(rt, path: Obj, _w: Erased) -> Obj {
        let (p, _) = fs_path!(rt, path.borrow());
        let abs = absolute_path(&p);
        observe(rt, |o| { o.real.insert(abs.clone()); });
        let r = std::fs::canonicalize(&p);
        if rt.io.is_capturing_values() {
            let cap = r.as_ref().ok().cloned();
            observe(rt, |o| o.captured.record_real(abs, cap));
        }
        let Ok(r) = r else {
            let mut e = Obj::ctor(Kind::NoFileOrDirectory as u8, [path, Obj::string("")], 4);
            e.set_scalar_field(2, 0, libc::ENOENT as u32);
            return fail(e);
        };
        ok(string_bytes(std::os::unix::ffi::OsStrExt::as_bytes(r.as_os_str())))
    }
}
crate::prim! {
    /// `System.FilePath.readDir (path : @&)`: `IO.FS.DirEntry` { root, fileName } of every entry but `.` and `..`.
    pub(crate) fn read_dir(rt, path: Ref, _w: Erased) -> Obj {
        let (p, _) = fs_path!(rt, path);
        let abs = absolute_path(&p);
        let capture = rt.io.is_capturing_values();
        observe(rt, |o| { o.listed.insert(abs.clone()); });
        let dir = match std::fs::read_dir(&p) {
            Ok(dir) => dir,
            Err(e) => {
                if capture {
                    observe(rt, |o| o.captured.record_listed(abs, None));
                }
                return fail(io_error(os_code(&e), Some(path)));
            }
        };
        // The entries `readdir` gives until its first failure, `.` and `..` left out.
        let mut raw_names: Vec<std::ffi::OsString> = Vec::new();
        let mut dir_err = false;
        let mut entries = Vec::new();
        for item in dir {
            match item {
                Ok(e) => {
                    let fname = e.file_name();
                    let name = super::string::string_from_bytes(std::os::unix::ffi::OsStrExt::as_bytes(fname.as_os_str()));
                    if capture {
                        raw_names.push(fname);
                    }
                    entries.push(Obj::ctor(0, [path.to_owned(), name.erase()], 0));
                }
                Err(_) => {
                    dir_err = true;
                    break;
                }
            }
        }
        if capture {
            let digest = if dir_err {
                None
            } else {
                raw_names.sort();
                let mut h = blake3::Hasher::new();
                for n in &raw_names {
                    h.update(n.as_encoded_bytes()).update(b"\0");
                }
                Some(h.finalize().to_hex().to_string())
            };
            observe(rt, |o| o.captured.record_listed(abs, digest));
        }
        ok(Obj::<crate::view::Array<Any>>::array_of(entries.into_iter()).erase())
    }
}
/// `IO.FS.SystemTime` { sec : Int, nsec : UInt32 }.
fn system_time(sec: i64, nsec: i64) -> Obj {
    let mut t = Obj::ctor(0, [Obj::<crate::containers::Int>::of_i64(sec).erase()], 4);
    t.set_scalar_field(1, 0, nsec as u32);
    t
}
/// `IO.FS.Metadata` { accessed, modified : SystemTime; byteSize, numLinks : UInt64; type : FileType } of `path`,
/// following a final symbolic link or not.
fn metadata_of<H: Host>(rt: &mut Rt<H>, path: Ref, follow: bool) -> R<Obj> {
    use std::os::unix::fs::MetadataExt;
    let (p, redirected) = fs_path!(rt, path);
    let abs = absolute_path(&p);
    observe(rt, |o| {
        if follow {
            o.stat.insert(abs.clone());
        } else {
            o.lstat.insert(abs.clone());
        }
    });
    let st_res = if follow { std::fs::metadata(&p) } else { std::fs::symlink_metadata(&p) };
    if rt.io.is_capturing_values() {
        let k = kind_tag_of_meta(st_res.as_ref().map_err(|e| e.kind()));
        let abs_cap = abs.clone();
        observe(rt, |o| {
            if follow {
                o.captured.record_stat(abs_cap, k);
            } else {
                o.captured.record_lstat(abs_cap, k);
            }
        });
        if let Ok(st) = &st_res && !st.is_dir() {
            let (abs_cap, meta) = (abs.clone(), Some((st.len(), st.mtime() * 1_000_000_000 + st.mtime_nsec())));
            observe(rt, |o| {
                let metas = if follow { &mut o.captured.stat_meta } else { &mut o.captured.lstat_meta };
                CapturedValues::record_meta(metas, abs_cap, meta);
            });
        }
    }
    let st = match st_res {
        Ok(st) => {
            if follow && rt.io.is_observing() {
                if st.is_file() {
                    // Record regular-file `metadata`/`pathExists` probes in `read_details` so `UserCache`
                    // content-hashes them (deduplicating with `Handle.mk` for `readFile`/`include_str`) and
                    // invalidates on deletion, edit, or replacement by a directory while preserving warm hits.
                    let raw = if redirected { p.clone() } else { std::path::PathBuf::from(path.str()) };
                    let redirected_from = redirected.then(|| lexical_abs(std::path::Path::new(path.str())));
                    observe_read(rt, raw, abs, redirected_from);
                } else {
                    observe(rt, |o| {
                        if !o.is_created_temp(&abs) {
                            o.stat_untracked = true;
                        }
                    });
                }
            }
            st
        }
        Err(e) => {
            if follow && rt.io.is_observing() {
                if e.kind() == std::io::ErrorKind::NotFound {
                    // `IO.FS.readFile` / `readBinFile` calls `metadata` (`follow = true`) before `Handle.mk`, so a
                    // missing file fails here before `handle_mk` ever runs; record it in `read_details` as an observed
                    // absence. `symlinkMetadata` (`follow = false`) is tracked via `o.lstat` instead so a dangling
                    // symlink replacing an absent path is never conflated with `ENOENT`.
                    let raw = if redirected { p.clone() } else { std::path::PathBuf::from(path.str()) };
                    let redirected_from = redirected.then(|| lexical_abs(std::path::Path::new(path.str())));
                    observe_read(rt, raw, abs, redirected_from);
                } else {
                    observe(rt, |o| {
                        if !o.is_created_temp(&abs) {
                            o.stat_untracked = true;
                        }
                    });
                }
            }
            let e = os_code(&e);
            return fail(uv_error(-e, e, Some(path)));
        }
    };
    let t = st.file_type();
    let ty: u8 = if t.is_dir() { 0 } else if t.is_file() { 1 } else if t.is_symlink() { 2 } else { 3 };
    let times = [system_time(st.atime(), st.atime_nsec()), system_time(st.mtime(), st.mtime_nsec())];
    let mut md = Obj::ctor(0, times, 17);
    md.set_scalar_field(2, 0, st.size());
    md.set_scalar_field(2, 8, st.nlink());
    md.set_scalar_field(2, 16, ty);
    ok(md)
}
crate::prim! {
    /// `System.FilePath.metadata (path : @&)`.
    pub(crate) fn metadata(rt, path: Ref, _w: Erased) -> Obj {
        metadata_of(rt, path, true)
    }
}
crate::prim! {
    /// `System.FilePath.symlinkMetadata (path : @&)`.
    pub(crate) fn symlink_metadata(rt, path: Ref, _w: Erased) -> Obj {
        metadata_of(rt, path, false)
    }
}
crate::prim! {
    pub(crate) fn create_dir(rt, path: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (p, redirected) = fs_path!(rt, path);
        // When `IO.FS.createDirAll` creates the redirected root itself (e.g. `.lake/config` -> `.lake/leap/config`),
        // its intermediate parent (`.lake/leap`) may not exist yet because Lean only created `.lake`.
        if redirected && rt.io.is_redirect_root(&p) {
            if let Some(parent) = p.parent() {
                let _ = std::fs::create_dir_all(parent);
            }
        }
        let abs = lexical_abs(&p);
        observe(rt, |o| { if !o.is_created_temp(&abs) { o.wrote_non_temp = true; } });
        let res = std::fs::create_dir(&p);
        if res.is_ok() && rt.io.is_capturing_values() {
            let cap_abs = absolute_path(&p);
            observe(rt, |o| {
                if !o.is_created_temp(&abs) {
                    o.captured.record_mkdir(cap_abs);
                }
            });
        }
        io_status(res, Some(path))
    }
}
crate::prim! {
    pub(crate) fn remove_dir(rt, path: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (p, _) = fs_path!(rt, path);
        let abs = lexical_abs(&p);
        observe(rt, |o| { if !o.is_created_temp(&abs) { o.wrote_non_temp = true; } });
        let res = std::fs::remove_dir(&p);
        if res.is_ok() && rt.io.is_capturing_values() {
            let cap_abs = absolute_path(&p);
            observe(rt, |o| {
                if !o.is_created_temp(&abs) {
                    o.captured.record_change(cap_abs);
                }
            });
        }
        io_status(res, Some(path))
    }
}
crate::prim! {
    /// `IO.FS.rename (old new : @&)`.
    pub(crate) fn rename(rt, from: Ref, to: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (from_p, _) = fs_path!(rt, from);
        let (to_p, _) = fs_path!(rt, to);
        let (from_abs, to_abs) = (lexical_abs(&from_p), lexical_abs(&to_p));
        observe(rt, |o| {
            if !o.is_created_temp(&from_abs) || !o.is_created_temp(&to_abs) {
                o.wrote_non_temp = true;
            }
        });
        let Err(e) = std::fs::rename(&from_p, &to_p) else {
            if rt.io.is_capturing_values() {
                let cap_from = absolute_path(&from_p);
                let cap_to = absolute_path(&to_p);
                observe(rt, |o| {
                    if !o.is_created_temp(&from_abs) {
                        o.captured.record_change(cap_from);
                    }
                    if !o.is_created_temp(&to_abs) {
                        o.captured.record_change(cap_to);
                    }
                });
            }
            rt.io.note_rename(&to_p);
            return unit();
        };
        let both = Obj::string(&format!("{} and/or {}", from.str(), to.str()));
        fail(io_error(os_code(&e), Some(both.borrow())))
    }
}
crate::prim! {
    /// `IO.FS.renameIfNew (old new : @&)`.
    pub(crate) fn rename_if_new(rt, from: Ref, to: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (from_p, _) = fs_path!(rt, from);
        let (to_p, _) = fs_path!(rt, to);
        let (from_abs, to_abs) = (lexical_abs(&from_p), lexical_abs(&to_p));
        observe(rt, |o| {
            if !o.is_created_temp(&from_abs) || !o.is_created_temp(&to_abs) {
                o.wrote_non_temp = true;
            }
        });
        let Err(code) = leap_sys::fs::rename_if_new(&from_p, &to_p) else {
            if rt.io.is_capturing_values() {
                let cap_from = absolute_path(&from_p);
                let cap_to = absolute_path(&to_p);
                observe(rt, |o| {
                    if !o.is_created_temp(&from_abs) {
                        o.captured.record_change(cap_from);
                    }
                    if !o.is_created_temp(&to_abs) {
                        o.captured.record_change(cap_to);
                    }
                });
            }
            rt.io.note_rename(&to_p);
            return unit();
        };
        let both = Obj::string(&format!("{} and/or {}", from.str(), to.str()));
        fail(io_error(code, Some(both.borrow())))
    }
}
/// Deep-copy an object graph while preserving pointer sharing (`Runtime.deepCopy`).
fn deep_copy_rec<H: Host>(rt: &Rt<H>, src: Ref<'_>, copies: &mut rustc_hash::FxHashMap<usize, Obj>) -> Result<Obj, &'static str> {
    if src.is_scalar() {
        return Ok(src.to_owned());
    }
    let addr = src.addr();
    if let Some(existing) = copies.get(&addr) {
        return Ok(existing.clone());
    }
    let copied = match src.object_kind() {
        ObjKind::Scalar => unreachable!(),
        ObjKind::Ctor(_) => {
            let (h, objs, scalars) = src.ctor_parts().expect("constructor parts");
            let mut new_objs = Vec::with_capacity(objs.len());
            for &child in objs {
                new_objs.push(deep_copy_rec(rt, child, copies)?);
            }
            let mut out = Obj::ctor_from_fn(h.tag, new_objs.len(), scalars.len(), |i| new_objs[i].clone());
            if !scalars.is_empty() {
                let (_, _, dst) = out.ctor_parts_mut().expect("fresh exclusive constructor");
                dst[..scalars.len()].copy_from_slice(scalars);
            }
            out
        }
        ObjKind::Array => {
            let n = src.array_size();
            let mut elems = Vec::with_capacity(n);
            for i in 0..n {
                elems.push(deep_copy_rec(rt, src.array_get(i), copies)?);
            }
            Obj::array(elems.into_iter())
        }
        ObjKind::ScalarArray => {
            let (elem_sz, bytes) = src.scalar_array();
            if elem_sz == 1 {
                Obj::<crate::containers::ByteArray>::of_slice(bytes).erase()
            } else if elem_sz == 8 {
                let vals: Vec<f64> = bytes.chunks_exact(8).map(|c| f64::from_ne_bytes(c.try_into().unwrap())).collect();
                Obj::<crate::containers::FloatArray>::of_slice(&vals).erase()
            } else {
                return Err("scalar arrays with unsupported element size cannot be copied");
            }
        }
        ObjKind::String => crate::prims::string::string_from_bytes(src.bytes()).erase(),
        ObjKind::BigNum => Obj::big_int(src.big_number().expect("mpz big number")),
        ObjKind::Closure => {
            let c = src.closure().expect("closure view");
            let (fun, arity, fixed) = (c.fun_id(), c.arity(), c.fixed());
            let mut args = Vec::with_capacity(fixed);
            for i in 0..fixed {
                args.push(deep_copy_rec(rt, c.arg(i).expect("closure arg"), copies)?);
            }
            Obj::closure_of(fun, arity, args)
        }
        ObjKind::External => return Err("external objects cannot be copied"),
        ObjKind::Thunk => {
            let Some(v) = src.thunk_value_owned() else {
                return Err("only evaluated Thunks can be copied");
            };
            let cv = deep_copy_rec(rt, v.borrow(), copies)?;
            crate::prims::sys::pure_thunk(cv)
        }
        ObjKind::Task => {
            let Some(v) = src.task_result_owned() else {
                return Err("only finished Tasks can be copied");
            };
            let cv = deep_copy_rec(rt, v.borrow(), copies)?;
            Obj::completed_task(cv, rt.tasks.id)
        }
        ObjKind::Promise => {
            let src_t = src.promise_task_ref();
            let new_t = if let Some(existing) = copies.get(&src_t.addr()) {
                existing.clone()
            } else {
                let Some(v) = src_t.task_result_owned() else {
                    return Err("only resolved Promises can be copied");
                };
                let cv = deep_copy_rec(rt, v.borrow(), copies)?;
                let t = Obj::completed_task(cv, rt.tasks.id);
                copies.insert(src_t.addr(), t.clone());
                t
            };
            Obj::new_cell_in(PROMISE, new_t, Obj::scalar(0), 0)
        }
        ObjKind::Ref => return Err("Refs cannot be copied"),
        ObjKind::StructArray => return Err("struct arrays cannot be copied"),
    };
    copies.insert(addr, copied.clone());
    Ok(copied)
}
crate::prim! {
    /// `Runtime.deepCopy {α : Type} (a : @& α) : IO α`.
    pub(crate) fn runtime_deep_copy(rt, _a: Erased, o: Ref, _w: Erased) -> Obj {
        let mut copies = rustc_hash::FxHashMap::default();
        match deep_copy_rec(rt, o, &mut copies) {
            Ok(v) => Ok(crate::prims::sys::io_ok(v)),
            Err(msg) => Ok(crate::prims::sys::io_error_msg(msg)),
        }
    }
}
crate::prim! {
    /// `IO.FS.hardLink (orig link : @&)`.
    pub(crate) fn hard_link(rt, orig: Ref, link: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (orig_p, _) = fs_path!(rt, orig);
        let (link_p, _) = fs_path!(rt, link);
        let link_abs = lexical_abs(&link_p);
        observe(rt, |o| { if !o.is_created_temp(&link_abs) { o.wrote_non_temp = true; } });
        let res = std::fs::hard_link(&orig_p, &link_p);
        if res.is_ok() && rt.io.is_capturing_values() {
            let cap_link = absolute_path(&link_p);
            observe(rt, |o| {
                if !o.is_created_temp(&link_abs) {
                    o.captured.record_change(cap_link);
                }
            });
        }
        uv_status(res, Some(orig))
    }
}
crate::prim! {
    pub(crate) fn remove_file(rt, path: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (p, _) = fs_path!(rt, path);
        let abs = lexical_abs(&p);
        observe(rt, |o| { if !o.is_created_temp(&abs) { o.wrote_non_temp = true; } });
        let res = std::fs::remove_file(&p);
        if res.is_ok() && rt.io.is_capturing_values() {
            let cap_abs = absolute_path(&p);
            observe(rt, |o| {
                if !o.is_created_temp(&abs) {
                    o.captured.record_change(cap_abs);
                }
            });
        }
        uv_status(res, Some(path))
    }
}
/// `uv_os_tmpdir` joined with libuv's pattern for temporary names: `$TMPDIR/tmp.XXXXXX`, or under `TMP`, `TEMP`,
/// `TEMPDIR` or `/tmp`.
fn temp_template() -> CString {
    let dir = ["TMPDIR", "TMP", "TEMP", "TEMPDIR"].iter().find_map(|v| std::env::var_os(v).filter(|d| !d.is_empty())).unwrap_or_else(|| "/tmp".into());
    let mut dir = std::os::unix::ffi::OsStrExt::as_bytes(dir.as_os_str()).to_vec();
    if dir.len() > 1 && dir.ends_with(b"/") {
        dir.pop();
    }
    if !dir.ends_with(b"/") {
        dir.push(b'/');
    }
    dir.extend_from_slice(b"tmp.XXXXXXXX");
    CString::new(dir).unwrap_or_else(|_| c"/tmp/tmp.XXXXXXXX".to_owned())
}
crate::prim! {
    /// `IO.FS.createTempFile`: a new file, open for reading and writing, and its path.
    pub(crate) fn create_temp_file(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (fd, t) = match leap_sys::fs::temp_file(temp_template()) {
            Ok(made) => made,
            Err(e) => return fail(uv_error(-e, e, None)),
        };
        let abs = lexical_abs(std::path::Path::new(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(t.as_bytes())));
        observe(rt, |o| { o.created_temps.insert(abs); });
        let stream = match Stream::of_fd(fd, c"r+") {
            Ok(stream) => stream,
            Err(e) => return fail(io_error(e, None)),
        };
        ok(Obj::ctor(0, [wrap(file_handle(stream)).erase(), crate::prims::string::string_from_bytes(t.as_bytes()).erase()], 0))
    }
}
crate::prim! {
    /// `IO.FS.createTempDir`: a new directory's path.
    pub(crate) fn create_temp_dir(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let t = match leap_sys::fs::temp_dir(temp_template()) {
            Ok(t) => t,
            Err(e) => return fail(uv_error(-e, e, None)),
        };
        let abs = lexical_abs(std::path::Path::new(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(t.as_bytes())));
        observe(rt, |o| { o.created_temp_dirs.insert(abs); });
        ok(string_bytes(t.as_bytes()))
    }
}
/// The working directory, if it has one.
fn cwd() -> Option<Vec<u8>> {
    std::env::current_dir().ok().map(|p| std::os::unix::ffi::OsStrExt::as_bytes(p.as_os_str()).to_vec())
}
crate::prim! {
    /// `IO.currentDir`.
    pub(crate) fn current_dir(rt, _w: Erased) -> Obj {
        observe(rt, |o| o.cwd = true);
        match cwd() {
            Some(d) => ok(string_bytes(&d)),
            None => user_fail("failed to retrieve current working directory"),
        }
    }
}
crate::prim! {
    /// `IO.Process.getCurrentDir`.
    pub(crate) fn process_current_dir(rt, _w: Erased) -> Obj {
        observe(rt, |o| o.cwd = true);
        match cwd() {
            Some(d) => ok(string_bytes(&d)),
            None => os_fail(None),
        }
    }
}
crate::prim! {
    /// `IO.Process.setCurrentDir (path : @&)`.
    pub(crate) fn set_current_dir(rt, path: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (p, _) = fs_path!(rt, path);
        observe(rt, |o| o.cwd = true);
        io_status(std::env::set_current_dir(&p), Some(path))
    }
}
crate::prim! {
    pub(crate) fn get_env(rt, name: Ref, _w: Erased) -> Obj {
        if name.str().as_bytes().contains(&0) {
            return Ok(Obj::scalar(0));
        }
        observe(rt, |o| { o.env.insert(name.str().to_owned()); });
        let val = variable(name.str());
        if rt.io.is_capturing_values() {
            let key = name.str().to_owned();
            match &val {
                Some(v) => match v.to_str() {
                    Some(s) => observe(rt, |o| o.captured.record_env(key, Some(s.to_owned()))),
                    None => observe(rt, |o| o.captured.incomplete = true),
                },
                None => observe(rt, |o| o.captured.record_env(key, None)),
            }
        }
        match val {
            Some(v) => Ok(Obj::<crate::view::Opt<Any>>::some(super::string::string_from_bytes(std::os::unix::ffi::OsStrExt::as_bytes(v.as_os_str())).erase()).erase()),
            None => Ok(Obj::scalar(0)),
        }
    }
}

// Processes.

crate::prim! {
    pub(crate) fn get_pid(rt, _w: Erased) -> u32 {
        super::sys::differs_between_processes(rt)?;
        Ok(std::process::id())
    }
}
crate::prim! {
    /// `IO.Process.exit (code)`: the process ends, its output flushed.
    pub(crate) fn exit(rt, _t: Erased, code: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let _ = std::io::stdout().flush();
        std::process::exit(code as i32)
    }
}
crate::prim! {
    /// `IO.Process.forceExit (code)`: the process ends at once.
    pub(crate) fn force_exit(rt, _t: Erased, code: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        leap_sys::process::exit_now(code as i32)
    }
}

/// How a child's standard stream is set up: `IO.Process.Stdio`.
fn stdio(m: u8) -> leap_sys::process::Stdio {
    use leap_sys::process::Stdio;
    match m {
        0 => Stdio::Piped,
        1 => Stdio::Inherit,
        _ => Stdio::Null,
    }
}
/// Stock checks every string before creating pipes, including environment entries it will ignore.
fn spawn_nul(sa: Ref) -> Option<Ref> {
    let nul = |s: Ref| s.str().as_bytes().contains(&0);
    if nul(sa.field(1)) { return Some(sa.field(1)); }
    let args = sa.field(2);
    for i in 0..args.array_size() {
        let arg = args.array_get(i);
        if nul(arg) { return Some(arg); }
    }
    let cwd = sa.field(3);
    if !cwd.is_scalar() && nul(cwd.field(0)) { return Some(cwd.field(0)); }
    let env = sa.field(4);
    for i in 0..env.array_size() {
        let pair = env.array_get(i);
        if nul(pair.field(0)) { return Some(pair.field(0)); }
        let val = pair.field(1);
        if !val.is_scalar() && nul(val.field(0)) { return Some(val.field(0)); }
    }
    None
}

fn spawn_error(e: SpawnError, sa: Ref) -> Obj {
    let err = match e {
        SpawnError::Pipe(e) => return io_error(e, None),
        SpawnError::Launch(libc::ENOMEM) => return io_error(libc::ENOMEM, None),
        SpawnError::Launch(e) => e,
    };
    let cwd = sa.field(3);
    if !cwd.is_scalar() {
        let dir = cwd.field(0);
        match std::fs::metadata(dir.str()) {
            Err(e) => return io_error(e.raw_os_error().unwrap_or(libc::EIO), Some(dir)),
            Ok(m) if !m.is_dir() => return io_error(libc::ENOTDIR, Some(dir)),
            _ => {}
        }
    }
    uv_error(-err, err, Some(sa.field(1)))
}

const INTERNAL_CHILD_ENV_STRIP: &[&str] = &[
    "LEAP_LAKE_CONFIG_FROM",
    "LEAP_LAKE_CONFIG_TO",
    "LEAP_NATIVES_CHILD_ENV_START",
    "LEAP_NATIVES_CHILD_PATH",
    "LEAP_NATIVES_CHILD_NO_CACHE",
    "LEAP_NATIVES_CHILD_TOOLCHAIN",
    "LEAP_BUILD_ERROR_FD",
    "LEAP_KERNEL_CTRL_FD",
    "LEAP_KERNEL_CANCEL_FD",
    "LEAP_KERNEL_PANIC_FD",
    "LEAP_KERNEL_PREDECESSOR_FD",
];

fn merge_child_env_vars(
    base: Vec<(Vec<u8>, Vec<u8>)>,
    post_freeze: &[(Vec<u8>, Vec<u8>)],
    explicit: Vec<(Vec<u8>, Option<Vec<u8>>)>,
) -> Vec<CString> {
    let mut vars = base;
    let overrides = post_freeze.iter().map(|(k, v)| (k.clone(), Some(v.clone())));
    for (key, value) in overrides.chain(explicit) {
        if key.is_empty() || key.contains(&b'=') { continue; }
        let index = vars.iter().position(|(k, _)| k == &key);
        match (index, value) {
            (Some(i), Some(v)) => vars[i].1 = v,
            (Some(i), None) => { vars.remove(i); }
            (None, Some(v)) => vars.push((key, v)),
            (None, None) => {}
        }
    }
    vars.into_iter().map(|(mut k, v)| {
        k.push(b'=');
        k.extend_from_slice(&v);
        CString::new(k).unwrap()
    }).collect()
}

/// The changes of the process's environment that Lean code sees: a variable's value, or none for one that is not there.
pub type EnvironmentChanges = Vec<(String, Option<String>)>;

static ENVIRONMENT: std::sync::RwLock<EnvironmentChanges> = std::sync::RwLock::new(Vec::new());

/// From here on Lean code, in all of the process's runtimes, sees the environment with `changes` in place of any earlier ones.
pub fn change_environment(changes: EnvironmentChanges) {
    *ENVIRONMENT.write().expect("no reader panics") = changes;
}

/// The environment variable `name` as Lean code sees it.
fn variable(name: &str) -> Option<std::ffi::OsString> {
    let changes = ENVIRONMENT.read().expect("no writer panics");
    match changes.iter().rev().find(|(changed, _)| changed == name) {
        Some((_, value)) => value.as_ref().map(Into::into),
        None => std::env::var_os(name),
    }
}

/// The environment a child starts with: the one that Lean code sees when `inherit` (plus any active post-freeze overrides),
/// then `env`'s entries set (`some v`) or removed (`none`).
fn child_env(inherit: bool, env: Ref, post_freeze: &[(Vec<u8>, Vec<u8>)]) -> Vec<CString> {
    use std::os::unix::ffi::OsStrExt;
    let mut explicit = Vec::with_capacity(env.array_size());
    let base: Vec<(Vec<u8>, Vec<u8>)> = if inherit {
        let bytes = |text: &String| text.as_bytes().to_vec();
        explicit.extend(ENVIRONMENT.read().expect("no writer panics").iter().map(|(name, value)| (bytes(name), value.as_ref().map(bytes))));
        std::env::vars_os()
            .filter(|(k, _)| !INTERNAL_CHILD_ENV_STRIP.iter().any(|s| k == s))
            .map(|(k, v)| (k.as_bytes().to_vec(), v.as_bytes().to_vec()))
            .collect()
    } else {
        Vec::new()
    };
    for i in 0..env.array_size() {
        let entry = env.array_get(i);
        let key = entry.field(0).str().as_bytes().to_vec();
        let value = entry.field(1);
        let val = (!value.is_scalar()).then(|| value.field(0).str().as_bytes().to_vec());
        explicit.push((key, val));
    }
    merge_child_env_vars(base, if inherit { post_freeze } else { &[] }, explicit)
}
fn spawn_inner<H: Host>(rt: &mut Rt<H>, spawn_args: Obj) -> R<Obj> {
    rt.check_reader_side_effect()?;
    let sa = spawn_args.borrow();
    if let Some(bad) = spawn_nul(sa) { return fail(embedded_nul_error(bad)); }
    let cfg = sa.field(0);
    let modes = [0, 1, 2].map(|k| stdio(cfg.scalar_field::<u8>(0, k)));
    if modes[0] == leap_sys::process::Stdio::Inherit {
        let _ = std::io::stdout().flush();
    }
    let c_text = |s: Ref| CString::new(s.str()).unwrap();
    let args_arr = sa.field(2);
    let mut argv: Vec<CString> = vec![c_text(sa.field(1))];
    argv.extend((0..args_arr.array_size()).map(|i| c_text(args_arr.array_get(i))));
    let cwd = sa.field(3);
    let cwd = if cwd.is_scalar() { None } else { Some(c_text(cwd.field(0))) };
    let inherit_env = sa.scalar_field::<u8>(5, 0) != 0;
    let setsid = sa.scalar_field::<u8>(5, 1) != 0;
    let all_null = modes == [leap_sys::process::Stdio::Null; 3];
    let capture_stdout = !all_null;
    if rt.io.is_observing() {
        let string = |o: Ref| o.str().to_owned();
        let vars = sa.field(4);
        let spawn = Spawn {
            cmd: string(sa.field(1)),
            args: (0..args_arr.array_size()).map(|i| string(args_arr.array_get(i))).collect(),
            cwd: cwd.as_ref().map_or_else(|| std::env::current_dir().unwrap_or_default(), |c| absolute(&String::from_utf8_lossy(c.as_bytes()))),
            env: (0..vars.array_size()).map(|i| {
                let entry = vars.array_get(i);
                let value = entry.field(1);
                (string(entry.field(0)), (!value.is_scalar()).then(|| string(value.field(0))))
            }).collect(),
            inherit_env,
            capture_stdout,
        };
        observe(rt, |o| {
            o.spawned.push(spawn);
            if o.captured.taken != 0 {
                o.captured.spawned.push(None);
            }
        });
    }
    let capture_spawn = rt.io.is_capturing_values().then(|| {
        let bid = rt.io.active_bucket_id();
        let mut idx = None;
        observe(rt, |o| {
            idx = o.spawned.len().checked_sub(1);
        });
        idx.map(|i| (i, bid))
    }).flatten();
    let env = child_env(inherit_env, sa.field(4), rt.io.active_post_freeze_child_env());
    let spawned = match leap_sys::process::spawn(argv, env, cwd, setsid, modes) {
        Ok(spawned) => spawned,
        Err(e) => {
            if let Some((idx, _)) = capture_spawn {
                observe(rt, |o| {
                    if let Some(slot) = o.captured.spawned.get_mut(idx) {
                        *slot = Some((None, String::new()));
                    }
                });
            }
            return fail(spawn_error(e, sa));
        }
    };
    let capture = capture_spawn.and_then(|(idx, bid)| {
        if !all_null && spawned.ours[1].is_none() { return None; }
        let cap = Arc::new(std::sync::Mutex::new(SpawnCapture {
            hasher: blake3::Hasher::new(), capture_stdout, eof: all_null, read_err: false, exit_status: None,
        }));
        rt.io.spawn_captures.push((cap.clone(), idx, bid));
        Some(cap)
    });
    let mut streams = spawned.ours.into_iter();
    let [stdin, stdout, stderr] = [0, 1, 2].map(|fd| streams.next().unwrap().map_or_else(|| Obj::scalar(0), |st| {
        let h = if fd == 1 && let Some(ref cap) = capture {
            Handle::CapturedPipe { stream: Arc::new(st), cap: Arc::clone(cap) }
        } else {
            file_handle(st)
        };
        wrap(h).erase()
    }));
    let process = Process { child: spawned.child, capture, counted: false.into() };
    ok(Obj::ctor(0, [stdin, stdout, stderr, Obj::external_owned_sync(Process::KIND, process)], 0))
}

crate::prim! {
    /// `IO.Process.spawn (args)`: `SpawnArgs` { stdio config; cmd, args, cwd, env; inheritEnv, setsid }.
    pub(crate) fn spawn(rt, spawn_args: Obj, _w: Erased) -> Obj {
        spawn_inner(rt, spawn_args)
    }
}

struct Process {
    child: Arc<Child>,
    capture: Option<Arc<std::sync::Mutex<SpawnCapture>>>,
    counted: std::sync::atomic::AtomicBool,
}

impl ExternalKind for Process {
    const KIND: usize = 208;
}

fn process(ch: Ref<'_>) -> &Process {
    ch.field(3).external::<Process>().expect("a child process").get()
}

fn reaped<H: Host>(rt: &mut Rt<H>, p: &Process, exit: Exit) -> Obj {
    if !p.counted.swap(true, std::sync::atomic::Ordering::Relaxed) {
        rt.io.child_instructions += exit.instructions;
        rt.io.child_runs += 1;
    }
    if let Some(cap) = &p.capture {
        cap.lock().unwrap_or_else(|e| e.into_inner()).exit_status = Some((!exit.signal).then_some(exit.code as i32));
    }
    Obj::scalar(exit.code as usize)
}

crate::prim! {
    /// `Child.wait (cfg : @&) (child : @&)`.
    pub(crate) fn child_wait(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let p = process(child);
        let exit = match crate::tasks::event_callback_epoch(rt) {
            Some(epoch) => match p.child.try_wait_before(epoch) {
                Some(exit) => exit,
                None => return user_fail("cannot wait for a child process on the event loop thread"),
            },
            None => match p.child.try_wait() {
                Some(exit) => exit,
                None => {
                    let c = p.child.clone();
                    crate::tasks::blocking(rt, move || c.wait())?
                }
            },
        };
        match exit {
            Ok(exit) => ok(reaped(rt, p, exit)),
            Err(e) => fail(io_error(e, None)),
        }
    }
}
crate::prim! {
    /// `Child.tryWait (cfg : @&) (child : @&)`.
    pub(crate) fn child_try_wait(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let p = process(child);
        let exit = match crate::tasks::event_callback_epoch(rt) {
            Some(epoch) => p.child.try_wait_before(epoch),
            None => p.child.try_wait(),
        };
        match exit {
            None => ok(Obj::scalar(0)),
            Some(Ok(exit)) => ok(some(reaped(rt, p, exit))),
            Some(Err(e)) => fail(io_error(e, None)),
        }
    }
}
crate::prim! {
    /// `Child.kill (cfg : @&) (child : @&) (force : Bool)`.
    pub(crate) fn child_kill(rt, _cfg: Ref, child: Ref, force: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match process(child).child.kill(force != 0) {
            Ok(()) => unit(),
            Err(e) => fail(io_error(e, None)),
        }
    }
}
crate::prim! {
    /// `Child.pid (cfg : @&) (child : @&)`.
    pub(crate) fn child_pid_prim(rt, _cfg: Ref, child: Ref) -> u32 {
        Ok(process(child).child.pid as u32)
    }
}
crate::prim! {
    /// `Child.takeStdin (cfg : @&) (child)`: keep the same process object in the child without stdin.
    pub(crate) fn take_stdin(rt, _cfg: Ref, child: Obj, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let c = child.borrow();
        let rest = Obj::ctor(0, [Obj::scalar(0), c.field(1).to_owned(), c.field(2).to_owned(), c.field(3).to_owned()], 0);
        ok(Obj::ctor(0, [c.field(0).to_owned(), rest], 0))
    }
}

/// Result of running a spawned child with instant exit notification, timeout, and cancellation.
pub enum InterruptibleOutcome {
    Exited { exit_code: u32, stdout: String, stderr: String },
    TimedOut,
    Cancelled,
    SpawnFailed,
    IoError(Obj),
    Fallback,
}

fn drain_pipe_to_end(
    fp: Arc<leap_sys::stdio::Stream>,
    cap: Option<Arc<std::sync::Mutex<SpawnCapture>>>,
) -> Result<Vec<u8>, i32> {
    let mut out = Vec::new();
    let mut chunk = Vec::with_capacity(65536);
    loop {
        chunk.clear();
        let (eof, err) = fp.read(&mut chunk, 65536);
        if let Some(ref c) = cap {
            let mut g = c.lock().unwrap_or_else(|e| e.into_inner());
            if !chunk.is_empty() {
                g.hasher.update(&chunk);
            }
            if eof {
                g.eof = true;
            } else if chunk.is_empty() {
                g.read_err = true;
            }
        }
        if !chunk.is_empty() {
            out.extend_from_slice(&chunk);
        }
        if eof {
            return Ok(out);
        }
        if chunk.is_empty() {
            return Err(err);
        }
    }
}

fn pipe_stream_and_cap(
    h_obj: Ref<'_>,
) -> Option<(Arc<leap_sys::stdio::Stream>, Option<Arc<std::sync::Mutex<SpawnCapture>>>)> {
    let h = h_obj.external::<Handle>().map(|e| e.get())?;
    match h {
        Handle::File(fp) | Handle::ObservedRead { stream: fp, .. } | Handle::HashedRead { stream: fp, .. } => {
            Some((Arc::clone(fp), None))
        }
        Handle::CapturedPipe { stream: fp, cap } => Some((Arc::clone(fp), Some(Arc::clone(cap)))),
        _ => None,
    }
}

/// Spawn `spawn_args` (whose stdio config must be `stdin=.null, stdout=.piped, stderr=.piped`) and wait
/// for exit without sleep polling, checking `timeout` and `is_cancelled`.
pub fn run_interruptible_process<H: Host>(
    rt: &mut Rt<H>,
    spawn_args: Obj,
    timeout: std::time::Duration,
    mut is_cancelled: impl FnMut(&mut Rt<H>) -> bool,
) -> crate::interp::R<InterruptibleOutcome> {
    if crate::tasks::event_callback_epoch(rt).is_some() {
        return Ok(InterruptibleOutcome::Fallback);
    }
    {
        let cfg = spawn_args.borrow().field(0);
        let modes = [0, 1, 2].map(|k| stdio(cfg.scalar_field::<u8>(0, k)));
        if modes != [leap_sys::process::Stdio::Null, leap_sys::process::Stdio::Piped, leap_sys::process::Stdio::Piped] {
            return Ok(InterruptibleOutcome::Fallback);
        }
    }
    let spawned = spawn_inner(rt, spawn_args)?;
    if spawned.borrow().obj_tag() != 0 {
        return Ok(InterruptibleOutcome::SpawnFailed);
    }
    let child_obj = spawned.borrow().field(0).to_owned();
    let child_ref = child_obj.borrow();
    let p = process(child_ref);
    let Some((out_fp, out_cap)) = pipe_stream_and_cap(child_ref.field(1)) else {
        let _ = p.child.kill(false);
        let c = p.child.clone();
        if let Ok(exit) = crate::tasks::blocking(rt, move || c.wait())? {
            let _ = reaped(rt, p, exit);
        }
        return Ok(InterruptibleOutcome::IoError(io_error(libc::EIO, None)));
    };
    let Some((err_fp, err_cap)) = pipe_stream_and_cap(child_ref.field(2)) else {
        let _ = p.child.kill(false);
        let c = p.child.clone();
        if let Ok(exit) = crate::tasks::blocking(rt, move || c.wait())? {
            let _ = reaped(rt, p, exit);
        }
        return Ok(InterruptibleOutcome::IoError(io_error(libc::EIO, None)));
    };
    let out_handle = std::thread::spawn(move || drain_pipe_to_end(out_fp, out_cap));
    let err_handle = std::thread::spawn(move || drain_pipe_to_end(err_fp, err_cap));
    let deadline = std::time::Instant::now() + timeout;
    loop {
        if is_cancelled(rt) {
            let _ = p.child.kill(false);
            let c = p.child.clone();
            if let Ok(exit) = crate::tasks::blocking(rt, move || c.wait())? {
                let _ = reaped(rt, p, exit);
            }
            return Ok(InterruptibleOutcome::Cancelled);
        }
        let now = std::time::Instant::now();
        if now >= deadline {
            let _ = p.child.kill(false);
            let c = p.child.clone();
            if let Ok(exit) = crate::tasks::blocking(rt, move || c.wait())? {
                let _ = reaped(rt, p, exit);
            }
            return Ok(InterruptibleOutcome::TimedOut);
        }
        let step = (deadline - now).min(std::time::Duration::from_millis(50));
        let c = p.child.clone();
        if let Some(exit_res) = crate::tasks::blocking(rt, move || c.wait_timeout(step))? {
            let exit = match exit_res {
                Ok(exit) => exit,
                Err(e) => return Ok(InterruptibleOutcome::IoError(io_error(e, None))),
            };
            let _ = reaped(rt, p, exit);
            let out_bytes = match out_handle.join() {
                Ok(Ok(b)) => b,
                Ok(Err(e)) => return Ok(InterruptibleOutcome::IoError(io_error(e, None))),
                Err(_) => return Ok(InterruptibleOutcome::IoError(io_error(libc::EIO, None))),
            };
            let err_bytes = match err_handle.join() {
                Ok(Ok(b)) => b,
                Ok(Err(e)) => return Ok(InterruptibleOutcome::IoError(io_error(e, None))),
                Err(_) => return Ok(InterruptibleOutcome::IoError(io_error(libc::EIO, None))),
            };
            let stdout = match String::from_utf8(out_bytes) {
                Ok(s) => s,
                Err(_) => {
                    return Ok(InterruptibleOutcome::IoError(Obj::ctor(
                        18,
                        [Obj::string("Tried to read from stream containing non UTF-8 data.")],
                        0,
                    )));
                }
            };
            let stderr = match String::from_utf8(err_bytes) {
                Ok(s) => s,
                Err(_) => {
                    return Ok(InterruptibleOutcome::IoError(Obj::ctor(
                        18,
                        [Obj::string("Tried to read from stream containing non UTF-8 data.")],
                        0,
                    )));
                }
            };
            return Ok(InterruptibleOutcome::Exited { exit_code: exit.code, stdout, stderr });
        }
    }
}

// Time and profiling.

crate::prim! {
    /// `Std.Time.Timestamp.now`: { second, nano : Int } since the epoch.
    pub(crate) fn current_time(rt, _w: Erased) -> Obj {
        super::sys::differs_between_processes(rt)?;
        observe(rt, |o| o.clock = true);
        let d = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
        let int = |x: i64| Obj::<crate::containers::Int>::of_i64(x).erase();
        ok(Obj::ctor(0, [int(d.as_secs() as i64), int(d.subsec_nanos() as i64)], 0))
    }
}
crate::prim! {
    /// `Std.Time.Database.Windows.getNextTransition`: Windows only.
    pub(crate) fn windows_next_transition(rt, _tz: Ref, _t: u64, _default: u8, _w: Erased) -> Obj {
        invalid_argument("failed to get timezone, its windows only.")
    }
}
crate::prim! {
    /// `Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt`: Windows only.
    pub(crate) fn windows_local_timezone(rt, _t: u64, _w: Erased) -> Obj {
        invalid_argument("timezone retrieval is Windows-only")
    }
}
/// `IO.Error.invalidArgument none EINVAL details`.
pub(crate) fn invalid_argument(details: &str) -> R<Obj> {
    let mut e = Obj::ctor(Kind::InvalidArgument as u8, [Obj::scalar(0), Obj::string(details)], 4);
    e.set_scalar_field(2, 0, libc::EINVAL as u32);
    fail(e)
}
/// `x` with three significant digits, as C++ streams print it with `setprecision(3)` (`%.3g`).
fn three_digits(x: f64) -> String {
    let sci = format!("{:.2e}", x);
    let (m, exp) = sci.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let trim = |s: &str| if s.contains('.') { s.trim_end_matches('0').trim_end_matches('.').to_string() } else { s.to_string() };
    if !(-4..3).contains(&exp) {
        return format!("{}e{}{:02}", trim(m), if exp < 0 { '-' } else { '+' }, exp.abs());
    }
    trim(&format!("{:.*}", (2 - exp) as usize, x))
}
crate::prim! {
    /// `timeit (msg : @&) (f : IO α)`: `f`, its time printed after `msg` on the standard error stream.
    pub(crate) fn timeit(rt, _t: Erased, msg: Ref, f: Obj, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let start = std::time::Instant::now();
        let r: Obj = rt.apply_obj(f, [Obj::scalar(0)])?;
        let d = start.elapsed().as_secs_f64();
        let line = if d < 1.0 { format!("{} {}ms", msg.str(), three_digits(d * 1000.0)) } else { format!("{} {}s", msg.str(), three_digits(d)) };
        eprintln(rt, &line)?;
        Ok(r)
    }
}
crate::prim! {
    /// `allocprof (msg : @&) (f : IO α)`: `f`, then `msg` and, as from a runtime built without allocation statistics,
    /// that there are none.
    pub(crate) fn allocprof(rt, _t: Erased, msg: Ref, f: Obj, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let r: Obj = rt.apply_obj(f, [Obj::scalar(0)])?;
        eprintln(rt, &format!("{}\nAllocation profiling data is not available, compile lean using `-D RUNTIME_STATS=ON`\n", msg.str()))?;
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_single_missing_probe_can_belong_to_mkdir() {
        let path = std::path::PathBuf::from("/example");
        let mut once = CapturedValues::default();
        once.record_stat(path.clone(), 0);
        let mut twice = once.clone();
        twice.record_stat(path.clone(), 0);
        twice.record_mkdir(path.clone());
        assert!(twice.created_after_probe.is_empty());
        let probe = once.clone();
        once.record_mkdir(path.clone());
        assert!(once.created_after_probe.contains(&path));
        assert!(once.changed_paths.contains(&path));
        let mut merged = probe.clone();
        merged.extend_from(once.clone());
        assert!(merged.created_after_probe.is_empty());
        let mut present = CapturedValues::default();
        present.record_stat(path.clone(), 2);
        present.extend_from(once.clone());
        assert!(present.created_after_probe.is_empty());
        once.extend_from(probe);
        assert!(once.created_after_probe.is_empty());
    }

    #[test]
    fn another_mutation_disqualifies_mkdir_in_either_capture_order() {
        let path = std::path::PathBuf::from("/example");
        let mut created = CapturedValues::default();
        created.record_stat(path.clone(), 0);
        created.record_mkdir(path.clone());
        let mut change = CapturedValues::default();
        change.record_change(path.clone());
        let mut merged = CapturedValues::default();
        merged.extend_from(created.clone());
        assert!(merged.created_after_probe.contains(&path));
        merged.extend_from(change.clone());
        change.extend_from(created.clone());
        created.record_change(path.clone());
        for capture in [created, merged, change] {
            assert!(capture.created_after_probe.is_empty());
            assert!(capture.changed_paths.contains(&path));
        }
    }

    #[test]
    fn children_are_reaped_without_wait_and_share_exit_status() {
        use leap_sys::process::{spawn, Stdio};
        use std::time::{Duration, Instant};
        let run = |cmd: &str| spawn(vec![c"/bin/sh".into(), c"-c".into(), CString::new(cmd).unwrap()],
            vec![], None, false, [Stdio::Null; 3]).unwrap().child;
        let child = run("exit 37");
        let deadline = Instant::now() + Duration::from_secs(10);
        while child.try_wait().is_none() {
            assert!(Instant::now() < deadline, "child exit not reported");
            std::thread::sleep(Duration::from_millis(1));
        }
        assert_eq!(leap_sys::process::try_wait(child.pid), Err(libc::ECHILD));
        let other = run("exit 42");
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    assert_eq!(other.wait().unwrap().code, 42);
                    assert_eq!(child.wait().unwrap().code, 37);
                    child.kill(true).unwrap();
                    assert_eq!(run("exit 8").wait().unwrap().code, 8);
                });
            }
        });
    }

    #[test]
    fn build_forks_preserve_parent_children_and_start_with_no_observer() {
        use leap_sys::process::{self, Stdio};
        // Run outside a concurrent test harness, as in the build worker.
        let exe = std::env::current_exe().unwrap();
        let name = "prims::io::tests::build_forks_preserve_parent_children_and_start_with_no_observer";
        if std::env::var_os("LEAP_TEST_PROCESS_FORK").is_none() {
            let status = std::process::Command::new(exe).env("LEAP_TEST_PROCESS_FORK", "1")
                .args(["--exact", name, "--test-threads=1"]).status().unwrap();
            assert!(status.success());
            return;
        }
        let run = |arg: &str| process::spawn(vec![c"/bin/sh".into(), c"-c".into(), CString::new(arg).unwrap()],
            vec![], None, false, [Stdio::Null; 3]).unwrap().child;
        let pending = run("exec /bin/sleep 30");
        for _ in 0..3 {
            assert_eq!(run("exit 7").wait().unwrap().code, 7);
            match process::fork_child_pidfd("test lane").unwrap() {
                None => {
                    let clean = !process::children_active() && matches!(pending.try_wait(), Some(Err(libc::ECHILD)));
                    let ok = clean && run("exit 9").wait().unwrap().code == 9;
                    process::exit_now(if ok { 0 } else { 1 });
                }
                Some((pid, _)) => assert!(process::wait_status(process::wait(pid).unwrap()).success()),
            }
            assert!(pending.try_wait().is_none());
        }
        pending.kill(true).unwrap();
        assert_eq!(pending.wait().unwrap().code, 137);
        // The last child has just notified its waiters. The observer may still be retiring.
        match process::fork_process().unwrap() {
            None => process::exit_now(if run("exit 11").wait().unwrap().code == 11 { 0 } else { 1 }),
            Some(pid) => assert!(process::wait_status(process::wait(pid).unwrap()).success()),
        }
    }

    #[test]
    fn session_kill_reaches_a_child_after_its_leader_exits() {
        use leap_sys::process::{spawn, Stdio};
        let group = spawn(vec![c"/bin/sh".into(), c"-c".into(), c"sleep 30 & echo ready".into()],
            vec![], None, true, [Stdio::Null, Stdio::Piped, Stdio::Null]).unwrap();
        let stdout = group.ours[1].as_ref().unwrap();
        assert_eq!(stdout.get_line().0, b"ready\n");
        assert_eq!(group.child.wait().unwrap().code, 0);
        group.child.kill(true).unwrap();
        assert!(leap_sys::process::poll_read(stdout.fileno(), 5000).unwrap());
        assert_eq!(stdout.get_line(), (Vec::new(), None));
    }

    #[test]
    fn observed_freezes_at_until_rename() {
        let mut io = Io::default();
        let target = std::path::PathBuf::from("/tmp/leap-observed-until-test.json");
        io.start_observing(Some(target.clone()));
        assert!(io.is_observing());

        io.record(|o| { o.env.insert("BEFORE".into()); });
        io.note_rename(std::path::Path::new("/tmp/other-file.json"));
        assert!(io.is_observing());
        io.record(|o| { o.env.insert("STILL_BEFORE".into()); });

        io.note_rename(std::path::Path::new("/tmp/leap-observed-until-test.json"));
        assert!(!io.is_observing());
        io.record(|o| { o.env.insert("AFTER".into()); });

        let obs = io.take_observed().expect("recorded observations");
        assert!(obs.env.contains("BEFORE"));
        assert!(obs.env.contains("STILL_BEFORE"));
        assert!(!obs.env.contains("AFTER"));
        assert!(!io.is_observing());

        // Subsequent recording starts unfrozen with no leftover `until` path.
        io.start_observing(None);
        assert!(io.is_observing());
        io.note_rename(std::path::Path::new("/tmp/leap-observed-until-test.json"));
        assert!(io.is_observing());
        io.record(|o| { o.env.insert("NEXT".into()); });
        let next = io.take_observed().expect("next observations");
        assert!(next.env.contains("NEXT"));
    }

    #[test]
    fn path_redirect_isolates_lake_config_tree() {
        let mut io = Io::default();
        io.set_path_redirect(
            vec![
                std::path::PathBuf::from("/ws/.lake/config"),
                std::path::PathBuf::from("/real-ws/.lake/config"),
            ],
            std::path::PathBuf::from("/ws/.lake/leap/config"),
        );
        assert_eq!(
            io.resolve_path(std::path::Path::new("/ws/.lake/config")),
            (std::path::PathBuf::from("/ws/.lake/leap/config"), true),
        );
        assert_eq!(
            io.resolve_path(std::path::Path::new("/ws/.lake/config/1/lakefile.olean")),
            (std::path::PathBuf::from("/ws/.lake/leap/config/1/lakefile.olean"), true),
        );
        assert_eq!(
            io.resolve_path(std::path::Path::new("/real-ws/.lake/config/0/lakefile.olean.trace")),
            (std::path::PathBuf::from("/ws/.lake/leap/config/0/lakefile.olean.trace"), true),
        );
        assert_eq!(
            io.resolve_path(std::path::Path::new("/ws/.lake/sub/../config/1/lakefile.olean")),
            (std::path::PathBuf::from("/ws/.lake/leap/config/1/lakefile.olean"), true),
        );
        // Sibling and escaped paths must never redirect.
        assert_eq!(
            io.resolve_path(std::path::Path::new("/ws/.lake/config2/1/lakefile.olean")),
            (std::path::PathBuf::from("/ws/.lake/config2/1/lakefile.olean"), false),
        );
        assert_eq!(
            io.resolve_path(std::path::Path::new("/ws/.lake/config/../build/lib.olean")),
            (std::path::PathBuf::from("/ws/.lake/config/../build/lib.olean"), false),
        );
        assert_eq!(
            io.resolve_path(std::path::Path::new("/other/.lake/config/0/lakefile.olean")),
            (std::path::PathBuf::from("/other/.lake/config/0/lakefile.olean"), false),
        );
    }

    #[test]
    fn observed_after_rename_segments_per_library_observations() {
        let mut io = Io::default();
        let meta = std::path::PathBuf::from("/tmp/leap-meta.json");
        let natives = std::path::PathBuf::from("/tmp/leap-natives.json");
        let sep = std::path::PathBuf::from("/tmp/leap-natives.json.check.sep");
        io.start_observing_with_after(Some(meta.clone()), Some(natives.clone()), Some(sep.clone()));
        assert!(io.is_observing());
        io.record(|o| { o.read.insert(std::path::PathBuf::from("/ws/lakefile.lean")); });
        // Publishing meta freezes the first bucket; compiler spawns during buildNativesLines are ignored.
        io.note_rename(&meta);
        assert!(!io.is_observing());
        io.record(|o| {
            o.spawned.push(Spawn {
                cmd: "cc".into(),
                args: vec![],
                cwd: std::path::PathBuf::from("/ws"),
                env: vec![],
                inherit_env: true,
                capture_stdout: true,
            });
        });
        // Publishing natives opens per-library buckets separated by `sep`.
        io.note_rename(&natives);
        assert!(io.is_observing());
        io.record(|o| {
            o.read.insert(std::path::PathBuf::from("/ws/c/shared.h"));
            o.read.insert(std::path::PathBuf::from("/ws/c/a.c"));
        });
        io.note_rename(&sep);
        io.record(|o| {
            o.read.insert(std::path::PathBuf::from("/ws/c/shared.h"));
            o.read.insert(std::path::PathBuf::from("/ws/c/b.c"));
        });
        io.note_rename(&sep);
        // Trailing writes after the last separator stay outside the completed segments.
        io.record(|o| { o.read.insert(std::path::PathBuf::from("/ws/trailing.json")); });
        let before = io.take_observed().expect("before observations");
        let segs = io.take_observed_after_segments();
        assert!(before.read.contains(std::path::Path::new("/ws/lakefile.lean")));
        assert!(before.spawned.is_empty());
        assert_eq!(segs.len(), 2);
        assert!(segs[0].read.contains(std::path::Path::new("/ws/c/shared.h")));
        assert!(segs[0].read.contains(std::path::Path::new("/ws/c/a.c")));
        assert!(!segs[0].read.contains(std::path::Path::new("/ws/c/b.c")));
        assert!(segs[1].read.contains(std::path::Path::new("/ws/c/shared.h")));
        assert!(segs[1].read.contains(std::path::Path::new("/ws/c/b.c")));
        assert!(!segs[1].read.contains(std::path::Path::new("/ws/c/a.c")));
    }

    #[test]
    fn redirect_target_containment_rejects_escapes_and_symlinks() {
        let base = std::env::temp_dir().join(format!("leap-io-contain-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let from = base.join("ws/.lake/config");
        let to = base.join("ws/.lake/leap/config");
        let outside = base.join("outside");
        std::fs::create_dir_all(to.join("0")).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(to.join("0/lakefile.olean.trace"), "ok").unwrap();
        std::fs::write(outside.join("secret"), "x").unwrap();
        std::os::unix::fs::symlink(outside.join("secret"), to.join("link-file")).unwrap();
        std::os::unix::fs::symlink(&outside, to.join("link-dir")).unwrap();
        std::os::unix::fs::symlink(base.join("nonexistent-outside"), to.join("dangling-dir")).unwrap();

        let mut io = Io::default();
        io.set_path_redirect(vec![from], to.clone());

        assert!(io.is_contained_in_redirect_target(&to.join("0/lakefile.olean.trace")));
        assert!(io.is_contained_in_redirect_target(&to.join("0/future.trace")));
        assert!(!io.is_contained_in_redirect_target(&to.join("../../../outside/secret")));
        assert!(!io.is_contained_in_redirect_target(&to.join("link-dir/../0/lakefile.olean.trace")));
        assert!(!io.is_contained_in_redirect_target(&to.join("link-file")));
        assert!(!io.is_contained_in_redirect_target(&to.join("link-dir/secret")));
        assert!(!io.is_contained_in_redirect_target(&to.join("dangling-dir/sub/file")));
        assert!(!io.is_contained_in_redirect_target(&outside.join("secret")));

        // A symlinked redirect target root must never be treated as contained.
        let sym_to = base.join("ws/.lake/leap/sym-config");
        std::os::unix::fs::symlink(&outside, &sym_to).unwrap();
        let mut io_sym = Io::default();
        io_sym.set_path_redirect(vec![base.join("ws/.lake/config")], sym_to.clone());
        assert!(!io_sym.is_contained_in_redirect_target(&sym_to.join("secret")));

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn post_freeze_child_env_activates_only_between_start_marker_and_after_rename() {
        let mut io = Io::default();
        let meta = std::path::PathBuf::from("/tmp/leap-post-freeze-meta.json");
        let env_start = std::path::PathBuf::from("/tmp/leap-post-freeze-natives.json.env-start");
        let natives = std::path::PathBuf::from("/tmp/leap-post-freeze-natives.json");
        let sep = std::path::PathBuf::from("/tmp/leap-post-freeze-sep");
        io.set_post_freeze_child_env(
            env_start.clone(),
            vec![
                (b"PATH".to_vec(), b"/ws/.lake/leap/bin:/usr/bin".to_vec()),
                (b"LAKE_NO_CACHE".to_vec(), b"1".to_vec()),
            ],
        );
        io.start_observing_with_after(Some(meta.clone()), Some(natives.clone()), Some(sep));

        // During workspace loading (before freeze): overrides are inactive.
        assert!(io.active_post_freeze_child_env().is_empty());

        // Freezing meta WITHOUT renaming `env_start` (e.g. all natives cached, `@STOCK` only): still inactive.
        io.note_rename(&meta);
        assert!(io.active_post_freeze_child_env().is_empty());

        // Entering `buildNativesLines` renames `env_start`: overrides activate.
        io.note_rename(&env_start);
        assert_eq!(io.active_post_freeze_child_env().len(), 2);

        // Explicit SpawnArgs.env entries override post-freeze defaults, which override inherited env.
        let merged = merge_child_env_vars(
            vec![(b"PATH".to_vec(), b"/usr/bin".to_vec()), (b"KEEP".to_vec(), b"ok".to_vec())],
            io.active_post_freeze_child_env(),
            vec![(b"LAKE_NO_CACHE".to_vec(), Some(b"0".to_vec()))],
        );
        let strs: Vec<&str> = merged.iter().map(|c| c.to_str().unwrap()).collect();
        assert!(strs.contains(&"KEEP=ok"));
        assert!(strs.contains(&"PATH=/ws/.lake/leap/bin:/usr/bin"));
        assert!(strs.contains(&"LAKE_NO_CACHE=0"));
        assert!(!strs.contains(&"LAKE_NO_CACHE=1"));

        // Once post-build `natives-check` / `@STOCK` starts (after_rename): overrides deactivate again.
        io.note_rename(&natives);
        assert!(io.active_post_freeze_child_env().is_empty());
    }

    struct NoHost;
    impl Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    #[test]
    fn rename_if_new_checks_reader_side_effect_and_observes_paths() {
        let dir = std::env::temp_dir().join(format!("leap-rename-if-new-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("src.txt");
        let dst = dir.join("dst.txt");
        std::fs::write(&src, "hello").unwrap();

        let mut rt = Rt::new(NoHost);
        let src_obj = Obj::string(src.to_str().unwrap());
        let dst_obj = Obj::string(dst.to_str().unwrap());
        let args = [src_obj.borrow().addr() as u64, dst_obj.borrow().addr() as u64, 1];

        // Reader role must trap before renaming on disk.
        let state = crate::interp::SharedRefState::new(rustc_hash::FxHashSet::default(), 0);
        rt.set_shared_refs(state.clone(), crate::interp::SharedRefRole::Reader);
        let err = (rename_if_new().imp)(&mut rt, &args)
            .err()
            .expect("reader rename_if_new must trap");
        assert!(err.0.contains("command reader performed external IO"), "unexpected trap: {}", err.0);
        assert!(src.exists() && !dst.exists());
        rt.clear_shared_refs();

        // Owner/normal execution records wrote_non_temp and changed_paths.
        rt.io.start_observing_with_values(None, None, None);
        let word = (rename_if_new().imp)(&mut rt, &args).unwrap();
        let res = <Obj as crate::typed::Plain>::decode(word).expect("EST.Out result");
        assert_eq!(res.borrow().tag(), 0);
        assert!(!src.exists() && dst.exists());
        let obs = rt.io.take_observed().expect("observed IO");
        assert!(obs.wrote_non_temp);
        assert!(obs.captured.changed_paths.contains(&absolute_path(&src)));
        assert!(obs.captured.changed_paths.contains(&absolute_path(&dst)));

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The result of `prim`, an IO action that succeeds, applied to `args` and the world.
    fn run_io(rt: &mut Rt<NoHost>, prim: crate::interp::Prim<NoHost>, args: &[u64]) -> Obj {
        let (ok, value) = try_io(rt, prim, args);
        assert!(ok, "the action failed");
        value
    }

    /// Whether `prim` applied to `args` and the world succeeds, with its result or error.
    fn try_io(rt: &mut Rt<NoHost>, prim: crate::interp::Prim<NoHost>, args: &[u64]) -> (bool, Obj) {
        let word = prim(rt, &[args, &[1]].concat()).map_err(|t| t.0).unwrap();
        let result = <Obj as crate::typed::Plain>::decode(word).unwrap();
        (result.borrow().tag() == 0, result.borrow().field(0).to_owned())
    }

    #[test]
    fn a_buffered_file_is_observed_where_it_is_read() {
        let path = std::env::temp_dir().join(format!("leap-small-read-{}", std::process::id()));
        std::fs::write(&path, "0123456789").unwrap();
        let name = Obj::string(path.to_str().unwrap());
        let abs = absolute_path(&path);
        let open = |rt: &mut Rt<NoHost>| run_io(rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]);
        let read = |rt: &mut Rt<NoHost>, h: &Obj, n: u64| { run_io(rt, read().imp, &[h.borrow().addr() as u64, n]); };

        let mut rt = Rt::new(NoHost);
        rt.io.start_observing_with_values(None, None, None);
        let h = open(&mut rt);
        read(&mut rt, &h, 1);
        let part = rt.io.take_observed().unwrap().captured;
        assert!(!part.incomplete && part.read.contains_key(&abs), "Lean's bytes come from the recorded buffer");

        rt.io.start_observing_with_values(None, None, None);
        open(&mut rt);
        std::fs::remove_file(&path).unwrap();
        assert!(!try_io(&mut rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]).0);
        std::fs::write(&path, "0123456789").unwrap();
        assert!(rt.io.take_observed().unwrap().captured.incomplete, "its absence alone does not stand for a file that opened before");

        let (start, sep) = (std::env::temp_dir().join("leap-small-read-start"), std::env::temp_dir().join("leap-small-read-sep"));
        rt.io.start_observing_with_values(Some(start.clone()), Some(start.clone()), Some(sep.clone()));
        rt.io.note_rename(&start);
        let h = open(&mut rt);
        read(&mut rt, &h, 1);
        rt.io.note_rename(&sep);
        read(&mut rt, &h, 9);
        rt.io.note_rename(&sep);
        rt.io.note_rename(&sep);
        let segments = rt.io.take_observed_after_segments();
        assert_eq!(segments.iter().map(|o| o.captured.incomplete).collect::<Vec<_>>(), [false, true, false], "the second read a buffer the first recorded");
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn a_handle_of_an_earlier_observation_leaves_a_later_one_incomplete() {
        let path = std::env::temp_dir().join(format!("leap-read-later-{}", std::process::id()));
        std::fs::write(&path, "0123456789").unwrap();
        let name = Obj::string(path.to_str().unwrap());
        let open = |rt: &mut Rt<NoHost>| run_io(rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]);
        let read = |rt: &mut Rt<NoHost>, h: &Obj| { run_io(rt, read().imp, &[h.borrow().addr() as u64, 1]); };
        let [until, after, sep] = ["until", "after", "sep"].map(|n| std::env::temp_dir().join(format!("leap-read-later-{n}")));

        let mut rt = Rt::new(NoHost);
        rt.io.start_observing_with_values(None, None, None);
        let h = open(&mut rt);
        read(&mut rt, &h);
        rt.io.start_observing_with_values(None, None, None);
        read(&mut rt, &h);
        assert!(rt.io.take_observed().unwrap().captured.incomplete, "an observation started anew");

        // One handle from between the two parts, one from a later part that is begun again.
        rt.io.start_observing_with_values(Some(until.clone()), Some(after.clone()), Some(sep.clone()));
        rt.io.note_rename(&until);
        let between = open(&mut rt);
        read(&mut rt, &between);
        rt.io.note_rename(&after);
        read(&mut rt, &between);
        rt.io.note_rename(&sep);
        let h = open(&mut rt);
        read(&mut rt, &h);
        rt.io.note_rename(&sep);
        assert_eq!(rt.io.observed_after_segments.iter().map(|o| o.captured.incomplete).collect::<Vec<_>>(), [true, false]);
        let h = open(&mut rt);
        read(&mut rt, &h);
        rt.io.note_rename(&after);
        read(&mut rt, &h);
        rt.io.note_rename(&sep);
        assert!(!rt.io.take_observed().unwrap().captured.incomplete);
        assert_eq!(rt.io.take_observed_after_segments().iter().map(|o| o.captured.incomplete).collect::<Vec<_>>(), [true]);
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn an_opened_directory_is_recorded_as_one() {
        let dir = std::env::temp_dir();
        let name = Obj::string(dir.to_str().unwrap());
        let mut rt = Rt::new(NoHost);
        rt.io.start_observing_with_values(None, None, None);
        run_io(&mut rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]);
        let observed = rt.io.take_observed().unwrap().captured;
        assert!(!observed.incomplete);
        assert!(matches!(observed.read.get(&absolute_path(&dir)), Some((_, CapturedReadContent::Kind(2)))));
    }

    #[test]
    fn a_buffered_files_bytes_go_with_its_handle() {
        let path = std::env::temp_dir().join(format!("leap-read-lifetime-{}", std::process::id()));
        std::fs::write(&path, "0123456789").unwrap();
        let name = Obj::string(path.to_str().unwrap());
        let mut rt = Rt::new(NoHost);
        rt.io.start_observing_with_values(None, None, None);
        for n in 1..=16 {
            let before = DROPPED_BUFFERS.get();
            let h = run_io(&mut rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]);
            drop(run_io(&mut rt, read().imp, &[h.borrow().addr() as u64, 1]));
            assert_eq!(DROPPED_BUFFERS.get(), before);
            drop(h);
            assert_eq!(DROPPED_BUFFERS.get(), before + 1, "the bucket holds the bytes of handle {n}");
        }
        let observed = rt.io.take_observed().unwrap().captured;
        assert!(!observed.incomplete && observed.read.contains_key(&absolute_path(&path)));
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn a_large_file_is_observed_by_the_digest_of_its_whole_read() {
        use std::os::unix::fs::FileExt;
        let path = std::env::temp_dir().join(format!("leap-large-read-{}", std::process::id()));
        let len = MAX_BUFFERED_READ as u64 + 5000;
        let file = std::fs::File::create(&path).unwrap();
        file.set_len(len).unwrap();
        file.write_all_at(b"end", len - 3).unwrap();
        let digest = |path: &std::path::Path| CapturedReadContent::Hash(blake3::hash(&std::fs::read(path).unwrap()).to_hex().to_string());
        let name = Obj::string(path.to_str().unwrap());
        let open = |rt: &mut Rt<NoHost>| run_io(rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]);
        let size = |bytes: &Obj| bytes.borrow().downcast::<crate::containers::ByteArray>().unwrap().as_slice().len() as u64;
        let read_to = |rt: &mut Rt<NoHost>, h: &Obj, end: u64| {
            let mut at = 0;
            while at < end {
                let n = size(&run_io(rt, read().imp, &[h.borrow().addr() as u64, 1 << 20]));
                if n == 0 { break; }
                at += n;
            }
            at
        };
        let observe = |act: &dyn Fn(&mut Rt<NoHost>)| {
            let mut rt = Rt::new(NoHost);
            rt.io.start_observing_with_values(None, None, None);
            act(&mut rt);
            rt.io.take_observed().unwrap().captured
        };
        let abs = absolute_path(&path);

        let whole = observe(&|rt| { let h = open(rt); assert_eq!(read_to(rt, &h, u64::MAX), len); });
        assert!(!whole.incomplete && whole.changed_paths.is_empty());
        assert!(whole.read.get(&abs).is_some_and(|(_, content)| *content == digest(&path)));

        let part = observe(&|rt| { let h = open(rt); read_to(rt, &h, len - 5000); });
        assert!(part.incomplete && part.read.is_empty());

        let unread = observe(&|rt| {
            open(rt);
            let moved = path.with_extension("moved");
            std::fs::rename(&path, &moved).unwrap();
            assert!(!try_io(rt, handle_mk().imp, &[name.borrow().addr() as u64, 0]).0);
            std::fs::rename(&moved, &path).unwrap();
        });
        assert!(unread.incomplete, "its absence alone does not stand for a file that opened before");

        let twice = observe(&|rt| {
            let h = open(rt);
            read_to(rt, &h, u64::MAX);
            run_io(rt, rewind().imp, &[h.borrow().addr() as u64]);
            read_to(rt, &h, u64::MAX);
        });
        assert!(!twice.incomplete && twice.changed_paths.is_empty() && twice.read.contains_key(&abs));

        let after_part = observe(&|rt| {
            let h = open(rt);
            read_to(rt, &h, 1 << 20);
            run_io(rt, rewind().imp, &[h.borrow().addr() as u64]);
            read_to(rt, &h, u64::MAX);
        });
        assert!(after_part.incomplete, "the bytes of the first pass have no digest");

        let changed = observe(&|rt| {
            let h = open(rt);
            read_to(rt, &h, u64::MAX);
            file.write_all_at(b"END", len - 3).unwrap();
            run_io(rt, rewind().imp, &[h.borrow().addr() as u64]);
            read_to(rt, &h, u64::MAX);
        });
        assert!(changed.changed_paths.contains(&abs));

        let grown = observe(&|rt| {
            let h = open(rt);
            read_to(rt, &h, u64::MAX);
            file.write_all_at(b"x", len).unwrap();
            assert_eq!(read_to(rt, &h, u64::MAX), 1);
        });
        file.set_len(len).unwrap();
        assert!(grown.incomplete, "a reader of the grown file sees one end, not two");

        let line = |rt: &mut Rt<NoHost>, h: &Obj| run_io(rt, get_line().imp, &[h.borrow().addr() as u64]).borrow().downcast::<crate::view::Str>().unwrap().bytes().len();
        let grown_line = observe(&|rt| {
            let h = open(rt);
            assert_eq!((line(rt, &h) as u64, { file.write_all_at(b"x", len).unwrap(); line(rt, &h) }, line(rt, &h)), (len, 1, 0));
        });
        file.set_len(len).unwrap();
        assert!(grown_line.incomplete, "a last line without its newline shows the end");

        let twice_at_the_end = observe(&|rt| { let h = open(rt); read_to(rt, &h, u64::MAX); assert_eq!(read_to(rt, &h, u64::MAX), 0); });
        assert!(!twice_at_the_end.incomplete && twice_at_the_end.read.contains_key(&abs));

        let too_long = observe(&|rt| {
            let h = open(rt);
            assert!(!try_io(rt, read().imp, &[h.borrow().addr() as u64, u64::MAX]).0);
            read_to(rt, &h, u64::MAX);
        });
        assert!(too_long.incomplete, "Lean may have caught the failure");

        let (start, sep) = (std::env::temp_dir().join("leap-large-read-start"), std::env::temp_dir().join("leap-large-read-sep"));
        let mut rt = Rt::new(NoHost);
        rt.io.start_observing_with_values(Some(start.clone()), Some(start.clone()), Some(sep.clone()));
        rt.io.note_rename(&start);
        let h = open(&mut rt);
        rt.io.note_rename(&sep);
        read_to(&mut rt, &h, u64::MAX);
        rt.io.note_rename(&sep);
        rt.io.note_rename(&sep);
        let segments = rt.io.take_observed_after_segments();
        assert_eq!(segments.iter().map(|o| o.captured.incomplete).collect::<Vec<_>>(), [true, true, false], "one opened the file, the next read it");
        std::fs::remove_file(&path).unwrap();
    }
}
