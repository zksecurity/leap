#![forbid(unsafe_code)]
//! A lane cannot rely on its log, a checkpoint or even a new directory entry to report a full disk.
//! Inherited pipes carry complete single-line diagnostics from workers to the supervisor and from there
//! to the CLI. Only the supervisor decides which warning to keep. A fatal build error takes precedence.

use std::io::{self, Read, Write};
use std::os::fd::{AsFd, AsRawFd, RawFd};
use std::path::Path;
use std::sync::{Mutex, OnceLock};

const DESTINATION: &str = "LEAP_BUILD_ERROR_FD";
const EXIT: i32 = 74;
/// Maximum message length before the trailing `'\n'`, kept within POSIX `PIPE_BUF` (4096 on Linux,
/// 512 on macOS) so concurrent writers emit each diagnostic in a single atomic pipe write.
const MAX_MESSAGE: usize = if cfg!(target_os = "macos") { 511 } else { 4095 };
pub(crate) const WARNING: &str = "warning: ";

pub(crate) struct Errors {
    read: Mutex<Option<io::PipeReader>>,
    write: Option<io::PipeWriter>,
    pending: Mutex<Vec<u8>>,
}

impl Errors {
    pub(crate) fn open() -> io::Result<Self> {
        let (read, write) = io::pipe()?;
        leap_sys::process::set_nonblocking(read.as_fd(), true)?;
        leap_sys::process::set_nonblocking(write.as_fd(), true)?;
        Ok(Self { read: Mutex::new(Some(read)), write: Some(write), pending: Mutex::new(Vec::new()) })
    }

    /// Close the write end in the parent after forking a worker so EOF is observed once the worker and its helpers exit.
    pub(crate) fn close_writer(&mut self) {
        let _ = self.write.take();
    }

    /// Close the read end in a forked worker and install the write end as this process's diagnostic sink.
    pub(crate) fn adopt_in_forked_worker(mut self) {
        let _ = self.read.lock().unwrap_or_else(|e| e.into_inner()).take();
        *inherited_writer_slot().lock().unwrap_or_else(|e| e.into_inner()) = self.write.take();
    }

    /// Spawn `cmd` with a fresh build-diagnostic pipe inherited via `LEAP_BUILD_ERROR_FD`.
    pub(crate) fn spawn_build(cmd: &mut std::process::Command) -> io::Result<(Self, std::process::Child)> {
        let mut errors = Self::open()?;
        let write = errors.write.take().expect("fresh error pipe writer");
        cmd.env(DESTINATION, write.as_raw_fd().to_string());
        let child = leap_sys::process::spawn_with_inherited_fds(cmd, &[write.as_fd()])?;
        drop(write);
        Ok((errors, child))
    }

    fn take_buffered_line(buf: &mut Vec<u8>) -> Option<String> {
        let pos = buf.iter().position(|&b| b == b'\n')?;
        let line: Vec<u8> = buf.drain(..=pos).collect();
        Some(String::from_utf8_lossy(&line[..pos]).into_owned())
    }

    fn receive(&self) -> Option<String> {
        let mut buf = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(line) = Self::take_buffered_line(&mut buf) {
            return Some(line);
        }
        let reader_guard = self.read.lock().unwrap_or_else(|e| e.into_inner());
        let Some(reader) = reader_guard.as_ref() else {
            return None;
        };
        let mut chunk = [0u8; 4096];
        loop {
            match (&*reader).read(&mut chunk) {
                Ok(0) => {
                    if !buf.is_empty() {
                        let rest = std::mem::take(&mut *buf);
                        return Some(String::from_utf8_lossy(&rest).into_owned());
                    }
                    return None;
                }
                Ok(n) => {
                    buf.extend_from_slice(&chunk[..n]);
                    if let Some(line) = Self::take_buffered_line(&mut buf) {
                        return Some(line);
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Self::take_buffered_line(&mut buf),
                Err(e) => return Some(format!("receive build error: {e}")),
            }
        }
    }

    pub(crate) fn diagnostic(&self) -> Option<String> {
        self.receive().map(|message| single_line(&message))
    }

    /// Drain all lines written to the pipe, prioritizing a fatal build error over warnings and combining an image
    /// warning with a cache warning, matching [`check`] + [`finish`].
    pub(crate) fn finish_diagnostic(&self) -> Option<String> {
        let mut image_warning: Option<String> = None;
        let mut cache_warning: Option<String> = None;
        while let Some(message) = self.receive() {
            if message.starts_with(IMAGE_PREFIX) {
                image_warning.get_or_insert(message);
            } else if message.starts_with(WARNING) {
                cache_warning.get_or_insert(message);
            } else {
                return Some(single_line(&message));
            }
        }
        match (image_warning, cache_warning) {
            (Some(image), Some(cache)) => Some(single_line(&format!("{image}. {cache}"))),
            (Some(message), None) | (None, Some(message)) => Some(single_line(&message)),
            (None, None) => None,
        }
    }
}

fn single_line(message: &str) -> String {
    message.replace(char::is_control, " ")
}

struct Supervisor {
    pid: u32,
    errors: Errors,
    parent: Mutex<Option<io::PipeWriter>>,
}

static INHERITED_WRITER: OnceLock<Mutex<Option<io::PipeWriter>>> = OnceLock::new();
static SUPERVISOR: OnceLock<Supervisor> = OnceLock::new();
static CACHE_FAILURE: OnceLock<String> = OnceLock::new();
static IMAGE_WARNING: OnceLock<String> = OnceLock::new();
const IMAGE_PREFIX: &str = "warning: cannot repair kernel image ";

fn inherited_writer_slot() -> &'static Mutex<Option<io::PipeWriter>> {
    INHERITED_WRITER.get_or_init(|| {
        let writer = (|| {
            let raw: RawFd = std::env::var(DESTINATION).ok()?.parse().ok()?;
            let owned = leap_sys::process::claim_inherited_fd(raw).ok()?;
            let _ = leap_sys::process::set_nonblocking(owned.as_fd(), true);
            Some(io::PipeWriter::from(owned))
        })();
        Mutex::new(writer)
    })
}

pub(super) fn supervise() -> io::Result<()> {
    let parent = inherited_writer_slot().lock().unwrap_or_else(|e| e.into_inner()).take();
    // Remove `LEAP_BUILD_ERROR_FD` from the process environment so user children never inherit a
    // stale descriptor number; forked lanes use `SUPERVISOR` in memory, and Leap helpers receive
    // the supervisor's pipe explicitly on their `Command` via `error_write_fd` / `spawn_inheriting_error_fd`.
    leap_sys::process::remove_env_var(DESTINATION);
    let errors = Errors::open()?;
    SUPERVISOR
        .set(Supervisor { pid: std::process::id(), errors, parent: Mutex::new(parent) })
        .ok()
        .expect("one build supervisor");
    Ok(())
}

/// Close supervisor-only diagnostic descriptors (the supervisor's pipe read end and the outer CLI's
/// pipe write end) in a forked lane so project code running in the lane can only write to the
/// lane-to-supervisor pipe.
pub(super) fn after_fork_in_lane() {
    if let Some(s) = SUPERVISOR.get() && s.pid != std::process::id() {
        let _ = s.errors.read.lock().unwrap_or_else(|e| e.into_inner()).take();
        let _ = s.parent.lock().unwrap_or_else(|e| e.into_inner()).take();
    }
    if let Some(slot) = INHERITED_WRITER.get() {
        let _ = slot.lock().unwrap_or_else(|e| e.into_inner()).take();
    }
}

fn supervisor() -> Option<&'static Supervisor> {
    SUPERVISOR.get().filter(|s| s.pid == std::process::id())
}

fn send_to_reporting_writer(message: &str) -> bool {
    match SUPERVISOR.get() {
        Some(s) if s.pid == std::process::id() => {
            s.parent.lock().unwrap_or_else(|e| e.into_inner()).as_ref().is_some_and(|w| send(w, message).is_ok())
        }
        Some(s) => s.errors.write.as_ref().is_some_and(|w| send(w, message).is_ok()),
        None => inherited_writer_slot()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .is_some_and(|w| send(w, message).is_ok()),
    }
}

fn has_reporting_writer() -> bool {
    match SUPERVISOR.get() {
        Some(s) if s.pid == std::process::id() => s.parent.lock().unwrap_or_else(|e| e.into_inner()).is_some(),
        Some(s) => s.errors.write.is_some(),
        None => inherited_writer_slot().lock().unwrap_or_else(|e| e.into_inner()).is_some(),
    }
}

/// The diagnostic pipe write descriptor that helper child processes (`kernel-worker`, `native-env`)
/// spawned by this build process should inherit via `LEAP_BUILD_ERROR_FD`.
pub(crate) fn error_write_fd() -> Option<io::PipeWriter> {
    match SUPERVISOR.get() {
        Some(s) => s.errors.write.as_ref().and_then(|w| w.try_clone().ok()),
        None => inherited_writer_slot()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .and_then(|w| w.try_clone().ok()),
    }
}

/// Spawn a Leap helper command (`native-env`, etc.), passing the active build diagnostic pipe if one exists.
pub(crate) fn spawn_inheriting_error_fd(cmd: &mut std::process::Command) -> io::Result<std::process::Child> {
    if let Some(w) = error_write_fd() {
        cmd.env(DESTINATION, w.as_raw_fd().to_string());
        let child = leap_sys::process::spawn_with_inherited_fds(cmd, &[w.as_fd()]);
        drop(w);
        child
    } else {
        cmd.env_remove(DESTINATION);
        cmd.spawn()
    }
}

pub(super) fn error_fd() -> RawFd {
    supervisor()
        .expect("the supervisor of the lanes")
        .errors
        .read
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .expect("supervisor error pipe reader")
        .as_raw_fd()
}

pub(super) fn check() {
    if let Some(s) = supervisor() {
        while let Some(message) = s.errors.receive() {
            if message.starts_with(IMAGE_PREFIX) {
                let _ = IMAGE_WARNING.set(message);
            } else if message.starts_with(WARNING) {
                let _ = CACHE_FAILURE.set(message);
            } else {
                stop_to_parent(s, &message);
            }
        }
    }
}

pub(super) fn finish() {
    check();
    if let Some(s) = supervisor() {
        match (IMAGE_WARNING.get(), CACHE_FAILURE.get()) {
            (Some(image), Some(cache)) => report_to_parent(s, &format!("{image}. {cache}")),
            (Some(message), None) | (None, Some(message)) => report_to_parent(s, message),
            (None, None) => {}
        }
    }
}

/// A refused image does not prevent other cache writes.
pub(super) fn image_warning(path: &Path, error: impl std::fmt::Display) {
    let message = format!("{IMAGE_PREFIX}{} ({error}). Future builds may replay dependencies", path.display());
    if supervisor().is_some() {
        let _ = IMAGE_WARNING.set(message);
    } else {
        report_current(&message);
    }
}

fn send(writer: &io::PipeWriter, message: &str) -> io::Result<()> {
    let clean = single_line(message);
    let truncated = &clean[..clean.floor_char_boundary(MAX_MESSAGE)];
    let mut frame = Vec::with_capacity(truncated.len() + 1);
    frame.extend_from_slice(truncated.as_bytes());
    frame.push(b'\n');
    (&*writer).write_all(&frame)
}

fn write_stderr_fallback(message: &str) {
    let prefix = if message.starts_with(WARNING) { "" } else { "error: " };
    let _ = writeln!(io::stderr(), "{prefix}{}", single_line(message));
}

fn report_to_parent(s: &Supervisor, message: &str) {
    if !s.parent.lock().unwrap_or_else(|e| e.into_inner()).as_ref().is_some_and(|w| send(w, message).is_ok()) {
        write_stderr_fallback(message);
    }
}

fn report_current(message: &str) {
    if !send_to_reporting_writer(message) {
        write_stderr_fallback(message);
    }
}

fn stop_to_parent(s: &Supervisor, message: &str) -> ! {
    report_to_parent(s, message);
    // Children have a parent-death signal. Do not recover, synthesize failed modules or write any more output.
    leap_sys::process::exit_now(EXIT)
}

fn stop_stderr(message: &str) -> ! {
    write_stderr_fallback(message);
    leap_sys::process::exit_now(EXIT)
}

pub(crate) fn fatal_message(message: &str) -> ! {
    fail_if_supervised(message);
    stop_stderr(message)
}

pub(crate) fn fatal(what: impl std::fmt::Display, error: io::Error) -> ! {
    fatal_message(&format!("{what}: {error}"))
}

/// Make `dir`, a folder leap keeps files of its own in. One that cannot be made stops the process with an error that
/// says what to do ([`cache_folder_message`]).
pub(crate) fn create_cache_dir(dir: &Path) {
    std::fs::create_dir_all(dir).unwrap_or_else(|e| cache_folder_error(dir, e));
}

/// [`create_cache_dir`], for a folder that files are written in next: one that cannot be written stops the process too.
pub(crate) fn create_writable_cache_dir(dir: &Path) {
    match crate::elab::lean_meta::writable(dir) {
        Ok(true) => {}
        Ok(false) => cache_folder_error(dir, io::ErrorKind::PermissionDenied.into()),
        Err(e) => cache_folder_error(dir, e),
    }
}

/// Make the folders a native compilation into `lib` writes in, with the native cache `native`, and check that they can
/// be written, before it starts ([`cache_folder_error`]).
pub(crate) fn prepare_native_folders(native: &Path, lib: &Path) {
    let [objects, work] = lean_native::folders(native);
    for dir in [lib.parent().expect("a library's folder"), &objects, &work] {
        create_writable_cache_dir(dir);
    }
}

pub(crate) fn cache_folder_error(dir: &Path, error: io::Error) -> ! {
    let message = cache_folder_message(dir, &error, &crate::elab::lean_meta::cache_dir());
    fail_if_supervised(&message);
    stop_stderr(&message)
}

/// Why `dir` cannot be used, and what to do about what stands in the way: `dir` itself, or the nearest thing above it
/// that exists, a broken link among them. Removing it is advised only in leap's own cache `cache`, which leap makes
/// again: above that, or beside leap's binary, it can hold anything.
pub(crate) fn cache_folder_message(dir: &Path, error: &io::Error, cache: &Path) -> String {
    let at = dir.ancestors().find(|p| p.symlink_metadata().is_ok()).unwrap_or(dir);
    let remove = if at.starts_with(cache) { ", or remove it: leap makes it again when it needs it" } else { "" };
    format!("cannot use leap's folder {}: {error}. Make {} a folder your user can read and write{remove}", dir.display(), at.display())
}

/// Whether a child leap process ended with `status` after it reported why, as [`fatal`] and [`cache_folder_error`] do.
/// Its error is this process's: it ends here too, without another.
pub(crate) fn end_with_reported(status: std::process::ExitStatus) {
    if status.code() == Some(EXIT) {
        check();
        leap_sys::process::exit_now(EXIT);
    }
}

/// Abort a supervised build with a single diagnostic. An editor handles the error in its own session.
pub(crate) fn fail_if_supervised(message: &str) {
    if let Some(s) = supervisor() {
        check();
        stop_to_parent(s, message);
    }
    if has_reporting_writer() {
        report_current(message);
        leap_sys::process::exit_now(EXIT);
    }
}

/// Preserve bad readings on the unit that used them, including the shared startup
/// and zygote work that runs outside any module's own counters.
pub(super) fn trace_line(mut unit: serde_json::Value) -> String {
    if !crate::instr::counters_sound() { unit["countersSound"] = serde_json::json!(false); }
    format!("{unit}\n")
}

pub(super) fn write(path: impl AsRef<Path>, data: impl AsRef<[u8]>) {
    let path = path.as_ref();
    std::fs::write(path, data).required("write", || path.to_owned());
}

pub(super) fn create_dir_all(path: impl AsRef<Path>) {
    let path = path.as_ref();
    std::fs::create_dir_all(path).required("create", || path.to_owned());
}

pub(super) trait Required<T> {
    fn required(self, what: &str, path: impl FnOnce() -> std::path::PathBuf) -> T;
}

impl<T> Required<T> for io::Result<T> {
    fn required(self, what: &str, path: impl FnOnce() -> std::path::PathBuf) -> T {
        self.unwrap_or_else(|e| fatal(format_args!("{what} {}", path().display()), e))
    }
}

/// A forked lane inherits the supervisor's decision. A failure in a lane or an image writer also tells the
/// supervisor, so it stops scheduling optional writes without changing which modules need to be built.
pub(crate) fn skip_cache_writes() -> bool { CACHE_FAILURE.get().is_some() }

/// Any failure to produce an optional cache entry, including loss of its writer, disables further writes.
pub(crate) fn cache_failure(path: &Path, error: impl std::fmt::Display) {
    let message = format!("{WARNING}write cache {}: {error}. Skipping further cache writes", path.display());
    if CACHE_FAILURE.set(message).is_ok() && supervisor().is_none() {
        report_current(CACHE_FAILURE.get().unwrap());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_leaps_own_cache_is_named_for_removal() {
        let home = std::env::temp_dir().join(format!("leap-folder-message-{}", std::process::id()));
        let cache = home.join(".cache/leap");
        let dir = cache.join("native/toolchain");
        std::fs::create_dir_all(&home).unwrap();
        let message = || cache_folder_message(&dir, &io::ErrorKind::PermissionDenied.into(), &cache);
        let ends = |at: &Path, advice: &str| {
            let text = message();
            assert!(text.ends_with(&format!("Make {} a folder your user can read and write{advice}", at.display())), "{text}");
        };
        ends(&home, "");
        std::fs::create_dir(home.join(".cache")).unwrap();
        ends(&home.join(".cache"), "");
        std::fs::create_dir(&cache).unwrap();
        ends(&cache, ", or remove it: leap makes it again when it needs it");
        std::os::unix::fs::symlink(home.join("missing"), cache.join("native")).unwrap();
        ends(&cache.join("native"), ", or remove it: leap makes it again when it needs it");
        std::fs::remove_dir_all(&home).unwrap();
    }

    #[test]
    fn startup_preserves_bad_counters_across_a_lane_reset() {
        crate::instr::invalidate();
        let startup = trace_line(serde_json::json!({"unit": "startup", "instructions": 0}));
        crate::instr::after_fork();
        assert!(crate::instr::counters_sound());
        let unit: serde_json::Value = serde_json::from_str(&startup).unwrap();
        assert_eq!(unit["countersSound"], false);
    }

    #[test]
    fn diagnostic_is_one_line_and_bounded_to_pipe_buf() {
        let errors = Errors::open().unwrap();
        let w = errors.write.as_ref().unwrap();
        send(w, "write a\n\x1b[2J: disk full").unwrap();
        let long = "x".repeat(MAX_MESSAGE + 128);
        send(w, &long).unwrap();
        assert_eq!(errors.diagnostic().as_deref(), Some("write a  [2J: disk full"));
        let second = errors.diagnostic().unwrap();
        assert_eq!(second.len(), MAX_MESSAGE);
        assert!(second.bytes().all(|b| b == b'x'));
        assert_eq!(errors.diagnostic(), None);
    }
}
