//! Lean 4.35 Language Server Protocol implementation.
//!
//! Architecture:
//! - Watchdog (`watchdog.rs`): owns client stdio JSON-RPC framing, `initialize`/`initialized`,
//!   per-file `leap-elab lsp-worker` process supervision, request routing, and clean shutdown.
//! - Worker (`worker.rs`): per-file process owning a `FileMap`, incremental elaboration session
//!   (`build::lsp_env::LspSession`), per-command snapshots, diagnostics, and `$/lean/fileProgress`.
//! - Template (`template.rs`): per-dependency-set process that loads the set once and forks each file's worker.
#![forbid(unsafe_code)]
pub mod file_map;
pub mod import_completion;
pub mod jsonrpc;
pub mod protocol;
pub mod refs;
pub mod template;
pub mod watchdog;
pub mod worker;

use std::fs::File;
use std::io::{self, BufWriter};
use std::sync::atomic::{AtomicI64, Ordering};

/// Which passes of the worker over its document a newer version, or the end, has cancelled. A cancellation names the versions
/// it is for, so one that comes late, when the next pass runs already, doesn't stop that.
struct Cancellation {
    /// The version whose pass runs, or ran last.
    pass: AtomicI64,
    /// Passes of versions before this one are cancelled.
    before: AtomicI64,
}

impl Cancellation {
    /// Before the first pass only the end cancels.
    const fn new() -> Self {
        Self { pass: AtomicI64::new(i64::MAX - 1), before: AtomicI64::new(i64::MIN) }
    }

    fn start_pass(&self, version: i64) { self.pass.store(version, Ordering::Release); }

    fn cancel_before(&self, version: i64) { self.before.fetch_max(version, Ordering::Release); }

    #[inline]
    fn is_cancelled(&self) -> bool { self.before.load(Ordering::Relaxed) > self.pass.load(Ordering::Relaxed) }
}

static CANCELLATION: Cancellation = Cancellation::new();

/// A pass over `version` begins.
pub(crate) fn start_pass(version: i64) { CANCELLATION.start_pass(version) }

/// Cancel the pass that runs if its version is before `version`, and those to come.
pub(crate) fn cancel_before(version: i64) { CANCELLATION.cancel_before(version) }

/// The worker ends: nothing it does is needed any more.
pub(crate) fn cancel_all() { CANCELLATION.cancel_before(i64::MAX) }

/// Fast check polled by `Meta::over_heartbeats()` to abort stale elaborations immediately.
#[inline]
pub(crate) fn is_cancelled() -> bool { CANCELLATION.is_cancelled() }

/// Detach the JSON-RPC protocol stream from fd 1 (`stdout`) and redirect fd 1 -> fd 2 (`stderr`),
/// setting `FD_CLOEXEC` on the protocol handle so neither stray stdout writes nor child processes
/// can corrupt or hold open the LSP wire stream.
pub(crate) fn take_protocol_stdout() -> io::Result<BufWriter<File>> {
    use std::os::fd::AsFd;
    let dup = std::io::stdout().as_fd().try_clone_to_owned()?;
    let _ = leap_sys::process::dup2(2, 1);
    Ok(BufWriter::new(File::from(dup)))
}

/// Entry point for `lean --server`, `lake serve`, and `leap serve`.
pub fn serve(args: &[String], lake_mode: bool) -> i32 {
    watchdog::run(args, lake_mode)
}

/// Entry point for `leap-elab lsp-worker` and `lean --worker`.
pub fn worker(args: &[String]) -> i32 {
    worker::run(args)
}

#[cfg(test)]
mod tests {
    use super::Cancellation;

    /// The reader can be held up between the edit it passes on and its cancellation. The pass over that edit goes on.
    #[test]
    fn a_late_cancellation_spares_the_pass_over_the_edit_it_came_with() {
        let c = Cancellation::new();
        assert!(!c.is_cancelled(), "before the first pass");
        c.start_pass(1);
        assert!(!c.is_cancelled());
        c.cancel_before(2);
        assert!(c.is_cancelled());
        c.start_pass(3);
        c.cancel_before(3);
        c.cancel_before(2);
        assert!(!c.is_cancelled(), "a cancellation of versions before 3 stopped 3");
        c.cancel_before(4);
        assert!(c.is_cancelled());
        c.start_pass(4);
        assert!(!c.is_cancelled());
        c.cancel_before(i64::MAX);
        assert!(c.is_cancelled());
        c.start_pass(5);
        assert!(c.is_cancelled(), "the worker's end is for every pass");
    }
}
