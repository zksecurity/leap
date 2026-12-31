//! Kept startup initializer images (`initialized-<hash>.bin`), cached beside each startup set's
//! `ir-functions.bin` directory.
//!
//! Cold start runs every startup initializer once in exact source order through
//! [`Rt::run_inits_recording`], producing a self-contained two-segment image (immutable data segment
//! in `IMMUTABLE_RANGES` + private writable `IO.Ref` cells segment) and a list of deferred
//! `Observe`-only initializers. Warm starts map that image at its fixed base address and re-run only
//! the deferred initializers under the same watch; if any deferred initializer attempts an action or
//! touches an older shared cell or unforced thunk, the process re-execs with `LEAP_NO_KEPT_INITS=1`.
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::core::Core;
use lean_rt::interp::{KeptInstallError, Rt};
use std::path::{Path, PathBuf};

/// Fixed virtual base for kept-initializer images, disjoint from module images, region packs, and
/// kernel snapshots. `map_kept` verifies the exact mapping address and falls back cleanly if occupied.
const BASE: usize = 0x4c00_0000_0000;

/// Environment variable disabling kept-initializer loading and recording (also set on warm-fallback re-exec).
pub(super) const NO_KEPT_INITS_ENV: &str = "LEAP_NO_KEPT_INITS";

pub(super) struct Kept {
    /// Search directories (first is writable in this user's cache; rest are read-only bundled/shared dirs).
    dirs: Vec<PathBuf>,
    file: String,
}

impl Kept {
    /// Resolve the kept-initializer image location for this fresh startup run, or `None` when kept
    /// initializers do not apply (isolated cache, program init order, restricted scope, precompiled
    /// startup plugins, or `LEAP_NO_KEPT_INITS`).
    pub(super) fn of<C: Core>(
        rt: &Rt<MetaHost<C>>,
        runs: &[bool],
        has_precompiled_in_runs: bool,
    ) -> Option<Self> {
        if std::env::var_os(NO_KEPT_INITS_ENV).is_some()
            || super::cache_base_dir().is_some()
            || has_precompiled_in_runs
        {
            return None;
        }
        let im = &rt.host.im;
        let (reg_path, reg_key) = im.registration_cache.as_ref()?;
        let own = reg_path.parent()?;
        let set = own.file_name()?;
        let dir_key = rt.directory_key()?;

        let active = lean_rt::patches::active();
        let mut h = blake3::Hasher::new();
        h.update(b"LEAPKI-v1\0");
        h.update(env!("LEAP_BUILD_ID").as_bytes()).update(b"\0");
        h.update(active.version.as_bytes()).update(b"\0");
        h.update(active.githash.as_bytes()).update(b"\0");
        h.update(dir_key.as_bytes());
        h.update(reg_key.as_bytes());
        h.update(&(leap_sys::mmap::page_size() as u64).to_le_bytes());
        h.update(&(BASE as u64).to_le_bytes());
        h.update(&(runs.len() as u64).to_le_bytes());
        for &run in runs {
            h.update(&[u8::from(run)]);
        }
        let file = format!("initialized-{}.bin", &h.finalize().to_hex()[..32]);

        let mut dirs = vec![own.to_owned()];
        dirs.extend(
            im.startup_search_dirs
                .iter()
                .map(|root| root.join(set))
                .filter(|dir| dir != own),
        );
        Some(Self { dirs, file })
    }

    /// Try to map and install the kept initializer image and run its deferred initializers.
    /// Returns `Some(deferred_count)` on warm hit, or `None` if no valid image exists (caller runs cold).
    /// On [`KeptInstallError::WarmFallback`], re-execs the current process with `LEAP_NO_KEPT_INITS=1`
    /// so no partial warm state can escape.
    pub(super) fn try_install<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> Option<usize> {
        let log = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let (dir_idx, path, file) = self.dirs.iter().enumerate().find_map(|(i, dir)| {
            let p = dir.join(&self.file);
            std::fs::File::open(&p).ok().map(|f| (i, p, f))
        })?;
        let region = match lean_rt::region::map_kept(&file) {
            Ok(Some(r)) => r,
            Ok(None) => {
                if log {
                    eprintln!("  meta.kept_inits: ignored {} (invalid or address busy)", self.file);
                }
                return None;
            }
            Err(e) => {
                if log {
                    eprintln!("  meta.kept_inits: map {} failed: {e}", self.file);
                }
                return None;
            }
        };
        match rt.install_kept_initialized(region) {
            Ok(n_deferred) => {
                if log {
                    eprintln!("  meta.kept_inits: warm hit ({n_deferred} deferred)");
                }
                Some(n_deferred)
            }
            Err(KeptInstallError::Mismatch(reason)) => {
                if log {
                    eprintln!("  meta.kept_inits: mismatch ({reason}), falling back to cold");
                }
                if dir_idx == 0 {
                    let _ = std::fs::remove_file(&path);
                }
                None
            }
            Err(KeptInstallError::WarmFallback(reason)) => {
                if log {
                    eprintln!("  meta.kept_inits: warm fallback ({reason}), re-execing cold");
                }
                reexec_without_kept_inits(&reason)
            }
        }
    }

    /// Run initializers cold while recording a kept image and atomically persist it into `self.dirs[0]`.
    pub(super) fn run_and_save<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> Vec<String> {
        let log = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let res = rt.run_inits_recording(BASE);
        match res.image {
            Some(img) => {
                let path = self.dirs[0].join(&self.file);
                let tmp = path.with_extension(format!("{}.tmp", leap_sys::fs::unique_name()));
                match std::fs::write(&tmp, &img.bytes).and_then(|()| std::fs::rename(&tmp, &path)) {
                    Ok(()) => {
                        prune_old_images(&self.dirs[0], &self.file);
                        if log {
                            eprintln!(
                                "  meta.kept_inits: saved {} ({} KiB, {} obj + {} scalar kept, {} deferred)",
                                self.file,
                                img.bytes.len() / 1024,
                                img.kept_obj_consts,
                                img.kept_scalar_consts,
                                img.deferred.len(),
                            );
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        let _ = std::fs::remove_file(&tmp);
                    }
                    Err(e) => {
                        let _ = std::fs::remove_file(&tmp);
                        crate::build::output::cache_failure(&path, e);
                    }
                }
            }
            None => {
                if log && let Some(reason) = &res.abort_reason {
                    eprintln!("  meta.kept_inits: not saved ({reason})");
                }
            }
        }
        res.failed
    }
}

/// Remove older `initialized-*.bin` files from previous builds in the same startup directory.
fn prune_old_images(dir: &Path, keep: &str) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(s) = name.to_str() else { continue };
        if s != keep && s.starts_with("initialized-") && s.ends_with(".bin") {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

#[cfg(not(test))]
fn reexec_without_kept_inits(reason: &str) -> ! {
    use std::os::unix::process::CommandExt as _;
    let exe = leap_sys::process::current_exe()
        .unwrap_or_else(|e| panic!("kept initializers warm fallback ({reason}): current_exe failed: {e}"));
    let mut argv = std::env::args_os();
    let mut cmd = std::process::Command::new(exe);
    if let Some(arg0) = argv.next() {
        cmd.arg0(arg0);
    }
    let err = cmd
        .args(argv)
        .env(NO_KEPT_INITS_ENV, "1")
        .exec();
    panic!("kept initializers warm fallback ({reason}): exec failed: {err}");
}

#[cfg(test)]
fn reexec_without_kept_inits(reason: &str) -> ! {
    panic!("kept initializers warm fallback in unit test process: {reason}");
}
