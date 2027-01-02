//! Kept startup initializer images (`initialized-<hash>.bin`), cached beside each startup set's
//! `ir-functions.bin` directory.
//!
//! Cold start runs every startup initializer once in exact source order through
//! [`Rt::run_inits_recording`], producing a self-contained two-segment image (immutable data segment
//! in `IMMUTABLE_RANGES` + private writable `IO.Ref` cells segment) and a list of deferred
//! `Observe`-only initializers. Warm starts map that image at its fixed base address and re-run only
//! the deferred initializers under the same watch; if any deferred initializer attempts an action or
//! touches an older shared cell or unforced thunk, the watch traps before executing it, removes the
//! image if writable, and the caller drops the warm runtime (unmapping the image) and rebuilds cold
//! in-process.
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::core::Core;
use lean_rt::interp::{KeptInstallError, Rt};
use std::path::{Path, PathBuf};

/// Fixed virtual base for kept-initializer images, disjoint from module images, region packs, and
/// kernel snapshots. `map_kept` verifies the exact mapping address and falls back cleanly if occupied.
const BASE: usize = 0x4c00_0000_0000;

/// Maximum number of `initialized-*.bin` variants retained per startup set directory (LRU by mtime),
/// so alternating `runs` masks (such as `leap lean` and `leap serve` LSP over the same startup set)
/// stay resident together instead of evicting each other.
const MAX_KEPT_IMAGES: usize = 4;

/// Environment variable disabling kept-initializer loading and recording.
pub(super) const NO_KEPT_INITS_ENV: &str = "LEAP_NO_KEPT_INITS";

pub(super) enum TryInstall {
    Hit(usize),
    Miss,
    WarmFallback(String),
}

pub(super) struct Kept {
    /// Trusted search directories (immutable home cache and bundled/shared startup dirs).
    read_dirs: Vec<PathBuf>,
    /// Writable directory for saving new kept images (`None` under isolated `LEAP_RUN_CACHE_DIR` runs,
    /// matching `slots_cache`'s trust model so untrusted run caches are never trusted or written).
    write_dir: Option<PathBuf>,
    file: String,
}

impl Kept {
    /// Resolve the kept-initializer image location for this fresh startup run, or `None` when kept
    /// initializers do not apply (program init order, precompiled startup plugins, or
    /// `LEAP_NO_KEPT_INITS`).
    pub(super) fn of<C: Core>(
        rt: &Rt<MetaHost<C>>,
        runs: &[bool],
        has_precompiled_in_runs: bool,
    ) -> Option<Self> {
        if std::env::var_os(NO_KEPT_INITS_ENV).is_some() || has_precompiled_in_runs {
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

        let (read_dirs, write_dir) = kept_read_write_dirs(
            super::cache_base_dir().as_deref(),
            own,
            set,
            &crate::build::cache::bundled_startup_roots(),
        );
        Some(Self { read_dirs, write_dir, file })
    }

    /// Try to map and install the kept initializer image and run its deferred initializers.
    /// Returns [`TryInstall::Hit`] on warm hit, [`TryInstall::Miss`] if no valid image exists
    /// (caller runs cold), or [`TryInstall::WarmFallback`] if a deferred initializer trapped before
    /// an uncommutable op (caller must drop `rt` and rebuild cold in-process).
    pub(super) fn try_install<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> TryInstall {
        let log = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let Some((dir, path, file)) = self.read_dirs.iter().find_map(|dir| {
            let p = dir.join(&self.file);
            std::fs::File::open(&p).ok().map(|f| (dir, p, f))
        }) else {
            return TryInstall::Miss;
        };
        let is_writable = self.write_dir.as_deref() == Some(dir.as_path());
        let region = match lean_rt::region::map_kept(&file) {
            Ok(Some(r)) => r,
            Ok(None) => {
                if log {
                    eprintln!("  meta.kept_inits: ignored {} (invalid or address busy)", self.file);
                }
                return TryInstall::Miss;
            }
            Err(e) => {
                if log {
                    eprintln!("  meta.kept_inits: map {} failed: {e}", self.file);
                }
                return TryInstall::Miss;
            }
        };
        match rt.install_kept_initialized(region) {
            Ok(n_deferred) => {
                if is_writable {
                    let _ = file.set_modified(std::time::SystemTime::now());
                }
                if log {
                    eprintln!("  meta.kept_inits: warm hit ({n_deferred} deferred)");
                }
                TryInstall::Hit(n_deferred)
            }
            Err(KeptInstallError::Mismatch(reason)) => {
                if log {
                    eprintln!("  meta.kept_inits: mismatch ({reason}), falling back to cold");
                }
                if is_writable {
                    let _ = std::fs::remove_file(&path);
                }
                TryInstall::Miss
            }
            Err(KeptInstallError::WarmFallback(reason)) => {
                if is_writable {
                    let _ = std::fs::remove_file(&path);
                }
                if log {
                    eprintln!("  meta.kept_inits: warm fallback ({reason}), rebuilding cold");
                }
                TryInstall::WarmFallback(reason)
            }
        }
    }

    /// Run initializers cold, recording and atomically persisting a kept image into `self.write_dir`
    /// when writable.
    pub(super) fn run_and_save<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> Vec<String> {
        let Some(write_dir) = self.write_dir.as_deref() else {
            return rt.run_inits();
        };
        let log = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let res = rt.run_inits_recording(BASE);
        match res.image {
            Some(img) => {
                let path = write_dir.join(&self.file);
                let tmp = path.with_extension(format!("{}.tmp", leap_sys::fs::unique_name()));
                match std::fs::write(&tmp, &img.bytes).and_then(|()| std::fs::rename(&tmp, &path)) {
                    Ok(()) => {
                        prune_old_images(write_dir, &self.file);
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

/// Compute trusted `(read_dirs, write_dir)` for a kept-initializer image: in an isolated run
/// (`cache_base.is_some()`), read only from the immutable home cache and bundled startup roots and
/// never read or write the project-writable run cache.
fn kept_read_write_dirs(
    cache_base: Option<&Path>,
    own: &Path,
    set: &std::ffi::OsStr,
    bundled_roots: &[PathBuf],
) -> (Vec<PathBuf>, Option<PathBuf>) {
    let (mut read_dirs, write_dir) = if let Some(base) = cache_base {
        (vec![base.join("startup").join(set)], None)
    } else {
        (vec![own.to_owned()], Some(own.to_owned()))
    };
    for root in bundled_roots {
        let dir = root.join(set);
        if !read_dirs.contains(&dir) {
            read_dirs.push(dir);
        }
    }
    (read_dirs, write_dir)
}

/// Retain `keep` plus up to `MAX_KEPT_IMAGES - 1` most-recently-used `initialized-*.bin` variants in `dir`.
fn prune_old_images(dir: &Path, keep: &str) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let mut others: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(s) = name.to_str() else { continue };
        if s != keep && s.starts_with("initialized-") && s.ends_with(".bin") {
            let mtime = entry
                .metadata()
                .ok()
                .and_then(|m| m.modified().ok())
                .unwrap_or(std::time::UNIX_EPOCH);
            others.push((mtime, entry.path()));
        }
    }
    let budget = MAX_KEPT_IMAGES.saturating_sub(1);
    if others.len() <= budget {
        return;
    }
    others.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, path) in others.into_iter().skip(budget) {
        let _ = std::fs::remove_file(path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lean_meta::{load_images_with_names, load_rt, runtime_search_path};

    #[test]
    fn kept_read_write_dirs_excludes_run_cache_in_isolated_runs() {
        let home = PathBuf::from("/tmp/home/.cache/leap");
        let run_own = PathBuf::from("/tmp/ws/.lake/leap/run-cache/startup/abc123");
        let bundled = vec![PathBuf::from("/tmp/dist/programs/startup")];
        let set = std::ffi::OsStr::new("abc123");

        let (ro_read, ro_write) = kept_read_write_dirs(Some(&home), &run_own, set, &bundled);
        assert_eq!(ro_read, vec![home.join("startup/abc123"), PathBuf::from("/tmp/dist/programs/startup/abc123")]);
        assert!(!ro_read.contains(&run_own));
        assert!(ro_write.is_none());

        let (rw_read, rw_write) = kept_read_write_dirs(None, &home.join("startup/abc123"), set, &bundled);
        assert_eq!(rw_read, vec![home.join("startup/abc123"), PathBuf::from("/tmp/dist/programs/startup/abc123")]);
        assert_eq!(rw_write, Some(home.join("startup/abc123")));
    }

    #[test]
    fn prune_old_images_retains_lru_variants_and_keep() {
        let dir = crate::cli::TempDir::new("leap-kept-prune");
        let now = std::time::SystemTime::now();
        let mk = |name: &str, age_secs: u64| {
            let p = dir.path().join(name);
            std::fs::write(&p, b"x").unwrap();
            let f = std::fs::File::options().write(true).open(&p).unwrap();
            let _ = f.set_modified(now - std::time::Duration::from_secs(age_secs));
            p
        };
        let keep = mk("initialized-keep.bin", 500);
        let r1 = mk("initialized-r1.bin", 10);
        let r2 = mk("initialized-r2.bin", 20);
        let r3 = mk("initialized-r3.bin", 30);
        let old1 = mk("initialized-old1.bin", 100);
        let old2 = mk("initialized-old2.bin", 200);
        prune_old_images(dir.path(), "initialized-keep.bin");
        assert!(keep.exists());
        assert!(r1.exists());
        assert!(r2.exists());
        assert!(r3.exists());
        assert!(!old1.exists());
        assert!(!old2.exists());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn kept_inits_differential_parity_against_cold_startup() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                type Native = crate::meta::Meta;
                let path = runtime_search_path().expect("LEAP_LEAN_PATH");
                let roots = vec!["Lean".to_string()];

                // 1. Cold recording run -> produces the kept-initializer image.
                let (images_rec, _) = load_images_with_names(&path, roots.clone());
                let (mut rec_rt, _) = load_rt::<Native>(images_rec, None);
                rec_rt.resolve_calls().unwrap();
                rec_rt.init_origins.clear();
                let rec = rec_rt.run_inits_recording(BASE);
                assert!(rec.failed.is_empty(), "cold recording init failures: {:?}", rec.failed);
                let img = rec.image.unwrap_or_else(|| {
                    panic!("expected kept image from Lean 4.37 startup, aborted: {:?}", rec.abort_reason)
                });
                let tmp = crate::cli::TempDir::new("leap-kept-inits-diff");
                let img_path = tmp.path().join("initialized.bin");
                std::fs::write(&img_path, &img.bytes).unwrap();
                drop(rec_rt);

                // 2. Warm load from the kept-initializer image.
                let (images_warm, _) = load_images_with_names(&path, roots.clone());
                let (mut warm_rt, _) = load_rt::<Native>(images_warm, None);
                warm_rt.resolve_calls().unwrap();
                warm_rt.init_origins.clear();
                let file = std::fs::File::open(&img_path).unwrap();
                let region = lean_rt::region::map_kept(&file).unwrap().expect("mapped kept region");
                let hb_warm_before = lean_rt::obj::heartbeats();
                let n_deferred = warm_rt.install_kept_initialized(region).expect("warm install");
                let hb_warm_delta = lean_rt::obj::heartbeats() - hb_warm_before;
                assert_eq!(n_deferred, img.deferred.len());

                // 3. Cold reference load (normal `run_inits`).
                let (images_cold, _) = load_images_with_names(&path, roots);
                let (mut cold_rt, _) = load_rt::<Native>(images_cold, None);
                cold_rt.resolve_calls().unwrap();
                cold_rt.init_origins.clear();
                let cold_failed = cold_rt.run_inits();
                assert!(cold_failed.is_empty(), "cold reference init failures: {cold_failed:?}");

                assert_eq!(hb_warm_delta, 0, "warm kept-initializer install must not charge heartbeats");
                let (consts, refs) = warm_rt
                    .structural_parity_against(&cold_rt, &["IO.stdGenRef"])
                    .expect("warm kept runtime must match cold startup identically");
                // Also verify that `IO.stdGenRef` was recomputed (not frozen to the same random seed).
                assert!(
                    warm_rt.structural_parity_against(&cold_rt, &[]).is_err(),
                    "IO.stdGenRef should draw a fresh random seed on warm start instead of matching cold identically"
                );
                eprintln!("differential parity ok: {consts} constants, {refs} IO.Ref cells, {n_deferred} deferred");
                assert!(consts > 10_000, "expected full Lean startup constants, got {consts}");
                assert!(refs > 50, "expected Lean IO.Ref cells, got {refs}");
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
