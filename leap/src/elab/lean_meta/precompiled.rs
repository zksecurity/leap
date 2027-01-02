//! Native code for the build's modules that Lake precompiles (`precompileModules` on their library or package), as
//! stock compiles them to shared libraries and loads them into their importers. A module's library is compiled from its
//! IR declarations (`lean_native::module_code`) and keyed by its IR, local call routing and the toolchain library.
//! The first process that imports the module builds it and pays for the compile. Every importer loads it.
//! A dependency's module that Lake precompiled (stock's shared library for it beside its olean) gets its native code
//! the same way in the processes that import it. No other module gets native code beyond the toolchain's library.
#![forbid(unsafe_code)]
use super::{MetaHost, NativeMode, cache_dir, native_mode};
use crate::core::Core;
use lean_rt::interp::Rt;
use lean_rt::native::ModuleSource;
use lean_rt::obj::{Any, Ref};
use lean_rt::view::Array;
use lean_rt::views::{IrDecl, IrDeclView, Name};
use rustc_hash::FxHashSet;
use std::cell::RefCell;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex};

/// Where `sync_pending` reloads a module's IR declarations once its background-compiled `.so` lands on disk.
#[derive(Clone, Copy)]
pub(super) enum PendingSource {
    /// Module at index `mod_idx` in `rt.host.im`, with IR content hash `content`.
    Startup { mod_idx: usize, content: [u8; 32] },
    /// Build module stored in `rt.host.exts.artifacts`, with IR content hash `content`.
    Build { content: [u8; 32] },
}

struct PendingNative {
    module: String,
    lib: PathBuf,
    source: PendingSource,
}

struct PrecompileChild {
    stdin: std::process::ChildStdin,
    _child: std::process::Child,
}

#[derive(Default)]
struct BackgroundPrecompile {
    enqueued: FxHashSet<PathBuf>,
    pending_load: Vec<PendingNative>,
    last_sync: Option<std::time::Instant>,
    child: Option<PrecompileChild>,
}

/// Process-wide background precompiler state (no `thread_local!` needed; main/zygote process is single-threaded
/// across `fork()` and forked children call [`after_fork`] immediately to drop any inherited pipe fd).
static BACKGROUND: Mutex<BackgroundPrecompile> = Mutex::new(BackgroundPrecompile {
    enqueued: FxHashSet::with_hasher(rustc_hash::FxBuildHasher),
    pending_load: Vec::new(),
    last_sync: None,
    child: None,
});

const PRECOMPILE_JOB_MAGIC: &[u8; 8] = b"LPJB0001";

fn encode_job(lib: &Path, module: &str, code: &lean_native::ModuleCode) -> Vec<u8> {
    let lib_bytes = lib.as_os_str().as_encoded_bytes();
    let code_bytes = code.to_bytes();
    let mut out = Vec::with_capacity(32 + lib_bytes.len() + module.len() + code_bytes.len());
    out.extend_from_slice(PRECOMPILE_JOB_MAGIC);
    out.extend_from_slice(&(lib_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(lib_bytes);
    out.extend_from_slice(&(module.len() as u64).to_le_bytes());
    out.extend_from_slice(module.as_bytes());
    out.extend_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(&code_bytes);
    out
}

fn decode_job(bytes: &[u8]) -> Result<(PathBuf, String, lean_native::ModuleCode), String> {
    if bytes.len() < 8 || &bytes[..8] != PRECOMPILE_JOB_MAGIC {
        return Err("invalid precompile job magic".into());
    }
    let mut pos = 8usize;
    let read_slice = |pos: &mut usize| -> Result<&[u8], String> {
        let end = pos.checked_add(8).ok_or_else(|| "truncated length".to_owned())?;
        let len_bytes = bytes.get(*pos..end).ok_or_else(|| "truncated length".to_owned())?;
        *pos = end;
        let len = usize::try_from(u64::from_le_bytes(len_bytes.try_into().unwrap()))
            .map_err(|_| "length overflow".to_owned())?;
        let end = pos.checked_add(len).ok_or_else(|| "truncated payload".to_owned())?;
        let slice = bytes.get(*pos..end).ok_or_else(|| "truncated payload".to_owned())?;
        *pos = end;
        Ok(slice)
    };
    let lib_str = std::str::from_utf8(read_slice(&mut pos)?).map_err(|e| format!("invalid lib path utf8: {e}"))?;
    let module = std::str::from_utf8(read_slice(&mut pos)?).map_err(|e| format!("invalid module utf8: {e}"))?.to_owned();
    let code = lean_native::ModuleCode::from_bytes(read_slice(&mut pos)?)?;
    if pos != bytes.len() {
        return Err("trailing bytes in precompile job".into());
    }
    Ok((PathBuf::from(lib_str), module, code))
}

fn staged_job_path(dir: &Path, lib_hex: &str) -> PathBuf {
    dir.join("work").join(format!("staged-{lib_hex}.job"))
}

fn stage_job_in_lane(dir: &Path, lib: &Path, lib_hex: &str, module: &str, code: lean_native::ModuleCode) {
    let staged = staged_job_path(dir, lib_hex);
    if staged.is_file() {
        return;
    }
    let work_dir = dir.join("work");
    if std::fs::create_dir_all(&work_dir).is_err() {
        return;
    }
    let tmp = work_dir.join(format!("staged-{lib_hex}.tmp.{}", leap_sys::fs::unique_name()));
    if std::fs::write(&tmp, encode_job(lib, module, &code)).is_err() {
        let _ = std::fs::remove_file(&tmp);
        return;
    }
    if std::fs::rename(&tmp, &staged).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

fn enqueue_job_path(dir: &Path, lib: &Path, job_path: PathBuf) {
    let mut bg = BACKGROUND.lock().unwrap_or_else(|e| e.into_inner());
    if !bg.enqueued.insert(lib.to_path_buf()) {
        let _ = std::fs::remove_file(&job_path);
        return;
    }
    if bg.child.is_none() {
        let Ok(exe) = leap_sys::process::current_exe() else {
            let _ = std::fs::remove_file(&job_path);
            return;
        };
        let jobs = (std::thread::available_parallelism()
            .map_or(4, |n| n.get())
            / 4)
            .clamp(1, 4);
        let mut cmd = std::process::Command::new(exe);
        std::os::unix::process::CommandExt::arg0(&mut cmd, "leap-elab");
        std::os::unix::process::CommandExt::process_group(&mut cmd, 0);
        cmd.arg("precompile-worker")
            .arg(dir)
            .arg(jobs.to_string())
            .env_remove(crate::build::partial::EVICT_VAR)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null());
        match cmd.spawn() {
            Ok(mut child) => {
                if let Some(stdin) = child.stdin.take() {
                    bg.child = Some(PrecompileChild { stdin, _child: child });
                } else {
                    let _ = std::fs::remove_file(&job_path);
                    return;
                }
            }
            Err(_) => {
                let _ = std::fs::remove_file(&job_path);
                return;
            }
        }
    }
    if let Some(child) = bg.child.as_mut() {
        let line = format!("{}\n", job_path.display());
        if child.stdin.write_all(line.as_bytes()).is_err() || child.stdin.flush().is_err() {
            let _ = std::fs::remove_file(&job_path);
            bg.child = None;
        }
    }
}

fn enqueue_background(dir: &Path, lib: &Path, module: &str, code: lean_native::ModuleCode) {
    let already = {
        let bg = BACKGROUND.lock().unwrap_or_else(|e| e.into_inner());
        bg.enqueued.contains(lib)
    };
    if already {
        return;
    }
    let work_dir = dir.join("work");
    if std::fs::create_dir_all(&work_dir).is_err() {
        return;
    }
    let job_path = work_dir.join(format!("precompile-{}.job", leap_sys::fs::unique_name()));
    if std::fs::write(&job_path, encode_job(lib, module, &code)).is_err() {
        return;
    }
    enqueue_job_path(dir, lib, job_path);
}

/// Drop any inherited background precompiler pipe in a forked child lane without signalling completion to the
/// parent's worker.
pub(crate) fn after_fork() {
    let mut bg = BACKGROUND.lock().unwrap_or_else(|e| e.into_inner());
    bg.child = None;
    bg.enqueued.clear();
}

/// Tell the detached background `precompile-worker` (if any) that this build has finished queuing work, and
/// return immediately without waiting for it to finish compiling.
pub(crate) fn finish_background() {
    let child = {
        let mut bg = BACKGROUND.lock().unwrap_or_else(|e| e.into_inner());
        bg.child.take()
    };
    if let Some(mut child) = child {
        let _ = child.stdin.write_all(b"DONE\n");
        let _ = child.stdin.flush();
    }
}

/// Load any pending precompiled `.so` libraries that the background worker has finished compiling into `rt`.
/// Fast-path O(1) when nothing is pending; throttled to avoid redundant `open` probes in tight loops.
pub(super) fn sync_pending<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    const SYNC_INTERVAL: std::time::Duration = std::time::Duration::from_millis(25);
    let ready: Vec<PendingNative> = {
        let mut bg = BACKGROUND.lock().unwrap_or_else(|e| e.into_inner());
        if bg.pending_load.is_empty() {
            return;
        }
        let now = std::time::Instant::now();
        if bg.last_sync.is_some_and(|prev| now.duration_since(prev) < SYNC_INTERVAL) {
            return;
        }
        bg.last_sync = Some(now);
        let mut still = Vec::new();
        let mut ready = Vec::new();
        for item in bg.pending_load.drain(..) {
            if LOADED.with(|l| l.borrow().contains(&item.module)) {
                continue;
            }
            if lean_native::used(&item.lib) {
                ready.push(item);
            } else {
                still.push(item);
            }
        }
        bg.pending_load = still;
        ready
    };
    for item in ready {
        match item.source {
            PendingSource::Startup { mod_idx, content } => {
                let Some(decls_obj) = lean_rt::images::Images::entries(rt.host.im.ir(mod_idx).root(), "Lean.IR.declMapExt")
                    .and_then(|d| d.as_array())
                else {
                    continue;
                };
                let decls: Vec<_> = decls_obj
                    .iter()
                    .map(|d| d.downcast::<IrDecl>().expect("an IR declaration"))
                    .collect();
                if let Ok(loaded) = rt.load_native(&item.lib, &mut |n| {
                    (n.to_string() == item.module).then_some(ModuleSource::Declarations { content, decls: &decls })
                }) && loaded.modules > 0
                {
                    LOADED.with(|l| l.borrow_mut().insert(item.module.clone()));
                }
            }
            PendingSource::Build { content } => {
                let Some(decls_obj) = super::env::module_ir_entries(rt, &item.module, "Lean.IR.declMapExt")
                    .and_then(|d| d.as_array())
                else {
                    continue;
                };
                let decls: Vec<_> = decls_obj
                    .iter()
                    .map(|d| d.downcast::<IrDecl>().expect("an IR declaration"))
                    .collect();
                if let Ok(loaded) = rt.load_native(&item.lib, &mut |n| {
                    (n.to_string() == item.module).then_some(ModuleSource::Declarations { content, decls: &decls })
                }) && loaded.modules > 0
                {
                    LOADED.with(|l| l.borrow_mut().insert(item.module.clone()));
                }
            }
        }
    }
}

fn build_once_fallible(native_dir: &Path, lib: &Path, build: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    if !native_dir.is_dir() || lean_native::used(lib) {
        return Ok(());
    }
    let Some(dir) = lib.parent() else { return Ok(()) };
    if std::fs::create_dir_all(dir).is_err()
        || std::fs::create_dir_all(native_dir.join("objects")).is_err()
        || std::fs::create_dir_all(native_dir.join("work")).is_err()
    {
        return Ok(());
    }
    let lock_path = lib.with_extension("lock");
    let Ok(lock) = std::fs::File::options().create(true).append(true).open(&lock_path) else {
        return Ok(());
    };
    if lock.lock().is_err() {
        return Ok(());
    }
    let res = if native_dir.is_dir() && !lean_native::used(lib) {
        let r = build();
        let _ = std::fs::remove_file(&lock_path);
        r
    } else {
        Ok(())
    };
    res
}

/// Detached `nice 19` background precompiler (`leap-elab precompile-worker <native_dir> <jobs>`): reads `.job`
/// file paths from stdin until `DONE` (graceful drain) or EOF (parent exited early: drop unread jobs and exit),
/// compiling missing precompiled `.so` libraries in parallel without blocking builds.
pub(crate) fn run_worker(args: &[String]) {
    let Some(dir) = args.first().map(PathBuf::from) else { return };
    let workers = args
        .get(1)
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
        .clamp(1, 16);
    let _ = leap_sys::uv::setpriority(0, 19);
    let stdin = std::io::stdin();
    let compiled_any = run_worker_loop(&dir, workers, stdin.lock(), |dir, lib, code| {
        build_once_fallible(dir, lib, || lean_native::build_module(code, dir, lib))
    });
    if compiled_any && dir.is_dir() {
        lean_native::prune(&dir);
    }
}

fn run_worker_loop(
    dir: &Path,
    workers: usize,
    input: impl BufRead,
    build: impl Fn(&Path, &Path, &lean_native::ModuleCode) -> Result<(), String> + Sync,
) -> bool {
    #[derive(Default)]
    struct Queue {
        jobs: std::collections::VecDeque<PathBuf>,
        done: bool,
        aborted: bool,
    }
    let queue = Mutex::new(Queue::default());
    let cv = Condvar::new();
    let compiled_any = std::sync::atomic::AtomicBool::new(false);

    leap_sys::process::scope(|s| {
        for _ in 0..workers.max(1) {
            s.spawn(|| loop {
                let job_path = {
                    let mut q = queue.lock().unwrap_or_else(|e| e.into_inner());
                    loop {
                        if q.aborted {
                            return;
                        }
                        if let Some(p) = q.jobs.pop_front() {
                            break p;
                        }
                        if q.done {
                            return;
                        }
                        q = cv.wait(q).unwrap_or_else(|e| e.into_inner());
                    }
                };
                let bytes = match std::fs::read(&job_path) {
                    Ok(b) => {
                        let _ = std::fs::remove_file(&job_path);
                        b
                    }
                    Err(_) => continue,
                };
                let Ok((lib, _module, code)) = decode_job(&bytes) else { continue };
                if !dir.is_dir() {
                    return;
                }
                if build(dir, &lib, &code).is_ok() {
                    compiled_any.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }

        let mut saw_done = false;
        for line in input.lines() {
            let Ok(line) = line else { break };
            if line == "DONE" {
                saw_done = true;
                break;
            }
            if line.is_empty() {
                continue;
            }
            let mut q = queue.lock().unwrap_or_else(|e| e.into_inner());
            q.jobs.push_back(PathBuf::from(line));
            cv.notify_one();
        }

        let mut q = queue.lock().unwrap_or_else(|e| e.into_inner());
        if saw_done {
            q.done = true;
        } else {
            q.aborted = true;
            while let Some(p) = q.jobs.pop_front() {
                let _ = std::fs::remove_file(p);
            }
        }
        cv.notify_all();
    });

    compiled_any.load(std::sync::atomic::Ordering::Relaxed)
}

thread_local! {
    /// The build's modules that Lake precompiles, by name.
    static PRECOMPILED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The precompiled modules whose library this process has loaded.
    static LOADED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The shared library of each precompiled module's library's link inputs (`set_natives`), and those loaded.
    static NATIVES: RefCell<rustc_hash::FxHashMap<String, std::path::PathBuf>> = RefCell::new(Default::default());
    static NATIVES_LOADED: RefCell<FxHashSet<std::path::PathBuf>> = RefCell::new(FxHashSet::default());
    /// When set, limits eager startup `precompiled::install` to modules in the target's actual import closure
    /// so unrelated dependencies loaded only for shared `startup/` caches never run native constructors.
    static STARTUP_SCOPE: RefCell<Option<FxHashSet<String>>> = RefCell::new(None);
    /// Loaded `@[export]` C symbols, mapped to `(owner_module, exports_key, fn_addr)` so sibling modules exporting
    /// the same C symbol stay isolated per importer and never leak into unrelated modules via `RTLD_GLOBAL`.
    static LOADED_EXPORTS: RefCell<rustc_hash::FxHashMap<String, Vec<(String, String, usize)>>> = RefCell::new(Default::default());
    /// Live `dlopen` handles keeping `LOADED_EXPORTS` function addresses valid for the process lifetime.
    static EXPORT_HANDLES: RefCell<Vec<lean_rt::capi::Dynlib>> = RefCell::new(Vec::new());
}

/// Resolve an `@[export]` C symbol scoped to the modules visible in `host`, preferring the
/// outermost scope first (the module being built, whose dynlibs stock Lean's frontend loads for
/// `dlsym(RTLD_DEFAULT, sym)`), falling inward only when no outer scope sees an owner.
/// Returns `None` when `sym` is not a loaded Lean `@[export]` symbol (caller falls back to `dlsym`),
/// `Some(Some(addr))` when a visible module exports `sym`, and `Some(None)` when only unimported modules do.
pub(super) fn resolve_export_symbol<C: Core>(host: &MetaHost<C>, sym: &str) -> Option<Option<usize>> {
    LOADED_EXPORTS.with(|map| {
        let map = map.borrow();
        let owners = map.get(sym)?;
        let addr = owners
            .iter()
            .filter_map(|(module, _, addr)| {
                super::env::module_visibility_rank(host, module).map(|rank| (rank, *addr))
            })
            .min_by_key(|&(rank, _)| rank)
            .map(|(_, addr)| addr);
        Some(addr)
    })
}

/// The shared library of the link inputs of each module's library (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`s), which
/// its native code links as Lake links them into the library's shared library: loaded, its symbols global, before the
/// module's code.
pub fn set_natives(files: impl IntoIterator<Item = (String, std::path::PathBuf)>) {
    NATIVES.with(|n| *n.borrow_mut() = files.into_iter().collect());
}

/// Load the shared library of `module`'s library's link inputs, once per process, its symbols global so that the
/// module's code resolves its library's. Its own calls bind at their first call: the C code of a library calls back the
/// `@[export]` functions of the library's modules (lean-cvc5's `except_ok_u16`), which each module's exports library
/// defines, and the library loads with its first precompiled module, possibly before the module that declares one.
fn load_natives(module: &str) {
    let Some(file) = NATIVES.with(|n| n.borrow().get(module).cloned()) else { return };
    if !NATIVES_LOADED.with(|l| l.borrow_mut().insert(file.clone())) { return; }
    if let Err(error) = lean_rt::capi::load_global_lazy(&file) {
        crate::build::output::fatal_message(&format!("the libraries that {module}'s library links or loads: {error}"));
    }
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module}'s library's link inputs: {} loaded", file.display());
    }
}

/// The build's modules that Lake precompiles.
pub fn set_precompiled(modules: impl IntoIterator<Item = String>) {
    PRECOMPILED.with(|p| *p.borrow_mut() = modules.into_iter().collect());
}

/// Whether Lake precompiles build module `module`.
pub(crate) fn is_precompiled(module: &str) -> bool {
    PRECOMPILED.with(|p| p.borrow().contains(module))
}

/// Limit eager startup precompiled installation to `scope` (`None` permits all loaded modules).
pub fn set_startup_scope(scope: Option<FxHashSet<String>>) {
    STARTUP_SCOPE.with(|s| *s.borrow_mut() = scope);
}

/// Whether `module` is permitted for eager startup native installation.
pub(super) fn in_startup_scope(module: &str) -> bool {
    STARTUP_SCOPE.with(|s| s.borrow().as_ref().is_none_or(|allowed| allowed.contains(module)))
}

/// Give the runtime the native code of build module `module`, of IR declarations `decls` (an array, borrowed), when
/// Lake precompiles it.
pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    if is_precompiled(module) {
        let fp = lean_rt::region::section_fingerprint(&content);
        install(rt, module, name, decls, exports, fp, true, Some(PendingSource::Build { content: fp }));
    }
}

/// Compile and cache the `@[export]` C wrappers of build module `module` synchronously in its producer lane,
/// without blocking on `opt`/`llc`/linking the module's own native library.
pub(super) fn warm<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    if is_precompiled(module) {
        install(rt, module, name, decls, exports, lean_rt::region::section_fingerprint(&content), false, None);
    }
}

/// The `@[export]` declarations of a module's IR entries `entries` (`Lean.exportAttr`'s, borrowed), with their symbols.
pub(super) fn exports<'a>(entries: Option<Ref<'a>>) -> Vec<(Ref<'a, Name>, String)> {
    let Some(es) = entries else { return Vec::new() };
    (0..es.array_size()).map(|k| {
        let p = es.array_get(k);
        let decl = p.field(0).downcast::<Name>().expect("export declaration name");
        let sym = p.field(1).downcast::<Name>().expect("export symbol name");
        (decl, lean_rt::name::to_string(sym))
    }).collect()
}

/// Per-directory cache of `.so` filenames for [`stock_precompiled`] so startup scans each directory at most once
/// instead of calling `read_dir` for every imported module.
#[derive(Default)]
pub(super) struct StockPrecompiledCache {
    so_files: rustc_hash::FxHashMap<std::path::PathBuf, Vec<String>>,
}

impl StockPrecompiledCache {
    pub(super) fn contains(&mut self, olean: &std::path::Path, module: &str) -> bool {
        // Leap `.oleap` artifacts live in content-addressed stores (`artifacts/<hex>.oleap`),
        // never alongside stock Lake `PACKAGE_MODULE.so` shared libraries.
        if olean.extension() == Some(std::ffi::OsStr::new("oleap")) {
            return false;
        }
        let Some(dir) = (0..crate::name::module_parts(module).count()).try_fold(olean, |p, _| p.parent()) else { return false };
        let files = match self.so_files.get(dir) {
            Some(files) => files,
            None => {
                let list: Vec<String> = std::fs::read_dir(dir)
                    .map(|entries| {
                        entries
                            .flatten()
                            .filter_map(|e| {
                                let name = e.file_name().into_string().ok()?;
                                name.ends_with(std::env::consts::DLL_SUFFIX).then_some(name)
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                self.so_files.entry(dir.to_path_buf()).or_insert(list)
            }
        };
        if files.is_empty() {
            return false;
        }
        let suffix = format!("_{}{}", crate::name::module_parts(module).collect::<Vec<_>>().join("_"), std::env::consts::DLL_SUFFIX);
        files.iter().any(|n| n.ends_with(&suffix))
    }
}

/// Whether Lake precompiled the module `module` whose olean is at `olean` (with or without its extension): stock's
/// shared library for it, `PACKAGE_MODULE.so` (or `.dylib` on macOS) with the name's components joined by `_`, lies in
/// the library directory.
#[cfg(test)]
pub(super) fn stock_precompiled(olean: &std::path::Path, module: &str) -> bool {
    let Some(dir) = (0..crate::name::module_parts(module).count()).try_fold(olean, |p, _| p.parent()) else { return false };
    let suffix = format!("_{}{}", crate::name::module_parts(module).collect::<Vec<_>>().join("_"), std::env::consts::DLL_SUFFIX);
    std::fs::read_dir(dir).is_ok_and(|entries| entries.flatten().any(|e| e.file_name().to_str().is_some_and(|n| n.ends_with(&suffix))))
}

/// Build library `lib` with `build` unless a process has: under an exclusive lock on its lock file, so that the lanes
/// that import a module at once build its library once, the others waiting for it, not each its own copy.
fn build_once(lib: &std::path::Path, build: impl FnOnce()) {
    if lean_native::used(lib) { return; }
    let dir = lib.parent().expect("the precompiled libraries' directory");
    crate::build::output::prepare_native_folders(dir.parent().expect("the native cache"), lib);
    let path = lib.with_extension("lock");
    let lock = std::fs::File::options().create(true).append(true).open(&path).unwrap_or_else(|e| crate::build::output::cache_folder_error(dir, e));
    lock.lock().unwrap_or_else(|e| panic!("lock {}: {e}", path.display()));
    if !lean_native::used(lib) {
        build();
        // The library is there for whoever comes next: the lock is not taken again for it.
        let _ = std::fs::remove_file(&path);
    }
}

/// Give the runtime the native code of module `module`, of IR declarations `decls` (an array, borrowed) in entries of
/// content hash `content`: once per process, loading any cached library immediately and scheduling uncached libraries
/// for parallel background compilation without blocking the build. `@[export]` C wrappers and linked C libraries
/// (`load_natives`) remain synchronous because native C code calls them directly.
#[allow(clippy::too_many_arguments)]
pub(super) fn install<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    module: &str,
    name: Ref<'_, Name>,
    decls: Ref<'_, Array<Any>>,
    exports: &[(Ref<'_, Name>, String)],
    content: [u8; 32],
    load_into_rt: bool,
    pending_source: Option<PendingSource>,
) {
    let Some(toolchain) = rt.host.native_lib.clone() else { return };
    if native_mode() == NativeMode::Off || (load_into_rt && LOADED.with(|l| l.borrow().contains(module))) { return; }
    // Only local function bodies can have direct callers in this library. A build lane can
    // see them before their IR heads are installed, so consult the registered replacements
    // even for names missing from the runtime's function directory.
    let decls: Vec<_> = decls.iter().map(|d| d.downcast::<IrDecl>().expect("an IR declaration")).collect();
    let base = super::cache_base_dir();
    let dir = base.clone().unwrap_or_else(cache_dir).join("native");
    if !exports.is_empty() {
        let code = lean_native::export_code(&decls, exports).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        let lib = dir.join("precompiled").join(format!("{}.exports.so", code.key));
        if base.is_some() && !lean_native::used(&lib) { return; }
        if base.is_none() { build_once(&lib, || {
            crate::instr::charged_tools(|| lean_native::build_exports(&code, &dir, &lib))
                .0.unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        }); }
        if load_into_rt {
            let conflicting_sym = LOADED_EXPORTS.with(|map| {
                let map = map.borrow();
                exports.iter().find_map(|(_, sym)| {
                    map.get(sym).and_then(|owners| {
                        owners
                            .iter()
                            .find(|(prev_mod, prev_key, _)| prev_mod != module && prev_key != &code.key)
                            .map(|(prev_mod, _, _)| (sym.clone(), prev_mod.clone()))
                    })
                })
            });
            if let Some((sym, prev_mod)) = &conflicting_sym
                && NATIVES.with(|n| {
                    let n = n.borrow();
                    n.contains_key(module) || n.contains_key(prev_mod)
                })
            {
                let msg = format!(
                    "cannot load {module}'s @[export] symbol '{sym}': collides with already-loaded module '{prev_mod}' under linked native C libraries (unsupported)"
                );
                crate::build::output::fatal_message(&msg);
            }
            let global = conflicting_sym.is_none();
            let handle = lean_rt::capi::load_exports_handle(&lib, global)
                .unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
            LOADED_EXPORTS.with(|map| {
                let mut map = map.borrow_mut();
                for (_, sym) in exports {
                    if let Some(addr) = handle.symbol_addr(sym) {
                        let owners = map.entry(sym.clone()).or_default();
                        if !owners.iter().any(|(m, _, _)| m == module) {
                            owners.push((module.to_string(), code.key.clone(), addr));
                        }
                    }
                }
            });
            EXPORT_HANDLES.with(|h| h.borrow_mut().push(handle));
        }
    }
    if load_into_rt {
        load_natives(module);
        if !lean_rt::native::decls_eligible(rt, &decls) {
            return;
        }
    } else if !lean_rt::native::decls_unique(&decls) {
        return;
    }
    // A proof-only module can still have native link inputs, but its own
    // library would contain only an empty descriptor.
    if decls.is_empty() {
        if load_into_rt {
            LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
        }
        return;
    }
    // Module code can call the host fold projection just like the toolchain library.
    let mut indirect = FxHashSet::from_iter([lean_rt::ir::FOLD_RESULT.to_owned()]);
    let mut key = blake3::Hasher::new_derive_key("leap precompiled module v1");
    key.update(toolchain.file_name().expect("the toolchain library's file").as_encoded_bytes());
    key.update(module.as_bytes());
    key.update(&content);
    for decl in &decls {
        if let IrDeclView::Fdecl(f) = decl.view()
            && !rt.runs_from_ir(f.f())
        {
            let name = lean_rt::name::to_string(f.f());
            key.update(&(name.len() as u64).to_le_bytes());
            key.update(name.as_bytes());
            indirect.insert(name);
        }
    }
    // A run that caches in its workspace loads the home cache's libraries alone and builds none: one in its own cache
    // the project could have put there. A module without one runs from its IR.
    let lib_hex = lean_rt::native::hex(&key.finalize().as_bytes()[..16]);
    let lib = dir.join("precompiled").join(format!("{lib_hex}.so"));
    if !lean_native::used(&lib) {
        if base.is_none() {
            if crate::build::recovery::in_lane() {
                // Stage the LLVM IR job in the parallel producer lane so the single-threaded zygote never
                // generates LLVM IR serially on the critical path.
                let staged = staged_job_path(&dir, &lib_hex);
                if !staged.is_file() {
                    let code = lean_native::module_code(name, &decls, content, indirect);
                    stage_job_in_lane(&dir, &lib, &lib_hex, module, code);
                }
            } else {
                let staged = staged_job_path(&dir, &lib_hex);
                if staged.is_file() {
                    enqueue_job_path(&dir, &lib, staged);
                } else {
                    let code = lean_native::module_code(name, &decls, content, indirect);
                    enqueue_background(&dir, &lib, module, code);
                }
                if load_into_rt
                    && let Some(source) = pending_source
                {
                    let mut bg = BACKGROUND.lock().unwrap_or_else(|e| e.into_inner());
                    if !bg.pending_load.iter().any(|p| p.module == module) {
                        bg.pending_load.push(PendingNative {
                            module: module.to_owned(),
                            lib,
                            source,
                        });
                    }
                }
            }
        }
        return;
    }
    if !load_into_rt {
        return;
    }
    let loaded = rt.load_native(&lib, &mut |n| (n.to_string() == module).then_some(ModuleSource::Declarations { content, decls: &decls }))
        .unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    if loaded.modules > 0 {
        LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    }
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module} (precompiled): {} functions installed at load", loaded.functions);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stock_precompiled_cache_matches_direct_scan() {
        let root = std::env::temp_dir().join(format!("leap-stock-precompiled-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let sub = root.join("Foo");
        std::fs::create_dir_all(&sub).unwrap();
        let olean_hit = sub.join("Bar.olean");
        let olean_miss = sub.join("Baz.olean");
        std::fs::write(&olean_hit, b"").unwrap();
        std::fs::write(&olean_miss, b"").unwrap();
        let lib_name = format!("pkg_Foo_Bar{}", std::env::consts::DLL_SUFFIX);
        std::fs::write(root.join(&lib_name), b"").unwrap();
        std::fs::write(root.join("unrelated.txt"), b"").unwrap();

        let mut cache = StockPrecompiledCache::default();
        assert_eq!(cache.contains(&olean_hit, "Foo.Bar"), stock_precompiled(&olean_hit, "Foo.Bar"));
        assert!(cache.contains(&olean_hit, "Foo.Bar"));
        assert_eq!(cache.contains(&olean_miss, "Foo.Baz"), stock_precompiled(&olean_miss, "Foo.Baz"));
        assert!(!cache.contains(&olean_miss, "Foo.Baz"));
        assert_eq!(cache.so_files.len(), 1);
        assert_eq!(cache.so_files[&root], vec![lib_name]);

        // `.oleap` artifacts must short-circuit without walking parent directories or caching `read_dir` results.
        let mut oleap_cache = StockPrecompiledCache::default();
        let artifacts = root.join("artifacts");
        std::fs::create_dir_all(&artifacts).unwrap();
        let oleap = artifacts.join("0123456789abcdef.oleap");
        std::fs::write(&oleap, b"").unwrap();
        assert!(!oleap_cache.contains(&oleap, "Foo.Bar"));
        assert!(oleap_cache.so_files.is_empty());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn startup_scope_excludes_unrelated_precompiled_dependencies() {
        set_startup_scope(None);
        assert!(in_startup_scope("DepA"));
        assert!(in_startup_scope("DepB"));

        let scope: FxHashSet<String> = ["DepB".to_string()].into_iter().collect();
        set_startup_scope(Some(scope));
        assert!(!in_startup_scope("DepA"));
        assert!(in_startup_scope("DepB"));

        set_startup_scope(None);
    }

    fn make_test_module_code(key: &str, ll: &str) -> lean_native::ModuleCode {
        let mut raw = Vec::new();
        raw.extend_from_slice(b"LPMC0001");
        let push = |buf: &mut Vec<u8>, s: &str| {
            buf.extend_from_slice(&(s.len() as u64).to_le_bytes());
            buf.extend_from_slice(s.as_bytes());
        };
        push(&mut raw, key);
        push(&mut raw, "leap_desc_test");
        push(&mut raw, ll);
        raw.extend_from_slice(&0u64.to_le_bytes());
        lean_native::ModuleCode::from_bytes(&raw).unwrap()
    }

    #[test]
    fn precompile_job_roundtrip_and_corruption() {
        let code = make_test_module_code("0123456789abcdef", "define void @f() { ret void }\n");
        let lib = PathBuf::from("/tmp/cache/native/precompiled/0123456789abcdef.so");
        let encoded = encode_job(&lib, "Auto.Test", &code);
        let (dec_lib, dec_mod, dec_code) = decode_job(&encoded).unwrap();
        assert_eq!(dec_lib, lib);
        assert_eq!(dec_mod, "Auto.Test");
        assert_eq!(dec_code.key, code.key);
        assert_eq!(dec_code.ll, code.ll);

        let mut bad_magic = encoded.clone();
        bad_magic[0] ^= 0xff;
        assert!(decode_job(&bad_magic).is_err());

        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(decode_job(&trailing).is_err());

        assert!(decode_job(&encoded[..encoded.len() - 1]).is_err());
    }

    #[test]
    fn worker_loop_drains_on_done_and_cleans_up_on_eof() {
        let root = std::env::temp_dir().join(format!("leap-precompile-worker-test-{}", leap_sys::fs::unique_name()));
        std::fs::create_dir_all(&root).unwrap();
        // Graceful drain on DONE: every queued job runs and its .job file is removed.
        let j1 = root.join("j1.job");
        let j2 = root.join("j2.job");
        let lib1 = root.join("precompiled").join("a.so");
        let lib2 = root.join("precompiled").join("b.so");
        std::fs::write(&j1, encode_job(&lib1, "Mod.A", &make_test_module_code("key_a", ""))).unwrap();
        std::fs::write(&j2, encode_job(&lib2, "Mod.B", &make_test_module_code("key_b", ""))).unwrap();
        let built = Mutex::new(Vec::<String>::new());
        let input = format!("{}\n{}\nDONE\n", j1.display(), j2.display());
        let any = run_worker_loop(&root, 2, std::io::Cursor::new(input.into_bytes()), |_dir, _lib, code| {
            built.lock().unwrap().push(code.key.clone());
            Ok(())
        });
        assert!(any);
        assert!(!j1.exists() && !j2.exists());
        let mut seen = built.into_inner().unwrap();
        seen.sort();
        assert_eq!(seen, vec!["key_a".to_owned(), "key_b".to_owned()]);

        // Premature EOF (no DONE): unread jobs are removed cleanly instead of staying behind in work/.
        let j3 = root.join("j3.job");
        let j4 = root.join("j4.job");
        std::fs::write(&j3, encode_job(&lib1, "Mod.C", &make_test_module_code("key_c", ""))).unwrap();
        std::fs::write(&j4, encode_job(&lib2, "Mod.D", &make_test_module_code("key_d", ""))).unwrap();
        let eof_input = format!("{}\n{}\n", j3.display(), j4.display());
        let _ = run_worker_loop(&root, 1, std::io::Cursor::new(eof_input.into_bytes()), |_dir, _lib, _code| {
            std::thread::sleep(std::time::Duration::from_millis(20));
            Ok(())
        });
        assert!(!j3.exists() && !j4.exists());

        // Existing native_dir: build_once_fallible prepares precompiled/, objects/, and work/.
        let existing_native = root.join("existing-native");
        std::fs::create_dir_all(&existing_native).unwrap();
        let mut ran_existing = false;
        build_once_fallible(&existing_native, &existing_native.join("precompiled/x.so"), || {
            ran_existing = true;
            Ok(())
        }).unwrap();
        assert!(ran_existing);
        assert!(existing_native.join("objects").is_dir());
        assert!(existing_native.join("work").is_dir());
        assert!(existing_native.join("precompiled").is_dir());

        // Missing native_dir: build_once_fallible must not recreate a deleted cache directory.
        let missing = root.join("deleted-native");
        let mut ran = false;
        build_once_fallible(&missing, &missing.join("precompiled/x.so"), || {
            ran = true;
            Ok(())
        }).unwrap();
        assert!(!ran);
        assert!(!missing.exists());

        let _ = std::fs::remove_dir_all(&root);
    }
}
