//! Native code for build modules. Lake's precompiled modules are compiled at their first import, including
//! precompiled dependencies with a stock library beside their olean. A build worker also compiles frequently
//! interpreted functions for later importers. Their code binds to immutable declarations by image and offset.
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
        panic!("loading the link inputs of {module}'s library ({}): {error}", file.display());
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
    if PRECOMPILED.with(|p| p.borrow().contains(module)) { install(rt, module, name, decls, exports, content); }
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
        let Some(dir) = (0..module.split('.').count()).try_fold(olean, |p, _| p.parent()) else { return false };
        let files = match self.so_files.get(dir) {
            Some(files) => files,
            None => {
                let list: Vec<String> = std::fs::read_dir(dir)
                    .map(|entries| {
                        entries
                            .flatten()
                            .filter_map(|e| {
                                let name = e.file_name().into_string().ok()?;
                                name.ends_with(".so").then_some(name)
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
        let suffix = format!("_{}.so", module.replace('.', "_"));
        files.iter().any(|n| n.ends_with(&suffix))
    }
}

/// Whether Lake precompiled the module `module` whose olean is at `olean` (with or without its extension): stock's
/// shared library for it, `PACKAGE_MODULE.so` with the name's components joined by `_`, lies in the library directory.
#[cfg(test)]
pub(super) fn stock_precompiled(olean: &std::path::Path, module: &str) -> bool {
    let Some(dir) = (0..module.split('.').count()).try_fold(olean, |p, _| p.parent()) else { return false };
    let suffix = format!("_{}.so", module.replace('.', "_"));
    std::fs::read_dir(dir).is_ok_and(|entries| entries.flatten().any(|e| e.file_name().to_str().is_some_and(|n| n.ends_with(&suffix))))
}

/// Build library `lib` with `build` unless a process has: under an exclusive lock on its lock file, so that the lanes
/// that import a module at once build its library once, the others waiting for it, not each its own copy.
fn build_once(lib: &std::path::Path, build: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    if lean_native::used(lib) { return Ok(()); }
    std::fs::create_dir_all(lib.parent().expect("the precompiled libraries' directory")).map_err(|e| format!("{}: {e}", lib.display()))?;
    let path = lib.with_extension("lock");
    let lock = std::fs::File::options().create(true).append(true).open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    lock.lock().map_err(|e| format!("lock {}: {e}", path.display()))?;
    if !lean_native::used(lib) {
        build()?;
        // The library is there for whoever comes next: the lock is not taken again for it.
        let _ = std::fs::remove_file(&path);
    }
    Ok(())
}

/// Give the runtime the native code of module `module`, of IR declarations `decls` (an array, borrowed) in entries of
/// content hash `content`: once per process, building its library first when no process has.
pub(super) fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    let Some(toolchain) = rt.host.native_lib.clone() else { return };
    if native_mode() == NativeMode::Off || LOADED.with(|l| l.borrow().contains(module)) { return; }
    LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    // Only local function bodies can have direct callers in this library. A build lane can
    // see them before their IR heads are installed, so consult the registered replacements
    // even for names missing from the runtime's function directory.
    let decls: Vec<_> = decls.iter().map(|d| d.downcast::<IrDecl>().expect("an IR declaration")).collect();
    let mut indirect = FxHashSet::default();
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
    let base = super::cache_base_dir();
    let dir = base.clone().unwrap_or_else(cache_dir).join("native");
    let lib = dir.join("precompiled").join(format!("{}.so", lean_rt::native::hex(&key.finalize().as_bytes()[..16])));
    if base.is_some() && !lean_native::used(&lib) { return; }
    if base.is_none() { build_once(&lib, || {
        // The compile's own instructions are this thread's; its tools' (opt, llc, the linker) are charged with them.
        let own = crate::instr::raw();
        let (result, tools) = crate::instr::charged_tools(|| {
            let code = lean_native::module_code(name, &decls, indirect);
            lean_native::build_module(&code, &dir, &lib)
        });
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module} (precompiled): compiled in {:.3} G instructions here and {:.3} G in its tools",
                (crate::instr::raw() - own) as f64 / 1e9, tools as f64 / 1e9);
        }
        result
    }).unwrap_or_else(|e| panic!("native code for {module}: {e}")); }
    if !exports.is_empty() {
        let code = lean_native::export_code(&decls, exports).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        let lib = dir.join("precompiled").join(format!("{}.exports.so", code.key));
        if base.is_some() && !lean_native::used(&lib) { return; }
        if base.is_none() { build_once(&lib, || {
            crate::instr::charged_tools(|| lean_native::build_module(&code, &dir, &lib)).0
        }).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}")); }
        lean_rt::capi::load_exports(&lib).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
    }
    load_natives(module);
    let loaded = rt.load_native(&lib, &mut |n| (n.to_string() == module).then_some(ModuleSource::Declarations))
        .unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module} (precompiled): {} functions installed at load", loaded.functions);
    }
}

/// Sampled branch counts across the lanes of one build. The compact key only
/// selects work. A declaration's image and offset identify the code we execute.
#[derive(Default)]
pub struct HotImports {
    hits: rustc_hash::FxHashMap<super::env::IrNameKey, u32>,
    compiled: FxHashSet<super::env::ModuleId>,
    waiting: std::collections::VecDeque<(HotJob, HotImage)>,
    assigned: Option<(usize, HotImage)>,
    finished: Vec<HotImage>,
}

/// Only the worker keeps the LLVM IR after the fork.
pub struct HotJob {
    code: lean_native::ModuleCode,
    lib: std::path::PathBuf,
}

impl HotJob {
    pub fn build(&self) -> Result<(), String> {
        let dir = cache_dir().join("native");
        build_once(&self.lib, || {
            crate::instr::charged_tools(|| lean_native::build_module(&self.code, &dir, &self.lib)).0
        })
    }
}

/// The zygote retains the image and exact declarations to install when the worker exits.
struct HotImage {
    module: std::rc::Rc<str>,
    region: lean_rt::region::Region,
    selected: Vec<Ref<'static, IrDecl>>,
    lib: std::path::PathBuf,
}

impl HotImage {
    fn install<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) {
        let r = self.region;
        let loaded = rt.load_native(&self.lib, &mut |n| (n.to_string() == self.module.as_ref()).then(|| {
            ModuleSource::Image(lean_rt::native::Image { hash: r.fingerprint, begin: r.begin, size: r.size })
        }));
        let loaded = match loaded {
            Ok(loaded) => loaded,
            Err(e) => {
                if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                    eprintln!("[native] skipping hot library for {}: {e}", self.module);
                }
                r.release_pages();
                return;
            }
        };
        rt.activate_image_code(&self.selected);
        r.release_pages();
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {} (hot imports): {} functions installed", self.module, loaded.functions);
        }
    }
}

impl HotImports {
    // A long loop in a single importer does not predict reuse. Bound each
    // importer's contribution so at least 64 need to execute the function.
    const HOT: u32 = 8192;

    fn sample(&mut self, key: super::env::IrNameKey, n: u32) -> bool {
        let hits = self.hits.entry(key).or_default();
        if *hits >= Self::HOT { return false; }
        *hits += n.min(Self::HOT / 64);
        *hits >= Self::HOT
    }

    /// Install completed libraries and prepare code for the next lanes. Return the number of images processed.
    pub fn observe<C: Core>(&mut self, e: &mut super::Elab<C>, samples: Vec<(super::env::IrNameKey, u32)>) -> usize {
        if !super::is_multi_module_build() || native_mode() != NativeMode::On || super::cache_base_dir().is_some() { return 0; }
        let ready: Vec<_> = samples.into_iter().filter_map(|(k, n)| self.sample(k, n).then_some(k)).collect();
        if ready.is_empty() && self.finished.is_empty() { return 0; }
        let Some(mut m) = super::Meta::enter(e) else { return 0 };
        let rt = &mut m.rt;
        if rt.host.native_lib.is_none() { return 0; }
        let mut processed = 0;
        for job in self.finished.drain(..) {
            // A lane can exit early, e.g. for a retry with fewer workers.
            if lean_native::used(&job.lib) {
                job.install(rt);
                processed += 1;
            }
        }
        for key in ready {
            let Some(id) = super::env::sampled_owner(rt, key) else { continue };
            if self.compiled.contains(&id) { continue; }
            let Some((module, region, entries)) = super::env::sampled_image(rt, id, key) else { continue };
            let mut selected = Vec::new();
            for entry in entries.iter() {
                let decl = entry.downcast::<IrDecl>().expect("an IR declaration");
                let IrDeclView::Fdecl(f) = decl.view() else { continue };
                if decl.addr().wrapping_sub(region.begin) >= region.size || f.xs().is_empty() { continue; }
                let k = super::env::ir_name_key_ref(f.f().erase());
                if self.hits.get(&k).is_some_and(|&n| n >= Self::HOT / 4)
                    && super::env::sampled_owner(rt, k) == Some(id)
                    && rt.runs_from_ir(f.f())
                {
                    selected.push(decl);
                }
            }
            processed += 1;
            if selected.is_empty() {
                region.release_pages();
                continue;
            }
            self.compiled.insert(id);
            let image = lean_rt::native::Image { hash: region.fingerprint, begin: region.begin, size: region.size };
            let name = module.split('.').fold(lean_rt::name::anonymous(), lean_rt::name::cached_name_str);
            let code = lean_native::hot_code(name, &selected, &image);
            let lib = cache_dir().join("native/precompiled").join(format!("{}.so", code.key));
            let job = HotImage { module, region, selected, lib };
            if lean_native::used(&job.lib) {
                job.install(rt);
            } else {
                region.release_pages();
                self.waiting.push_back((HotJob { code, lib: job.lib.clone() }, job));
            }
        }
        processed
    }

    /// Hand off one library at a time so parallel imports never run multiple compilers.
    pub fn assign(&mut self, lane: usize) -> Option<HotJob> {
        if self.assigned.is_some() { return None; }
        let (job, image) = self.waiting.pop_front()?;
        self.assigned = Some((lane, image));
        Some(job)
    }

    pub fn finish(&mut self, lane: usize) {
        if let Some((_, image)) = self.assigned.take_if(|(i, _)| *i == lane) {
            self.finished.push(image);
        }
    }

    pub fn has_finished(&self) -> bool { !self.finished.is_empty() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hot_imports_require_repeated_use() {
        let mut hot = HotImports::default();
        for _ in 0..63 {
            assert!(!hot.sample([1; 16], u32::MAX));
            assert!(!hot.sample([2; 16], 2));
        }
        assert!(hot.sample([1; 16], u32::MAX));
        assert!(!hot.sample([1; 16], u32::MAX));
        assert!(!hot.sample([2; 16], 2));
    }

    #[test]
    fn failed_hot_job_releases_the_compiler_without_a_learned_report() {
        use lean_rt::obj::Obj;
        let dir = std::env::temp_dir().join(format!("leap-hot-job-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("ir");
        let bytes = lean_rt::region::compact(Obj::string("image").borrow(), 0x5600_0000_0000, &mut |_| unreachable!()).unwrap().bytes;
        std::fs::write(&path, &bytes).unwrap();
        let region = lean_rt::region::map_section(&path, &std::fs::File::open(&path).unwrap(), 0, bytes.len(), blake3::hash(&bytes).as_bytes()).unwrap();
        let mut hot = HotImports::default();
        for module in ["First", "Second"] {
            let code = lean_native::ModuleCode { ll: String::new(), key: module.to_owned() };
            // A regular file in place of the cache directory makes compilation fail before invoking LLVM.
            let lib = path.join(module);
            let image = HotImage { module: module.into(), selected: vec![], region, lib: lib.clone() };
            hot.waiting.push_back((HotJob { code, lib }, image));
        }
        let job = hot.assign(3).unwrap();
        assert!(job.build().is_err());
        hot.finish(1);
        assert!(hot.assign(1).is_none());
        hot.finish(3);
        hot.finish(3);
        assert!(hot.has_finished());
        assert_eq!(hot.finished.len(), 1);
        assert_eq!(hot.assign(1).unwrap().code.key, "Second");
        std::fs::remove_dir_all(dir).unwrap();
    }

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
        std::fs::write(root.join("pkg_Foo_Bar.so"), b"").unwrap();
        std::fs::write(root.join("unrelated.txt"), b"").unwrap();

        let mut cache = StockPrecompiledCache::default();
        assert_eq!(cache.contains(&olean_hit, "Foo.Bar"), stock_precompiled(&olean_hit, "Foo.Bar"));
        assert!(cache.contains(&olean_hit, "Foo.Bar"));
        assert_eq!(cache.contains(&olean_miss, "Foo.Baz"), stock_precompiled(&olean_miss, "Foo.Baz"));
        assert!(!cache.contains(&olean_miss, "Foo.Baz"));
        assert_eq!(cache.so_files.len(), 1);
        assert_eq!(cache.so_files[&root], vec!["pkg_Foo_Bar.so"]);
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
}
