//! An interpreter for an import closure: every IR declaration, externs resolved to primitives or to their
//! `@[export]` implementations, and `[init]` declarations bound to their initializers.
#![deny(unsafe_code)]
use crate::images::Images;
use crate::interp::{Host, Rt, SharedImports};
use crate::name::to_string as name_to_string;
mod directory;
mod scan;
pub(crate) use directory::{FunctionIndex, MappedRows, Regions};
use crate::obj::*;
use crate::region;
use crate::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};

/// Module index in `im` owning IR declaration address `addr`, building `Regions` lazily on first query.
fn module_of(regions: &mut Option<directory::Regions>, im: &Images, addr: usize) -> Option<u32> {
    let r = regions.get_or_insert_with(|| directory::Regions::new(im));
    r.locate(addr)
        .filter(|loc| loc.region != u32::MAX)
        .map(|loc| loc.region / 2)
}

/// The `ParametricAttribute` entries `(declName, value)` of extension `ext` in modules `range` of `im`.
fn parametric_range(im: &Images, ext: &str, range: std::ops::Range<usize>) -> Result<Vec<(usize, Ref<'static, lean::Name>, Ref<'static>)>, region::Error> {
    let mut v = Vec::new();
    for (i, es) in im.ir_extension_entries_range(ext, range)? {
        for k in 0..es.array_size() {
            let p = es.array_get(k);
            let decl = p.field(0).downcast::<lean::Name>().map_err(region::Error::Format)?;
            v.push((i, decl, p.field(1)));
        }
    }
    Ok(v)
}

/// Build the interpreter for these imported images. `setup` registers the host's overrides. The initializers
/// (`[builtin_init]`, then `[init]`, each in import order) are listed in `init_order`, for [`Rt::run_inits`], with their
/// images in `init_origins`. The IR of the images `first` marks registers before the others': the runtime's functions are
/// named, a name's first declaration its function, so that of a running program's own import closure is the program's,
/// whatever other image of its set declares the same name. A module the program imports at run time that calls such a
/// name of its own gets the program's: stock interprets each environment's declarations apart.
pub fn load<H: Host>(host: H, im: Images, first: &[bool], setup: impl FnOnce(&mut Rt<H>)) -> Result<(Rt<H>, Images), region::Error> {
    let mut rt = Rt::new(host);
    crate::prims::register(&mut rt);
    setup(&mut rt);
    let cache = directory::Cache::new(&rt, &im, first);
    rt.directory_key = cache.as_ref().map(|c| c.key);
    if let Some(cache) = &cache && cache.restore(&mut rt, &im)? {
        rt.fns.finish_imports();
        return Ok((rt, im));
    }
    let prefix = if let Some(cache) = &cache { cache.restore_prefix(&mut rt, &im)? } else { None };
    if let Some(p) = &prefix && p.modules == im.modules().len() {
        // Exact hit from another startup search directory (e.g., prebuilt `<toolchain>/startup`).
        if let Some(cache) = &cache {
            let _ = cache.save_and_map(&mut rt, &im, Some(p), p.exports.clone())?;
        }
        rt.fns.finish_imports();
        return Ok((rt, im));
    }
    let linked = link(&mut rt, &im, first, cache.as_ref(), prefix.as_ref())?;
    publish(&mut rt, &im, cache.as_ref(), prefix.as_ref(), linked)?;
    Ok((rt, im))
}

/// What [`link`] leaves to publish: the `@[export]` symbols, and the directory it linked privately, if it did.
struct Linked {
    exports: Vec<(String, u32)>,
    private: Option<directory::Private>,
}

/// Link the IR declarations of `im`'s modules after those of `prefix` (restored over `rt`, or none), their externs
/// to `@[export]` implementations and their initializers. With a cache to publish to, the functions they add are
/// linked privately, without a function of their own each, unless `rt` must see each declaration added.
fn link<H: Host>(
    rt: &mut Rt<H>, im: &Images, first: &[bool], cache: Option<&directory::Cache>, prefix: Option<&directory::PrefixRestore>,
) -> Result<Linked, region::Error> {
    let start_mod = prefix.map_or(0, |p| p.modules);
    let start_fn = prefix.map_or(0, |p| p.fns);
    // A cold uncached IR scan maps and prefaults the uncached suffix concurrently first.
    let suffix_len = im.modules().len().saturating_sub(start_mod);
    if suffix_len >= 32 {
        let workers = std::thread::available_parallelism().map_or(1, usize::from).clamp(1, 8);
        if workers > 1 {
            let next = std::sync::atomic::AtomicUsize::new(start_mod);
            leap_sys::process::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| loop {
                        let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= im.modules().len() { break; }
                        let ir = im.ir(idx);
                        if let Some(r) = ir.undisplaced_range() { r.prefetch(); }
                        if let Some(r) = im.modules()[idx].ir_sig.and_then(|s| s.undisplaced_range()) { r.prefetch(); }
                    });
                }
            });
        } else {
            for idx in start_mod..im.modules().len() {
                let ir = im.ir(idx);
                if let Some(r) = ir.undisplaced_range() { r.prefetch(); }
                if let Some(r) = im.modules()[idx].ir_sig.and_then(|s| s.undisplaced_range()) { r.prefetch(); }
            }
        }
    }
    // Record all cross-module duplicate declarations/exports and cross-module extern/init links
    // unconditionally (without consulting header import edges, which are outside the startup cache key)
    // so cached directories remain valid across import-edge changes and callers filter by their own scope.
    let mut dup_collisions: FxHashSet<(u32, u32)> = prefix
        .map(|p| p.ir_dup_collisions.iter().copied().collect())
        .unwrap_or_default();
    let mut extern_links: FxHashSet<(u32, u32)> = prefix
        .map(|p| p.extern_links.iter().copied().collect())
        .unwrap_or_default();
    let mut regions: Option<directory::Regions> = None;
    let mut private = None;
    if let Some(cache) = cache && cache.is_writable() && rt.links_directory_privately() {
        let sig_base = prefix.map_or(0, directory::PrefixRestore::signatures_len);
        let regions = regions.get_or_insert_with(|| directory::Regions::new(im));
        let scanned = scan::link(rt, im, first, start_mod, sig_base, regions, &mut dup_collisions)?;
        // A primitive that disagrees with its declaration fails the load before its directory is published.
        rt.refuse_signature_errors();
        private = cache.install_private(rt, im, prefix, scanned)?;
    }
    if private.is_none() {
        let marked = |i: usize| first.get(i).copied().unwrap_or(false);
        for pass in [true, false] {
            for i in start_mod..im.modules().len() {
                if marked(i) != pass { continue; }
                if let Some(ds) = im.ir_decls(i) {
                    for d in ds.iter() {
                        if let Some(existing_id) = rt.add_ir_decl_checked(d)
                            && let Some(addr) = rt.fns.quick_decl_addr(existing_id as usize)
                            && let Some(first_mod) = module_of(&mut regions, im, addr)
                            && first_mod != i as u32
                        {
                            let pair = (first_mod.min(i as u32), first_mod.max(i as u32));
                            dup_collisions.insert(pair);
                        }
                    }
                }
            }
        }
        rt.refuse_signature_errors();
    }
    rt.link_reduced();
    let mut exports: FxHashMap<String, u32> = FxHashMap::default();
    if let Some(p) = prefix {
        for (sym, id) in &p.exports {
            exports.insert(sym.clone(), *id);
        }
    }
    let mut new_exports: FxHashMap<String, u32> = FxHashMap::default();
    let mut colliding_exports: rustc_hash::FxHashSet<String> = Default::default();
    for (mod_i, decl, sym) in parametric_range(im, "Lean.exportAttr", start_mod..im.modules().len())? {
        if let Some(id) = rt.find_name(decl) {
            let sym = name_to_string(sym.downcast::<lean::Name>().map_err(region::Error::Format)?);
            if let Some(prev_id) = exports.insert(sym.clone(), id)
                && prev_id != id
                && let Some(prev_addr) = rt.fns.quick_decl_addr(prev_id as usize)
                && let Some(first_mod) = module_of(&mut regions, im, prev_addr)
                && first_mod != mod_i as u32
            {
                let pair = (first_mod.min(mod_i as u32), first_mod.max(mod_i as u32));
                dup_collisions.insert(pair);
                colliding_exports.insert(sym.clone());
            }
            new_exports.insert(sym, id);
        }
    }
    for sym in &colliding_exports {
        exports.remove(sym);
        new_exports.remove(sym);
    }
    if start_fn > 0 && !colliding_exports.is_empty() {
        for f in 0..start_fn {
            if !rt.fns.quick_slot_meta(f).1 {
                continue;
            }
            let hits = rt.fns[f]
                .head
                .as_ref()
                .and_then(|h| h.extern_symbols())
                .is_some_and(|syms| syms.iter().any(|s| colliding_exports.contains(s)));
            if hits {
                rt.unlink_export(f as u32);
            }
        }
    }
    // Link externs in newly scanned functions against all exports (only externs' signatures are read).
    for f in start_fn..rt.fns.len() {
        if !rt.fns.quick_slot_meta(f).1 {
            continue;
        }
        let syms = match &rt.fns[f].head {
            Some(h) => h.extern_symbols().unwrap_or_default().to_vec(),
            None => continue,
        };
        for s in syms {
            if let Some(&imp) = exports.get(&s) {
                if let (Some(f_addr), Some(imp_addr)) = (
                    rt.fns.quick_decl_addr(f),
                    rt.fns.quick_decl_addr(imp as usize),
                ) && let (Some(consumer_mod), Some(provider_mod)) = (
                    module_of(&mut regions, im, f_addr),
                    module_of(&mut regions, im, imp_addr),
                ) && provider_mod != consumer_mod
                {
                    extern_links.insert((provider_mod, consumer_mod));
                }
                rt.export(f as u32, imp);
            }
        }
    }
    // Only if new exports were added in `start_mod..`, check earlier externs (using packed `is_extern`, zero IR page reads).
    if start_fn > 0 && !new_exports.is_empty() {
        for f in 0..start_fn {
            if !rt.fns.quick_slot_meta(f).1 {
                continue;
            }
            let syms = match &rt.fns[f].head {
                Some(h) => h.extern_symbols().unwrap_or_default().to_vec(),
                None => continue,
            };
            for s in syms {
                if let Some(&imp) = new_exports.get(&s) {
                    if let (Some(f_addr), Some(imp_addr)) = (
                        rt.fns.quick_decl_addr(f),
                        rt.fns.quick_decl_addr(imp as usize),
                    ) && let (Some(consumer_mod), Some(provider_mod)) = (
                        module_of(&mut regions, im, f_addr),
                        module_of(&mut regions, im, imp_addr),
                    ) && provider_mod != consumer_mod
                    {
                        extern_links.insert((provider_mod, consumer_mod));
                    }
                    rt.export(f as u32, imp);
                }
            }
        }
    }
    // An initializer's declaration, and its initializing function, have IR in the image that declares them: one
    // without is a broken image, on which stock's import fails too.
    let missing = |what: &str, ext: &str, d: Ref<'_, lean::Name>| region::Error::Format(format!("{ext}: {what} {} has no IR declaration", name_to_string(d)));
    let mut new_builtin_order = Vec::new();
    let mut new_builtin_origins = Vec::new();
    for (image, decl, init) in parametric_range(im, "Lean.builtinInitAttr", start_mod..im.modules().len())? {
        let d = rt.find_name(decl).ok_or_else(|| missing("the declaration", "Lean.builtinInitAttr", decl))?;
        if let Some(d_addr) = rt.fns.quick_decl_addr(d as usize)
            && let Some(decl_mod) = module_of(&mut regions, im, d_addr)
            && decl_mod != image as u32
        {
            extern_links.insert((image as u32, decl_mod));
        }
        if !init.is_scalar() {
            let init = init.downcast::<lean::Name>().map_err(region::Error::Format)?;
            let i = rt.find_name(init).ok_or_else(|| missing("the initializer", "Lean.builtinInitAttr", init))?;
            rt.inits.insert(d, i);
        }
        new_builtin_order.push(d);
        new_builtin_origins.push((image, false));
    }
    if !new_builtin_order.is_empty() {
        let split = rt.init_origins.iter().position(|&(_, regular)| regular).unwrap_or(rt.init_origins.len());
        rt.init_order.splice(split..split, new_builtin_order);
        rt.init_origins.splice(split..split, new_builtin_origins);
    }
    for (image, decl, init) in parametric_range(im, "Lean.regularInitAttr", start_mod..im.modules().len())? {
        let d = rt.find_name(decl).ok_or_else(|| missing("the declaration", "Lean.regularInitAttr", decl))?;
        if let Some(d_addr) = rt.fns.quick_decl_addr(d as usize)
            && let Some(decl_mod) = module_of(&mut regions, im, d_addr)
            && decl_mod != image as u32
        {
            extern_links.insert((image as u32, decl_mod));
        }
        if !init.is_scalar() {
            let init = init.downcast::<lean::Name>().map_err(region::Error::Format)?;
            let i = rt.find_name(init).ok_or_else(|| missing("the initializer", "Lean.regularInitAttr", init))?;
            rt.inits.insert(d, i);
        }
        rt.init_order.push(d);
        rt.init_origins.push((image, true));
    }
    let mut ir_dup_collisions: Vec<(u32, u32)> = dup_collisions.into_iter().collect();
    ir_dup_collisions.sort_unstable();
    rt.ir_dup_collisions = ir_dup_collisions;
    let mut sorted_links: Vec<(u32, u32)> = extern_links.into_iter().collect();
    sorted_links.sort_unstable();
    rt.extern_links = sorted_links;
    rt.export_symbols = std::sync::Arc::new(exports.clone());
    Ok(Linked { exports: exports.into_iter().collect(), private })
}

/// Publish the directory [`link`] linked to the cache, and seal it as `rt`'s imports.
fn publish<H: Host>(
    rt: &mut Rt<H>, im: &Images, cache: Option<&directory::Cache>, prefix: Option<&directory::PrefixRestore>, linked: Linked,
) -> Result<(), region::Error> {
    if let Some(private) = linked.private {
        let cache = cache.expect("a private directory links for a cache");
        cache.publish_private(rt, im, prefix, private, linked.exports)?;
        rt.fns.finish_imports();
        return Ok(());
    }
    let mapped = match cache {
        Some(cache) => cache.save_and_map(rt, im, prefix, linked.exports)?,
        None => false,
    };
    rt.fns.finish_imports();
    if !mapped {
        rt.compact_imported_index();
    }
    Ok(())
}

/// Build a runtime over an already linked import directory from another runtime in this process.
pub fn load_shared<H: Host>(host: H, im: Images, shared: SharedImports<H>, setup: impl FnOnce(&mut Rt<H>)) -> (Rt<H>, Images) {
    let mut rt = Rt::new(host);
    crate::prims::register(&mut rt);
    setup(&mut rt);
    rt.install_shared_imports(shared);
    (rt, im)
}

/// Pre-validated dynamic IR link ready to commit into `rt` via [`apply_dynamic`].
pub struct PreparedDynamic<H: Host>(PreparedDynamicInner<H>);

/// Result of committing a [`PreparedDynamic`] into `rt`.
pub struct AppliedDynamic {
    /// `(global_fn_id, local_image_idx, is_regular)` for every `[builtin_init]` and `[init]`
    /// declaration newly bound in `rt` (including any previously headless placeholders filled).
    pub new_inits: Vec<(u32, usize, bool)>,
    /// Colliding `(local_mod_a, local_mod_b)` image pairs within the newly linked `Images`
    /// (for rebuilding `dep_dup_owners` across the active dynamic set).
    pub ir_dup_collisions: Vec<(u32, u32)>,
}

enum PreparedDynamicInner<H: Host> {
    Mapped(directory::PreparedMappedDynamic<H>),
    Direct {
        im: Images,
        ir_dup_collisions: Vec<(u32, u32)>,
    },
}

/// Prepare additional modules from `im` for linking into a running `rt` without mutating `rt` or
/// disturbing any existing `FnId`s (`0..base_fn`). All I/O, validation, and cold directory builds
/// happen here; committing the returned [`PreparedDynamic`] via [`apply_dynamic`] updates `rt`.
pub fn prepare_dynamic<H: Host>(
    rt: &Rt<H>,
    im: &Images,
    mut scratch_host: impl FnMut() -> H,
    mut setup: impl FnMut(&mut Rt<H>),
) -> Result<PreparedDynamic<H>, region::Error> {
    if let Some(cache) = directory::Cache::new_dynamic(rt, im) {
        if let Some(prepared) = cache.prepare_dynamic(rt, im)? {
            return Ok(PreparedDynamic(PreparedDynamicInner::Mapped(prepared)));
        }
        // Cold miss: build and publish `ir-functions.bin` once via a scratch runtime (reusing any
        // matching toolchain prefix cache), then map the published directory against `&rt`.
        let (scratch_rt, _) = load(scratch_host(), im.clone(), &[], &mut setup)?;
        if let Some(prepared) = cache.prepare_dynamic(rt, im)? {
            return Ok(PreparedDynamic(PreparedDynamicInner::Mapped(prepared)));
        }
        return Ok(PreparedDynamic(PreparedDynamicInner::Direct {
            im: im.clone(),
            ir_dup_collisions: scratch_rt.ir_dup_collisions,
        }));
    }
    // Uncached fallback: validate IR declarations, signatures, exports, and initializers on a
    // disposable scratch runtime before committing anything to `rt`.
    let (scratch_rt, _) = load(scratch_host(), im.clone(), &[], &mut setup)?;
    Ok(PreparedDynamic(PreparedDynamicInner::Direct {
        im: im.clone(),
        ir_dup_collisions: scratch_rt.ir_dup_collisions,
    }))
}

/// Commit a [`PreparedDynamic`] into `rt`, returning newly bound initializers and colliding image
/// pairs within `im`.
///
/// The mapped path is strictly infallible; the uncached direct fallback was validated on a scratch
/// runtime in [`prepare_dynamic`] and panics only if `rt` disagrees with that validation.
pub fn apply_dynamic<H: Host>(rt: &mut Rt<H>, prepared: PreparedDynamic<H>) -> AppliedDynamic {
    match prepared.0 {
        PreparedDynamicInner::Mapped(mapped) => {
            let (new_inits, ir_dup_collisions) = mapped.apply(rt);
            AppliedDynamic { new_inits, ir_dup_collisions }
        }
        PreparedDynamicInner::Direct { im, ir_dup_collisions } => {
            let base_fn = rt.fns.len() as u32;
            let headless_before: FxHashSet<u32> = rt.fns.headless_ids().into_iter().collect();
            for i in 0..im.modules().len() {
                if let Some(ds) = im.ir_decls(i) {
                    for d in ds.iter() {
                        let _ = rt.add_ir_decl_checked(d);
                    }
                }
            }
            let filled_placeholders: FxHashSet<u32> = headless_before
                .into_iter()
                .filter(|&id| rt.fns.has_head(id as usize))
                .collect();
            rt.refuse_signature_errors();
            rt.link_reduced();
            let mut new_exports: Vec<(String, u32)> = Vec::new();
            for (_mod_i, decl, sym) in parametric_range(&im, "Lean.exportAttr", 0..im.modules().len())
                .expect("validated during prepare_dynamic")
            {
                if let Some(id) = rt.find_name(decl) {
                    let sym = name_to_string(sym.downcast::<lean::Name>().expect("validated export name"));
                    if !rt.export_symbols.contains_key(&sym) {
                        new_exports.push((sym, id));
                    }
                }
            }
            if !new_exports.is_empty() {
                let exports = std::sync::Arc::make_mut(&mut rt.export_symbols);
                for (sym, imp) in &new_exports {
                    exports.entry(sym.clone()).or_insert(*imp);
                }
            }
            for f in ((base_fn as usize)..rt.fns.len()).chain(filled_placeholders.iter().map(|&id| id as usize)) {
                if !rt.fns.quick_slot_meta(f).1 {
                    continue;
                }
                let syms = match &rt.fns[f].head {
                    Some(h) => h.extern_symbols().unwrap_or_default().to_vec(),
                    None => continue,
                };
                for s in syms {
                    if let Some(&imp) = rt.export_symbols.get(&s) {
                        rt.export(f as u32, imp);
                    }
                }
            }
            let mut new_inits = Vec::new();
            for (ext, is_regular) in [("Lean.builtinInitAttr", false), ("Lean.regularInitAttr", true)] {
                for (image, decl, init) in parametric_range(&im, ext, 0..im.modules().len())
                    .expect("validated during prepare_dynamic")
                {
                    let d = rt.find_name(decl).expect("validated init decl");
                    if d < base_fn && !filled_placeholders.contains(&d) {
                        continue;
                    }
                    if !init.is_scalar() {
                        let init = init.downcast::<lean::Name>().expect("validated init name");
                        let i = rt.find_name(init).expect("validated init fn");
                        rt.inits.insert(d, i);
                    }
                    new_inits.push((d, image, is_regular));
                }
            }
            AppliedDynamic { new_inits, ir_dup_collisions }
        }
    }
}

/// Convenience wrapper for tests: prepare and apply dynamic modules in one step.
#[cfg(test)]
pub fn link_dynamic<H: Host>(
    rt: &mut Rt<H>,
    im: &Images,
    scratch_host: impl FnMut() -> H,
    setup: impl FnMut(&mut Rt<H>),
) -> Result<Vec<(u32, usize, bool)>, region::Error> {
    let prepared = prepare_dynamic(rt, im, scratch_host, setup)?;
    Ok(apply_dynamic(rt, prepared).new_inits)
}
