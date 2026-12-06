//! An interpreter for an import closure: every IR declaration, externs resolved to primitives or to their
//! `@[export]` implementations, and `[init]` declarations bound to their initializers.
use crate::images::Images;
use crate::interp::{Host, Rt, SharedImports};
use crate::name::name_string;
mod directory;
pub(crate) use directory::FunctionIndex;
use crate::obj::*;
use crate::region;
use rustc_hash::FxHashMap;

/// The `ParametricAttribute` entries `(declName, value)` of extension `ext` in modules `range` of `im`.
fn parametric_range(im: &Images, ext: &str, range: std::ops::Range<usize>) -> Result<Vec<(usize, O, O)>, region::Error> {
    let mut v = Vec::new();
    for (i, es) in im.ir_extension_entries_range(ext, range)? {
        for k in 0..unsafe { array_size(es) } {
            let p = unsafe { array_get(es, k) };
            v.push(unsafe { (i, ctor_get(p, 0), ctor_get(p, 1)) });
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
            let _ = cache.save(&rt, &im, Some(p), p.exports.clone())?;
        }
        rt.fns.finish_imports();
        return Ok((rt, im));
    }
    let start_mod = prefix.as_ref().map_or(0, |p| p.modules);
    let start_fn = prefix.as_ref().map_or(0, |p| p.fns);
    let marked = |i: usize| first.get(i).copied().unwrap_or(false);
    for pass in [true, false] {
        for (i, m) in im.modules().iter().enumerate().skip(start_mod) {
            if marked(i) != pass { continue; }
            if let Some(ds) = Images::entries(m.ir.root, "Lean.IR.declMapExt") {
                for k in 0..unsafe { array_size(ds) } {
                    rt.add_decl(unsafe { array_get(ds, k) });
                }
            }
        }
    }
    rt.refuse_signature_errors();
    rt.link_reduced();
    let mut exports: FxHashMap<String, u32> = FxHashMap::default();
    if let Some(p) = &prefix {
        for (sym, id) in &p.exports {
            exports.insert(sym.clone(), *id);
        }
    }
    let mut new_exports: FxHashMap<String, u32> = FxHashMap::default();
    for (_, decl, sym) in parametric_range(&im, "Lean.exportAttr", start_mod..im.modules().len())? {
        if let Some(id) = rt.find(decl) {
            let sym = name_string(sym);
            exports.insert(sym.clone(), id);
            new_exports.insert(sym, id);
        }
    }
    // Link externs in newly scanned functions against all exports.
    for f in start_fn..rt.fns.len() {
        let syms = match &rt.fns[f].head {
            Some(h) => h.extern_symbols().unwrap_or_default().to_vec(),
            None => continue,
        };
        for s in syms {
            if let Some(&imp) = exports.get(&s) {
                rt.export(f as u32, imp);
            }
        }
    }
    // Only if new exports were added in `start_mod..`, check earlier externs (using packed `is_extern`, zero IR page reads).
    if start_fn > 0 && !new_exports.is_empty() {
        for f in 0..start_fn {
            let syms = match &rt.fns[f].head {
                Some(h) if h.is_extern() => h.extern_symbols().unwrap_or_default().to_vec(),
                _ => continue,
            };
            for s in syms {
                if let Some(&imp) = new_exports.get(&s) {
                    rt.export(f as u32, imp);
                }
            }
        }
    }
    // An initializer's declaration, and its initializing function, have IR in the image that declares them: one
    // without is a broken image, on which stock's import fails too.
    let missing = |what: &str, ext: &str, d: O| region::Error::Format(format!("{ext}: {what} {} has no IR declaration", name_string(d)));
    let mut new_builtin_order = Vec::new();
    let mut new_builtin_origins = Vec::new();
    for (image, decl, init) in parametric_range(&im, "Lean.builtinInitAttr", start_mod..im.modules().len())? {
        let d = rt.find(decl).ok_or_else(|| missing("the declaration", "Lean.builtinInitAttr", decl))?;
        if !is_scalar(init) {
            let i = rt.find(init).ok_or_else(|| missing("the initializer", "Lean.builtinInitAttr", init))?;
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
    for (image, decl, init) in parametric_range(&im, "Lean.regularInitAttr", start_mod..im.modules().len())? {
        let d = rt.find(decl).ok_or_else(|| missing("the declaration", "Lean.regularInitAttr", decl))?;
        if !is_scalar(init) {
            let i = rt.find(init).ok_or_else(|| missing("the initializer", "Lean.regularInitAttr", init))?;
            rt.inits.insert(d, i);
        }
        rt.init_order.push(d);
        rt.init_origins.push((image, true));
    }
    let exports_vec: Vec<(String, u32)> = exports.into_iter().collect();
    let saved_names = if let Some(cache) = cache { cache.save(&rt, &im, prefix.as_ref(), exports_vec)? } else { None };
    rt.fns.finish_imports();
    rt.compact_imported_index(saved_names);
    Ok((rt, im))
}

/// Build a runtime over an already linked import directory from another runtime in this process.
pub fn load_shared<H: Host>(host: H, im: Images, shared: SharedImports<H>, setup: impl FnOnce(&mut Rt<H>)) -> (Rt<H>, Images) {
    let mut rt = Rt::new(host);
    crate::prims::register(&mut rt);
    setup(&mut rt);
    rt.install_shared_imports(shared);
    (rt, im)
}
