//! The images of an import closure: each module's `.ir` (with `.ir.sig`) and, on demand, its `.olean`
//! parts, found on a search path laid out as Lean's `LEAN_PATH` (`A/B/C.ir` for module `A.B.C`).
use crate::name::{Comp, NameKey, name_components, name_string};
use crate::obj::*;
use crate::region::{self, Region, module_data};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::sync::atomic::{AtomicUsize, Ordering};
use rustc_hash::FxHashMap;

pub struct Module {
    pub name: O,
    pub ir: Region,
    pub ir_sig: Option<Region>,
    /// `.olean`, `.olean.server`, `.olean.private`, once loaded.
    olean: OnceLock<[Region; 3]>,
    /// Cold compiler/LSP `.olean` parts (`Section::ColdEntries`), when separated from `olean`.
    cold_olean: Option<[Region; 3]>,
    pub path: PathBuf,
    /// For a module whose `.olean` parts are provided and whose IR is the search path's, the image built with that IR:
    /// its private `.olean` part (or, outside the module system, the IR's own `.olean`), once loaded.
    ir_olean: OnceLock<Region>,
    ir_provided: bool,
}

// SAFETY: names are made persistent at import, region mappings live for the process, and
// the mutable fields publish each module's mapped parts once.
unsafe impl Send for Module {}
unsafe impl Sync for Module {}

impl Module {
    pub fn mapped_olean(&self) -> Option<[Region; 3]> { self.olean.get().copied() }
    pub fn mapped_cold_olean(&self) -> Option<[Region; 3]> { self.cold_olean }
}

/// A module's image made from elsewhere than its `.olean` and `.ir` on the search path (an artifact of our own build):
/// its `.olean` parts, and its IR unless the module's `.ir` on the search path is to be loaded as its IR. A root is a
/// `ModuleData`; the IR's imports are the module's.
pub struct Provided {
    pub ir: Option<Region>,
    pub olean: [Region; 3],
    pub cold_olean: Option<[Region; 3]>,
    pub path: PathBuf,
}

/// Nonempty directory rows are kept in module order. A null slot denotes a missing entry.
pub type ImageEntries = FxHashMap<Arc<str>, Vec<(usize, [O; 2])>>;

struct Directory(ImageEntries);
// SAFETY: each non-null entry points into a permanent image mapping.
unsafe impl Send for Directory {}
unsafe impl Sync for Directory {}

struct MappedImages {
    modules: Vec<Module>,
    generation: AtomicUsize,
    mapping: Mutex<()>,
    entries: OnceLock<Directory>,
    indexing: Mutex<()>,
    ir_entries: OnceLock<Directory>,
    ir_indexing: Mutex<()>,
}

#[derive(Clone)]
pub struct Images {
    search: Arc<[PathBuf]>,
    mapped: Arc<MappedImages>,
    pub registration_cache: Option<(PathBuf, blake3::Hash)>,
    /// Startup cache roots (`~/.cache/leap/startup` and any prebuilt `<toolchain>/startup`) searched for
    /// exact or longest-prefix `ir-functions.bin` caches.
    pub startup_search_dirs: Vec<PathBuf>,
}

fn rel_path(n: Ref<'_, crate::views::Name>) -> PathBuf {
    let mut p = PathBuf::new();
    for c in name_components(n) {
        match c {
            Comp::Str(s) => p.push(s),
            Comp::Num(k) => p.push(k.to_string()),
        }
    }
    p
}

impl Images {
    pub fn new(search: Vec<PathBuf>) -> Self {
        Images {
            search: search.into(),
            mapped: Arc::new(MappedImages {
                modules: Vec::new(), generation: AtomicUsize::new(1), mapping: Mutex::new(()),
                entries: OnceLock::new(), indexing: Mutex::new(()),
                ir_entries: OnceLock::new(), ir_indexing: Mutex::new(()),
            }),
            registration_cache: None,
            startup_search_dirs: Vec::new(),
        }
    }

    pub fn modules(&self) -> &[Module] { &self.mapped.modules }

    /// Changes when another immutable object region is mapped.
    pub fn generation(&self) -> usize { self.mapped.generation.load(Ordering::Acquire) }

    /// Append the active image ranges and return their generation.
    pub fn mapped_ranges(&self, ranges: &mut Vec<(usize, usize)>) -> usize {
        let _mapping = self.mapped.mapping.lock().unwrap();
        ranges.extend(self.modules().iter().flat_map(|module| {
            std::iter::once(module.ir).chain(module.ir_sig).chain(module.mapped_olean().into_iter().flatten())
                .chain(module.cold_olean.into_iter().flatten())
                .chain(module.ir_olean.get().copied())
        }).map(|region| (region.begin, region.begin + region.size)));
        self.generation()
    }

    /// The images of `roots` and their imports, a module `provided` gives taken from it.
    pub fn imported(search: Vec<PathBuf>, roots: &[O], provided: &mut dyn FnMut(&str) -> Option<Provided>) -> Result<Self, region::Error> {
        let mut images = Self::new(search);
        let modules = images.read_imports(roots, provided)?;
        let mapped = Arc::get_mut(&mut images.mapped).expect("unpublished images");
        *mapped.generation.get_mut() += modules.len();
        mapped.modules = modules;
        Ok(images)
    }

    /// The first array of each extension in each public and private image, in import order.
    pub fn entry_directory(&self) -> Result<&ImageEntries, region::Error> {
        let images = &self.mapped;
        if let Some(directory) = images.entries.get() { return Ok(&directory.0); }
        let _indexing = images.indexing.lock().unwrap();
        if let Some(directory) = images.entries.get() { return Ok(&directory.0); }
        let directory = self.scan_entries_range(0..self.modules().len())?;
        Ok(&images.entries.get_or_init(|| Directory(directory)).0)
    }

    fn collect_root_entries(
        root: O,
        module: usize,
        side: usize,
        names: &mut FxHashMap<NameKey, Arc<str>>,
        directory: &mut ImageEntries,
    ) {
        let entries = unsafe { ctor_get(root, module_data::ENTRIES) };
        for k in 0..unsafe { array_size(entries) } {
            let pair = unsafe { array_get(entries, k) };
            let name = unsafe { ctor_get(pair, 0) };
            let text = names.entry(NameKey(name)).or_insert_with(|| Arc::from(name_string(name)));
            let rows = directory.entry(Arc::clone(text)).or_default();
            if rows.last().is_none_or(|r| r.0 != module) {
                rows.push((module, [std::ptr::null_mut(); 2]));
            }
            let slot = &mut rows.last_mut().unwrap().1[side];
            if slot.is_null() { *slot = unsafe { ctor_get(pair, 1) }; }
        }
    }

    /// Scan `ModuleData.entries` for modules in `range` only (used when extending a prefix startup cache
    /// without touching pages of earlier modules).
    pub fn scan_entries_range(&self, range: std::ops::Range<usize>) -> Result<ImageEntries, region::Error> {
        let mut directory = ImageEntries::default();
        let mut names = FxHashMap::default();
        for i in range {
            for parts in [Some(self.olean(i)?), self.modules()[i].cold_olean].into_iter().flatten() {
                for (side, part) in [0, 2].into_iter().enumerate() {
                    Self::collect_root_entries(parts[part].root, i, side, &mut names, &mut directory);
                }
            }
        }
        Ok(directory)
    }

    /// Scan `ModuleData.entries` of `Section::Ir` / `.ir` roots for modules in `range` only.
    pub fn scan_ir_entries_range(&self, range: std::ops::Range<usize>) -> Result<ImageEntries, region::Error> {
        let mut directory = ImageEntries::default();
        let mut names = FxHashMap::default();
        for i in range {
            Self::collect_root_entries(self.modules()[i].ir.root, i, 0, &mut names, &mut directory);
        }
        Ok(directory)
    }

    /// The first array of each extension in each module's IR image (`m.ir.root`), in import order.
    pub fn ir_entry_directory(&self) -> Result<&ImageEntries, region::Error> {
        let images = &self.mapped;
        if let Some(directory) = images.ir_entries.get() { return Ok(&directory.0); }
        let _indexing = images.ir_indexing.lock().unwrap();
        if let Some(directory) = images.ir_entries.get() { return Ok(&directory.0); }
        let directory = self.scan_ir_entries_range(0..self.modules().len())?;
        Ok(&images.ir_entries.get_or_init(|| Directory(directory)).0)
    }

    /// The entries of extension `ext` in module `module`'s IR image (`m.ir.root`), if any, without
    /// faulting IR pages for extensions not present in that module's IR section.
    pub fn ir_extension_entry(&self, ext: &str, module: usize) -> Result<Option<O>, region::Error> {
        let Some(rows) = self.ir_entry_directory()?.get(ext) else { return Ok(None); };
        Ok(rows.binary_search_by_key(&module, |&(m, _)| m).ok().map(|idx| rows[idx].1[0]).filter(|p| !p.is_null()))
    }

    pub fn extension_entries(&self, ext: &str) -> Result<&[(usize, [O; 2])], region::Error> {
        Ok(self.entry_directory()?.get(ext).map_or(&[], Vec::as_slice))
    }

    /// [`Images::extension_entries`] as arrays of `T`, each checked to hold `T`s ([`Ref::check_shape`]): each
    /// module's exported and private entries, when it has them.
    pub fn extension_entries_as<T: crate::verified::Shape>(&self, ext: &str) -> Result<Vec<(usize, [Option<Ref<'_, crate::view::Array<T>>>; 2])>, region::Error> {
        self.extension_entries(ext)?.iter().map(|&(i, arrays)| {
            let [public, private] = arrays.map(|a| (!a.is_null()).then(|| {
                // SAFETY: an entries array of a mapped image, which the images keep.
                unsafe { Ref::from_raw(a) }.check_shape::<crate::view::Array<T>>().map_err(region::Error::Format)
            }).transpose());
            Ok((i, [public?, private?]))
        }).collect()
    }

    /// The entries of extension `ext` in each module's image built with the IR the runtime loads, in module order:
    /// its private `.olean` part, but for a module whose `.olean` parts are provided and whose IR is the search path's,
    /// that IR's own image. The loader reads its initializers and exports from them, so that their names are the
    /// loaded IR's, while elaboration reads the provided parts.
    pub fn ir_extension_entries(&self, ext: &str) -> Result<Vec<(usize, O)>, region::Error> {
        self.ir_extension_entries_range(ext, 0..self.modules().len())
    }

    /// Like [`Images::ir_extension_entries`], restricted to modules in `range`.
    pub fn ir_extension_entries_range(&self, ext: &str, range: std::ops::Range<usize>) -> Result<Vec<(usize, O)>, region::Error> {
        if let Some(dir) = self.mapped.entries.get()
            && self.modules()[range.clone()].iter().all(|m| m.ir_provided)
        {
            let mut out = Vec::new();
            if let Some(rows) = dir.0.get(ext) {
                for &(i, [_, private]) in rows {
                    if range.contains(&i) && !private.is_null() {
                        out.push((i, private));
                    }
                }
            }
            return Ok(out);
        }
        let mut out = Vec::new();
        for i in range {
            let module = &self.modules()[i];
            let root = if module.ir_provided {
                self.olean(i)?[2].root
            } else if module.ir_sig.is_none() {
                module.ir.root
            } else {
                if module.ir_olean.get().is_none() {
                    let _mapping = self.mapped.mapping.lock().unwrap();
                    if module.ir_olean.get().is_none() {
                        let image = module_parts(&module.path)?[2];
                        self.mapped.generation.fetch_add(1, Ordering::Relaxed);
                        module.ir_olean.set(image).expect("the first IR image mapping of a module");
                    }
                }
                module.ir_olean.get().expect("loaded above").root
            };
            let found = Self::entries(root, ext).or_else(|| {
                if module.ir_provided {
                    module.cold_olean.and_then(|cold| Self::entries(cold[2].root, ext))
                } else {
                    None
                }
            });
            if let Some(es) = found {
                out.push((i, es));
            }
        }
        Ok(out)
    }

    pub fn index_entries(entries: O) -> FxHashMap<String, O> {
        // SAFETY: the caller lends an image's entries array, its `(Name × Array EnvExtensionEntry)` pairs.
        let entries = unsafe { Ref::from_raw(entries) };
        let mut index = FxHashMap::default();
        for pair in (0..entries.array_size()).map(|i| entries.array_get(i)) {
            // SAFETY: an entry's first component is its extension's name.
            index.entry(crate::name::to_string(unsafe { pair.field(0).cast() })).or_insert_with(|| pair.field(1).raw());
        }
        index
    }

    /// Install borrowed arrays from this module's mapped images. The mappings own them for the process lifetime.
    ///
    /// # Safety
    /// The arrays must remain live and available to other threads for the process lifetime.
    pub unsafe fn set_entry_directory(&mut self, entries: ImageEntries, ir_entries: ImageEntries) {
        let images = Arc::get_mut(&mut self.mapped).expect("setting the directory before sharing images");
        images.entries = OnceLock::from(Directory(entries));
        images.ir_entries = OnceLock::from(Directory(ir_entries));
    }

    /// The path of module `n` without extension: where its `.olean` is.
    fn locate(&self, n: Ref<'_, crate::views::Name>) -> Option<PathBuf> {
        let rel = rel_path(n);
        let mut candidate = PathBuf::new();
        for dir in self.search.iter() {
            candidate.clear();
            candidate.push(dir);
            candidate.push(&rel);
            candidate.set_extension("olean");
            if candidate.exists() {
                return Some(dir.join(&rel));
            }
        }
        None
    }

    fn locate_text(&self, n: &str) -> Option<PathBuf> {
        self.locate(Obj::<crate::views::Name>::of_str(n).borrow())
    }

    /// Load the IR of `roots` and everything they import, in import order (dependencies first), a module `provided`
    /// gives taken from it.
    fn read_imports(&self, roots: &[O], provided: &mut dyn FnMut(&str) -> Option<Provided>) -> Result<Vec<Module>, region::Error> {
        let mut modules = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        // Depth-first, post-order, with an explicit stack: (module, its image, next import index).
        type Image = (Region, Option<Region>, PathBuf, Option<([Region; 3], Option<[Region; 3]>, bool)>);
        let mut stack: Vec<(O, Option<Image>, usize)> = roots.iter().rev().map(|&r| (r, None, 0)).collect();
        while let Some((n, img, next)) = stack.pop() {
            let (ir, ir_sig, path, olean) = match img {
                Some(x) => x,
                None => {
                    if !seen.insert(NameKey(n)) {
                        continue;
                    }
                    let given = provided(&name_string(n));
                    let (ir, ir_sig, path) = match given.as_ref().and_then(|p| p.ir.map(|ir| (ir, p.path.clone()))) {
                        Some((ir, path)) => (ir, None, path),
                        None => {
                            // SAFETY: a module name, which the caller or the importing module's image keeps.
                            let Some(path) = self.locate(unsafe { Ref::from_raw(n).cast() }) else {
                                return Err(region::Error::Format(format!("module {} not found", name_string(n))));
                            };
                            // A module of the module system has its IR in `.ir`; others in their only `.olean`.
                            let ir_path = path.with_extension("ir");
                            if ir_path.exists() {
                                let sig = region::read(&path.with_extension("ir.sig"), &[])?;
                                (region::read(&ir_path, &[sig])?, Some(sig), path)
                            } else {
                                (region::read(&path.with_extension("olean"), &[])?, None, path)
                            }
                        }
                    };
                    (ir, ir_sig, path, given.map(|p| (p.olean, p.cold_olean, p.ir.is_some())))
                }
            };
            // SAFETY: the module's IR image root, its `ModuleData`, which the image keeps.
            let imports = unsafe { Ref::from_raw(ir.root) }.field(module_data::IMPORTS);
            let next_import = (next..imports.array_size()).find_map(|i| {
                let m = imports.array_get(i).field(0).raw();
                (!seen.contains(&NameKey(m))).then_some((i + 1, m))
            });
            if let Some((next, m)) = next_import {
                stack.push((n, Some((ir, ir_sig, path, olean)), next));
                stack.push((m, None, 0));
            } else {
                mark_persistent(n);
                let ir_provided = olean.is_none_or(|(_, _, provided)| provided);
                let (olean, cold_olean) = match olean {
                    Some((parts, cold, _)) => (OnceLock::from(parts), cold),
                    None => (OnceLock::new(), None),
                };
                modules.push(Module { name: n, ir, ir_sig, olean, cold_olean, path, ir_olean: OnceLock::new(), ir_provided });
            }
        }
        Ok(modules)
    }

    /// The entries of extension `ext` in module `m`'s image root (`ModuleData.entries`).
    pub fn entries(root: O, ext: &str) -> Option<O> {
        // SAFETY: a module image's root, its `ModuleData`, which the image keeps.
        let es = unsafe { Ref::from_raw(root) }.field(module_data::ENTRIES);
        (0..es.array_size()).map(|i| es.array_get(i)).find(|p| crate::name::to_string(unsafe { p.field(0).cast() }) == ext).map(|p| p.field(1).raw())
    }

    /// Module `m`'s IR declarations (`Lean.IR.declMapExt`'s entries), which its mapped image holds.
    pub fn ir_decls(m: &Module) -> Option<Ref<'_, crate::view::Array<crate::views::IrDecl>>> {
        // SAFETY: an IR image's `declMapExt` entries are its `Lean.IR.Decl`s, which live while the module's image is
        // mapped, as long as `m` is borrowed.
        Self::entries(m.ir.root, "Lean.IR.declMapExt").map(|e| unsafe { Ref::from_raw(e).cast() })
    }

    /// Map module `i`'s `.olean` parts (a module outside the module system has one, its IR image).
    pub fn olean(&self, i: usize) -> Result<[Region; 3], region::Error> {
        let module = &self.modules()[i];
        if let Some(parts) = module.mapped_olean() { return Ok(parts); }
        let _mapping = self.mapped.mapping.lock().unwrap();
        if let Some(parts) = module.mapped_olean() { return Ok(parts); }
        let parts = if module.ir_sig.is_some() { module_parts(&module.path)? } else { [module.ir; 3] };
        self.mapped.generation.fetch_add(1, Ordering::Relaxed);
        module.olean.set(parts).expect("the first mapping of a module");
        Ok(parts)
    }

    /// Map the `.ir` (with its `.ir.sig`) of module `n` on the search path, which need not be among the loaded modules;
    /// `None` when it has none there.
    pub fn find_ir(&self, n: &str) -> Result<Option<Region>, region::Error> {
        let Some(path) = self.locate_text(n) else { return Ok(None) };
        let ir_path = path.with_extension("ir");
        if !ir_path.exists() {
            return Ok(None);
        }
        let sig = region::read(&path.with_extension("ir.sig"), &[])?;
        region::read(&ir_path, &[sig]).map(Some)
    }

    /// Map the `.olean` parts of module `n` on the search path, which need not be among the loaded modules; `None`
    /// when it is not on the path.
    pub fn find_olean(&self, n: &str) -> Result<Option<[Region; 3]>, region::Error> {
        let Some(path) = self.locate_text(n) else { return Ok(None) };
        if path.with_extension("ir").exists() {
            return module_parts(&path).map(Some);
        }
        let r = region::read(&path.with_extension("olean"), &[])?;
        Ok(Some([r, r, r]))
    }
}

/// The parts of the module-system module at `path` (without extension): `.olean`, `.olean.server`, `.olean.private`.
fn module_parts(path: &std::path::Path) -> Result<[Region; 3], region::Error> {
    let a = region::read(&path.with_extension("olean"), &[])?;
    let b = region::read(&path.with_extension("olean.server"), &[a])?;
    let c = region::read(&path.with_extension("olean.private"), &[a, b])?;
    Ok([a, b, c])
}

/// A name object built from a dotted string (components without dots).
pub fn mk_name(s: &str) -> O {
    let mut n = bx(0);
    for c in s.split('.') {
        n = crate::name::mk_name_str(n, c);
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imported_images_share_lazy_mappings_and_extension_index() {
        let dir = std::env::temp_dir().join(format!("leap-shared-images-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let extension = Obj::<crate::views::Name>::of_str("fixtureExt").erase();
        let value = Obj::array([Obj::scalar(42)].into_iter());
        let entries = Obj::array([Obj::ctor(0, [extension, value], 0)].into_iter());
        let root = Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1);
        for (i, ext) in ["ir.sig", "ir", "olean", "olean.server", "olean.private"].into_iter().enumerate() {
            let region = region::compact(root.borrow().raw(), 0x5a76_0000_0000 + i * 4096, &mut |_| unreachable!()).unwrap();
            std::fs::write(dir.join(format!("Fixture.{ext}")), region.bytes).unwrap();
        }
        let module = Obj::<crate::views::Name>::of_str("Fixture");
        let images = Images::imported(vec![dir.clone()], &[module.borrow().raw()], &mut |_| None).unwrap();
        let initial = images.generation();
        let read = |images: &Images| {
            let rows = images.extension_entries("fixtureExt").unwrap();
            let [public, private] = rows[0].1;
            let typed = images.extension_entries_as::<Any>("fixtureExt").unwrap();
            let [Some(typed_public), Some(typed_private)] = typed[0].1 else { panic!("both entries arrays") };
            assert_eq!([typed_public.addr(), typed_private.addr()], [public as usize, private as usize]);
            assert_eq!([typed_public.get(0).unwrap().addr(), typed_private.get(0).unwrap().addr()], [bx(42) as usize; 2]);
            let mut ranges = Vec::new();
            let generation = images.mapped_ranges(&mut ranges);
            (rows.as_ptr() as usize, public as usize, private as usize, generation, ranges.len())
        };
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let other = images.clone();
            let ready = &ready;
            let worker = scope.spawn(move || {
                ready.wait();
                read(&other)
            });
            ready.wait();
            let result = read(&images);
            assert_eq!(worker.join().unwrap(), result);
            assert_eq!((result.3, result.4), (initial + 1, 5));
        });
        std::fs::remove_dir_all(dir).unwrap();
    }
}
