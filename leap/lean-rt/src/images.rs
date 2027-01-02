//! The images of an import closure: each module's `.ir` (with `.ir.sig`) and, on demand, its `.olean`
//! parts, found on a search path laid out as Lean's `LEAN_PATH` (`A/B/C.ir` for module `A.B.C`).
use crate::name::{Comp, NameKey, NameMap, NameRef, NameSet, name_components};
use crate::obj::*;
use crate::region::{self, Region, module_data};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::sync::atomic::{AtomicUsize, Ordering};
use rustc_hash::FxHashMap;

pub struct Module {
    pub name: Ref<'static, crate::views::Name>,
    ir: OnceLock<Region>,
    deferred_ir: Option<Arc<DeferredIr>>,
    pub ir_sig: Option<Region>,
    /// `.olean`, `.olean.server`, `.olean.private`, once loaded.
    olean: OnceLock<[Region; 3]>,
    /// Deferred `.olean` loader for provided artifact modules whose `Section::Entries` is mapped on first use.
    deferred_olean: Option<Arc<DeferredOlean>>,
    /// Cold compiler/LSP `.olean` parts (`Section::ColdEntries`), when separated from `olean`.
    cold: Option<Arc<Cold>>,
    pub path: PathBuf,
    /// For a module whose `.olean` parts are provided and whose IR is the search path's, the image built with that IR:
    /// its private `.olean` part (or, outside the module system, the IR's own `.olean`), once loaded.
    ir_olean: OnceLock<Region>,
    /// Whether this module's `ir` came from `Provided::ir`.
    pub ir_provided: bool,
    /// Whether `ir` is an actual separate `.ir` / artifact IR part (true for provided artifact IR or a search-path
    /// `.ir` file; false when the search path fell back to `.olean`, e.g. non-module or `writeIR := false`).
    pub has_ir_part: bool,
    /// `ModuleData.isModule` recorded for provided artifact modules without mapping `Section::Entries`.
    pub is_module: Option<bool>,
}

/// A module's IR (`Section::Ir`), mapped on first access rather than at import.
///
/// Artifact files stay in place for the process lifetime via the dependency set's shared advisory
/// reader lease (`.readers.lock`, which prevents concurrent pruning of active sets) and user-cache
/// retention—the same lifetime guarantee that backs [`DeferredCold`].
pub struct DeferredIr {
    /// Content fingerprint (`region::section_fingerprint`), matching the mapped region's `Region::fingerprint`.
    pub fingerprint: [u8; 32],
    /// Prebuilt `ModuleData.imports` array, avoiding mapping `Section::Ir` during import traversal.
    pub imports: Persistent,
    /// Map the IR region, called at most once, on the first thread that reads it: a `ModuleData` root.
    pub map: Box<dyn Fn() -> Region + Send + Sync>,
}

/// Provided IR: either already mapped (e.g. from a startup pack or legacy artifact) or deferred.
pub enum ProvidedIr {
    Mapped(Region),
    Deferred(DeferredIr),
}

/// A module's `.olean` parts (`Section::Entries`), mapped on first access rather than at import.
///
/// Artifact files stay in place for the process lifetime via the dependency set's shared advisory
/// reader lease (`.readers.lock`) and user-cache retention—the same guarantee that backs [`DeferredCold`].
pub struct DeferredOlean {
    /// Content fingerprint (`region::section_fingerprint`), matching each mapped part's `Region::fingerprint`.
    pub fingerprint: [u8; 32],
    /// Map the parts, called at most once, on the first thread that reads them: each a `ModuleData` root.
    pub map: Box<dyn Fn() -> [Region; 3] + Send + Sync>,
}

/// Provided `.olean` parts: either already mapped (e.g. from a startup pack or legacy artifact) or deferred.
pub enum ProvidedOlean {
    Mapped([Region; 3]),
    Deferred(DeferredOlean),
}

/// A module's cold `.olean` parts, once they are mapped.
struct Cold {
    parts: OnceLock<[Region; 3]>,
    deferred: DeferredCold,
}

/// Cold `.olean` parts, whose bytes are not mapped at import (few starts read them, and a partial artifact lacks them until it is completed):
/// not in the images' entry directory, an extension's entries of them read on first use ([`Images::cold_entries`]).
pub struct DeferredCold {
    /// The parts' fingerprint, which the startup caches key on: another than that of the parts mapped.
    pub fingerprint: [u8; 32],
    /// Whether cold parts may hold entries of an extension of this name: the same function for every module.
    pub holds: fn(&str) -> bool,
    /// The extensions the parts hold entries of, when known: those of no other extension are absent.
    pub exts: Option<std::sync::Arc<Vec<String>>>,
    /// Map the parts, called once, on the thread that first reads them: each a `ModuleData` root.
    pub map: Box<dyn Fn() -> [Region; 3] + Send + Sync>,
}

// SAFETY: names are made persistent at import, region mappings live for the process, and
// the mutable fields publish each module's mapped parts once.
unsafe impl Send for Module {}
unsafe impl Sync for Module {}

impl Module {
    fn clone_module(&self) -> Self {
        Self {
            name: self.name,
            ir: self.ir.get().copied().map(OnceLock::from).unwrap_or_default(),
            deferred_ir: self.deferred_ir.clone(),
            ir_sig: self.ir_sig,
            olean: self.olean.get().copied().map(OnceLock::from).unwrap_or_default(),
            deferred_olean: self.deferred_olean.clone(),
            cold: self.cold.clone(),
            path: self.path.clone(),
            ir_olean: self.ir_olean.get().copied().map(OnceLock::from).unwrap_or_default(),
            ir_provided: self.ir_provided,
            has_ir_part: self.has_ir_part,
            is_module: self.is_module,
        }
    }

    pub fn mapped_ir(&self) -> Option<Region> { self.ir.get().copied() }
    pub fn mapped_olean(&self) -> Option<[Region; 3]> { self.olean.get().copied() }
    pub fn mapped_cold_olean(&self) -> Option<[Region; 3]> { self.cold.as_ref().and_then(|c| c.parts.get().copied()) }

    /// Content fingerprint of this module's IR region, without mapping a deferred `Section::Ir`.
    pub fn ir_fingerprint(&self) -> [u8; 32] {
        if let Some(ir) = self.ir.get() {
            ir.fingerprint
        } else {
            self.deferred_ir.as_ref().expect("unmapped module lacks deferred IR").fingerprint
        }
    }

    /// This module's `ModuleData.imports` array, without mapping a deferred `Section::Ir`.
    pub fn imports_array(&self) -> Ref<'static> {
        if let Some(d) = &self.deferred_ir {
            d.imports.get()
        } else {
            self.ir.get().expect("mapped IR region").root().field(module_data::IMPORTS)
        }
    }

    /// `ModuleData.isModule` flag, without mapping a deferred `Section::Ir`.
    pub fn is_module_flag(&self) -> bool {
        if let Some(is_mod) = self.is_module {
            is_mod
        } else {
            self.ir.get().expect("mapped IR region").root().scalar_field::<u8>(7, 0) != 0
        }
    }

    /// Fingerprints of the three `.olean` parts, without mapping a deferred artifact section.
    /// Returns `None` for a search-path module whose `.olean` files have not yet been mapped.
    pub fn olean_part_fingerprints(&self) -> Option<[[u8; 32]; 3]> {
        if let Some(parts) = self.olean.get() {
            Some(parts.map(|p| p.fingerprint))
        } else {
            self.deferred_olean.as_ref().map(|d| [d.fingerprint; 3])
        }
    }

    /// The private `.olean` part's fingerprint, mapped or deferred.
    pub fn olean_fingerprint(&self) -> Option<[u8; 32]> {
        self.olean_part_fingerprints().map(|fps| fps[2])
    }

    /// The cold parts' fingerprint, mapped or not.
    pub fn cold_fingerprint(&self) -> Option<[u8; 32]> { self.cold.as_ref().map(|c| c.deferred.fingerprint) }

    /// Whether the module has cold parts that may hold entries of extension `ext`.
    fn defers(&self, ext: &str) -> bool { self.cold.as_ref().is_some_and(|c| c.deferred.may_hold(ext)) }

    /// Whether the module has cold parts that are known to hold no entries of extension `ext`.
    fn lacks(&self, ext: &str) -> bool { self.cold.as_ref().is_some_and(|c| !c.deferred.may_hold(ext)) }
}

impl DeferredCold {
    fn may_hold(&self, ext: &str) -> bool {
        (self.holds)(ext) && self.exts.as_ref().is_none_or(|exts| exts.iter().any(|e| e == ext))
    }
}

/// A module's image made from elsewhere than its `.olean` and `.ir` on the search path (an artifact of our own build):
/// its `.olean` parts, and its IR unless the module's `.ir` on the search path is to be loaded as its IR. A root is a
/// `ModuleData`; the IR's imports are the module's.
pub struct Provided {
    pub ir: Option<ProvidedIr>,
    pub olean: ProvidedOlean,
    pub cold_olean: Option<DeferredCold>,
    pub is_module: bool,
    pub path: PathBuf,
}

/// Nonempty directory rows are kept in module order. `None` denotes a missing entry.
pub type ImageEntries = FxHashMap<Arc<str>, Vec<(usize, [Option<Persistent>; 2])>>;

/// Packed record byte length for one lazy extension entry location (`module: u32, private: u8, part: u8, offset: u64`).
pub const LAZY_LOCATION_LEN: usize = 4 + 1 + 1 + 8;

struct LazyExt {
    offset: usize,
    count: usize,
    resolved: OnceLock<Result<Vec<(usize, [Option<Persistent>; 2])>, String>>,
}

enum LazySource {
    Raw(Arc<[u8]>),
    Segmented(Vec<(usize, Arc<MappedImages>)>),
}

struct LazyDirectory {
    source: LazySource,
    entries: FxHashMap<Arc<str>, LazyExt>,
}

struct LazyIrDirectory {
    raw: Arc<[u8]>,
    entries: FxHashMap<Arc<str>, (usize, usize)>,
}

#[derive(Default)]
struct MappingLog {
    ranges: Vec<(usize, usize)>,
    ir_ranges: Vec<(usize, usize, usize)>,
}

struct Directory(ImageEntries);

/// The modules whose cold parts may hold an extension's entries. A process asks for hundreds of extensions over thousands of modules, each of
/// which names a few.
#[derive(Default)]
struct ColdModules {
    /// By extension, the modules that name it, in their order.
    named: FxHashMap<Box<str>, Vec<usize>>,
    /// The modules that don't say which extensions their cold parts hold.
    unnamed: Vec<usize>,
}

impl ColdModules {
    fn of(modules: &[Module]) -> Self {
        let mut cold = Self::default();
        for (i, module) in modules.iter().enumerate() {
            let Some(mod_cold) = module.cold.as_deref() else { continue };
            let Some(exts) = &mod_cold.deferred.exts else { cold.unnamed.push(i); continue };
            for ext in exts.iter() {
                match cold.named.get_mut(ext.as_str()) {
                    Some(modules) => modules.push(i),
                    None => { cold.named.insert(ext.as_str().into(), vec![i]); }
                }
            }
        }
        let holds = modules.iter().find_map(|m| m.cold.as_ref()).map(|c| c.deferred.holds);
        cold.named.retain(|ext, _| holds.is_some_and(|holds| holds(ext)));
        cold
    }
}

/// The number of the next images of this process.
fn next_number() -> usize {
    static LAST: AtomicUsize = AtomicUsize::new(0);
    LAST.fetch_add(1, Ordering::Relaxed) + 1
}

/// The addresses that belong to `region` alone, none when it is empty.
fn range_of(region: &Region) -> Option<(usize, usize)> {
    if region.size == 0 { return None; }
    // Page-aligned mappings (`StartupPack`, `RegionArena`, and standalone `mmap`s) own their
    // trailing partial page exclusively; rounding `end` to the page boundary lets contiguous
    // packed sections coalesce into one interval in `ImageRanges`.
    let raw_end = region.begin.saturating_add(region.size);
    let end = if region.begin != 0 && region.begin & 4095 == 0 {
        raw_end.checked_next_multiple_of(4096).unwrap_or(raw_end)
    } else {
        raw_end
    };
    Some((region.begin, end))
}

/// What is mapped of which images: another one for each region that is mapped after them ([`Images::generation`]).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Generation {
    /// The images' number in this process, from one.
    images: usize,
    /// How many ranges their log has.
    logged: usize,
}

struct MappedImages {
    /// These images' number in this process, from one.
    number: usize,
    modules: Vec<Module>,
    /// The length of `mapping.ranges`.
    logged: AtomicUsize,
    /// The length of `mapping.ir_ranges` (deferred IR regions mapped after import).
    ir_logged: AtomicUsize,
    /// Held while a region is mapped: logs of ranges mapped after import, in mapping order.
    mapping: Mutex<MappingLog>,
    entries: OnceLock<Directory>,
    lazy_entries: OnceLock<LazyDirectory>,
    indexing: Mutex<()>,
    ir_entries: OnceLock<Directory>,
    lazy_ir_entries: OnceLock<LazyIrDirectory>,
    ir_indexing: Mutex<()>,
    /// When [`Images::extend_from`] appends dynamic worlds, each source `MappedImages` keeps its own
    /// lazy/eager entry directories under its module offset so extensions stay decoded on demand.
    segments: Vec<(usize, Arc<MappedImages>)>,
    cold_modules: OnceLock<ColdModules>,
}

/// Registration cache location for `ir-functions.bin`.
#[derive(Clone, Debug)]
pub struct RegistrationCache {
    /// Subdirectory name under each `startup_search_dirs` root (e.g. 32-hex key), used for read-only lookups.
    pub dir_name: String,
    /// Writable `ir-functions.bin` path (`None` in isolated runs, where nothing is written to the run cache).
    pub write_path: Option<PathBuf>,
    /// Content identity hash of the images.
    pub identity: blake3::Hash,
}

#[derive(Clone)]
pub struct Images {
    search: Arc<[PathBuf]>,
    mapped: Arc<MappedImages>,
    pub registration_cache: Option<RegistrationCache>,
    /// Startup cache roots (`~/.cache/leap/startup` and any prebuilt `<toolchain>/startup`) searched for
    /// exact or longest-prefix `ir-functions.bin` caches.
    pub startup_search_dirs: Vec<PathBuf>,
    /// Running prefix keys matching `image_index`'s `startup_cache` directory names for `modules[..=i]`,
    /// enabling O(1) prefix-cache lookup without reading unrelated cache directories.
    pub startup_prefix_keys: Vec<blake3::Hash>,
    /// Salt (`LEAP_IMAGE_CACHE_ID`) for lazily computing [`Self::startup_prefix_keys`] on `ir-functions.bin`
    /// miss when an exact `olean-entries.bin` hit skipped eager prefix-key hashing.
    pub startup_prefix_key_salt: Option<&'static str>,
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
                number: next_number(), modules: Vec::new(), logged: AtomicUsize::new(0), ir_logged: AtomicUsize::new(0),
                mapping: Mutex::default(),
                entries: OnceLock::new(), lazy_entries: OnceLock::new(), indexing: Mutex::new(()),
                ir_entries: OnceLock::new(), lazy_ir_entries: OnceLock::new(), ir_indexing: Mutex::new(()),
                segments: Vec::new(),
                cold_modules: OnceLock::new(),
            }),
            registration_cache: None,
            startup_search_dirs: Vec::new(),
            startup_prefix_keys: Vec::new(),
            startup_prefix_key_salt: None,
        }
    }

    /// Compute running prefix keys matching `image_index`'s `startup_cache` directory names for `modules[..=i]`.
    pub fn compute_startup_prefix_keys(&self, salt: &str) -> Vec<blake3::Hash> {
        let mut h = blake3::Hasher::new();
        h.update(salt.as_bytes());
        let mut pkeys = Vec::with_capacity(self.modules().len());
        let mut name_buf = Vec::with_capacity(64);
        for (i, m) in self.modules().iter().enumerate() {
            let Some(olean_fp) = m.olean_fingerprint() else {
                return Vec::new();
            };
            crate::name::write_to_buf(self.module_name(i), &mut name_buf);
            h.update(&(name_buf.len() as u64).to_le_bytes());
            h.update(&name_buf);
            h.update(&m.ir_fingerprint());
            h.update(&olean_fp);
            h.update(&m.cold_fingerprint().unwrap_or([0; 32]));
            pkeys.push(h.finalize());
        }
        pkeys
    }

    #[cfg(test)]
    pub(crate) fn from_test_modules(specs: &[(&str, [u8; 32], [u8; 32])]) -> Self {
        let dummy = |fp: [u8; 32]| Region {
            base: 0,
            begin: 0,
            root: std::ptr::null_mut(),
            size: 0,
            map_begin: 0,
            map_len: 0,
            fingerprint: fp,
        };
        let specs: Vec<_> = specs.iter().map(|&(name, ir_fp, olean2_fp)| (name, dummy(ir_fp), olean2_fp)).collect();
        Self::from_test_ir_regions(&specs)
    }

    #[cfg(test)]
    pub(crate) fn from_test_ir_regions(specs: &[(&str, Region, [u8; 32])]) -> Self {
        let dummy = |fp: [u8; 32]| Region {
            base: 0,
            begin: 0,
            root: std::ptr::null_mut(),
            size: 0,
            map_begin: 0,
            map_len: 0,
            fingerprint: fp,
        };
        let modules = specs
            .iter()
            .map(|&(name, ir, olean2_fp)| {
                let olean = OnceLock::new();
                let _ = olean.set([dummy([0; 32]), dummy([0; 32]), dummy(olean2_fp)]);
                Module {
                    name: Obj::<crate::views::Name>::of_str(name).persist(),
                    ir: OnceLock::from(ir),
                    deferred_ir: None,
                    ir_sig: None,
                    olean,
                    deferred_olean: None,
                    cold: None,
                    path: PathBuf::new(),
                    ir_olean: OnceLock::new(),
                    ir_provided: false,
                    has_ir_part: ir.fingerprint != [0; 32],
                    is_module: None,
                }
            })
            .collect();
        Images {
            search: Arc::from([]),
            mapped: Arc::new(MappedImages {
                number: next_number(),
                modules,
                logged: AtomicUsize::new(0),
                ir_logged: AtomicUsize::new(0),
                mapping: Mutex::default(),
                entries: OnceLock::new(),
                lazy_entries: OnceLock::new(),
                indexing: Mutex::new(()),
                ir_entries: OnceLock::new(),
                lazy_ir_entries: OnceLock::new(),
                ir_indexing: Mutex::new(()),
                segments: Vec::new(),
                cold_modules: OnceLock::new(),
            }),
            registration_cache: None,
            startup_search_dirs: Vec::new(),
            startup_prefix_keys: Vec::new(),
            startup_prefix_key_salt: None,
        }
    }

    /// Append `other`'s modules after this `Images`'s modules without shifting any existing index `0..base`,
    /// preserving each source's lazy entry directory under its offset and advancing [`Self::generation`] so
    /// immutable image range caches refresh. Returns `base` (the starting index of `other`'s modules).
    pub fn extend_from(&mut self, other: Images) -> usize {
        let base = self.mapped.modules.len();
        if other.mapped.modules.is_empty() {
            return base;
        }
        let mut modules: Vec<Module> = self.mapped.modules.iter().map(Module::clone_module).collect();
        modules.extend(other.mapped.modules.iter().map(Module::clone_module));
        let mut segments = if self.mapped.segments.is_empty() {
            if base > 0 { vec![(0, Arc::clone(&self.mapped))] } else { Vec::new() }
        } else {
            self.mapped.segments.clone()
        };
        if other.mapped.segments.is_empty() {
            segments.push((base, Arc::clone(&other.mapped)));
        } else {
            for (off, seg) in &other.mapped.segments {
                segments.push((base + *off, Arc::clone(seg)));
            }
        }
        let mut ext_names: FxHashMap<Arc<str>, LazyExt> = FxHashMap::default();
        let mut all_names_ok = true;
        for (_, seg) in &segments {
            match Images::from_mapped(Arc::clone(seg)).extension_names() {
                Ok(names) => {
                    for name in names {
                        ext_names.entry(name).or_insert_with(|| LazyExt {
                            offset: 0,
                            count: 0,
                            resolved: OnceLock::new(),
                        });
                    }
                }
                Err(_) => {
                    all_names_ok = false;
                    break;
                }
            }
        }
        let lazy_entries = OnceLock::new();
        if all_names_ok {
            let _ = lazy_entries.set(LazyDirectory {
                source: LazySource::Segmented(segments.clone()),
                entries: ext_names,
            });
        }
        self.mapped = Arc::new(MappedImages {
            number: next_number(),
            modules,
            logged: AtomicUsize::new(0),
            ir_logged: AtomicUsize::new(0),
            mapping: Mutex::default(),
            entries: OnceLock::new(),
            lazy_entries,
            indexing: Mutex::new(()),
            ir_entries: OnceLock::new(),
            lazy_ir_entries: OnceLock::new(),
            ir_indexing: Mutex::new(()),
            segments,
            cold_modules: OnceLock::new(),
        });
        base
    }

    pub fn modules(&self) -> &[Module] { &self.mapped.modules }
    /// The name of module `i`, an object of its image.
    pub fn module_name(&self, i: usize) -> Ref<'static, crate::views::Name> {
        self.mapped.modules[i].name
    }

    /// Changes when another immutable object region is mapped.
    pub fn generation(&self) -> Generation {
        Generation { images: self.mapped.number, logged: self.mapped.logged.load(Ordering::Acquire) }
    }

    /// Append the ranges that are mapped, and return their generation.
    pub fn mapped_ranges(&self, ranges: &mut Vec<(usize, usize)>) -> Generation {
        let _mapping = self.mapped.mapping.lock().unwrap();
        ranges.extend(self.modules().iter().flat_map(|module| {
            module.mapped_ir().into_iter().chain(module.ir_sig).chain(module.mapped_olean().into_iter().flatten())
                .chain(module.mapped_cold_olean().into_iter().flatten())
                .chain(module.ir_olean.get().copied())
        }).filter_map(|region| range_of(&region)));
        self.generation()
    }

    /// Map module `i`'s IR region if it was deferred, returning the mapped region.
    pub fn ir(&self, i: usize) -> Region {
        let module = &self.modules()[i];
        if let Some(ir) = module.mapped_ir() { return ir; }
        let mut log = self.mapped.mapping.lock().unwrap();
        if let Some(ir) = module.mapped_ir() { return ir; }
        let ir = (module.deferred_ir.as_ref().expect("unmapped module lacks deferred IR").map)();
        self.log(&mut log, &[ir]);
        if ir.size > 0 {
            log.ir_ranges.push((ir.begin, ir.begin.saturating_add(ir.size), i));
            self.mapped.ir_logged.store(log.ir_ranges.len(), Ordering::Release);
        }
        module.ir.set(ir).expect("the first IR mapping of a module");
        ir
    }

    /// Number of deferred IR regions logged since import (monotonically non-decreasing).
    #[inline]
    pub fn ir_logged(&self) -> usize {
        self.mapped.ir_logged.load(Ordering::Acquire)
    }

    /// Append `(begin, end, module_idx)` for every deferred IR region mapped since cursor `before`,
    /// returning the new cursor. O(newly mapped IRs).
    pub fn ir_mapped_since(&self, before: usize, out: &mut Vec<(usize, usize, usize)>) -> usize {
        if self.mapped.ir_logged.load(Ordering::Acquire) == before {
            return before;
        }
        let log = self.mapped.mapping.lock().unwrap();
        out.extend_from_slice(&log.ir_ranges[before..]);
        log.ir_ranges.len()
    }

    /// Return module `i`'s IR region slot (`want_sig == true`: `.ir.sig` if present else `.ir`; `false`: `.ir`),
    /// mapping deferred `Section::Ir` on demand.
    pub fn ir_slot(&self, i: usize, want_sig: bool) -> Option<Region> {
        let m = self.modules().get(i)?;
        if want_sig && let Some(sig) = m.ir_sig {
            return Some(sig);
        }
        Some(self.ir(i))
    }

    /// Count of modules whose IR region is currently mapped.
    pub fn mapped_ir_count(&self) -> usize {
        self.modules().iter().filter(|m| m.mapped_ir().is_some()).count()
    }

    /// Append the ranges mapped since `before`, a generation of these images, and return the present one; `None` for one of others.
    pub fn mapped_since(&self, before: Generation, ranges: &mut Vec<(usize, usize)>) -> Option<Generation> {
        if before.images != self.mapped.number { return None; }
        // Under one lock: a range logged after the copy is of a later generation.
        let log = self.mapped.mapping.lock().unwrap();
        ranges.extend_from_slice(&log.ranges[before.logged..]);
        Some(Generation { images: self.mapped.number, logged: log.ranges.len() })
    }

    /// Log the regions `mapped`, before they are given to others, under the lock whose `log` this is.
    fn log(&self, log: &mut MappingLog, mapped: &[Region]) {
        let mut prev = None;
        for region in mapped {
            if let Some(range) = range_of(region)
                && prev != Some(range)
            {
                log.ranges.push(range);
                prev = Some(range);
            }
        }
        self.mapped.logged.store(log.ranges.len(), Ordering::Release);
    }

    /// The images of modules `roots` and their imports, a module `provided` gives taken from it. The images keep the
    /// roots' names, which therefore live for the process.
    pub fn imported(search: Vec<PathBuf>, roots: &[Ref<'static, crate::views::Name>], provided: &mut dyn FnMut(&str) -> Option<Provided>) -> Result<Self, region::Error> {
        let mut name_buf = String::new();
        Self::imported_by_name(search, roots, &mut |n| {
            crate::name::write_to_str(n, &mut name_buf);
            provided(&name_buf)
        })
    }

    /// Like [`Images::imported`], passing each module's persistent [`crate::views::Name`] directly to `provided` so
    /// callers with an interned address-to-name table avoid converting every module name back to text.
    pub fn imported_by_name(
        search: Vec<PathBuf>,
        roots: &[Ref<'static, crate::views::Name>],
        provided: &mut dyn FnMut(Ref<'static, crate::views::Name>) -> Option<Provided>,
    ) -> Result<Self, region::Error> {
        let mut images = Self::new(search);
        let modules = images.read_imports(roots, provided)?;
        Arc::get_mut(&mut images.mapped).expect("unpublished images").modules = modules;
        Ok(images)
    }

    fn decode_lazy_entry_loc_rows(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
    ) -> Result<Vec<(usize, [Option<(u8, u64)>; 2])>, String> {
        let byte_len = count
            .checked_mul(LAZY_LOCATION_LEN)
            .ok_or_else(|| "extension entry table length overflow".to_string())?;
        let end = offset
            .checked_add(byte_len)
            .ok_or_else(|| "extension entry table offset overflow".to_string())?;
        let slice = raw
            .get(offset..end)
            .ok_or_else(|| "extension entry table out of bounds".to_string())?;
        let mut rows: Vec<(usize, [Option<(u8, u64)>; 2])> = Vec::with_capacity(count);
        for rec in slice.chunks_exact(LAZY_LOCATION_LEN) {
            let module = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
            let private = match rec[4] {
                0 => 0usize,
                1 => 1usize,
                other => return Err(format!("invalid extension entry visibility flag {other}")),
            };
            let part = rec[5];
            let loc_offset = u64::from_le_bytes([rec[6], rec[7], rec[8], rec[9], rec[10], rec[11], rec[12], rec[13]]);
            if module >= self.modules().len() {
                return Err(format!("extension entry module index {module} out of bounds"));
            }
            if rows.last().is_some_and(|r| r.0 > module) {
                return Err("extension entries not in module order".to_string());
            }
            if rows.last().is_none_or(|r| r.0 != module) {
                rows.push((module, [None; 2]));
            }
            let slot = &mut rows.last_mut().unwrap().1[private];
            if slot.is_some() {
                return Err(format!("duplicate extension entry for module {module}"));
            }
            *slot = Some((part, loc_offset));
        }
        Ok(rows)
    }

    /// Resolve one lazy extension entry location `(part, offset)` in `module`, mapping `module`'s
    /// deferred `.olean` section on demand if needed.
    pub fn resolve_entry_loc(&self, module: usize, loc: (u8, u64)) -> Result<Persistent, region::Error> {
        let (part, loc_offset) = loc;
        let parts = self.olean(module)?;
        let cold = self.modules()[module].mapped_cold_olean();
        let reg = if part < 3 {
            parts.get(part as usize)
        } else {
            cold.as_ref().and_then(|c| c.get((part - 3) as usize))
        }
        .ok_or_else(|| region::Error::Format(format!("extension entry part {part} missing for module {module}")))?;
        Self::entry_at(reg, loc_offset).ok_or_else(|| {
            region::Error::Format(format!("extension entry offset {loc_offset} outside region for module {module}"))
        })
    }

    /// Unresolved `(part, offset)` locations of extension `ext` from a lazy entry directory (`LOEI0002`),
    /// without mapping any module's deferred `.olean` section. Returns `Ok(None)` when no lazy directory is installed.
    pub fn extension_entry_locations(
        &self,
        ext: &str,
    ) -> Result<Option<Vec<(usize, [Option<(u8, u64)>; 2])>>, region::Error> {
        let Some(lazy) = self.mapped.lazy_entries.get() else {
            return Ok(None);
        };
        let Some(slot) = lazy.entries.get(ext) else {
            return Ok(Some(Vec::new()));
        };
        match &lazy.source {
            LazySource::Raw(raw) => self
                .decode_lazy_entry_loc_rows(raw, slot.offset, slot.count)
                .map(Some)
                .map_err(region::Error::Format),
            LazySource::Segmented(segments) => {
                let mut rows = Vec::new();
                for (offset, seg) in segments {
                    let Some(seg_rows) = Images::from_mapped(Arc::clone(seg)).extension_entry_locations(ext)? else {
                        return Ok(None);
                    };
                    for (m, locs) in seg_rows {
                        rows.push((offset + m, locs));
                    }
                }
                Ok(Some(rows))
            }
        }
    }

    fn decode_lazy_entry_rows(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
    ) -> Result<Vec<(usize, [Option<Persistent>; 2])>, String> {
        let loc_rows = self.decode_lazy_entry_loc_rows(raw, offset, count)?;
        let mut rows: Vec<(usize, [Option<Persistent>; 2])> = Vec::with_capacity(loc_rows.len());
        for (module, locs) in loc_rows {
            let pub_arr = locs[0]
                .map(|loc| self.resolve_entry_loc(module, loc).map_err(|e| e.to_string()))
                .transpose()?;
            let priv_arr = locs[1]
                .map(|loc| self.resolve_entry_loc(module, loc).map_err(|e| e.to_string()))
                .transpose()?;
            rows.push((module, [pub_arr, priv_arr]));
        }
        Ok(rows)
    }

    fn decode_lazy_ir_loc_rows(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
    ) -> Result<Vec<(usize, u8, u64)>, String> {
        let byte_len = count
            .checked_mul(LAZY_LOCATION_LEN)
            .ok_or_else(|| "IR extension entry table length overflow".to_string())?;
        let end = offset
            .checked_add(byte_len)
            .ok_or_else(|| "IR extension entry table offset overflow".to_string())?;
        let slice = raw
            .get(offset..end)
            .ok_or_else(|| "IR extension entry table out of bounds".to_string())?;
        let mut rows: Vec<(usize, u8, u64)> = Vec::with_capacity(count);
        for rec in slice.chunks_exact(LAZY_LOCATION_LEN) {
            let module = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
            if rec[4] > 1 {
                return Err(format!("invalid IR extension entry visibility flag {}", rec[4]));
            }
            let part = rec[5];
            let loc_offset = u64::from_le_bytes([rec[6], rec[7], rec[8], rec[9], rec[10], rec[11], rec[12], rec[13]]);
            if module >= self.modules().len() {
                return Err(format!("IR extension entry module index {module} out of bounds"));
            }
            if rows.last().is_some_and(|r| r.0 >= module) {
                return Err("IR extension entries not strictly in module order".to_string());
            }
            rows.push((module, part, loc_offset));
        }
        Ok(rows)
    }

    fn resolve_ir_loc(&self, module: usize, part: u8, loc_offset: u64) -> Result<Persistent, String> {
        let reg = match part {
            0 => Some(self.ir(module)),
            1 => self.modules().get(module).and_then(|m| m.ir_sig),
            _ => None,
        }
        .ok_or_else(|| format!("IR extension entry part {part} missing for module {module}"))?;
        Self::entry_at(&reg, loc_offset)
            .ok_or_else(|| format!("IR extension entry offset {loc_offset} outside region for module {module}"))
    }

    fn lookup_lazy_ir_loc(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
        target_module: usize,
    ) -> Result<Option<(u8, u64)>, String> {
        let byte_len = count
            .checked_mul(LAZY_LOCATION_LEN)
            .ok_or_else(|| "IR extension entry table length overflow".to_string())?;
        let end = offset
            .checked_add(byte_len)
            .ok_or_else(|| "IR extension entry table offset overflow".to_string())?;
        let slice = raw
            .get(offset..end)
            .ok_or_else(|| "IR extension entry table out of bounds".to_string())?;
        let (mut lo, mut hi) = (0usize, count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let rec = &slice[mid * LAZY_LOCATION_LEN..(mid + 1) * LAZY_LOCATION_LEN];
            let m = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
            if m >= self.modules().len() {
                return Err(format!("IR extension entry module index {m} out of bounds"));
            }
            match m.cmp(&target_module) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    if rec[4] > 1 {
                        return Err(format!("invalid IR extension entry visibility flag {}", rec[4]));
                    }
                    let part = rec[5];
                    let loc_offset = u64::from_le_bytes([rec[6], rec[7], rec[8], rec[9], rec[10], rec[11], rec[12], rec[13]]);
                    return Ok(Some((part, loc_offset)));
                }
            }
        }
        Ok(None)
    }

    fn decode_lazy_ir_rows(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
    ) -> Result<Vec<(usize, [Option<Persistent>; 2])>, String> {
        let loc_rows = self.decode_lazy_ir_loc_rows(raw, offset, count)?;
        let mut rows: Vec<(usize, [Option<Persistent>; 2])> = Vec::with_capacity(loc_rows.len());
        for (module, part, loc_offset) in loc_rows {
            let array = self.resolve_ir_loc(module, part, loc_offset)?;
            rows.push((module, [Some(array), None]));
        }
        Ok(rows)
    }

    fn lazy_extension_rows(&self, ext: &str) -> Option<Result<&[(usize, [Option<Persistent>; 2])], region::Error>> {
        let lazy = self.mapped.lazy_entries.get()?;
        let Some(slot) = lazy.entries.get(ext) else {
            return Some(Ok(&[]));
        };
        let res = slot.resolved.get_or_init(|| match &lazy.source {
            LazySource::Raw(raw) => self.decode_lazy_entry_rows(raw, slot.offset, slot.count),
            LazySource::Segmented(segments) => {
                let mut out = Vec::new();
                for (offset, seg) in segments {
                    let seg_im = Images::from_mapped(Arc::clone(seg));
                    let iter = seg_im.extension_entries(ext).map_err(|e| e.to_string())?;
                    for (m, arrays) in iter {
                        out.push((offset + m, arrays));
                    }
                }
                Ok(out)
            }
        });
        Some(match res {
            Ok(rows) => Ok(rows.as_slice()),
            Err(msg) => Err(region::Error::Format(msg.clone())),
        })
    }

    /// The first array of each extension in each public and private image, in import order.
    pub fn entry_directory(&self) -> Result<&ImageEntries, region::Error> {
        let images = &self.mapped;
        if let Some(directory) = images.entries.get() { return Ok(&directory.0); }
        let _indexing = images.indexing.lock().unwrap();
        if let Some(directory) = images.entries.get() { return Ok(&directory.0); }
        let directory = if !images.segments.is_empty() {
            let mut out = ImageEntries::default();
            for (offset, seg) in &images.segments {
                let seg_im = Images::from_mapped(Arc::clone(seg));
                for (name, rows) in seg_im.entry_directory()? {
                    let dst = out.entry(Arc::clone(name)).or_default();
                    for &(m, arrays) in rows {
                        dst.push((offset + m, arrays));
                    }
                }
            }
            out
        } else if let Some(lazy) = images.lazy_entries.get() {
            let mut out = ImageEntries::with_capacity_and_hasher(lazy.entries.len(), Default::default());
            let LazySource::Raw(raw) = &lazy.source else {
                unreachable!("segmented directories are handled above");
            };
            for (name, slot) in &lazy.entries {
                let res = slot
                    .resolved
                    .get_or_init(|| self.decode_lazy_entry_rows(raw, slot.offset, slot.count));
                let rows = res.as_ref().map_err(|e| region::Error::Format(e.clone()))?;
                out.insert(Arc::clone(name), rows.clone());
            }
            out
        } else {
            self.scan_entries_range(0..self.modules().len())?
        };
        Ok(&images.entries.get_or_init(|| Directory(directory)).0)
    }

    fn collect_root_entries(
        root: Ref<'static>,
        module: usize,
        side: usize,
        names: &mut NameMap<Arc<str>>,
        directory: &mut ImageEntries,
    ) {
        let entries = root.field(module_data::ENTRIES);
        for k in 0..entries.array_size() {
            let pair = entries.array_get(k);
            let name = pair.field(0).downcast::<crate::views::Name>().expect("extension name");
            let text = match names.get(&NameRef(name)) {
                Some(text) => text,
                None => names.entry(NameKey::of(name)).or_insert_with(|| Arc::from(crate::name::to_string(name))),
            };
            let rows = directory.entry(Arc::clone(text)).or_default();
            if rows.last().is_none_or(|r| r.0 != module) {
                rows.push((module, [None; 2]));
            }
            let slot = &mut rows.last_mut().unwrap().1[side];
            if slot.is_none() { *slot = Some(Self::permanent(pair.field(1))); }
        }
    }

    /// `entries`, an object of a mapped image, which is never unmapped.
    fn permanent(entries: Ref<'static>) -> Persistent {
        // SAFETY: a `Ref<'static>` to an image's object lies in a mapping that the process keeps.
        unsafe { Persistent::image_ref(entries) }
    }

    /// Scan `ModuleData.entries` for modules in `range` only (used when extending a prefix startup cache
    /// without touching pages of earlier modules).
    pub fn scan_entries_range(&self, range: std::ops::Range<usize>) -> Result<ImageEntries, region::Error> {
        let mut directory = ImageEntries::default();
        let mut names = NameMap::default();
        for i in range {
            let parts = self.olean(i)?;
            for (side, part) in [0, 2].into_iter().enumerate() {
                Self::collect_root_entries(parts[part].root(), i, side, &mut names, &mut directory);
            }
        }
        Ok(directory)
    }

    /// Scan `ModuleData.entries` of `Section::Ir` / `.ir` roots for modules in `range` only.
    pub fn scan_ir_entries_range(&self, range: std::ops::Range<usize>) -> Result<ImageEntries, region::Error> {
        let mut directory = ImageEntries::default();
        let mut names = NameMap::default();
        for i in range {
            Self::collect_root_entries(self.ir(i).root(), i, 0, &mut names, &mut directory);
        }
        Ok(directory)
    }

    /// The first array of each extension in each module's IR image (`m.ir.root`), in import order.
    pub fn ir_entry_directory(&self) -> Result<&ImageEntries, region::Error> {
        let images = &self.mapped;
        if let Some(directory) = images.ir_entries.get() { return Ok(&directory.0); }
        let _indexing = images.ir_indexing.lock().unwrap();
        if let Some(directory) = images.ir_entries.get() { return Ok(&directory.0); }
        let directory = if !images.segments.is_empty() {
            let mut out = ImageEntries::default();
            for (offset, seg) in &images.segments {
                let seg_im = Images::from_mapped(Arc::clone(seg));
                for (name, rows) in seg_im.ir_entry_directory()? {
                    let dst = out.entry(Arc::clone(name)).or_default();
                    for &(m, arrays) in rows {
                        dst.push((offset + m, arrays));
                    }
                }
            }
            out
        } else if let Some(lazy) = images.lazy_ir_entries.get() {
            let mut out = ImageEntries::with_capacity_and_hasher(lazy.entries.len(), Default::default());
            for (name, &(offset, count)) in &lazy.entries {
                let rows = self
                    .decode_lazy_ir_rows(&lazy.raw, offset, count)
                    .map_err(region::Error::Format)?;
                out.insert(Arc::clone(name), rows);
            }
            out
        } else {
            self.scan_ir_entries_range(0..self.modules().len())?
        };
        Ok(&images.ir_entries.get_or_init(|| Directory(directory)).0)
    }

    fn from_mapped(mapped: Arc<MappedImages>) -> Self {
        Images {
            search: Arc::from([]),
            mapped,
            registration_cache: None,
            startup_search_dirs: Vec::new(),
            startup_prefix_keys: Vec::new(),
            startup_prefix_key_salt: None,
        }
    }

    /// Whether any module's IR image has entries for extension `ext`, without decoding other extensions.
    pub fn has_ir_extension(&self, ext: &str) -> Result<bool, region::Error> {
        if !self.mapped.segments.is_empty() {
            for (_, seg) in &self.mapped.segments {
                if Images::from_mapped(Arc::clone(seg)).has_ir_extension(ext)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        if let Some(lazy) = self.mapped.lazy_ir_entries.get() {
            return Ok(lazy.entries.contains_key(ext));
        }
        Ok(self.ir_entry_directory()?.contains_key(ext))
    }

    /// Names of all extensions present in the images' `.olean` entry directory, without decoding their rows.
    pub fn extension_names(&self) -> Result<Vec<Arc<str>>, region::Error> {
        if !self.mapped.segments.is_empty() {
            let mut seen = rustc_hash::FxHashSet::default();
            let mut out = Vec::new();
            for (_, seg) in &self.mapped.segments {
                for name in Images::from_mapped(Arc::clone(seg)).extension_names()? {
                    if seen.insert(Arc::clone(&name)) {
                        out.push(name);
                    }
                }
            }
            return Ok(out);
        }
        if let Some(lazy) = self.mapped.lazy_entries.get() {
            return Ok(lazy.entries.keys().cloned().collect());
        }
        Ok(self.entry_directory()?.keys().cloned().collect())
    }

    /// The entries of extension `ext` in module `module`'s IR image (`m.ir.root`), if any, without
    /// mapping or faulting IR pages for other modules or allocating the extension's row table.
    pub fn ir_extension_entry(&self, ext: &str, module: usize) -> Result<Option<Persistent>, region::Error> {
        if !self.mapped.segments.is_empty() {
            for (offset, seg) in &self.mapped.segments {
                if module >= *offset && module < *offset + seg.modules.len() {
                    return Images::from_mapped(Arc::clone(seg)).ir_extension_entry(ext, module - *offset);
                }
            }
            return Ok(None);
        }
        if let Some(lazy) = self.mapped.lazy_ir_entries.get() {
            let Some(&(offset, count)) = lazy.entries.get(ext) else {
                return Ok(None);
            };
            let Some((part, loc_offset)) = self
                .lookup_lazy_ir_loc(&lazy.raw, offset, count, module)
                .map_err(region::Error::Format)?
            else {
                return Ok(None);
            };
            return self.resolve_ir_loc(module, part, loc_offset).map(Some).map_err(region::Error::Format);
        }
        let rows = self.ir_entry_directory()?.get(ext).map_or(&[][..], Vec::as_slice);
        Ok(rows.binary_search_by_key(&module, |&(m, _)| m).ok().and_then(|idx| rows[idx].1[0]))
    }

    /// The modules whose deferred cold parts may hold entries of extension `ext`, which the entry directory leaves out
    /// ([`Images::cold_entries`]).
    pub fn deferred_cold(&self, ext: &str) -> Vec<usize> {
        let cold = self.mapped.cold_modules.get_or_init(|| ColdModules::of(self.modules()));
        let mut modules = cold.named.get(ext).cloned().unwrap_or_default();
        if !cold.unnamed.is_empty() {
            modules.extend(cold.unnamed.iter().copied().filter(|&i| self.modules()[i].defers(ext)));
            modules.sort_unstable();
        }
        modules
    }

    /// Module `i`'s cold parts, mapped now if deferred.
    pub fn cold_olean(&self, i: usize) -> Option<[Region; 3]> {
        let cold = self.modules()[i].cold.as_ref()?;
        if let Some(parts) = cold.parts.get() { return Some(*parts); }
        let mut log = self.mapped.mapping.lock().unwrap();
        if let Some(parts) = cold.parts.get() { return Some(*parts); }
        let parts = (cold.deferred.map)();
        self.log(&mut log, &parts);
        cold.parts.set(parts).expect("the first mapping of a module's cold parts");
        Some(parts)
    }

    /// Module `i`'s cold parts that may hold entries of extension `ext`, mapped now if deferred: none when it has none,
    /// or when its deferred parts are known to hold none of `ext`, whose entries in the module are then its `.olean`
    /// parts', none.
    pub fn cold_olean_for(&self, i: usize, ext: &str) -> Option<[Region; 3]> {
        if self.modules()[i].lacks(ext) { return None; }
        self.cold_olean(i)
    }

    /// The exported and private entries of extension `ext` in module `i`'s cold parts, mapped now if deferred.
    pub fn cold_entries(&self, i: usize, ext: &str) -> [Option<Persistent>; 2] {
        let Some(parts) = self.cold_olean(i) else { return [None; 2] };
        [0, 2].map(|part| Self::entries(parts[part].root(), ext).map(Self::permanent))
    }

    /// The entries of extension `ext` of each module whose image has them: its exported and private entries arrays.
    pub fn extension_entries(&self, ext: &str) -> Result<impl ExactSizeIterator<Item = (usize, [Option<Persistent>; 2])> + '_, region::Error> {
        let rows: &[(usize, [Option<Persistent>; 2])] = match self.lazy_extension_rows(ext) {
            Some(res) => res?,
            None => self.entry_directory()?.get(ext).map_or(&[][..], Vec::as_slice),
        };
        Ok(rows.iter().copied())
    }

    /// [`Images::extension_entries`] as arrays of `T`, each checked to hold `T`s ([`Ref::check_shape`]): each
    /// module's exported and private entries, when it has them.
    pub fn extension_entries_as<T: crate::verified::Shape>(&self, ext: &str) -> Result<Vec<(usize, [Option<Ref<'_, crate::view::Array<T>>>; 2])>, region::Error> {
        self.extension_entries(ext)?.map(|(i, [public, private])| {
            let same = matches!((public, private), (Some(a), Some(b)) if a.get().same(b.get()));
            let pub_checked = public
                .map(|a| a.get().check_shape::<crate::view::Array<T>>().map_err(region::Error::Format))
                .transpose()?;
            let priv_checked = if same {
                pub_checked
            } else {
                private
                    .map(|a| a.get().check_shape::<crate::view::Array<T>>().map_err(region::Error::Format))
                    .transpose()?
            };
            Ok((i, [pub_checked, priv_checked]))
        }).collect()
    }

    /// The entries of extension `ext` in each module's image built with the IR the runtime loads, in module order:
    /// its private `.olean` part, but for a module whose `.olean` parts are provided and whose IR is the search path's,
    /// that IR's own image. The loader reads its initializers and exports from them, so that their names are the
    /// loaded IR's, while elaboration reads the provided parts.
    pub fn ir_extension_entries(&self, ext: &str) -> Result<Vec<(usize, Ref<'static>)>, region::Error> {
        self.ir_extension_entries_range(ext, 0..self.modules().len())
    }

    /// Like [`Images::ir_extension_entries`], restricted to modules in `range`.
    pub fn ir_extension_entries_range(&self, ext: &str, range: std::ops::Range<usize>) -> Result<Vec<(usize, Ref<'static>)>, region::Error> {
        if !self.mapped.segments.is_empty() {
            let mut out = Vec::new();
            for (offset, seg) in &self.mapped.segments {
                let seg_end = offset + seg.modules.len();
                let lo = range.start.max(*offset);
                let hi = range.end.min(seg_end);
                if lo >= hi {
                    continue;
                }
                let seg_im = Images::from_mapped(Arc::clone(seg));
                for (i, es) in seg_im.ir_extension_entries_range(ext, (lo - offset)..(hi - offset))? {
                    out.push((offset + i, es));
                }
            }
            return Ok(out);
        }
        if (self.mapped.entries.get().is_some() || self.mapped.lazy_entries.get().is_some())
            && self.modules()[range.clone()].iter().all(|m| m.ir_provided)
        {
            let rows: &[(usize, [Option<Persistent>; 2])] = match self.lazy_extension_rows(ext) {
                Some(res) => res?,
                None => self.mapped.entries.get().unwrap().0.get(ext).map_or(&[][..], Vec::as_slice),
            };
            let mut out = Vec::new();
            for &(i, [_, private]) in rows {
                if range.contains(&i) && let Some(private) = private {
                    out.push((i, private.get()));
                }
            }
            let deferred: Vec<usize> = self.deferred_cold(ext).into_iter().filter(|i| range.contains(i)).collect();
            if !deferred.is_empty() {
                out.extend(deferred.into_iter().filter_map(|i| Some((i, self.cold_entries(i, ext))).and_then(|(i, [_, p])| Some((i, p?.get())))));
                out.sort_by_key(|&(i, _)| i);
            }
            return Ok(out);
        }
        let mut out = Vec::new();
        for i in range {
            let module = &self.modules()[i];
            let root = if module.ir_provided {
                self.olean(i)?[2].root()
            } else if module.ir_sig.is_none() {
                self.ir(i).root()
            } else {
                if module.ir_olean.get().is_none() {
                    let mut log = self.mapped.mapping.lock().unwrap();
                    if module.ir_olean.get().is_none() {
                        let image = module_parts(&module.path)?[2];
                        self.log(&mut log, &[image]);
                        module.ir_olean.set(image).expect("the first IR image mapping of a module");
                    }
                }
                module.ir_olean.get().expect("loaded above").root()
            };
            let found = Self::entries(root, ext).or_else(|| {
                if !module.ir_provided { return None; }
                let cold = if module.defers(ext) { self.cold_olean(i) } else { module.mapped_cold_olean() };
                cold.and_then(|cold| Self::entries(cold[2].root(), ext))
            });
            if let Some(es) = found {
                out.push((i, es));
            }
        }
        Ok(out)
    }

    /// The entries arrays of `entries`, an image's `(Name × Array EnvExtensionEntry)` pairs, by extension name.
    pub fn index_entries<'a>(entries: Ref<'a>) -> FxHashMap<String, Ref<'a>> {
        let mut index = FxHashMap::default();
        for pair in (0..entries.array_size()).map(|i| entries.array_get(i)) {
            let name = pair.field(0).downcast::<crate::views::Name>().expect("extension name");
            index.entry(crate::name::to_string(name)).or_insert_with(|| pair.field(1));
        }
        index
    }

    /// Resolve a cached byte offset inside a mapped region `r` into a [`Persistent`] image entry.
    pub fn entry_at(r: &Region, offset: u64) -> Option<Persistent> {
        let offset = usize::try_from(offset).ok()?;
        // The first object follows the region header and root word. An array includes its two size words.
        r.persistent_at(offset, 24)
    }

    /// Install persistent entry arrays into the image directory before sharing images across threads.
    pub fn set_entry_directory(&mut self, entries: ImageEntries, ir_entries: ImageEntries) {
        let images = Arc::get_mut(&mut self.mapped).expect("setting the directory before sharing images");
        images.entries = OnceLock::from(Directory(entries));
        images.ir_entries = OnceLock::from(Directory(ir_entries));
    }

    /// Install a verified lazy entry directory (`LOEI0002`) so individual extensions are resolved on first query.
    pub fn set_lazy_entry_directory(
        &mut self,
        raw: Arc<[u8]>,
        entries: FxHashMap<Arc<str>, (usize, usize)>,
        ir_entries: FxHashMap<Arc<str>, (usize, usize)>,
    ) {
        let images = Arc::get_mut(&mut self.mapped).expect("setting the lazy directory before sharing images");
        images.lazy_entries = OnceLock::from(LazyDirectory {
            source: LazySource::Raw(Arc::clone(&raw)),
            entries: entries
                .into_iter()
                .map(|(name, (offset, count))| (name, LazyExt { offset, count, resolved: OnceLock::new() }))
                .collect(),
        });
        images.lazy_ir_entries = OnceLock::from(LazyIrDirectory { raw, entries: ir_entries });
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
    fn read_imports(&self, roots: &[Ref<'static, crate::views::Name>], provided: &mut dyn FnMut(Ref<'static, crate::views::Name>) -> Option<Provided>) -> Result<Vec<Module>, region::Error> {
        let mut modules = Vec::new();
        let mut seen = NameSet::default();
        // Every root and mapped/interned import name is an immutable process-lifetime object, so remembering
        // already-seen `Name` addresses skips `NameKey` hashing and `Name` shape downcasts on repeated edges.
        let mut seen_addrs: rustc_hash::FxHashSet<usize> = Default::default();
        // Depth-first, post-order, with an explicit stack: (module, its image, next import index).
        type Image = (ProvidedIr, Option<Region>, PathBuf, bool, Option<(ProvidedOlean, Option<DeferredCold>, bool, bool)>);
        let mut stack: Vec<(Ref<'static, crate::views::Name>, Option<Image>, usize)> = roots.iter().rev().map(|&r| (r, None, 0)).collect();
        while let Some((n, img, next)) = stack.pop() {
            let (ir, ir_sig, path, has_ir_part, olean) = match img {
                Some(x) => x,
                None => {
                    if !seen.insert(NameKey::of(n)) {
                        seen_addrs.insert(n.addr());
                        continue;
                    }
                    seen_addrs.insert(n.addr());
                    let given = provided(n);
                    let (ir, ir_sig, path, has_ir_part, olean) = match given {
                        Some(Provided { ir: Some(ir), olean, cold_olean, is_module, path }) => (
                            ir,
                            None,
                            path,
                            true,
                            Some((olean, cold_olean, true, is_module)),
                        ),
                        other => {
                            let Some(path) = self.locate(n) else {
                                return Err(region::Error::Format(format!("module {} not found", crate::name::to_string(n))));
                            };
                            // A module of the module system has its IR in `.ir`; others in their only `.olean`.
                            let ir_path = path.with_extension("ir");
                            let (ir, ir_sig, has_ir_part) = if ir_path.exists() {
                                let sig = region::read(&path.with_extension("ir.sig"), &[])?;
                                (ProvidedIr::Mapped(region::read(&ir_path, &[sig])?), Some(sig), true)
                            } else {
                                (ProvidedIr::Mapped(region::read(&path.with_extension("olean"), &[])?), None, false)
                            };
                            (ir, ir_sig, path, has_ir_part, other.map(|p| (p.olean, p.cold_olean, false, p.is_module)))
                        }
                    };
                    (ir, ir_sig, path, has_ir_part, olean)
                }
            };
            let imports = match &ir {
                ProvidedIr::Mapped(r) => r.root().field(module_data::IMPORTS),
                ProvidedIr::Deferred(d) => d.imports.get(),
            };
            let next_import = (next..imports.array_size()).find_map(|i| {
                let raw = imports.array_get(i).field(0);
                let addr = raw.addr();
                // Already-seen import names in admitted images skip `NameKey` hashing and `Name` shape downcasts.
                if seen_addrs.contains(&addr) {
                    return None;
                }
                if seen.contains(&crate::name::AnyNameRef(raw)) {
                    seen_addrs.insert(addr);
                    return None;
                }
                let m = raw.downcast::<crate::views::Name>().expect("import module name");
                Some((i + 1, m))
            });
            if let Some((next, m)) = next_import {
                stack.push((n, Some((ir, ir_sig, path, has_ir_part, olean)), next));
                stack.push((m, None, 0));
            } else {
                let n = n.lasting();
                let ir_provided = olean.as_ref().is_none_or(|(_, _, provided, _)| *provided);
                let (ir_lock, deferred_ir) = match ir {
                    ProvidedIr::Mapped(r) => (OnceLock::from(r), None),
                    ProvidedIr::Deferred(d) => (OnceLock::new(), Some(Arc::new(d))),
                };
                let (olean, deferred_olean, cold, is_module) = match olean {
                    Some((ProvidedOlean::Mapped(parts), cold, _, is_mod)) => (
                        OnceLock::from(parts),
                        None,
                        cold.map(|deferred| Arc::new(Cold { parts: OnceLock::new(), deferred })),
                        Some(is_mod),
                    ),
                    Some((ProvidedOlean::Deferred(deferred), cold, _, is_mod)) => (
                        OnceLock::new(),
                        Some(Arc::new(deferred)),
                        cold.map(|deferred| Arc::new(Cold { parts: OnceLock::new(), deferred })),
                        Some(is_mod),
                    ),
                    None => (OnceLock::new(), None, None, None),
                };
                modules.push(Module {
                    name: n,
                    ir: ir_lock,
                    deferred_ir,
                    ir_sig,
                    olean,
                    deferred_olean,
                    cold,
                    path,
                    ir_olean: OnceLock::new(),
                    ir_provided,
                    has_ir_part,
                    is_module,
                });
            }
        }
        Ok(modules)
    }

    /// The entries of extension `ext` in module `m`'s image root (`ModuleData.entries`).
    pub fn entries<'a>(root: Ref<'a>, ext: &str) -> Option<Ref<'a>> {
        let es = root.field(module_data::ENTRIES);
        let mut name = Vec::with_capacity(64);
        (0..es.array_size()).map(|i| es.array_get(i))
            .find(|p| p.field(0).downcast::<crate::views::Name>().is_ok_and(|n| {
                crate::name::write_to_buf(n, &mut name);
                name == ext.as_bytes()
            }))
            .map(|p| p.field(1))
    }

    /// Module `i`'s IR declarations (`Lean.IR.declMapExt`'s entries), mapping its deferred IR on demand.
    pub fn ir_decls(&self, i: usize) -> Option<Ref<'static, crate::view::Array<crate::views::IrDecl>>> {
        // SAFETY: an IR image's `declMapExt` entries are its `Lean.IR.Decl`s, which live for the process.
        Self::entries(self.ir(i).root(), "Lean.IR.declMapExt").map(|e| e.downcast().expect("declMapExt entries"))
    }

    /// Map module `i`'s `.olean` parts (a module outside the module system has one, its IR image).
    pub fn olean(&self, i: usize) -> Result<[Region; 3], region::Error> {
        let module = &self.modules()[i];
        if let Some(parts) = module.mapped_olean() { return Ok(parts); }
        let mut log = self.mapped.mapping.lock().unwrap();
        if let Some(parts) = module.mapped_olean() { return Ok(parts); }
        let parts = if let Some(deferred) = &module.deferred_olean {
            (deferred.map)()
        } else if module.ir_sig.is_some() {
            module_parts(&module.path)?
        } else {
            let ir = module.mapped_ir().expect("non-module search-path IR is eagerly mapped");
            [ir; 3]
        };
        self.log(&mut log, &parts);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_generation_has_the_ranges_that_came_with_it_while_others_map() {
        const RANGES: usize = 200_000;
        let images = Images::new(Vec::new());
        let region = |i: usize| Region { base: 0, begin: (i + 1) * 4096, size: 8, map_begin: 0, map_len: 0, root: std::ptr::null_mut(), fingerprint: [0; 32] };
        std::thread::scope(|scope| {
            let (reader, writer) = (images.clone(), images.clone());
            scope.spawn(move || for i in 0..RANGES { writer.log(&mut writer.mapped.mapping.lock().unwrap(), &[region(i)]); });
            let (mut at, mut ranges) = (reader.generation(), Vec::new());
            at = Generation { logged: 0, ..at };
            while ranges.len() < RANGES {
                let before = ranges.len();
                let now = reader.mapped_since(at, &mut ranges).unwrap();
                assert_eq!(now.logged, at.logged + ranges.len() - before);
                at = now;
            }
            assert!(ranges.iter().enumerate().all(|(i, r)| *r == range_of(&region(i)).unwrap()));
        });
    }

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
            let region = region::compact(root.borrow(), 0x5a76_0000_0000 + i * 4096, &mut |_| unreachable!()).unwrap();
            std::fs::write(dir.join(format!("Fixture.{ext}")), region.bytes).unwrap();
        }
        let module = Obj::<crate::views::Name>::of_str("Fixture").persist();
        let images = Images::imported(vec![dir.clone()], &[module], &mut |_| None).unwrap();
        let initial = images.generation();
        let read = |images: &Images| {
            let rows: Vec<_> = images.extension_entries("fixtureExt").unwrap().collect();
            let [Some(public), Some(private)] = rows[0].1.map(|a| a.map(|a| a.get().addr())) else { panic!("both entries arrays") };
            let typed = images.extension_entries_as::<Any>("fixtureExt").unwrap();
            let [Some(typed_public), Some(typed_private)] = typed[0].1 else { panic!("both entries arrays") };
            assert_eq!([typed_public.addr(), typed_private.addr()], [public, private]);
            assert_eq!([typed_public.get(0).unwrap().addr(), typed_private.get(0).unwrap().addr()], [bx(42) as usize; 2]);
            let mut ranges = Vec::new();
            let generation = images.mapped_ranges(&mut ranges);
            let directory = images.entry_directory().unwrap() as *const ImageEntries as usize;
            (directory, public, private, generation, ranges.len())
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
            // Both threads' mapping is logged once: the three `.olean` parts.
            assert_eq!(result.4, 5);
            let mut later = Vec::new();
            assert_eq!(images.mapped_since(initial, &mut later), Some(result.3));
            assert_eq!(later.len(), 3);
            assert_eq!(images.mapped_since(result.3, &mut later), Some(result.3));
            assert_eq!(later.len(), 3);
            assert_eq!(Images::new(Vec::new()).mapped_since(result.3, &mut later), None);
        });
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A provided module's deferred cold parts are mapped only for an extension they hold, by their known list where
    /// there is one: the entry table's rows (`deferred_cold`), and both ways IR entries are read, before the entry
    /// directory is built and over it.
    #[test]
    fn deferred_cold_parts_map_for_their_extensions_alone() {
        let dir = std::env::temp_dir().join(format!("leap-deferred-cold-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let data = |exts: &[(&str, u64)]| {
            let entries = Obj::array(exts.iter().map(|&(ext, v)| {
                Obj::ctor(0, [Obj::<crate::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v as usize)].into_iter())], 0)
            }).collect::<Vec<_>>().into_iter());
            Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1)
        };
        let file = |name: &str, base: usize, root: Obj| {
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            region::read(&path, &[]).unwrap()
        };
        let hot = file("hot", 0x5a77_0000_0000, data(&[("hotExt", 1)]));
        let ir = file("ir", 0x5a77_0001_0000, data(&[]));
        file("cold", 0x5a77_0002_0000, data(&[("coldExt", 2)]));
        let cold = dir.join("cold");
        let maps = std::sync::Arc::new([AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0)]);
        // Module A's cold parts hold coldExt, B's nothing, and C's don't say.
        let provided = |m: usize, exts: Option<Vec<String>>| {
            let maps = maps.clone();
            Provided { ir: Some(ProvidedIr::Mapped(ir)), olean: ProvidedOlean::Mapped([hot; 3]), is_module: true, path: dir.join(format!("M{m}")), cold_olean: Some(DeferredCold {
                fingerprint: [m as u8; 32], holds: |ext| ext != "hotExt", exts: exts.map(std::sync::Arc::new),
                map: Box::new({ let cold = cold.clone(); move || { maps[m].fetch_add(1, Ordering::Relaxed); [region::read(&cold, &[]).unwrap(); 3] } }),
            }) }
        };
        let (a, b) = (Obj::<crate::views::Name>::of_str("A").persist(), Obj::<crate::views::Name>::of_str("B").persist());
        let mut given = |n: &str| Some(if n == "A" { provided(0, Some(vec!["coldExt".into(), "hotExt".into()])) } else { provided(1, Some(Vec::new())) });
        let images = Images::imported(vec![dir.clone()], &[a, b], &mut given).unwrap();
        let (ia, ib) = (images.modules().iter().position(|m| crate::name::to_string(m.name) == "A").unwrap(), 1 - images.modules().iter().position(|m| crate::name::to_string(m.name) == "A").unwrap());
        let mapped = || [maps[0].load(Ordering::Relaxed), maps[1].load(Ordering::Relaxed)];
        assert_eq!(images.deferred_cold("coldExt"), vec![ia]);
        assert!(images.deferred_cold("otherExt").is_empty() && images.deferred_cold("hotExt").is_empty());
        assert!(images.cold_olean_for(ib, "coldExt").is_none());
        assert_eq!(mapped(), [0, 0]);
        // IR entries before the directory, then over it: an extension no list names maps nothing.
        for pass in 0..2 {
            assert!(images.ir_extension_entries("otherExt").unwrap().is_empty());
            if pass == 0 { assert_eq!(mapped(), [0, 0]); }
            let rows = images.ir_extension_entries("coldExt").unwrap();
            assert_eq!(rows.iter().map(|&(i, _)| i).collect::<Vec<_>>(), vec![ia]);
            images.entry_directory().unwrap();
        }
        assert_eq!(mapped(), [1, 0]);
        assert!(images.cold_entries(ia, "coldExt")[1].is_some());
        let c = Obj::<crate::views::Name>::of_str("C").persist();
        let mut given = |n: &str| Some(match n { "A" => provided(0, Some(vec!["coldExt".into()])), "B" => provided(1, Some(Vec::new())), _ => provided(2, None) });
        let images = Images::imported(vec![dir.clone()], &[c, b, a], &mut given).unwrap();
        let named = |ext: &str| images.deferred_cold(ext).into_iter().map(|i| crate::name::to_string(images.modules()[i].name)).collect::<Vec<_>>();
        let order: Vec<_> = images.modules().iter().map(|m| crate::name::to_string(m.name)).filter(|n| n != "B").collect();
        assert_eq!((named("coldExt"), named("otherExt"), named("hotExt")), (order, vec!["C".to_string()], Vec::new()));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn lazy_entry_directory_resolves_only_queried_extensions_and_validates_on_access() {
        let dir = std::env::temp_dir().join(format!("leap-lazy-entries-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let data = |exts: &[(&str, u64)]| {
            let entries = Obj::array(exts.iter().map(|&(ext, v)| {
                Obj::ctor(0, [Obj::<crate::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v as usize)].into_iter())], 0)
            }).collect::<Vec<_>>().into_iter());
            Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1)
        };
        let file = |name: &str, base: usize, root: Obj| {
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            region::read(&path, &[]).unwrap()
        };
        let ol = file("ol", 0x5a78_0000_0000, data(&[("goodExt", 7)]));
        let ir = file("ir", 0x5a78_0001_0000, data(&[("irExt", 9)]));
        let good_arr = Images::entries(ol.root(), "goodExt").unwrap();
        let ir_arr = Images::entries(ir.root(), "irExt").unwrap();
        let good_off = (good_arr.addr() - ol.begin) as u64;
        let ir_off = (ir_arr.addr() - ir.begin) as u64;

        let a = Obj::<crate::views::Name>::of_str("LazyMod").persist();
        let mut given = |_n: &str| Some(Provided {
            ir: Some(ProvidedIr::Mapped(ir)),
            olean: ProvidedOlean::Mapped([ol; 3]),
            cold_olean: None,
            is_module: true,
            path: dir.join("LazyMod"),
        });
        let mut images = Images::imported(vec![dir.clone()], &[a], &mut given).unwrap();

        let mut raw = Vec::new();
        let push_loc = |buf: &mut Vec<u8>, module: u32, private: u8, part: u8, offset: u64| {
            buf.extend_from_slice(&module.to_le_bytes());
            buf.push(private);
            buf.push(part);
            buf.extend_from_slice(&offset.to_le_bytes());
        };
        let good_pos = raw.len();
        push_loc(&mut raw, 0, 0, 0, good_off);
        push_loc(&mut raw, 0, 1, 2, good_off);
        let bad_pos = raw.len();
        push_loc(&mut raw, 0, 2, 0, good_off); // invalid private flag
        let ir_pos = raw.len();
        push_loc(&mut raw, 0, 0, 0, ir_off);

        let dir_toc = FxHashMap::from_iter([
            (Arc::from("goodExt"), (good_pos, 2)),
            (Arc::from("badExt"), (bad_pos, 1)),
        ]);
        let ir_toc = FxHashMap::from_iter([(Arc::from("irExt"), (ir_pos, 1))]);
        images.set_lazy_entry_directory(Arc::from(raw), dir_toc, ir_toc);

        // Querying metadata and valid extensions must succeed without decoding `badExt`.
        assert!(images.has_ir_extension("irExt").unwrap());
        assert!(!images.has_ir_extension("missingExt").unwrap());
        let mut names: Vec<String> = images.extension_names().unwrap().into_iter().map(|s| s.to_string()).collect();
        names.sort();
        assert_eq!(names, vec!["badExt", "goodExt"]);
        let rows: Vec<_> = images.extension_entries("goodExt").unwrap().collect();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].0, 0);
        assert_eq!(rows[0].1[0].unwrap().get().addr(), good_arr.addr());
        assert_eq!(rows[0].1[1].unwrap().get().addr(), good_arr.addr());
        assert_eq!(images.ir_extension_entry("irExt", 0).unwrap().unwrap().get().addr(), ir_arr.addr());
        assert!(images.ir_extension_entry("missingExt", 0).unwrap().is_none());
        let ir_priv = images.ir_extension_entries("goodExt").unwrap();
        assert_eq!(ir_priv.len(), 1);
        assert_eq!(ir_priv[0].1.addr(), good_arr.addr());

        // Querying the corrupted extension fails cleanly on lazy decode.
        assert!(images.extension_entries("badExt").is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn imported_by_name_deduplicates_diamond_imports_across_shared_and_distinct_names() {
        let dir = std::env::temp_dir().join(format!("leap-diamond-imports-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let mk_import = |n: Ref<'static, crate::views::Name>| Obj::ctor(0, [n.to_owned().erase()], 3);
        let mk_region = |name: &str, base: usize, imps: &[Ref<'static, crate::views::Name>]| {
            let imports = Obj::array(imps.iter().map(|&n| mk_import(n)));
            let root = Obj::ctor(0, [imports, empty(), empty(), empty(), empty()], 1);
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            region::read(&path, &[]).unwrap()
        };
        let a = Obj::<crate::views::Name>::of_str("A").persist();
        let b = Obj::<crate::views::Name>::of_str("B").persist();
        let c = Obj::<crate::views::Name>::of_str("C").persist();
        let d_shared = Obj::<crate::views::Name>::of_str("D").persist();
        let d_other = Obj::<crate::views::Name>::of_str("D").persist();
        assert_ne!(d_shared.addr(), d_other.addr());

        // C imports D via a distinct `Name` object, while B imports `d_shared` twice (covering both `seen_addrs` and `seen`).
        let reg_d = mk_region("D", 0x5a79_0000_0000, &[]);
        let reg_b = mk_region("B", 0x5a79_0001_0000, &[d_shared, d_shared]);
        let reg_c = mk_region("C", 0x5a79_0002_0000, &[d_other]);
        let reg_a = mk_region("A", 0x5a79_0003_0000, &[b, c]);

        let by_name = |name: &str| {
            let reg = match name {
                "A" => reg_a,
                "B" => reg_b,
                "C" => reg_c,
                "D" => reg_d,
                other => panic!("unexpected module {other}"),
            };
            Some(Provided { ir: Some(ProvidedIr::Mapped(reg)), olean: ProvidedOlean::Mapped([reg; 3]), cold_olean: None, is_module: true, path: dir.join(name) })
        };
        let im_str = Images::imported(vec![dir.clone()], &[a, a], &mut |s| by_name(s)).unwrap();
        let im_name = Images::imported_by_name(vec![dir.clone()], &[a, a], &mut |n| by_name(&crate::name::to_string(n))).unwrap();
        let order = |im: &Images| im.modules().iter().map(|m| crate::name::to_string(m.name)).collect::<Vec<_>>();
        assert_eq!(order(&im_str), vec!["D", "B", "C", "A"]);
        assert_eq!(order(&im_name), order(&im_str));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn deferred_olean_maps_on_first_access_and_logs_ranges() {
        let dir = std::env::temp_dir().join(format!("leap-deferred-olean-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let data = |exts: &[(&str, u64)]| {
            let entries = Obj::array(exts.iter().map(|&(ext, v)| {
                Obj::ctor(0, [Obj::<crate::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v as usize)].into_iter())], 0)
            }).collect::<Vec<_>>().into_iter());
            Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1)
        };
        let write_reg = |name: &str, base: usize, root: Obj| {
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            path
        };
        let ir_path = write_reg("ir", 0x5a7a_0000_0000, data(&[]));
        let ol_path = write_reg("ol", 0x5a7a_0001_0000, data(&[("testExt", 11)]));
        let ir = region::read(&ir_path, &[]).unwrap();
        let ol_fp = region::read(&ol_path, &[]).unwrap().fingerprint;
        let maps = Arc::new(AtomicUsize::new(0));
        let maps_c = Arc::clone(&maps);
        let ol_path_c = ol_path.clone();
        let mod_name = Obj::<crate::views::Name>::of_str("DefMod").persist();
        let images = Images::imported(vec![dir.clone()], &[mod_name], &mut |_| {
            let maps = Arc::clone(&maps_c);
            let ol_path = ol_path_c.clone();
            Some(Provided {
                ir: Some(ProvidedIr::Mapped(ir)),
                olean: ProvidedOlean::Deferred(DeferredOlean {
                    fingerprint: ol_fp,
                    map: Box::new(move || {
                        maps.fetch_add(1, Ordering::Relaxed);
                        let r = region::read(&ol_path, &[]).unwrap();
                        [r; 3]
                    }),
                }),
                cold_olean: None,
                is_module: true,
                path: dir.join("DefMod"),
            })
        }).unwrap();

        // Not mapped at import; fingerprint and startup prefix keys work without mapping.
        assert_eq!(maps.load(Ordering::Relaxed), 0);
        assert!(images.modules()[0].mapped_olean().is_none());
        assert_eq!(images.modules()[0].olean_fingerprint(), Some(ol_fp));
        assert_eq!(images.modules()[0].olean_part_fingerprints(), Some([ol_fp; 3]));
        assert_eq!(images.compute_startup_prefix_keys("salt").len(), 1);
        assert_eq!(maps.load(Ordering::Relaxed), 0);

        let before = images.generation();
        let parts = images.olean(0).unwrap();
        assert_eq!(maps.load(Ordering::Relaxed), 1);
        assert_eq!(parts[2].fingerprint, ol_fp);
        assert!(images.modules()[0].mapped_olean().is_some());
        let mut later = Vec::new();
        let after = images.mapped_since(before, &mut later).unwrap();
        assert_ne!(after, before);
        assert_eq!(later.len(), 1, "identical 3-part region logs one range");
        assert_eq!(images.olean(0).unwrap()[0].begin, parts[0].begin);
        assert_eq!(maps.load(Ordering::Relaxed), 1);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn deferred_ir_maps_on_first_use_and_updates_generation() {
        let dir = std::env::temp_dir().join(format!("leap-deferred-ir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let mk_import = |n: Ref<'static, crate::views::Name>| Obj::ctor(0, [n.to_owned().erase()], 3);
        let data = |imps: &[Ref<'static, crate::views::Name>], exts: &[(&str, u64)]| {
            let imports = Obj::array(imps.iter().map(|&n| mk_import(n)));
            let entries = Obj::array(exts.iter().map(|&(ext, v)| {
                Obj::ctor(0, [Obj::<crate::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v as usize)].into_iter())], 0)
            }).collect::<Vec<_>>().into_iter());
            Obj::ctor(0, [imports, empty(), empty(), empty(), entries], 1)
        };
        let write_reg = |name: &str, base: usize, root: Obj| {
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            path
        };
        let dep_name = Obj::<crate::views::Name>::of_str("DefDep").persist();
        let root_name = Obj::<crate::views::Name>::of_str("DefRoot").persist();
        let dep_path = write_reg("dep.ir", 0x5a7b_0000_0000, data(&[], &[("irExt", 1)]));
        let root_path = write_reg("root.ir", 0x5a7b_0001_0000, data(&[dep_name], &[("irExt", 2)]));
        let dep_ref = region::read(&dep_path, &[]).unwrap();
        let root_ref = region::read(&root_path, &[]).unwrap();
        let dep_off = (Images::entries(dep_ref.root(), "irExt").unwrap().addr() - dep_ref.begin) as u64;
        let root_off = (Images::entries(root_ref.root(), "irExt").unwrap().addr() - root_ref.begin) as u64;
        let (dep_fp, root_fp) = (dep_ref.fingerprint, root_ref.fingerprint);
        let maps = Arc::new([AtomicUsize::new(0), AtomicUsize::new(0)]);
        let mut images = Images::imported(vec![dir.clone()], &[root_name], &mut |name| {
            let (idx, path, fp, imps) = if name == "DefDep" {
                (0, dep_path.clone(), dep_fp, Persistent::empty_array())
            } else {
                let imp_p = Persistent::of(mk_import(dep_name).persist()).unwrap();
                (1, root_path.clone(), root_fp, Persistent::array([imp_p].into_iter()))
            };
            let maps = Arc::clone(&maps);
            let path_o = path.clone();
            Some(Provided {
                ir: Some(ProvidedIr::Deferred(DeferredIr {
                    fingerprint: fp,
                    imports: imps,
                    map: Box::new(move || {
                        maps[idx].fetch_add(1, Ordering::Relaxed);
                        region::read(&path, &[]).unwrap()
                    }),
                })),
                olean: ProvidedOlean::Deferred(DeferredOlean {
                    fingerprint: fp,
                    map: Box::new(move || [region::read(&path_o, &[]).unwrap(); 3]),
                }),
                cold_olean: None,
                is_module: true,
                path: dir.join(name),
            })
        }).unwrap();

        // Import traversal, fingerprints, and prefix keys succeed with 0 IR or olean mappings.
        assert_eq!(images.modules().len(), 2);
        assert_eq!(images.mapped_ir_count(), 0);
        assert_eq!(maps[0].load(Ordering::Relaxed), 0);
        assert_eq!(maps[1].load(Ordering::Relaxed), 0);
        assert_eq!(images.modules()[0].ir_fingerprint(), dep_fp);
        assert_eq!(images.modules()[1].ir_fingerprint(), root_fp);
        assert_eq!(images.compute_startup_prefix_keys("salt").len(), 2);
        assert_eq!(images.mapped_ir_count(), 0);

        // Lazy IR directory lookup for module 0 maps ONLY module 0 and leaves module 1 unmapped.
        let mut raw = Vec::new();
        for (m, off) in [(0u32, dep_off), (1u32, root_off)] {
            raw.extend_from_slice(&m.to_le_bytes());
            raw.push(0);
            raw.push(0);
            raw.extend_from_slice(&off.to_le_bytes());
        }
        images.set_lazy_entry_directory(
            Arc::from(raw),
            FxHashMap::default(),
            FxHashMap::from_iter([(Arc::from("irExt"), (0, 2))]),
        );
        let before = images.generation();
        assert!(images.ir_extension_entry("irExt", 0).unwrap().is_some());
        assert_eq!(images.mapped_ir_count(), 1);
        assert_eq!(maps[0].load(Ordering::Relaxed), 1);
        assert_eq!(maps[1].load(Ordering::Relaxed), 0);
        let mut later = Vec::new();
        let after = images.mapped_since(before, &mut later).unwrap();
        assert_ne!(after, before);
        assert_eq!(later.len(), 1);

        // Explicit mapping of module 1 maps it once.
        let _ = images.ir(1);
        let _ = images.ir(1);
        assert_eq!(images.mapped_ir_count(), 2);
        assert_eq!(maps[1].load(Ordering::Relaxed), 1);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
