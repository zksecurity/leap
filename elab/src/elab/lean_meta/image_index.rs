//! The locations of each extension's exported arrays in the immutable dependency images.
use lean_rt::images::{ImageEntries, Images};
use lean_rt::name::name_string;
use lean_rt::obj::O;
use lean_rt::region::Region;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::sync::Arc;

/// An array may belong to an earlier part of the same compaction.
#[derive(Serialize, Deserialize)]
struct Location {
    module: u32,
    private: bool,
    part: u8,
    offset: u64,
}

impl Location {
    fn new(module: usize, private: bool, parts: &[Region; 3], array: O) -> Option<Self> {
        for (part, region) in parts.iter().enumerate() {
            if let Some(offset) = (array as usize).checked_sub(region.begin)
                && offset < region.size
            {
                return Some(Self { module: module.try_into().ok()?, private, part: part as u8, offset: offset as u64 });
            }
        }
        None
    }

    fn array(&self, parts: &[Region; 3]) -> Option<O> {
        let r = parts.get(self.part as usize)?;
        let offset = usize::try_from(self.offset).ok()?;
        // The first object follows the region header and root word. An array includes its two size words.
        if offset < 96 || offset % 8 != 0 || offset.checked_add(24)? > r.size { return None; }
        Some((r.begin + offset) as O)
    }
}

type Directory = FxHashMap<Arc<str>, Vec<Location>>;

#[derive(Serialize, Deserialize)]
struct CachedIndex {
    build_id: String,
    /// Per-module `(ir.fingerprint, olean[2].fingerprint)` in module order, enabling prefix reuse
    /// when a larger dependency set extends an earlier startup cache.
    modules: Vec<([u8; 32], [u8; 32])>,
    directory: Directory,
}

fn module_fingerprints(images: &Images, regions: &[[Region; 3]]) -> Vec<([u8; 32], [u8; 32])> {
    images.modules().iter().zip(regions).map(|(m, parts)| (m.ir.fingerprint, parts[2].fingerprint)).collect()
}

fn key(images: &Images, regions: &[[Region; 3]]) -> blake3::Hash {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_IMAGE_CACHE_ID").as_bytes());
    for (m, parts) in images.modules().iter().zip(regions) {
        let name = name_string(m.name);
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&m.ir.fingerprint);
        h.update(&parts[2].fingerprint);
    }
    h.finalize()
}

fn resolve_directory(directory: &Directory, regions: &[[Region; 3]]) -> Option<ImageEntries> {
    let mut indices = ImageEntries::default();
    for (name, entries) in directory {
        let rows = indices.entry(Arc::clone(name)).or_default();
        for loc in entries {
            let i = loc.module as usize;
            let array = loc.array(regions.get(i)?)?;
            if rows.last().is_some_and(|r| r.0 > i) { return None; }
            if rows.last().is_none_or(|r| r.0 != i) { rows.push((i, [std::ptr::null_mut(); 2])); }
            let slot = &mut rows.last_mut()?.1[usize::from(loc.private)];
            if !slot.is_null() { return None; }
            *slot = array;
        }
    }
    Some(indices)
}

fn decode_cached(raw: &[u8], expected_key: Option<blake3::Hash>) -> Option<CachedIndex> {
    let (header, payload) = raw.split_at_checked(64)?;
    if let Some(k) = expected_key
        && &header[..32] != k.as_bytes()
    {
        return None;
    }
    if &header[32..] != blake3::hash(payload).as_bytes() {
        return None;
    }
    let cached: CachedIndex = bincode::deserialize(payload).ok()?;
    if cached.build_id != env!("LEAP_IMAGE_CACHE_ID") {
        return None;
    }
    Some(cached)
}

fn decode(raw: &[u8], key: blake3::Hash, regions: &[[Region; 3]]) -> Option<ImageEntries> {
    let cached = decode_cached(raw, Some(key))?;
    resolve_directory(&cached.directory, regions)
}

/// Candidate `olean-entries.bin` files across `search_dirs` (each dir itself and its immediate subdirectories).
fn candidate_files(search_dirs: &[PathBuf], file_name: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for root in search_dirs {
        let direct = root.join(file_name);
        if direct.is_file() {
            out.push(direct);
        }
        let Ok(entries) = std::fs::read_dir(root) else { continue };
        for entry in entries.flatten() {
            let p = entry.path().join(file_name);
            if p.is_file() {
                out.push(p);
            }
        }
    }
    out
}

/// Find the longest cached prefix of `fps` across `search_dirs`, without touching any mapped module pages.
fn find_best_prefix(search_dirs: &[PathBuf], fps: &[([u8; 32], [u8; 32])]) -> Option<(usize, Directory)> {
    let mut best: Option<(usize, Directory)> = None;
    for path in candidate_files(search_dirs, "olean-entries.bin") {
        let Ok(raw) = std::fs::read(&path) else { continue };
        let Some(cached) = decode_cached(&raw, None) else { continue };
        let p = cached.modules.len();
        if p == 0 || p > fps.len() || cached.modules.as_slice() != &fps[..p] {
            continue;
        }
        if best.as_ref().is_none_or(|(bp, _)| p > *bp) {
            best = Some((p, cached.directory));
            if p == fps.len() {
                break;
            }
        }
    }
    best
}

fn advise_range(begin: usize, size: usize, advice: libc::c_int) {
    if size > 0 {
        // SAFETY: `(begin, size)` is a valid immutable `MAP_PRIVATE` file mapping with no pointer fixups (`begin == base`).
        unsafe { libc::madvise(begin as *mut libc::c_void, size, advice); }
    }
}

/// Release clean file-backed pages of an un-displaced region back to the OS (`MADV_DONTNEED`).
/// A displaced region (`begin != base`) holds relocated pointers in private anon pages and must not be dropped.
fn release_region(r: &Region) {
    if r.begin == r.base {
        advise_range(r.begin, r.size, libc::MADV_DONTNEED);
    }
}

/// Issue parallel `MADV_WILLNEED` across un-displaced mapped ranges so cold disk scans run with I/O concurrency.
fn prefetch_ranges(ranges: &[(usize, usize)]) {
    if ranges.len() >= 16 {
        crate::build::par::map(ranges, |&(begin, size)| advise_range(begin, size, libc::MADV_WILLNEED));
    }
}

/// The three module-system parts must be fresh mappings seen only by the read-only index scan.
/// A displaced part can force pointer fixups even in later parts at their preferred addresses.
fn release_scan_pages(parts: &[Region; 3]) {
    if parts.iter().all(|r| r.begin == r.base) {
        let mut seen = [0usize; 3];
        let mut n = 0;
        for r in parts {
            if seen[..n].contains(&r.begin) { continue; }
            seen[n] = r.begin;
            n += 1;
            release_region(r);
        }
    }
}

/// Release clean scanned `Section::Ir` / `.ir` pages after `lean_rt::load` builds or restores its function directory.
pub(super) fn release_ir_pages(images: &Images) {
    for module in images.modules() {
        if module.ir_sig.is_none_or(|s| s.begin == s.base) {
            release_region(&module.ir);
        }
    }
}

/// Index the images' extension arrays from their startup cache (`super::startup_cache`, by the images and the code
/// that reads them) or extend the longest matching prefix cache, and name the runtime's function directory cache next to it.
fn populate(images: &mut Images) -> Result<(), lean_rt::region::Error> {
    let regions: Vec<_> = (0..images.modules().len()).map(|i| images.olean(i)).collect::<Result<_, _>>()?;
    let key = key(images, &regions);
    let dir = super::startup_cache(&key);
    let path = dir.join("olean-entries.bin");
    let path = path.as_path();
    let mut search_dirs = vec![super::cache_dir().join("startup")];
    if let Some(tc) = std::env::var_os("LEAP_TOOLCHAIN") {
        let tc_startup = PathBuf::from(tc).join("startup");
        if tc_startup.is_dir() {
            search_dirs.push(tc_startup);
        }
    }
    images.registration_cache = Some((dir.join("ir-functions.bin"), key));
    images.startup_search_dirs = search_dirs.clone();
    if let Ok(raw) = std::fs::read(path)
        && let Some(indices) = decode(&raw, key, &regions)
    {
        // SAFETY: decode resolves all entries to the permanent mapped regions.
        unsafe { images.set_entry_directory(indices); }
        return Ok(());
    }
    let fps = module_fingerprints(images, &regions);
    let (prefix_len, mut directory) = find_best_prefix(&search_dirs, &fps).unwrap_or_else(|| (0, Directory::default()));
    if prefix_len < images.modules().len() {
        const CHUNK: usize = 256;
        let mut chunk_start = prefix_len;
        while chunk_start < images.modules().len() {
            let chunk_end = (chunk_start + CHUNK).min(images.modules().len());
            let mut ranges = Vec::with_capacity(chunk_end - chunk_start);
            for parts in &regions[chunk_start..chunk_end] {
                let mut seen = [0usize; 3];
                let mut n = 0;
                for r in parts {
                    if r.begin == r.base && r.size > 0 && !seen[..n].contains(&r.begin) {
                        seen[n] = r.begin;
                        n += 1;
                        ranges.push((r.begin, r.size));
                    }
                }
            }
            prefetch_ranges(&ranges);
            let scanned = images.scan_entries_range(chunk_start..chunk_end)?;
            for (name, rows) in &scanned {
                let locations = directory.entry(name.clone()).or_default();
                for &(i, arrays) in rows {
                    for (side, array) in arrays.into_iter().enumerate() {
                        if array.is_null() { continue; }
                        locations.push(Location::new(i, side == 1, &regions[i], array)
                            .ok_or_else(|| lean_rt::region::Error::Format(format!("extension {name} outside its compacted image")))?);
                    }
                }
            }
            // Release scanned read-only pages of both module-system `.olean` parts and artifact `Section::Entries`.
            for parts in &regions[chunk_start..chunk_end] {
                release_scan_pages(parts);
            }
            chunk_start = chunk_end;
        }
    }
    // If `ir-functions.bin` is not yet cached, prefetch un-displaced `Section::Ir` mappings in parallel before `load_rt`.
    if !dir.join("ir-functions.bin").is_file() {
        let ir_ranges: Vec<(usize, usize)> = images
            .modules()
            .iter()
            .skip(prefix_len)
            .filter(|m| m.ir.begin == m.ir.base && m.ir.size > 0)
            .map(|m| (m.ir.begin, m.ir.size))
            .collect();
        let total_ir: usize = ir_ranges.iter().map(|&(_, s)| s).sum();
        if total_ir <= 512 << 20 {
            prefetch_ranges(&ir_ranges);
        }
    }
    if let Some(indices) = resolve_directory(&directory, &regions) {
        // SAFETY: resolve_directory resolves all entries to the permanent mapped regions.
        unsafe { images.set_entry_directory(indices); }
    }
    let cached = CachedIndex {
        build_id: env!("LEAP_IMAGE_CACHE_ID").to_string(),
        modules: fps,
        directory,
    };
    let payload = bincode::serialize(&cached).expect("serialize imported entry index");
    // A pruning process may have removed the directory meanwhile: the next process then builds the index again.
    match crate::env::replace_parts(path, &[key.as_bytes(), blake3::hash(&payload).as_bytes(), &payload]) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        r => r?,
    }
    Ok(())
}

/// Index the images' extension arrays and set up the runtime's function directory cache, both kept by the images'
/// content in this machine's cache (`startup/`), so that every process loading the same images reads them.
pub(super) fn imported(search: Vec<PathBuf>, roots: &[O], provided: &mut dyn FnMut(&str) -> Option<lean_rt::images::Provided>) -> Images {
    let mut images = Images::imported(search, roots, provided).unwrap_or_else(|e| panic!("loading imported Lean images: {e}"));
    populate(&mut images).expect("index imported Lean extension entries");
    images
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_preserves_pointer_fixups_in_parts_at_their_preferred_address() {
        // Model three separate parts. The second and third contain relocated pointers
        // into the first, which could not be mapped at its preferred address.
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let ptr = unsafe { libc::mmap(std::ptr::null_mut(), 3 * page, libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) };
        assert_ne!(ptr, libc::MAP_FAILED);
        let mut parts = std::array::from_fn(|i| {
            let begin = ptr as usize + i * page;
            Region { base: begin, begin, root: std::ptr::null_mut(), size: page, fingerprint: [0; 32] }
        });
        parts[0].base = 0;
        unsafe {
            for part in &parts[1..] { *(part.begin as *mut usize) = parts[0].begin; }
            release_scan_pages(&parts);
            for part in &parts[1..] { assert_eq!(*(part.begin as *const usize), parts[0].begin); }
            assert_eq!(libc::munmap(ptr, 3 * page), 0);
        }
    }

    #[test]
    fn index_relocates_arrays_from_earlier_parts_and_rejects_changed_inputs() {
        let region = |begin| Region { base: 0, begin, size: 256, root: std::ptr::null_mut(), fingerprint: [0; 32] };
        let old = [region(4096), region(8192), region(12288)];
        let new = [region(16384), region(20480), region(24576)];
        let loc = Location::new(0, true, &old, (old[0].begin + 128) as O).unwrap();
        assert_eq!(loc.array(&new), Some((new[0].begin + 128) as O));
        let key = blake3::hash(b"images");
        let serialize = |offset| {
            let loc = Location { offset, ..loc };
            let entries = Directory::from_iter([("ext".into(), vec![loc])]);
            let cached = CachedIndex { build_id: env!("LEAP_IMAGE_CACHE_ID").to_string(), modules: vec![([0; 32], [0; 32])], directory: entries };
            let data = bincode::serialize(&cached).unwrap();
            [key.as_bytes().as_slice(), blake3::hash(&data).as_bytes(), &data].concat()
        };
        let mut raw = serialize(128);
        let indices = decode(&raw, key, &[new]).unwrap();
        assert_eq!(indices["ext"][0].0, 0);
        assert!(indices["ext"][0].1[0].is_null());
        assert_eq!(indices["ext"][0].1[1] as usize, new[0].begin + 128);
        assert!(decode(&raw, blake3::hash(b"replacement"), &[new]).is_none());
        *raw.last_mut().unwrap() ^= 1;
        assert!(decode(&raw, key, &[new]).is_none());
        assert!(decode(&serialize(248), key, &[new]).is_none());
    }
}
