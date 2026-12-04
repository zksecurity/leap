//! Compacted regions: `.olean` and `.ir` files, which are images of Lean objects at the base address
//! their header names ([the `.olean` format](../../../refs/olean.md)).
//!
//! A file is mapped at its base address when that range is free, so its pointers are valid as they are;
//! otherwise it is mapped elsewhere and every pointer is relocated, as Lean's `region_reader` does. The
//! parts of a module-system module (`.olean`, `.olean.server`, `.olean.private`; `.ir.sig`, `.ir`) are
//! written as one compaction, so later parts point into earlier ones, which are given as dependencies.
use crate::obj::*;
use std::fs::File;
use std::os::unix::io::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::io::Write;

const HEADER: usize = 88;
/// The Lean version whose images these are (`elab/lean-meta/lean-toolchain`), at offset 7 of the header (33-byte NUL-padded field).
const LEAN_VERSION: &str = env!("LEAN_VERSION");
const _: () = assert!(LEAN_VERSION.len() < 33);
/// The header's version byte of an image holding closures (`CompactedRegion.save`'s `allowClosures`). Its closures name
/// their functions, which the reading process resolves ([`closures`]), so stock Lean, whose version 3 relocates native
/// function pointers instead, refuses it.
pub const CLOSURE_VERSION: u8 = 0x83;

/// A mapped region; it lives as long as the process.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    /// The address the file asks to be mapped at.
    pub base: usize,
    /// Where it is mapped.
    pub begin: usize,
    pub size: usize,
    pub root: O,
    /// File identity of this image and the images its pointers refer to.
    pub fingerprint: [u8; 32],
}

impl Region {
    /// The root object, borrowed for the rest of the process: a mapped region is never unmapped.
    pub fn root(&self) -> crate::obj::Ref<'static> {
        // SAFETY: the region's root, mapped for the process's lifetime.
        unsafe { crate::obj::Ref::from_raw(self.root) }
    }
}

#[derive(Debug)]
pub enum Error {
    Io(std::io::Error),
    Format(String),
}
impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Error::Io(e)
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{e}"),
            Error::Format(s) => write!(f, "{s}"),
        }
    }
}

/// Map `path`, whose pointers may also point into the regions `deps`.
pub fn read(path: &std::path::Path, deps: &[Region]) -> Result<Region, Error> {
    let f = File::open(path)?;
    let metadata = f.metadata()?;
    let fingerprint = file_fingerprint(&metadata, deps);
    map_file(path, &f, 0, metadata.len() as usize, fingerprint, deps)
}

/// The Lean version string validated in region headers.
pub fn lean_version() -> &'static str {
    LEAN_VERSION
}

/// Cached header metadata for a single compacted-region artifact section, keyed by its 32-byte
/// content hash. Allows mapping an un-displaced section with zero file reads and zero page faults.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachedHeader {
    pub base: usize,
    /// Scalar (`odd`) or 8-byte-aligned offset from `base` in `[HEADER + 8, size)`.
    pub root_rel: usize,
}

/// Advise the kernel against sequential readahead on `[offset, offset + size)` of `file` before
/// header probes (`read_at` / `read_exact_at`).
pub fn advise_random(file: &File, offset: usize, size: usize) {
    // SAFETY: `file.as_raw_fd()` is an open descriptor; `posix_fadvise` is advisory.
    let _ = unsafe { libc::posix_fadvise(file.as_raw_fd(), offset as libc::off_t, size as libc::off_t, libc::POSIX_FADV_RANDOM) };
}

/// Encode `value` relative to `region` (scalar kept as odd `usize`, pointer as offset in `[HEADER + 8, size)`).
pub fn encode_ptr(region: &Region, value: O) -> Option<usize> {
    if is_scalar(value) {
        return Some(value as usize);
    }
    let off = (value as usize).checked_sub(region.begin)?;
    (off >= HEADER + 8 && off % 8 == 0 && off < region.size).then_some(off)
}

/// Decode a `rel` produced by [`encode_ptr`] back into an object pointer inside `region`.
pub fn decode_ptr(region: &Region, rel: usize) -> Option<O> {
    let addr = if rel == 0 {
        return None;
    } else if rel & 1 == 1 {
        rel
    } else if rel >= HEADER + 8 && rel % 8 == 0 && rel < region.size {
        region.begin + rel
    } else {
        return None;
    };
    Some(std::ptr::with_exposed_provenance_mut(addr))
}

/// Map the region of `size` bytes at the page-aligned `offset` of `file` (at `path`), whose bytes hash to `content`
/// and point into nothing outside it.
pub fn map_section(path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32]) -> Result<Region, Error> {
    map_section_cached(path, file, offset, size, content, None)
}

/// Like [`map_section`], skipping the header `pread` when `cached` supplies validated header metadata
/// for `content` and the mapping lands at its preferred base address.
pub fn map_section_cached(
    path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32],
    cached: Option<CachedHeader>,
) -> Result<Region, Error> {
    let mut hash = blake3::Hasher::new();
    hash.update(content);
    hash.update(&0u64.to_le_bytes());
    let fingerprint = *hash.finalize().as_bytes();
    if let Some(hdr) = cached
        && size >= HEADER + 8
        && hdr.base != 0
        && hdr.base % 4096 == 0
    {
        let probe = Region { base: hdr.base, begin: hdr.base, size, root: std::ptr::null_mut(), fingerprint };
        if let Some(root) = decode_ptr(&probe, hdr.root_rel) {
            return map_region_bytes(path, file, offset, size, hdr.base, root, fingerprint, &[]);
        }
    }
    map_file(path, file, offset, size, fingerprint, &[])
}

fn map_region_bytes(
    path: &std::path::Path, f: &File, offset: usize, size: usize,
    base: usize, unrelocated_root: O, fingerprint: [u8; 32], deps: &[Region],
) -> Result<Region, Error> {
    let fd = f.as_raw_fd();
    let prot = libc::PROT_READ | libc::PROT_WRITE;
    let at = offset as libc::off_t;
    // SAFETY: `fd` is an open immutable image file; mapping at `base` (or relocating on displacement)
    // and marking `MADV_RANDOM` match `Region`'s process-lifetime invariant.
    let begin = unsafe {
        let mut begin = libc::mmap(base as *mut libc::c_void, size, prot, libc::MAP_PRIVATE | libc::MAP_FIXED_NOREPLACE, fd, at);
        if begin == libc::MAP_FAILED || begin as usize != base {
            if begin != libc::MAP_FAILED {
                libc::munmap(begin, size);
            }
            begin = libc::mmap(std::ptr::null_mut(), size, prot, libc::MAP_PRIVATE, fd, at);
            if begin == libc::MAP_FAILED {
                return Err(std::io::Error::last_os_error().into());
            }
        }
        // Importers read a region's objects scattered over it: readahead around each fault would read the rest of the
        // file into the page cache with them.
        if libc::madvise(begin, size, libc::MADV_RANDOM) != 0 {
            let e = std::io::Error::last_os_error();
            libc::munmap(begin, size);
            return Err(e.into());
        }
        begin as usize
    };
    let mut r = Region { base, begin, size, root: std::ptr::null_mut(), fingerprint };
    if begin == base && deps.iter().all(|d| d.begin == d.base) {
        // The root word follows the header. Using the header/cached root leaves unused
        // image parts (including relocation dependencies) out of the resident set.
        r.root = unrelocated_root;
    } else {
        r.root = unsafe { relocate(&r, deps) }.map_err(|e| Error::Format(format!("{}: {e}", path.display())))?;
    }
    crate::obj::register_immutable_range(r.begin, r.size);
    Ok(r)
}

fn map_file(path: &std::path::Path, f: &File, offset: usize, size: usize, fingerprint: [u8; 32], deps: &[Region]) -> Result<Region, Error> {
    if size < HEADER + 8 {
        return Err(Error::Format(format!("{}: too short", path.display())));
    }
    advise_random(f, offset, size);
    let mut hdr = [0u8; HEADER + 8];
    f.read_exact_at(&mut hdr, offset as u64)?;
    if &hdr[0..5] != b"olean" || (hdr[5] != 2 && hdr[5] != CLOSURE_VERSION) {
        return Err(Error::Format(format!("{}: not a version 2 olean image", path.display())));
    }
    if &hdr[7..7 + LEAN_VERSION.len()] != LEAN_VERSION.as_bytes() || hdr[7 + LEAN_VERSION.len()] != 0 {
        return Err(Error::Format(format!("{}: not written by Lean {LEAN_VERSION}", path.display())));
    }
    let base = usize::from_le_bytes(hdr[80..88].try_into().unwrap());
    let root = usize::from_le_bytes(hdr[HEADER..].try_into().unwrap()) as O;
    map_region_bytes(path, f, offset, size, base, root, fingerprint, deps)
}

/// Identity of the open file supplying a mapping and the regions its pointers may reference.
fn file_fingerprint(metadata: &std::fs::Metadata, deps: &[Region]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new();
    hash.update(&file_identity(metadata));
    hash.update(&(deps.len() as u64).to_le_bytes());
    for dependency in deps { hash.update(&dependency.fingerprint); }
    *hash.finalize().as_bytes()
}

/// Change time also detects in-place rewrites that preserve length and modification time.
pub fn file_identity(metadata: &std::fs::Metadata) -> [u8; 56] {
    let mut bytes = [0; 56];
    let fields = [metadata.dev(), metadata.ino(), metadata.len(), metadata.mtime() as u64,
        metadata.mtime_nsec() as u64, metadata.ctime() as u64, metadata.ctime_nsec() as u64];
    for (slot, field) in bytes.chunks_exact_mut(8).zip(fields) { slot.copy_from_slice(&field.to_le_bytes()); }
    bytes
}

fn fix(p: O, own: &Region, deps: &[Region]) -> Result<O, String> {
    if is_scalar(p) {
        return Ok(p);
    }
    let a = p as usize;
    if a >= own.base && a < own.base + own.size {
        return Ok((own.begin + (a - own.base)) as O);
    }
    for d in deps {
        if a >= d.base && a < d.base + d.size {
            return Ok((d.begin + (a - d.base)) as O);
        }
    }
    Err(format!("pointer {a:#x} outside the region and its dependencies"))
}

/// The walk of `region_reader::read`: objects follow the root slot back to back, 8-byte aligned.
unsafe fn relocate(r: &Region, deps: &[Region]) -> Result<O, String> {
    unsafe {
        let root = fix(*((r.begin + HEADER) as *const usize) as O, r, deps)?;
        let mut next = r.begin + HEADER + 8;
        let end = r.begin + r.size;
        while next < end {
            let o = next as O;
            let t = tag(o);
            let sz;
            if t <= MAX_CTOR_TAG {
                for i in 0..ctor_num_objs(o) {
                    ctor_set(o, i, fix(ctor_get(o, i), r, deps)?);
                }
                sz = (*o).cs_sz as usize;
            } else {
                match t {
                    ARRAY => {
                        for i in 0..array_size(o) {
                            *array_data(o).add(i) = fix(array_get(o, i), r, deps)?;
                        }
                        sz = 24 + 8 * array_cap(o);
                    }
                    SCALAR_ARRAY => sz = 24 + sarray_elem(o) * array_cap(o),
                    STRING => sz = 32 + str_cap(o),
                    MPZ => {
                        let p = o as *mut u8;
                        let n = (*(p.add(12) as *const i32)).unsigned_abs() as usize;
                        *(p.add(16) as *mut usize) = p.add(24) as usize;
                        sz = 24 + 8 * n;
                    }
                    THUNK | REF | TASK => {
                        *cell_val(o) = fix(*cell_val(o), r, deps)?;
                        sz = if t == REF { 16 } else { 24 };
                    }
                    CLOSURE => {
                        let fun = (o as *mut u8).add(crate::layout::CLOSURE_FUN as usize) as *mut usize;
                        *fun = fix(*fun as O, r, deps)? as usize;
                        for i in 0..closure_fixed(o) {
                            *closure_args(o).add(i) = fix(*closure_args(o).add(i), r, deps)?;
                        }
                        sz = 24 + 8 * closure_fixed(o);
                    }
                    _ => return Err(format!("object with tag {t} in a compacted region")),
                }
            }
            next += (sz + 7) & !7;
        }
        Ok(root)
    }
}

/// The objects of region `r`, in the order they are laid out.
fn for_each_object(r: &Region, mut f: impl FnMut(O)) {
    unsafe {
        let mut next = r.begin + HEADER + 8;
        let end = r.begin + r.size;
        while next < end {
            let o = next as O;
            let t = tag(o);
            let sz = if t <= MAX_CTOR_TAG { (*o).cs_sz as usize } else {
                match t {
                    ARRAY => 24 + 8 * array_cap(o),
                    SCALAR_ARRAY => 24 + sarray_elem(o) * array_cap(o),
                    STRING => 32 + str_cap(o),
                    MPZ => 24 + 8 * (*((o as *const u8).add(12) as *const i32)).unsigned_abs() as usize,
                    REF => 16,
                    THUNK | TASK => 24,
                    CLOSURE => 24 + 8 * closure_fixed(o),
                    _ => unreachable!("an image's objects are sized when it is mapped"),
                }
            };
            f(o);
            next += (sz + 7) & !7;
        }
    }
}

/// The closures of region `r` when its image holds some ([`CLOSURE_VERSION`]): each one's function field is the address
/// of the function's name (a Lean name in the image), for the reading process to resolve to its function.
pub fn closures(r: &Region) -> Vec<O> {
    let mut out = Vec::new();
    if unsafe { *((r.begin + 5) as *const u8) } != CLOSURE_VERSION {
        return out;
    }
    for_each_object(r, |o| if unsafe { tag(o) } == CLOSURE { out.push(o) });
    out
}

/// Whether region `r` holds a mutable cell (a `Ref`, `Thunk` or `Task`): one without any holds only immutable values.
pub fn holds_mutable_cells(r: &Region) -> bool {
    let mut mutable = false;
    for_each_object(r, |o| mutable |= matches!(unsafe { tag(o) }, REF | THUNK | TASK));
    mutable
}

/// A compacted region's bytes.
pub struct Compacted {
    pub bytes: Vec<u8>,
    /// Whether the compacted region contains any mutable cell (`Ref`, `Thunk`, `Task`).
    pub has_mutable_cells: bool,
}

/// The objects reachable from `root` as a compacted region at base address `base`, which [`map_section`] maps
/// ([`Compactor::compact`] of a new compactor without dependencies).
pub fn compact(root: O, base: usize, external: &mut dyn FnMut(O) -> Result<O, String>) -> Result<Compacted, Error> {
    Compactor::new(base, Vec::new()).compact(root, external, None)
}

/// Lean's `object_compactor`: the parts it saves form one image at its base address, each part a file of its own
/// beginning at a 64 KiB boundary, so a later part points into earlier ones; objects in its dependency regions are not
/// written but pointed to at their base addresses.
pub struct Compactor {
    base: usize,
    /// The image's size so far.
    size: usize,
    /// The image address of each object written so far (an external's stands for its replacement's).
    at: rustc_hash::FxHashMap<usize, usize>,
    deps: Vec<Region>,
    /// The objects written for externals, kept so that their addresses keep standing for them.
    replacements: Vec<Replacement>,
}

const PART_ALIGN: usize = 1 << 16;

impl Compactor {
    pub fn new(base: usize, deps: Vec<Region>) -> Compactor {
        Compactor { base, size: 0, at: rustc_hash::FxHashMap::default(), deps, replacements: Vec::new() }
    }

    /// The address object `o` is written at: a dependency's base-relative address, or one this compactor gave.
    fn known(&self, o: O) -> Option<usize> {
        let a = o as usize;
        if let Some(&x) = self.at.get(&a) {
            return Some(x);
        }
        self.deps.iter().find(|d| a >= d.begin && a < d.begin + d.size).map(|d| d.base + (a - d.begin))
    }

    /// Write the next part to `path` ([`Compactor::compact`]).
    pub fn save(&mut self, path: &std::path::Path, root: O, external: &mut dyn FnMut(O) -> Result<O, String>,
                closure_name: Option<&mut dyn FnMut(usize) -> O>) -> Result<(), Error> {
        let part = self.compact(root, external, closure_name).map_err(|e| match e {
            Error::Format(e) => Error::Format(format!("{}: {e}", path.display())),
            e => e,
        })?;
        let temp = path.with_extension(format!("tmp{}", std::process::id()));
        let mut file = File::options().write(true).create(true).truncate(true).open(&temp)?;
        file.write_all(&part.bytes)?;
        std::fs::rename(&temp, path)?;
        Ok(())
    }

    /// The objects reachable from `root` not written before, as the next part: each object once, and byte-equal objects
    /// once (max sharing), persistent, arrays and strings without spare capacity, big numbers in GMP's layout, thunks and tasks by their
    /// values, as Lean's `object_compactor` writes them. An external object is written as the owned object `external`
    /// gives for it, retained until serialization finishes. Unforced thunks are not data and fail; so do closures unless
    /// `closure_name` gives the name of a closure's function (borrowed), which the image then holds in its place
    /// ([`CLOSURE_VERSION`]).
    pub fn compact(&mut self, root: O, external: &mut dyn FnMut(O) -> Result<O, String>,
                   mut closure_name: Option<&mut dyn FnMut(usize) -> O>) -> Result<Compacted, Error> {
        let fail = Error::Format;
        let start = self.size.div_ceil(PART_ALIGN) * PART_ALIGN;
        let part_base = self.base + start;
        // Objects are written after their children (post-order), so that an object's bytes, its children's addresses
        // included, are final when it is written: one byte-equal to an object written before takes that one's address
        // (`max_sharing`, as Lean's `object_compactor` shares), but references, which are mutable, and big numbers, which
        // point into themselves. `self.at` takes each object's image address as it is written.
        let mut replaced: rustc_hash::FxHashMap<usize, Replacement> = rustc_hash::FxHashMap::default();
        let mut ref_values: rustc_hash::FxHashMap<usize, Replacement> = rustc_hash::FxHashMap::default();
        // The offset and length of the first object written with each hash of its bytes, and of the others with that
        // hash and other bytes (a part is below 4 GiB).
        let mut shared: rustc_hash::FxHashMap<u64, (u32, u32)> = rustc_hash::FxHashMap::default();
        let mut colliding: rustc_hash::FxHashMap<u64, Vec<(u32, u32)>> = rustc_hash::FxHashMap::default();
        let mut b: Vec<u8> = Vec::new();
        let mut out = vec![0u8; HEADER + 8];
        let mut has_closures = false;
        let mut has_mutable_cells = false;
        // Each closure's function name, by the closure.
        let mut fun_names: rustc_hash::FxHashMap<usize, O> = rustc_hash::FxHashMap::default();
        // The objects whose children are being written: an object met again among them is a cycle, which only a
        // reference may close (its offset is taken before its value is written).
        let mut open: rustc_hash::FxHashSet<usize> = rustc_hash::FxHashSet::default();
        let mut todo: Vec<(O, bool)> = vec![(root, false)];
        while let Some((mut o, children_done)) = todo.pop() {
            // A reference's address is known before its value is written (its second visit).
            if is_scalar(o) || !children_done && self.known(o).is_some() {
                continue;
            }
            unsafe {
                if tag(o) == EXTERNAL {
                    let r = match replaced.get(&(o as usize)) {
                        Some(r) => r.0,
                        None => {
                            let r = external(o).map_err(fail)?;
                            replaced.insert(o as usize, Replacement(r));
                            r
                        }
                    };
                    if is_scalar(r) || !children_done && self.known(r).is_some() {
                        continue;
                    }
                    o = r;
                }
                let t = tag(o);
                if !children_done {
                    if self.at.contains_key(&(o as usize)) {
                        continue;
                    }
                    if !open.insert(o as usize) {
                        return Err(fail("a cycle of objects not through a reference".into()));
                    }
                    todo.push((o, true));
                    match t {
                        _ if t <= MAX_CTOR_TAG => todo.extend((0..ctor_num_objs(o)).map(|i| (ctor_get(o, i), false))),
                        ARRAY => todo.extend((0..array_size(o)).map(|i| (array_get(o, i), false))),
                        SCALAR_ARRAY | STRING | MPZ => {}
                        THUNK | TASK | REF => {
                            has_mutable_cells = true;
                            let v = if t == REF && shared_ref(o) {
                                let value = read_ref(o, false);
                                ref_values.insert(o as usize, Replacement(value));
                                value
                            } else if t == THUNK {
                                thunk_value(o)
                            } else if t == TASK {
                                task_result(o)
                            } else {
                                *cell_val(o)
                            };
                            if v.is_null() {
                                return Err(fail("an unforced thunk".into()));
                            }
                            if t == REF {
                                // Its offset before its value's, which may point back to it.
                                self.at.insert(o as usize, part_base + out.len());
                                out.resize(out.len() + 16, 0);
                                open.remove(&(o as usize));
                            }
                            todo.push((v, false));
                        }
                        CLOSURE => {
                            let Some(name_of) = closure_name.as_mut() else { return Err(fail("a closure".into())) };
                            let name = name_of(closure_fun(o));
                            has_closures = true;
                            fun_names.insert(o as usize, name);
                            todo.push((name, false));
                            todo.extend((0..closure_fixed(o)).map(|i| (*closure_args(o).add(i), false)));
                        }
                        _ => return Err(fail(format!("an object with tag {t}"))),
                    }
                    continue;
                }
                open.remove(&(o as usize));
                let ptr = |x: O| -> u64 {
                    if is_scalar(x) {
                        return x as u64;
                    }
                    let x = replaced.get(&(x as usize)).map_or(x, |r| r.0);
                    if is_scalar(x) {
                        return x as u64;
                    }
                    self.known(x).expect("a child written before its parent or in a dependency") as u64
                };
                let header = |b: &mut [u8], cs_sz: u16, other: u8| {
                    b[4..6].copy_from_slice(&cs_sz.to_le_bytes());
                    b[6] = other;
                    b[7] = t;
                };
                let put = |b: &mut [u8], off: usize, v: u64| b[off..off + 8].copy_from_slice(&v.to_le_bytes());
                if t == REF {
                    let off = self.at[&(o as usize)] - part_base;
                    let value = ref_values.get(&(o as usize)).map_or_else(|| *cell_val(o), |v| v.0);
                    header(&mut out[off..off + 16], 16, 0);
                    let p = ptr(value);
                    put(&mut out[off..off + 16], 8, p);
                    continue;
                }
                let size = match t {
                    _ if t <= MAX_CTOR_TAG => (*o).cs_sz as usize,
                    ARRAY => 24 + 8 * array_size(o),
                    SCALAR_ARRAY => 24 + sarray_elem(o) * array_size(o),
                    STRING => 32 + str_size(o),
                    MPZ => 24 + 8 * mpz_limbs(&mpz_value(o)).len(),
                    THUNK | TASK => 24,
                    CLOSURE => 24 + 8 * closure_fixed(o),
                    _ => unreachable!("visited above"),
                };
                b.clear();
                b.resize((size + 7) & !7, 0);
                let off = out.len();
                match t {
                    _ if t <= MAX_CTOR_TAG => {
                        let n = ctor_num_objs(o);
                        header(&mut b, (*o).cs_sz, (*o).other);
                        let scalar = 8 + 8 * n;
                        b[scalar..size].copy_from_slice(std::slice::from_raw_parts(o.cast::<u8>().add(scalar), size - scalar));
                        for i in 0..n {
                            put(&mut b, 8 + 8 * i, ptr(ctor_get(o, i)));
                        }
                    }
                    ARRAY => {
                        header(&mut b, 0, 0);
                        let n = array_size(o);
                        put(&mut b, 8, n as u64);
                        put(&mut b, 16, n as u64);
                        for i in 0..n {
                            put(&mut b, 24 + 8 * i, ptr(array_get(o, i)));
                        }
                    }
                    SCALAR_ARRAY => {
                        header(&mut b, 0, other(o));
                        let n = array_size(o);
                        let bytes = sarray_elem(o) * n;
                        put(&mut b, 8, n as u64);
                        put(&mut b, 16, n as u64);
                        b[24..24 + bytes].copy_from_slice(std::slice::from_raw_parts((o as *const u8).add(24), bytes));
                    }
                    STRING => {
                        header(&mut b, 0, 0);
                        let n = str_size(o);
                        put(&mut b, 8, n as u64);
                        put(&mut b, 16, n as u64);
                        put(&mut b, 24, str_len(o) as u64);
                        b[32..32 + n].copy_from_slice(std::slice::from_raw_parts((o as *const u8).add(32), n));
                    }
                    MPZ => {
                        header(&mut b, 0, 0);
                        let v = mpz_value(o);
                        let limbs = mpz_limbs(&v);
                        let n = limbs.len() as i32;
                        b[8..12].copy_from_slice(&n.to_le_bytes());
                        let signed = if v.sign() == num_bigint::Sign::Minus { -n } else { n };
                        b[12..16].copy_from_slice(&signed.to_le_bytes());
                        put(&mut b, 16, (part_base + off + 24) as u64);
                        for (i, l) in limbs.iter().enumerate() {
                            put(&mut b, 24 + 8 * i, *l);
                        }
                    }
                    THUNK | TASK => {
                        header(&mut b, 24, 0);
                        let value = if t == THUNK { thunk_value(o) } else { task_result(o) };
                        put(&mut b, 8, ptr(value));
                    }
                    CLOSURE => {
                        header(&mut b, 0, 0);
                        put(&mut b, crate::layout::CLOSURE_FUN as usize, ptr(fun_names[&(o as usize)]));
                        let (arity, fixed) = (closure_arity(o) as u16, closure_fixed(o) as u16);
                        b[crate::layout::CLOSURE_ARITY as usize..][..2].copy_from_slice(&arity.to_le_bytes());
                        b[crate::layout::CLOSURE_FIXED as usize..][..2].copy_from_slice(&fixed.to_le_bytes());
                        for i in 0..fixed as usize {
                            put(&mut b, crate::layout::CLOSURE_ARGS as usize + 8 * i, ptr(*closure_args(o).add(i)));
                        }
                    }
                    _ => unreachable!("sized above"),
                }
                if t == MPZ {
                    self.at.insert(o as usize, part_base + off);
                    out.extend_from_slice(&b);
                    continue;
                }
                let key = {
                    use std::hash::{BuildHasher, Hasher};
                    let mut h = rustc_hash::FxBuildHasher.build_hasher();
                    h.write(&b);
                    h.finish()
                };
                let entry = (u32::try_from(off).map_err(|_| fail("a part of 4 GiB or more".into()))?, b.len() as u32);
                let equal = |&(c, len): &(u32, u32)| len == entry.1 && out[c as usize..(c + len) as usize] == b[..];
                let same = match shared.get(&key) {
                    None => {
                        shared.insert(key, entry);
                        None
                    }
                    Some(first) if equal(first) => Some(first.0 as usize),
                    Some(_) => {
                        let others = colliding.entry(key).or_default();
                        let same = others.iter().find(|c| equal(c)).map(|c| c.0 as usize);
                        if same.is_none() { others.push(entry); }
                        same
                    }
                };
                match same {
                    Some(same) => { self.at.insert(o as usize, part_base + same); }
                    None => {
                        self.at.insert(o as usize, part_base + off);
                        out.extend_from_slice(&b);
                    }
                }
            }
        }
        // An external's address stands for its replacement's.
        for (&x, replacement) in &replaced {
            let r = replacement.0;
            if let Some(&a) = (!is_scalar(r)).then(|| self.at.get(&(r as usize))).flatten() {
                self.at.insert(x, a);
            }
        }
        let root_ptr = {
            let r = if is_scalar(root) { root } else { replaced.get(&(root as usize)).map_or(root, |r| r.0) };
            if is_scalar(r) {
                r as u64
            } else {
                self.known(r).expect("the root written or in a dependency") as u64
            }
        };
        out[..5].copy_from_slice(b"olean");
        out[5] = if has_closures { CLOSURE_VERSION } else { 2 };
        out[7..7 + LEAN_VERSION.len()].copy_from_slice(LEAN_VERSION.as_bytes());
        out[80..88].copy_from_slice(&part_base.to_le_bytes());
        out[HEADER..HEADER + 8].copy_from_slice(&root_ptr.to_le_bytes());
        let end = out.len();
        self.replacements.extend(replaced.into_values());
        self.replacements.extend(ref_values.into_values());
        self.size = start + end;
        Ok(Compacted { bytes: out, has_mutable_cells })
    }
}

struct Replacement(O);

impl Drop for Replacement {
    fn drop(&mut self) { dec(self.0); }
}

/// The 64-bit limbs of `v`'s magnitude, least significant first.
fn mpz_limbs(v: &num_bigint::BigInt) -> Vec<u64> {
    v.magnitude().to_u64_digits()
}

/// `ModuleData`'s fields:`imports`, `constNames`, `constants`, `extraConstNames`, `entries`, then the
/// scalar `isModule`.
pub mod module_data {
    pub const IMPORTS: usize = 0;
    pub const CONST_NAMES: usize = 1;
    pub const CONSTANTS: usize = 2;
    pub const EXTRA_CONST_NAMES: usize = 3;
    pub const ENTRIES: usize = 4;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn external_replacements_are_released_after_success_and_errors() {
        let dir = std::env::temp_dir().join(format!("leap-region-replacements-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for failure in 0..4 {
            let value = mk_string("shared replacement");
            let first = unsafe { alloc_external(7, 0) };
            let second = unsafe { alloc_external(7, 1) };
            inc(first);
            let mut fields = vec![first, first, second];
            if failure == 1 { fields.insert(0, unsafe { alloc_closure(0, 0, 0) }); }
            let root = crate::prims::array::mk_array(&fields);
            let path = if failure == 2 { dir.join("missing/entries") } else { dir.join("entries") };
            let mut calls = 0;
            let result = Compactor::new(0x5a5a_0000_0000, Vec::new()).save(&path, root, &mut |_| {
                calls += 1;
                if failure == 3 && calls == 2 { return Err("external conversion".into()); }
                inc(value);
                Ok(value)
            }, None);
            assert_eq!(result.is_err(), failure != 0);
            assert_eq!(calls, 2, "each external is converted once");
            assert_eq!(unsafe { ref_count(value) }, 1, "the caller owns the only remaining reference");
            dec(root);
            dec(value);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn image_identity_tracks_replaced_files_and_region_dependencies() {
        let dir = std::env::temp_dir().join(format!("leap-region-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.olean");
        let mut bytes = vec![0; HEADER + 8];
        bytes[..5].copy_from_slice(b"olean");
        bytes[5] = 2;
        bytes[7..7 + super::LEAN_VERSION.len()].copy_from_slice(super::LEAN_VERSION.as_bytes());
        bytes[HEADER..].copy_from_slice(&1usize.to_le_bytes());
        std::fs::write(&path, &bytes).unwrap();
        let time = path.metadata().unwrap().modified().unwrap();
        let old = read(&path, &[]).unwrap();
        bytes[15] = 1;
        let replacement = dir.join("replacement");
        std::fs::write(&replacement, bytes).unwrap();
        File::options().write(true).open(&replacement).unwrap().set_modified(time).unwrap();
        std::fs::rename(&replacement, &path).unwrap();
        let new = read(&path, &[]).unwrap();
        let again = read(&path, &[]).unwrap();
        let dependent = read(&path, &[old]).unwrap();
        assert_eq!(old.root, bx(0));
        assert_ne!(old.fingerprint, new.fingerprint);
        assert_eq!(new.fingerprint, again.fingerprint);
        assert_ne!(new.fingerprint, dependent.fingerprint);
        for region in [old, new, again, dependent] {
            crate::obj::unregister_immutable_range(region.begin, region.size);
            unsafe { libc::munmap(region.begin as *mut libc::c_void, region.size); }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn written_region_reads_back() {
        let dir = std::env::temp_dir().join(format!("leap-region-write-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("entries.olean");
        let s = mk_string("entry");
        let big = alloc_mpz(num_bigint::BigInt::from(-1) << 100);
        let ext = unsafe { alloc_external(7, 3) };
        let arr = crate::prims::array::mk_array(&[s, big, ext, bx(5)]);
        inc(s);
        let root = unsafe {
            let o = alloc_ctor(1, 2, 0);
            ctor_set(o, 0, arr);
            ctor_set(o, 1, s);
            o
        };
        let entries = compact(root, 0x5a5a_0000_0000, &mut |o| Ok(if unsafe { external_kind(o) } == 7 { mk_string("handle") } else { bx(0) })).unwrap();
        // The region at a page boundary inside a larger file, as module artifacts hold it.
        let mut file = vec![9u8; 8192];
        file.extend_from_slice(&entries.bytes);
        std::fs::write(&path, &file).unwrap();
        let content = *blake3::hash(&entries.bytes).as_bytes();
        let r = map_section(&path, &File::open(&path).unwrap(), 8192, entries.bytes.len(), &content).unwrap();
        assert!(!holds_mutable_cells(&r));
        let root_rel = encode_ptr(&r, r.root).expect("encoded root");
        assert_eq!(decode_ptr(&r, root_rel), Some(r.root));
        assert_eq!(encode_ptr(&r, bx(5)), Some(bx(5) as usize));
        assert_eq!(decode_ptr(&r, bx(5) as usize), Some(bx(5)));
        let cached = CachedHeader { base: r.base, root_rel };
        // Displaced cached map (while `r` still occupies `r.base`) must relocate and match.
        let displaced = map_section_cached(&path, &File::open(&path).unwrap(), 8192, entries.bytes.len(), &content, Some(cached)).unwrap();
        assert_ne!(displaced.begin, displaced.base);
        assert_eq!(displaced.root().field(0).array_get(0).str(), "entry");
        let root = r.root();
        let a = root.field(0);
        assert_eq!(a.array_size(), 4);
        assert!(a.array_get(0).same(root.field(1)));
        assert_eq!(a.array_get(0).str(), "entry");
        assert_eq!(a.array_get(2).str(), "handle");
        assert_eq!(a.array_get(3).unbox(), 5);
        assert!(a.is_persistent());
        unsafe {
            assert_eq!(mpz_value(a.array_get(1).raw()), num_bigint::BigInt::from(-1) << 100);
            crate::obj::unregister_immutable_range(displaced.begin, displaced.size);
            crate::obj::unregister_immutable_range(r.begin, r.size);
            libc::munmap(displaced.begin as *mut libc::c_void, displaced.size);
            libc::munmap(r.begin as *mut libc::c_void, r.size);
            // Un-displaced cached map after freeing `r.base` must map at `base` with exact root.
            let direct = map_section_cached(&path, &File::open(&path).unwrap(), 8192, entries.bytes.len(), &content, Some(cached)).unwrap();
            assert_eq!(direct.begin, direct.base);
            assert_eq!(direct.root, r.root);
            assert_eq!(direct.root().field(0).array_get(0).str(), "entry");
            crate::obj::unregister_immutable_range(direct.begin, direct.size);
            libc::munmap(direct.begin as *mut libc::c_void, direct.size);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn compacted_references_publish_and_serialize_new_values() {
        let dir = std::env::temp_dir().join(format!("leap-region-ref-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("ref.olean");
        let cell = unsafe { alloc_cell(REF, bx(42), bx(0)) };
        Compactor::new(0x5a5a_1000_0000, Vec::new()).save(&path, cell, &mut |_| unreachable!(), None).unwrap();
        dec(cell);
        let initial = read(&path, &[]).unwrap();
        assert!(holds_mutable_cells(&initial));
        let updated = dir.join("updated.olean");
        unsafe {
            assert!(shared_ref(initial.root));
            assert_eq!(read_ref(initial.root, true), bx(42));
            put_shared_ref(initial.root, mk_string("replacement"));
            Compactor::new(0x5a5a_2000_0000, Vec::new()).save(&updated, initial.root, &mut |_| unreachable!(), None).unwrap();
            dec(read_ref(initial.root, true));
            crate::obj::unregister_immutable_range(initial.begin, initial.size);
            libc::munmap(initial.begin as *mut libc::c_void, initial.size);
            let image = read(&updated, &[]).unwrap();
            assert_eq!(str_ref(read_ref(image.root, false)), "replacement");
            crate::obj::unregister_immutable_range(image.begin, image.size);
            libc::munmap(image.begin as *mut libc::c_void, image.size);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn closures_are_written_with_their_functions_names() {
        let dir = std::env::temp_dir().join(format!("leap-region-closure-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("closure.olean");
        unsafe {
            let name = crate::images::mk_name("Test.addCaptured");
            let closure = alloc_closure(7, 3, 2);
            *closure_args(closure) = mk_string("captured");
            *closure_args(closure).add(1) = bx(5);
            let refused = Compactor::new(0x5a5a_3000_0000, Vec::new()).save(&path, closure, &mut |_| unreachable!(), None);
            assert!(refused.is_err());
            let mut name_of = |f: usize| { assert_eq!(f, 7); name };
            // Mapped elsewhere than its base, so that the closure's fields are relocated too.
            let blocker = libc::mmap(0x5a5a_4000_0000 as *mut libc::c_void, 1 << 16, libc::PROT_NONE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE, -1, 0);
            Compactor::new(0x5a5a_4000_0000, Vec::new()).save(&path, closure, &mut |_| unreachable!(), Some(&mut name_of)).unwrap();
            dec(closure);
            let image = read(&path, &[]).unwrap();
            assert_ne!(image.begin, image.base);
            assert_eq!(closures(&image), vec![image.root]);
            let c = image.root;
            assert_eq!((closure_arity(c), closure_fixed(c)), (3, 2));
            assert!(crate::name::name_eq(Ref::from_raw(closure_fun(c) as O), Ref::from_raw(name)));
            assert_eq!(str_ref(*closure_args(c)), "captured");
            assert_eq!(*closure_args(c).add(1), bx(5));
            crate::obj::unregister_immutable_range(image.begin, image.size);
            libc::munmap(image.begin as *mut libc::c_void, image.size);
            libc::munmap(blocker, 1 << 16);
            dec(name);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
