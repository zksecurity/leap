//! Compacted regions: `.olean` and `.ir` files, which are images of Lean objects at the base address
//! their header names ([the `.olean` format](../../../refs/olean.md)).
//!
//! A file is mapped at its base address when that range is free, so its pointers are valid as they are;
//! otherwise it is mapped elsewhere and every pointer is relocated, as Lean's `region_reader` does. The
//! parts of a module-system module (`.olean`, `.olean.server`, `.olean.private`; `.ir.sig`, `.ir`) are
//! written as one compaction, so later parts point into earlier ones, which are given as dependencies.
use crate::obj::*;
use leap_sys::mmap::page_size;
use std::fs::File;
use std::os::unix::io::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::io::Write;
use crate::name::Comp;

const HEADER: usize = 88;
/// Byte offset where v4 compacted data begins (after the 8-byte `data_size` field following `HEADER`): the `root` word
/// sits at `DATA_OFFSET..FIRST_OBJ`, and compacted objects span `FIRST_OBJ..DATA_OFFSET + data_size`.
const DATA_OFFSET: usize = HEADER + 8;
const FIRST_OBJ: usize = DATA_OFFSET + 8;
/// Stock Lean 4.37's `.olean` format version (`OLEAN_VERSION` in `src/library/module.cpp`).
pub const OLEAN_VERSION: u8 = 4;
/// Base Lean version (`leap/lean-meta/lean-toolchain`) stamped into leap's own internal `.leap` sections.
const BASE_LEAN_VERSION: &str = env!("LEAN_VERSION");
const BASE_LEAN_GITHASH: &str = env!("LEAN_GITHASH");
const _: () = assert!(BASE_LEAN_VERSION.len() < 33);
/// The header's version byte of an image holding closures (`CompactedRegion.save`'s `allowClosures`). Its closures name
/// their functions, which the reading process resolves ([`closures`]), so stock Lean, whose version 3 relocates native
/// function pointers instead, refuses it.
pub const CLOSURE_VERSION: u8 = 0x83;

/// A mapped region; it lives as long as the process.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    /// The address the file asks to be mapped at.
    pub base: usize,
    /// First byte of the image. A mapping that starts on an earlier page has this above [`Self::map_begin`].
    pub begin: usize,
    pub size: usize,
    /// Page-aligned address passed to `mmap`. `munmap` uses this, not [`Self::begin`], when the file offset was
    /// rounded down to the host page.
    pub map_begin: usize,
    /// Length passed to `mmap` and `munmap`.
    pub map_len: usize,
    pub root: O,
    /// File identity of this image and the images its pointers refer to.
    pub fingerprint: [u8; 32],
}

impl Region {
    /// The root object, borrowed for the rest of the process: a mapped region is never unmapped.
    pub fn root(&self) -> crate::obj::Ref<'static> {
        // SAFETY: the region's root, mapped for the process's lifetime.
        unsafe { crate::obj::Ref::from_word(self.root as u64) }
    }
    /// This region with `root` as its persistent root object.
    pub fn with_root(self, root: crate::obj::Ref<'static>) -> Self {
        Self { root: std::ptr::with_exposed_provenance_mut(root.addr()), ..self }
    }
    /// Encode `value` relative to this region (`encode_ptr`).
    pub fn encode_ref(&self, value: crate::obj::Ref<'_>) -> Option<usize> {
        encode_ptr(self, std::ptr::with_exposed_provenance_mut(value.addr()))
    }
    /// Decode a `rel` produced by [`Region::encode_ref`] back into a borrowed object inside this region.
    pub fn decode_ref(&self, rel: usize) -> Option<crate::obj::Ref<'static>> {
        if rel == 0 {
            None
        } else if rel & 1 == 1 {
            Some(crate::obj::Ref::scalar(rel >> 1))
        } else {
            self.object_at(rel, 8)
        }
    }
    /// The un-displaced (`begin == base`) mapped byte range of this region, safe to advise from worker threads.
    pub fn undisplaced_range(&self) -> Option<RegionRange> {
        (self.begin == self.base && self.size > 0).then_some(RegionRange { begin: self.begin, size: self.size })
    }
    /// Release clean file-backed pages of an un-displaced region back to the OS (`MADV_DONTNEED`).
    /// A displaced region (`begin != base`) holds relocated pointers in private anon pages and is untouched.
    pub fn release_pages(&self) {
        if let Some(r) = self.undisplaced_range() {
            r.release_pages();
        }
    }
}

/// An un-displaced (`begin == base`) permanent file-backed range of a [`Region`], safe to advise across threads.
#[derive(Clone, Copy)]
pub struct RegionRange {
    begin: usize,
    size: usize,
}

impl RegionRange {
    pub fn begin(self) -> usize { self.begin }
    pub fn size(self) -> usize { self.size }
    /// Advise the pages that hold the range. A section inside a pack starts on a 4 KiB boundary, which may be inside a
    /// host page: that page's other sections are the pack's too, and as clean.
    fn advise(self, advice: libc::c_int) {
        let before = self.begin % page_size();
        // SAFETY: constructed only from an un-displaced permanent `Region` (`begin == base`, `size > 0`).
        unsafe { libc::madvise((self.begin - before) as *mut libc::c_void, before + self.size, advice); }
    }
    /// Release clean file-backed pages back to the OS (`MADV_DONTNEED`).
    pub fn release_pages(self) {
        self.advise(libc::MADV_DONTNEED);
    }
    /// Request the kernel to read pages ahead (`MADV_WILLNEED`).
    pub fn prefetch(self) {
        self.advise(libc::MADV_WILLNEED);
    }
}

impl Region {
    /// Borrow the permanent image object at byte `offset` within this region (at least `min_bytes` wide).
    pub fn object_at(&self, offset: usize, min_bytes: usize) -> Option<crate::obj::Ref<'static>> {
        if offset < FIRST_OBJ || offset % 8 != 0 || offset.checked_add(min_bytes)? > self.size {
            return None;
        }
        // SAFETY: `(self.begin + offset)` is an aligned object inside permanent mapped region `self`.
        Some(unsafe { crate::obj::Ref::from_word((self.begin + offset) as u64) })
    }
    /// Resolve a cached byte `offset` inside this permanent mapped region as a [`Persistent`] handle.
    pub fn persistent_at(&self, offset: usize, min_bytes: usize) -> Option<crate::obj::Persistent> {
        let r = self.object_at(offset, min_bytes)?;
        // SAFETY: `r` belongs to this permanent mapped image region.
        Some(unsafe { crate::obj::Persistent::image_ref(r) })
    }
}

/// A region `CompactedRegion.read` mapped, which `CompactedRegion.free` unmaps (Lean's contract: nothing points into it
/// then). Its root is borrowed from this value, which a primitive makes only for the call that reads or frees the
/// region, so no reference to the root outlives the call; an image [`Region`] is never unmapped and lends its root for
/// the process.
pub struct CompactedMapping(Region);

impl CompactedMapping {
    /// Map `path`, whose pointers may also point into `deps`, and resolve each closure's function: the image holds its
    /// function's name, which `fun_of_name` resolves to this process's function.
    pub fn read(path: &std::path::Path, deps: &[Region], mut fun_of_name: impl FnMut(Ref<'_, crate::views::Name>) -> usize) -> Result<CompactedMapping, Error> {
        let r = read_mapped(path, deps, map_private)?;
        for c in closures(&r) {
            // SAFETY: a closure object of the region's private writable mapping, whose function field holds the
            // address of its function's name.
            unsafe {
                let fun = (c as *mut u8).add(crate::layout::CLOSURE_FUN as usize) as *mut usize;
                *fun = fun_of_name(Ref::from_word(*fun as u64).cast());
            }
        }
        Ok(CompactedMapping(r))
    }
    /// The region a `CompactedRegion` object `o` describes ({ filePath, root; size, baseAddr, bufferOffset; … }).
    pub fn of_object(o: crate::obj::Ref<'_>) -> CompactedMapping {
        let root = o.field(1);
        let (size, base, offset) = (o.scalar_field::<usize>(2, 0), o.scalar_field::<usize>(2, 8), o.scalar_field::<usize>(2, 16));
        let begin = root.addr() - offset;
        CompactedMapping(Region {
            base,
            begin,
            size,
            // Whole-file images are mapped at offset 0, so the image starts on the mapping.
            map_begin: begin,
            map_len: size,
            root: std::ptr::with_exposed_provenance_mut(root.addr()),
            fingerprint: [0; 32],
        })
    }
    /// The root object, borrowed while this value lives.
    pub fn root(&self) -> crate::obj::Ref<'_> {
        self.0.root()
    }
    /// The mapping's size, the address its pointers assume, and the root's offset from its start.
    pub fn layout(&self) -> (usize, usize, usize) {
        (self.0.size, self.0.base, self.0.root as usize - self.0.begin)
    }
    /// The region as another's dependency: its addresses and identity, without its root.
    pub fn dependency(&self) -> Region {
        Region { root: bx(0), ..self.0 }
    }
    /// `CompactedRegion.free`: unmap the region, after clearing the root field of `object` (the `CompactedRegion` that
    /// describes it), so that releasing the object reads no unmapped page.
    pub fn free(self, object: crate::obj::Ref<'_>) {
        assert!(object.field(1).addr() == self.0.root as usize, "the region of the object freed");
        unmap_mapping(self.0.map_begin, self.0.map_len, Some(object.addr()));
    }
}

/// Unmap a `mmap`-backed region, optionally clearing field 1 of a `CompactedRegion` object first.
fn unmap_mapping(map_begin: usize, map_len: usize, clear_root: Option<usize>) {
    // SAFETY: when `clear_root` is `Some`, it points to the `CompactedRegion` whose root is being released;
    // `[map_begin, map_begin + map_len)` is an owned mapping with no surviving live references.
    unsafe {
        if let Some(addr) = clear_root {
            ctor_set(std::ptr::with_exposed_provenance_mut(addr), 1, bx(0));
        }
        if map_len > 0 {
            libc::munmap(map_begin as *mut _, map_len);
        }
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

/// Map external `.olean`/`.ir` image `path`, whose pointers may also point into the regions `deps`,
/// validating its header against the active Lean patch version. The process keeps it ([`keep_file_range`]).
pub fn read(path: &std::path::Path, deps: &[Region]) -> Result<Region, Error> {
    read_mapped(path, deps, keep_file_range)
}

/// [`read`], with the file's bytes where `map` puts them.
fn read_mapped(path: &std::path::Path, deps: &[Region], map: MapRange) -> Result<Region, Error> {
    let f = File::open(path)?;
    let metadata = f.metadata()?;
    let fingerprint = file_fingerprint(&metadata, deps);
    map_file(path, &f, 0, metadata.len() as usize, fingerprint, deps, crate::patches::active().version, map)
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
#[cfg(target_os = "linux")]
pub fn try_advise_random(file: &File, offset: usize, size: usize) -> std::io::Result<()> {
    // SAFETY: `file.as_raw_fd()` is an open descriptor; `posix_fadvise` is advisory.
    let rc = unsafe { libc::posix_fadvise(file.as_raw_fd(), offset as libc::off_t, size as libc::off_t, libc::POSIX_FADV_RANDOM) };
    if rc == 0 { Ok(()) } else { Err(std::io::Error::from_raw_os_error(rc)) }
}

/// Advise the kernel against sequential readahead on `file` before header probes (`F_RDAHEAD`).
#[cfg(target_os = "macos")]
pub fn try_advise_random(file: &File, _offset: usize, _size: usize) -> std::io::Result<()> {
    // SAFETY: `file.as_raw_fd()` is an open descriptor; `fcntl(F_RDAHEAD, 0)` is advisory.
    let rc = unsafe { libc::fcntl(file.as_raw_fd(), libc::F_RDAHEAD, 0) };
    if rc == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) }
}

/// Advise the kernel against sequential readahead on `[offset, offset + size)` of `file`, ignoring errors.
pub fn advise_random(file: &File, offset: usize, size: usize) {
    let _ = try_advise_random(file, offset, size);
}

/// Encode `value` relative to `region` (scalar kept as odd `usize`, pointer as offset in `[FIRST_OBJ, size)`).
pub fn encode_ptr(region: &Region, value: O) -> Option<usize> {
    if is_scalar(value) {
        return Some(value as usize);
    }
    let off = (value as usize).checked_sub(region.begin)?;
    (off >= FIRST_OBJ && off % 8 == 0 && off < region.size).then_some(off)
}

/// Decode a `rel` produced by [`encode_ptr`] back into an object pointer inside `region`.
pub fn decode_ptr(region: &Region, rel: usize) -> Option<O> {
    let addr = if rel == 0 {
        return None;
    } else if rel & 1 == 1 {
        rel
    } else if rel >= FIRST_OBJ && rel % 8 == 0 && rel < region.size {
        region.begin + rel
    } else {
        return None;
    };
    Some(std::ptr::with_exposed_provenance_mut(addr))
}

/// Map the region of `size` bytes at `offset` of `file` (at `path`), whose bytes hash to `content`
/// and point into nothing outside it. `offset` is a multiple of 8, as the objects' words are read in place; another is
/// refused. It need not be a host-page multiple: the mapping starts at the page that contains it. A file that ends before
/// the region does is refused too.
pub fn map_section(path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32]) -> Result<Region, Error> {
    map_section_cached(path, file, offset, size, content, None)
}

/// The identity of a self-contained artifact section, independent of where it is mapped.
pub fn section_fingerprint(content: &[u8; 32]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new();
    hash.update(content);
    hash.update(&0u64.to_le_bytes());
    *hash.finalize().as_bytes()
}

/// Like [`map_section`], skipping the header `pread` when `cached` supplies validated header metadata
/// for `content` and the mapping lands at its preferred base address.
pub fn map_section_cached(
    path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32],
    cached: Option<CachedHeader>,
) -> Result<Region, Error> {
    if !offset.is_multiple_of(8) {
        return Err(Error::Format(format!("{}: a region at offset {offset}, not a multiple of 8", path.display())));
    }
    // A page mapped past the file's end faults when it is read.
    let readable = file.metadata()?.len();
    if offset.checked_add(size).is_none_or(|end| end as u64 > readable) {
        return Err(Error::Format(format!("{}: {readable} bytes, without all of the {size} at offset {offset}", path.display())));
    }
    let fingerprint = section_fingerprint(content);
    if let Some(hdr) = cached
        && size >= FIRST_OBJ
        && hdr.base != 0
        && hdr.base % page_size() == 0
    {
        let probe = Region { base: hdr.base, begin: hdr.base, size, map_begin: hdr.base, map_len: size, root: std::ptr::null_mut(), fingerprint };
        if let Some(root) = decode_ptr(&probe, hdr.root_rel) {
            return region_of(path, keep_file_range(file, offset, size, hdr.base)?, size, hdr.base, root, fingerprint, &[]);
        }
    }
    map_file(path, file, offset, size, fingerprint, &[], BASE_LEAN_VERSION, keep_file_range)
}

struct FileMap {
    /// First byte of the requested range.
    begin: usize,
    /// Page-aligned address passed to `mmap`.
    map_begin: usize,
    /// Length passed to `mmap`.
    map_len: usize,
}

/// How a region's bytes get into memory, given the file, their offset and size there, and the address that their pointers assume.
type MapRange = fn(&File, usize, usize, usize) -> Result<FileMap, Error>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum MapMode {
    PrivateRw,
    PrivateRwFixed,
    PrivateRoFixed,
    SharedRoFixed,
}

/// A mapping of its own, which can be unmapped: a [`CompactedMapping`]'s.
fn map_private(f: &File, offset: usize, size: usize, base: usize) -> Result<FileMap, Error> {
    map_file_range(f, offset, size, base, MapMode::PrivateRw)
}

/// The bytes of a region that this process keeps, which is never unmapped: mapped from the file while there is a place for one more mapping
/// ([`leap_sys::mmap::Kept`]), else copied.
fn keep_file_range(f: &File, offset: usize, size: usize, base: usize) -> Result<FileMap, Error> {
    if let Some(place) = leap_sys::mmap::Kept::place() {
        match map_file_range(f, offset, size, base, MapMode::PrivateRw) {
            Err(Error::Io(e)) if leap_sys::mmap::is_limit(&e) => {}
            mapped => {
                // Regions stay while the process runs.
                std::mem::forget(place);
                return mapped;
            }
        }
    }
    copy_file_range(f, offset, size).map_err(|e| match e {
        Error::Io(e) => leap_sys::mmap::unless_limit(e).into(),
        e => e,
    })
}

fn copy_file_range(f: &File, offset: usize, size: usize) -> Result<FileMap, Error> {
    let begin = leap_sys::mmap::copy_kept(f, offset, size)?.as_mut_ptr().expose_provenance();
    Ok(FileMap { begin, map_begin: begin, map_len: size })
}

fn map_file_range(f: &File, offset: usize, size: usize, base: usize, mode: MapMode) -> Result<FileMap, Error> {
    let fd = f.as_raw_fd();
    let prot = match mode {
        MapMode::PrivateRw | MapMode::PrivateRwFixed => libc::PROT_READ | libc::PROT_WRITE,
        MapMode::PrivateRoFixed | MapMode::SharedRoFixed => libc::PROT_READ,
    };
    let flags = match mode {
        MapMode::SharedRoFixed => libc::MAP_SHARED,
        MapMode::PrivateRw | MapMode::PrivateRwFixed | MapMode::PrivateRoFixed => libc::MAP_PRIVATE,
    };
    let fixed_only = !matches!(mode, MapMode::PrivateRw);
    // Round the file offset down to a host page and map that prefix with the requested bytes. The image stays
    // file-backed. A fixed address can put the first requested byte at `base` only when `offset` is already a
    // multiple of the page (so `base - prefix` is page-aligned). Otherwise the mapping is placed anywhere and the
    // caller relocates.
    let page = page_size();
    let prefix = offset % page;
    let map_off = offset - prefix;
    let map_len = prefix.checked_add(size).ok_or_else(|| Error::Format(format!("a region of {size} bytes at offset {offset}")))?;
    let fixed = if prefix == 0 && base != 0 && base.is_multiple_of(page) { base } else { 0 };
    if fixed_only && fixed == 0 {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "fixed mapping requires page-aligned base and offset").into());
    }
    // SAFETY: `fd` is an open file descriptor; `mmap` establishes a process-lifetime mapping.
    unsafe {
        #[cfg(target_os = "linux")]
        let fixed_flags = flags | libc::MAP_FIXED_NOREPLACE;
        #[cfg(not(target_os = "linux"))]
        let fixed_flags = flags;
        let mut map_begin = if fixed == 0 {
            libc::MAP_FAILED
        } else {
            libc::mmap(fixed as *mut libc::c_void, map_len, prot, fixed_flags, fd, map_off as libc::off_t)
        };
        if map_begin == libc::MAP_FAILED || map_begin as usize != fixed {
            if map_begin != libc::MAP_FAILED {
                libc::munmap(map_begin, map_len);
            }
            if fixed_only {
                return Err(std::io::Error::last_os_error().into());
            }
            map_begin = libc::mmap(std::ptr::null_mut(), map_len, prot, flags, fd, map_off as libc::off_t);
            if map_begin == libc::MAP_FAILED {
                return Err(std::io::Error::last_os_error().into());
            }
        }
        // Importers read a region's objects scattered over it.
        if !leap_sys::mmap::reads_ahead() && libc::madvise(map_begin, map_len, libc::MADV_RANDOM) != 0 {
            let e = std::io::Error::last_os_error();
            libc::munmap(map_begin, map_len);
            return Err(e.into());
        }
        Ok(FileMap { begin: map_begin as usize + prefix, map_begin: map_begin as usize, map_len })
    }
}

/// The region whose bytes, of the file at `path` with the preferred address `base`, are at `mapped`, its pointers those of its place.
fn region_of(
    path: &std::path::Path, mapped: FileMap, size: usize, base: usize, unrelocated_root: O, fingerprint: [u8; 32], deps: &[Region],
) -> Result<Region, Error> {
    let begin = mapped.begin;
    let mut r = Region { base, begin, size, map_begin: mapped.map_begin, map_len: mapped.map_len, root: std::ptr::null_mut(), fingerprint };
    if begin == base && deps.iter().all(|d| d.begin == d.base) {
        // The root word follows the header. Using the header/cached root leaves unused
        // image parts (including relocation dependencies) out of the resident set.
        r.root = unrelocated_root;
    } else {
        r.root = (if deps.is_empty() {
            relocate_to::<false, true>(&r, deps, r.begin)
        } else {
            relocate_to::<false, false>(&r, deps, r.begin)
        }).map_err(|e| Error::Format(format!("{}: {e}", path.display())))?.expect("non-rejecting relocation");
    }
    crate::obj::register_immutable_range(r.begin, r.size);
    Ok(r)
}

/// Map a pre-relocated packed region file read-only (`PROT_READ | MAP_SHARED`) at fixed address `base`
/// and register the whole range once as an immutable compacted region.
pub fn map_pack_readonly(f: &File, base: usize, size: usize) -> Result<RegionRange, Error> {
    let mapped = map_file_range(f, 0, size, base, MapMode::SharedRoFixed)?;
    crate::obj::register_immutable_range(mapped.begin, size);
    Ok(RegionRange { begin: mapped.begin, size })
}

/// Construct a [`Region`] view over an already-mapped packed section at `begin` (pre-relocated to `begin`).
pub fn packed_region(begin: usize, size: usize, root_rel: usize, content: &[u8; 32]) -> Option<Region> {
    let fingerprint = section_fingerprint(content);
    let probe = Region { base: begin, begin, size, map_begin: begin, map_len: size, root: std::ptr::null_mut(), fingerprint };
    let root = decode_ptr(&probe, root_rel)?;
    Some(Region { root, ..probe })
}

/// Validate and relocate a self-contained compacted section in `buf` in place so its internal pointers target
/// `target_base`. Returns `Ok(None)` for closure regions or regions holding mutable cells (`Ref`, `Thunk`, `Task`),
/// and `Ok(Some((root_rel, parts_rel)))` for immutable regions ready to be written into a read-only packed file.
pub fn prepare_packed_section(buf: &mut [u8], target_base: usize) -> Result<Option<(usize, [usize; 4])>, Error> {
    if buf.len() < FIRST_OBJ {
        return Err(Error::Format("packed region too short".into()));
    }
    if &buf[0..5] != b"olean" || buf[5] != OLEAN_VERSION {
        return Ok(None);
    }
    if &buf[7..7 + BASE_LEAN_VERSION.len()] != BASE_LEAN_VERSION.as_bytes() || buf[7 + BASE_LEAN_VERSION.len()] != 0 {
        return Ok(None);
    }
    let old_base = usize::from_le_bytes(buf[80..88].try_into().unwrap());
    let tmp = Region {
        base: old_base,
        begin: buf.as_ptr() as usize,
        size: buf.len(),
        map_begin: buf.as_ptr() as usize,
        map_len: buf.len(),
        root: std::ptr::null_mut(),
        fingerprint: [0; 32],
    };
    let Some(root) = relocate_to::<true, true>(&tmp, &[], target_base).map_err(Error::Format)? else {
        return Ok(None);
    };
    let root_addr = root as usize;
    buf[80..88].copy_from_slice(&target_base.to_le_bytes());
    buf[DATA_OFFSET..FIRST_OBJ].copy_from_slice(&root_addr.to_le_bytes());
    let root_rel = if root_addr & 1 == 1 {
        root_addr
    } else {
        let Some(rel) = root_addr.checked_sub(target_base) else {
            return Err(Error::Format("relocated root outside target region".into()));
        };
        rel
    };
    let mut parts_rel = [0usize; 4];
    if root_rel & 1 == 0 && root_rel + 8 <= buf.len() {
        let tag_byte = buf[root_rel + 7];
        let num_objs = buf[root_rel + 6] as usize;
        if tag_byte <= MAX_CTOR_TAG {
            for k in 0..num_objs.min(4) {
                let off = root_rel + 8 + k * 8;
                if off + 8 <= buf.len() {
                    let word = usize::from_le_bytes(buf[off..off + 8].try_into().unwrap());
                    if word & 1 == 1 {
                        parts_rel[k] = word;
                    } else if let Some(rel) = word.checked_sub(target_base) && rel >= FIRST_OBJ && rel < buf.len() {
                        parts_rel[k] = rel;
                    }
                }
            }
        }
    }
    Ok(Some((root_rel, parts_rel)))
}

/// An append-only unlinked read-only mapped file (`PROT_READ | MAP_SHARED`) holding immutable compacted sections
/// appended during a zygote build, collapsing thousands of per-module VMAs into one mapping.
///
/// Only the process that created the arena (`owner_pid`) may append to the underlying file; forked children inherit
/// read-only access to the prefix populated before `fork()` and must never compete with the parent or siblings for
/// offsets.
pub struct RegionArena {
    file: File,
    base: usize,
    cap: usize,
    cursor: usize,
    owner_pid: u32,
}

impl RegionArena {
    fn open_inner(dir: &std::path::Path, base: usize, cap: usize, register_immutable: bool) -> Result<Self, Error> {
        std::fs::create_dir_all(dir)?;
        let owner_pid = std::process::id();
        let path = dir.join(format!(".zygote-pack-{}.tmp", leap_sys::fs::unique_name()));
        let file = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&path)?;
        let _ = std::fs::remove_file(&path);
        let mapped = map_file_range(&file, 0, cap, base, MapMode::PrivateRwFixed)?;
        if register_immutable {
            crate::obj::register_immutable_range(mapped.begin, cap);
        }
        Ok(Self { file, base: mapped.begin, cap, cursor: 0, owner_pid })
    }

    pub fn open(dir: &std::path::Path, base: usize, cap: usize) -> Result<Self, Error> {
        Self::open_inner(dir, base, cap, true)
    }

    /// Open a growing read-only byte arena (not registered as Lean immutable object memory), for packing
    /// immutable constant sections into a single VMA.
    pub fn open_bytes(dir: &std::path::Path, base: usize, cap: usize) -> Result<Self, Error> {
        Self::open_inner(dir, base, cap, false)
    }

    /// Whether the calling process created this arena and may append to it.
    #[inline]
    pub fn is_owner(&self) -> bool {
        std::process::id() == self.owner_pid
    }

    /// The populated range of this read-only `MAP_SHARED` file arena, if non-empty.
    pub fn used_range(&self) -> Option<RegionRange> {
        (self.cursor > 0).then_some(RegionRange { begin: self.base, size: self.cursor })
    }

    fn write_all_at_chunked(&self, buf: &[u8], mut offset: u64) -> Result<(), Error> {
        // Cap individual write(2) calls at 64 KiB so filesystems with large folios (e.g. ext4 on Linux 7.0)
        // do not allocate 1-2 MiB folios that inflate the PSS of later mappings.
        const CHUNK: usize = 64 << 10;
        for part in buf.chunks(CHUNK) {
            self.file.write_all_at(part, offset)?;
            offset += part.len() as u64;
        }
        Ok(())
    }

    pub fn append_section(&mut self, src: &File, offset: usize, len: usize, content: &[u8; 32]) -> Result<Option<Region>, Error> {
        if !self.is_owner() {
            return Ok(None);
        }
        let aligned = len.next_multiple_of(page_size());
        if aligned == 0 || self.cursor.saturating_add(aligned) > self.cap {
            return Ok(None);
        }
        let mut buf = vec![0u8; len];
        src.read_exact_at(&mut buf, offset as u64)?;
        let target_base = self.base + self.cursor;
        let Some((root_rel, _)) = prepare_packed_section(&mut buf, target_base)? else {
            return Ok(None);
        };
        self.write_all_at_chunked(&buf, self.cursor as u64)?;
        self.cursor += aligned;
        Ok(packed_region(target_base, len, root_rel, content))
    }

    /// Append raw immutable bytes from `src[offset..offset+len]` into the arena and return a process-lifetime read-only slice.
    pub fn append_bytes(&mut self, src: &File, offset: usize, len: usize) -> Result<Option<&'static [u8]>, Error> {
        if !self.is_owner() {
            return Ok(None);
        }
        let aligned = len.next_multiple_of(page_size());
        if aligned == 0 || self.cursor.saturating_add(aligned) > self.cap {
            return Ok(None);
        }
        let mut buf = vec![0u8; len];
        src.read_exact_at(&mut buf, offset as u64)?;
        let target_base = self.base + self.cursor;
        self.write_all_at_chunked(&buf, self.cursor as u64)?;
        self.cursor += aligned;
        // SAFETY: `target_base..target_base+len` lies within our process-lifetime read-only `MAP_SHARED` file mapping
        // and was just populated via `write_all_at`.
        Ok(Some(unsafe { std::slice::from_raw_parts(std::ptr::with_exposed_provenance(target_base), len) }))
    }
}

/// Release clean pages of a page-aligned arena slice back to the OS (`MADV_DONTNEED`).
pub fn release_arena_slice(bytes: &[u8]) {
    let aligned = bytes.len().next_multiple_of(page_size());
    if aligned == 0 { return; }
    RegionRange { begin: bytes.as_ptr() as usize, size: aligned }.release_pages();
}

fn map_file(path: &std::path::Path, f: &File, offset: usize, size: usize, fingerprint: [u8; 32], deps: &[Region], expected_version: &str,
    map: MapRange) -> Result<Region, Error> {
    if size < FIRST_OBJ {
        return Err(Error::Format(format!("{}: too short", path.display())));
    }
    advise_random(f, offset, size);
    let mut hdr = [0u8; FIRST_OBJ];
    f.read_exact_at(&mut hdr, offset as u64)?;
    if &hdr[0..5] != b"olean" || (hdr[5] != OLEAN_VERSION && hdr[5] != CLOSURE_VERSION) {
        return Err(Error::Format(format!("{}: not a version {OLEAN_VERSION} olean image (got version {})", path.display(), hdr[5])));
    }
    if &hdr[7..7 + expected_version.len()] != expected_version.as_bytes() || hdr[7 + expected_version.len()] != 0 {
        return Err(Error::Format(format!("{}: not written by Lean {expected_version}", path.display())));
    }
    let base = usize::from_le_bytes(hdr[80..88].try_into().unwrap());
    let data_size = usize::from_le_bytes(hdr[HEADER..DATA_OFFSET].try_into().unwrap());
    if data_size < 8 || DATA_OFFSET.checked_add(data_size).is_none_or(|end| end > size) {
        return Err(Error::Format(format!("{}: invalid olean data size {data_size} for file of {size} bytes", path.display())));
    }
    let root = std::ptr::with_exposed_provenance_mut(usize::from_le_bytes(hdr[DATA_OFFSET..FIRST_OBJ].try_into().unwrap()));
    region_of(path, map(f, offset, size, base)?, size, base, root, fingerprint, deps)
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

/// The walk of `region_reader::read`: objects follow the root slot back to back, 8-byte aligned.
fn relocate_to<const REJECT_MUTABLE: bool, const SELF_ONLY: bool>(
    r: &Region, deps: &[Region], target_base: usize,
) -> Result<Option<O>, String> {
    let own_base = r.base;
    let own_size = r.size;
    let own_delta = target_base.wrapping_sub(own_base);
    let dep_spans: smallvec::SmallVec<[(usize, usize, usize); 8]> = if SELF_ONLY {
        smallvec::SmallVec::new()
    } else {
        deps.iter().map(|d| (d.base, d.size, d.begin.wrapping_sub(d.base))).collect()
    };
    let mut last_dep = dep_spans.first().copied().unwrap_or((0, 0, 0));
    let mut fix_ptr = |p: O| -> Result<O, String> {
        if is_scalar(p) {
            return Ok(p);
        }
        let a = p as usize;
        if a.wrapping_sub(own_base) < own_size {
            return Ok(std::ptr::with_exposed_provenance_mut(a.wrapping_add(own_delta)));
        }
        if !SELF_ONLY {
            if a.wrapping_sub(last_dep.0) < last_dep.1 {
                return Ok(std::ptr::with_exposed_provenance_mut(a.wrapping_add(last_dep.2)));
            }
            for &(base, size, delta) in &dep_spans {
                if a.wrapping_sub(base) < size {
                    last_dep = (base, size, delta);
                    return Ok(std::ptr::with_exposed_provenance_mut(a.wrapping_add(delta)));
                }
            }
        }
        Err(format!("pointer {a:#x} outside the region and its dependencies"))
    };
    unsafe {
        let data_size = *((r.begin + HEADER) as *const usize);
        if data_size < 8 || DATA_OFFSET.checked_add(data_size).is_none_or(|end| end > r.size) {
            return Err(format!("invalid olean data size {data_size} for region of {} bytes", r.size));
        }
        let root = fix_ptr(std::ptr::with_exposed_provenance_mut(*((r.begin + DATA_OFFSET) as *const usize)))?;
        let mut next = r.begin + FIRST_OBJ;
        let end = r.begin + DATA_OFFSET + data_size;
        while next < end {
            let o: O = std::ptr::with_exposed_provenance_mut(next);
            let t = tag(o);
            let sz;
            if t <= MAX_CTOR_TAG {
                let fields = (o as *mut O).add(1);
                for i in 0..(*o).other as usize {
                    let slot = fields.add(i);
                    let p = *slot;
                    if !is_scalar(p) {
                        *slot = fix_ptr(p)?;
                    }
                }
                sz = (*o).size() as usize;
            } else {
                let r_o = Ref::from_word(o as u64);
                match t {
                    ARRAY => {
                        let data = (o as *mut u8).add(crate::layout::ARRAY_DATA as usize) as *mut O;
                        for i in 0..r_o.array_size() {
                            let slot = data.add(i);
                            let p = *slot;
                            if !is_scalar(p) {
                                *slot = fix_ptr(p)?;
                            }
                        }
                        sz = 24 + 8 * r_o.array_cap();
                    }
                    SCALAR_ARRAY => sz = 24 + (((*o).other & !LINEAR_MARK) as usize) * r_o.array_cap(),
                    STRING => sz = 32 + r_o.str_capacity(),
                    MPZ => {
                        let p = o as *mut u8;
                        let n = (*(p.add(12) as *const i32)).unsigned_abs() as usize;
                        *(p.add(16) as *mut usize) = target_base + (p as usize - r.begin) + 24;
                        sz = 24 + 8 * n;
                    }
                    THUNK | REF | TASK => {
                        if REJECT_MUTABLE {
                            return Ok(None);
                        }
                        let val = (o as *mut u8).add(crate::layout::CELL_VALUE as usize) as *mut O;
                        *val = fix_ptr(*val)?;
                        sz = if t == REF { 16 } else { 24 };
                    }
                    CLOSURE => {
                        let fun = (o as *mut u8).add(crate::layout::CLOSURE_FUN as usize) as *mut usize;
                        *fun = fix_ptr(std::ptr::with_exposed_provenance_mut(*fun))? as usize;
                        for i in 0..closure_fixed(o) {
                            let slot = closure_args(o).add(i);
                            let p = *slot;
                            if !is_scalar(p) {
                                *slot = fix_ptr(p)?;
                            }
                        }
                        sz = 24 + 8 * closure_fixed(o);
                    }
                    _ => return Err(format!("object with tag {t} in a compacted region")),
                }
            }
            next += (sz + 7) & !7;
        }
        Ok(Some(root))
    }
}

/// The objects of region `r`, in the order they are laid out, along with their tags.
fn for_each_object(r: &Region, mut f: impl FnMut(O, u8) -> bool) {
    unsafe {
        let data_size = *((r.begin + HEADER) as *const usize);
        let mut next = r.begin + FIRST_OBJ;
        let end = r.begin + (DATA_OFFSET + data_size).min(r.size);
        while next < end {
            let o: O = std::ptr::with_exposed_provenance_mut(next);
            let r_o = Ref::from_word(o as u64);
            let t = tag(o);
            let sz = if t <= MAX_CTOR_TAG { (*o).size() as usize } else {
                match t {
                    ARRAY => 24 + 8 * r_o.array_cap(),
                    SCALAR_ARRAY => 24 + (((*o).other & !LINEAR_MARK) as usize) * r_o.array_cap(),
                    STRING => 32 + r_o.str_capacity(),
                    MPZ => 24 + 8 * (*((o as *const u8).add(12) as *const i32)).unsigned_abs() as usize,
                    REF => 16,
                    THUNK | TASK => 24,
                    CLOSURE => 24 + 8 * closure_fixed(o),
                    _ => unreachable!("an image's objects are sized when it is mapped"),
                }
            };
            if !f(o, t) {
                return;
            }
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
    for_each_object(r, |o, t| { if t == CLOSURE { out.push(o) } true });
    out
}

/// Whether region `r` holds a mutable cell (a `Ref`, `Thunk` or `Task`): one without any holds only immutable values.
pub fn holds_mutable_cells(r: &Region) -> bool {
    let mut mutable = false;
    for_each_object(r, |_, t| {
        if matches!(t, REF | THUNK | TASK) {
            mutable = true;
            return false;
        }
        true
    });
    mutable
}

/// A compacted region's bytes.
pub struct Compacted {
    pub bytes: Vec<u8>,
    /// Whether the compacted region contains any mutable cell (`Ref`, `Thunk`, `Task`).
    pub has_mutable_cells: bool,
}

/// The objects reachable from `root` as an internal compacted section at base address `base`, carrying the base
/// Lean version, which [`map_section`] maps.
pub fn compact(root: crate::obj::Ref<'_>, base: usize, external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>) -> Result<Compacted, Error> {
    Compactor::new_internal(base, Vec::new()).compact(root, external, None)
}

const KEPT_MAGIC: &[u8; 8] = b"LEAPKI01";
/// Temporary non-colliding base assigned to mutable `REF` cells during segmented kept-initializer compaction
/// before the final `data_len` is known and cell pointers are patched to `base + data_len + ref_off`.
const REF_PLACEHOLDER_BASE: usize = 0x7ffe_0000_0000;

/// Two-segment kept-initializer mapping: immutable objects in `[data_begin, data_begin + data_len)`
/// (`PROT_READ | MAP_PRIVATE`, registered in `IMMUTABLE_RANGES`) and mutable `IO.Ref` cells in
/// `[cells_begin, cells_begin + cells_len)` (`PROT_READ | PROT_WRITE | MAP_PRIVATE`, not registered as immutable).
/// Owns its mappings and unregisters/unmaps both segments on drop.
#[derive(Debug)]
pub struct KeptRegion {
    pub root: Region,
    pub data_len: usize,
    pub cells_begin: usize,
    pub cells_len: usize,
}

impl Drop for KeptRegion {
    fn drop(&mut self) {
        crate::obj::unregister_immutable_range(self.root.begin, self.data_len);
        unmap_mapping(self.root.map_begin, self.data_len, None);
        if self.cells_len > 0 {
            unmap_mapping(self.cells_begin, self.cells_len, None);
        }
    }
}

/// Compact `root` and what it reaches into a two-segment kept-initializer image at `base`:
/// - `[0..data_len)`: `LEAPKI01` header + immutable persistent objects (`rc = 0`, no linear/task marks), page-aligned.
/// - `[data_len..data_len + cells_len)`: mutable `IO.Ref` cells (`rc = 0`), page-aligned.
///
/// Pointers into `deps` stay pointers into `deps`. Closures store their function IDs directly (accepted or rejected by
/// `function`). Any `REF` cell for which `reject_cell(addr)` returns `true` fails closed, as do externals, promises,
/// and unforced thunks.
pub fn compact_kept(
    root: crate::obj::Ref<'_>,
    base: usize,
    deps: Vec<Region>,
    function: &mut dyn FnMut(usize) -> bool,
    reject_cell: &mut dyn FnMut(usize) -> bool,
) -> Result<Vec<u8>, Error> {
    let page = page_size();
    if !base.is_multiple_of(page) {
        return Err(Error::Format(format!("kept image base {base:#x} is not aligned to page size {page}")));
    }
    let mut refused = None;
    let mut id = |f: usize| {
        if !function(f) { refused = Some(f); }
        bx(f)
    };
    let external = &mut |_: crate::obj::Ref<'_>| Err("an external object".to_owned());
    let mut compactor = Compactor::new_kept(base, deps);
    let bytes = compactor.compact_kept_segmented(root, external, &mut id, reject_cell, page)?;
    match refused {
        Some(f) => Err(Error::Format(format!("a closure of function {f}"))),
        None => Ok(bytes),
    }
}

/// Map a two-segment image written by [`compact_kept`] at its fixed `base`:
/// - Data segment: `PROT_READ | MAP_PRIVATE`, registered in `IMMUTABLE_RANGES`.
/// - Cells segment: `PROT_READ | PROT_WRITE | MAP_PRIVATE`, not registered in `IMMUTABLE_RANGES`.
///
/// Returns `Ok(None)` if the file is corrupt, targets a different host page size, or either fixed range is occupied.
pub fn map_kept(file: &File) -> std::io::Result<Option<KeptRegion>> {
    let page = page_size();
    let file_len = file.metadata()?.len() as usize;
    if file_len < FIRST_OBJ { return Ok(None); }
    let mut head = [0u8; FIRST_OBJ];
    file.read_exact_at(&mut head, 0)?;
    if &head[..8] != KEPT_MAGIC { return Ok(None); }
    let word = |at: usize| usize::from_le_bytes(head[at..at + 8].try_into().expect("eight bytes"));
    let base = word(8);
    let data_len = word(16);
    let cells_len = word(24);
    let stored_page = word(32);
    let root = word(40);
    let expected_hash: [u8; 32] = head[48..80].try_into().expect("32-byte hash");
    if stored_page != page
        || !base.is_multiple_of(page)
        || data_len < FIRST_OBJ
        || !data_len.is_multiple_of(page)
        || !cells_len.is_multiple_of(page)
        || data_len.checked_add(cells_len) != Some(file_len)
        || base.checked_add(file_len).is_none()
        || root < base + FIRST_OBJ
        || root >= base + data_len
        || root % 8 != 0
    {
        return Ok(None);
    }
    let Ok(data_map) = map_file_range(file, 0, data_len, base, MapMode::PrivateRoFixed) else {
        return Ok(None);
    };
    if data_map.begin != base {
        unmap_mapping(data_map.map_begin, data_map.map_len, None);
        return Ok(None);
    }
    let cells_begin = base + data_len;
    if cells_len > 0 {
        let Ok(cells_map) = map_file_range(file, data_len, cells_len, cells_begin, MapMode::PrivateRwFixed) else {
            unmap_mapping(data_map.map_begin, data_map.map_len, None);
            return Ok(None);
        };
        if cells_map.begin != cells_begin {
            unmap_mapping(cells_map.map_begin, cells_map.map_len, None);
            unmap_mapping(data_map.map_begin, data_map.map_len, None);
            return Ok(None);
        }
    }
    // Verify integrity of both the header (excluding the checksum slot `[48..80]`) and the mapped payload
    // before exposing pointers or registering the immutable range.
    let mut hasher = blake3::Hasher::new();
    hasher.update(&head[..48]);
    hasher.update(&head[80..FIRST_OBJ]);
    let mut buf = vec![0u8; 64 << 10];
    let mut pos = FIRST_OBJ;
    while pos < file_len {
        let n = (file_len - pos).min(buf.len());
        file.read_exact_at(&mut buf[..n], pos as u64)?;
        hasher.update(&buf[..n]);
        pos += n;
    }
    if hasher.finalize().as_bytes() != &expected_hash {
        if cells_len > 0 {
            unmap_mapping(cells_begin, cells_len, None);
        }
        unmap_mapping(data_map.map_begin, data_map.map_len, None);
        return Ok(None);
    }
    crate::obj::register_immutable_range(base, data_len);
    let region = Region {
        base,
        begin: base,
        size: data_len,
        map_begin: data_map.map_begin,
        map_len: data_len,
        root: std::ptr::with_exposed_provenance_mut(root),
        fingerprint: expected_hash,
    };
    Ok(Some(KeptRegion { root: region, data_len, cells_begin, cells_len }))
}

/// Open-addressed Fibonacci hash table mapping non-zero 8-byte-aligned object addresses to image addresses.
struct AddrMap {
    slots: Vec<(usize, usize)>,
    len: usize,
    shift: u32,
}

impl AddrMap {
    fn new() -> Self {
        Self { slots: Vec::new(), len: 0, shift: 64 }
    }

    #[inline(always)]
    fn idx(k: usize, shift: u32) -> usize {
        (k >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() { 2048 } else { self.slots.len() * 2 };
        let new_mask = new_cap - 1;
        let new_shift = 64 - new_cap.trailing_zeros();
        let mut new_slots = vec![(0usize, 0usize); new_cap];
        for &(k, v) in &self.slots {
            if k != 0 {
                let mut i = Self::idx(k, new_shift);
                while new_slots[i].0 != 0 {
                    i = (i + 1) & new_mask;
                }
                new_slots[i] = (k, v);
            }
        }
        self.slots = new_slots;
        self.shift = new_shift;
    }

    #[inline(always)]
    fn insert(&mut self, k: usize, v: usize) -> (usize, usize) {
        if (self.len + 1) * 3 > self.slots.len() * 2 {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let slots = self.slots.as_mut_slice();
        let mut i = Self::idx(k, self.shift);
        loop {
            let ek = slots[i].0;
            if ek == 0 {
                slots[i] = (k, v);
                self.len += 1;
                return (i, cap);
            }
            if ek == k {
                slots[i].1 = v;
                return (i, cap);
            }
            i = (i + 1) & mask;
        }
    }

    /// Update the value of `k` in O(1) without probing if the table has not grown since `(slot, cap)` was recorded.
    #[inline(always)]
    fn update_slot(&mut self, slot: usize, cap: usize, k: usize, v: usize) {
        if self.slots.len() == cap
            && let Some(entry) = self.slots.get_mut(slot)
        {
            entry.1 = v;
        } else {
            self.insert(k, v);
        }
    }

    /// Lookup `k`; if absent, insert `(k, Compactor::IN_PROGRESS)` in the same probe and return `Err((slot, cap))`.
    #[inline(always)]
    fn get_or_insert_in_progress(&mut self, k: usize) -> Result<usize, (usize, usize)> {
        if (self.len + 1) * 3 > self.slots.len() * 2 {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let slots = self.slots.as_mut_slice();
        let mut i = Self::idx(k, self.shift);
        loop {
            let (ek, ev) = slots[i];
            if ek == k {
                return Ok(ev);
            }
            if ek == 0 {
                slots[i] = (k, Compactor::IN_PROGRESS);
                self.len += 1;
                return Err((i, cap));
            }
            i = (i + 1) & mask;
        }
    }
}

/// Open-addressed hash table for `max_sharing` deduplication of 8-byte-aligned compacted objects.
struct SharedMap {
    /// Packed `(hash_hi32 << 32) | (byte_offset >> 3)`, with `0` marking an empty slot.
    /// Every compacted object starts at `byte_offset >= FIRST_OBJ > 0` on an 8-byte boundary,
    /// so non-empty slots are always non-zero even when `hash_hi32 == 0`.
    /// The top `log2(cap)` bits index the table and the remaining `32 - log2(cap)` bits filter byte compares.
    slots: Vec<u64>,
    len: usize,
    shift: u32,
}

impl SharedMap {
    const HASH_MASK: u64 = 0xffff_ffff_0000_0000;

    fn new() -> Self {
        let cap = 2048usize;
        Self {
            slots: vec![0; cap],
            len: 0,
            shift: 64 - cap.trailing_zeros(),
        }
    }

    #[inline(always)]
    fn hash_hi(words: &[u64]) -> u64 {
        let mut h: u64 = 0x517c_c1b7_2722_0a95;
        for &w in words {
            h = h.wrapping_add(w).wrapping_mul(0xf135_7aea_2e62_a9c5);
        }
        (h ^ (h >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15) & Self::HASH_MASK
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let new_mask = new_cap - 1;
        let new_shift = 64 - new_cap.trailing_zeros();
        assert!(new_shift >= 32, "SharedMap exceeded 2^32 slots");
        let mut new_slots = vec![0u64; new_cap];
        for &slot in &self.slots {
            if slot != 0 {
                let mut i = (slot >> new_shift) as usize;
                while new_slots[i] != 0 {
                    i = (i + 1) & new_mask;
                }
                new_slots[i] = slot;
            }
        }
        self.slots = new_slots;
        self.shift = new_shift;
    }

    #[inline(always)]
    fn intern(&mut self, out: &mut Vec<u8>, words: &[u64], word_bytes: &[u8]) -> Result<usize, Error> {
        let h_hi = Self::hash_hi(words);
        if (self.len + 1) * 3 > self.slots.len() * 2 {
            self.grow();
        }
        let slots = self.slots.as_mut_slice();
        let mask = slots.len() - 1;
        let mut i = (h_hi >> self.shift) as usize;
        loop {
            let slot = slots[i];
            if slot == 0 {
                let off = out.len();
                debug_assert!(off >= FIRST_OBJ && off % 8 == 0);
                let off_w = u32::try_from(off >> 3).map_err(|_| Error::Format("a part of 32 GiB or more".into()))?;
                out.extend_from_slice(word_bytes);
                slots[i] = h_hi | (off_w as u64);
                self.len += 1;
                return Ok(off);
            }
            if (slot & Self::HASH_MASK) == h_hi {
                let soff = ((slot as u32) as usize) << 3;
                if let Some(cand) = out.get(soff..soff + word_bytes.len())
                    && cand == word_bytes
                {
                    return Ok(soff);
                }
            }
            i = (i + 1) & mask;
        }
    }
}

/// Lean's `object_compactor`: the parts it saves form one image at its base address, each part a file of its own
/// beginning at a 64 KiB boundary, so a later part points into earlier ones; objects in its dependency regions are not
/// written but pointed to at their base addresses.
pub struct Compactor {
    base: usize,
    /// The image's size so far.
    size: usize,
    /// The image address of each object written so far (an external maps to its replacement's address,
    /// or to the odd scalar word when replaced by a scalar).
    at: AddrMap,
    deps: Vec<Region>,
    /// Bounding address range `[deps_min, deps_min + deps_span)` covering all `deps`, for O(1) negative filtering.
    deps_min: usize,
    deps_span: usize,
    /// The objects written for externals, kept so that their addresses keep standing for them.
    replacements: Vec<crate::obj::Obj>,
    /// Flags, Lean version and githash stamped into written headers: stock's flags and the active patch for external
    /// `.olean` files ([`Compactor::new`]), no flags and the base version for internal `.leap` sections
    /// ([`Compactor::new_internal`]).
    header_flags: u8,
    header_version: &'static str,
    header_githash: &'static str,
    /// When `true`, closures store raw function IDs and mutable `REF` cells are placed in a separate trailing segment.
    kept_mode: bool,
    /// Byte offsets of placeholder `REF` pointers collected during `compact_inner` when `kept_mode` is `true`.
    kept_ref_fixups: Option<(Vec<usize>, Vec<usize>)>,
}

const PART_ALIGN: usize = 1 << 16;

impl Compactor {
    /// A compactor for external `.olean` / `CompactedRegion` files, stamping the active Lean patch header.
    pub fn new(base: usize, deps: Vec<Region>) -> Compactor {
        let active = crate::patches::active();
        Self::with_header(base, deps, crate::verified::GMP, active.version, active.githash)
    }

    /// A compactor for leap's own internal `.leap` artifact sections, stamping the base Lean version header.
    fn new_internal(base: usize, deps: Vec<Region>) -> Compactor {
        Self::with_header(base, deps, 0, BASE_LEAN_VERSION, BASE_LEAN_GITHASH)
    }

    /// A compactor for a two-segment kept-initializer image mapped by [`map_kept`].
    fn new_kept(base: usize, deps: Vec<Region>) -> Compactor {
        Compactor { kept_mode: true, ..Self::new_internal(base, deps) }
    }

    fn with_header(base: usize, mut deps: Vec<Region>, header_flags: u8, header_version: &'static str, header_githash: &'static str) -> Compactor {
        deps.sort_unstable_by_key(|d| d.begin);
        let (deps_min, deps_span) = if deps.is_empty() {
            (0, 0)
        } else {
            let min = deps.iter().map(|d| d.begin).min().unwrap_or(0);
            let max = deps.iter().map(|d| d.begin.saturating_add(d.size)).max().unwrap_or(min);
            (min, max - min)
        };
        Compactor { base, size: 0, at: AddrMap::new(), deps, deps_min, deps_span, replacements: Vec::new(), header_flags, header_version, header_githash, kept_mode: false, kept_ref_fixups: None }
    }

    /// Sentinel stored in `self.at` while an object's children are on the traversal stack (cycle detection).
    /// Even and not 8-byte aligned, so it cannot collide with any aligned pointer or any odd tagged scalar.
    const IN_PROGRESS: usize = 2;

    /// The dependency's base-relative address for object address `a`, when `a` lies in one of `self.deps`.
    #[inline(always)]
    fn dep_addr(&self, a: usize) -> Option<usize> {
        if a.wrapping_sub(self.deps_min) < self.deps_span {
            let idx = self.deps.partition_point(|d| d.begin <= a);
            if idx == 0 { return None; }
            let d = &self.deps[idx - 1];
            (a - d.begin < d.size).then(|| d.base + (a - d.begin))
        } else {
            None
        }
    }

    /// Write the next part to `path` ([`Compactor::compact`]).
    pub fn save<'n>(&mut self, path: &std::path::Path, root: crate::obj::Ref<'_>, external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>,
                closure_name: Option<&mut dyn FnMut(usize) -> crate::obj::Ref<'n>>) -> Result<(), Error> {
        let mut names = closure_name.map(|f| move |i: usize| std::ptr::with_exposed_provenance_mut(f(i).addr()));
        let names = names.as_mut().map(|f| f as &mut dyn FnMut(usize) -> O);
        let part = self.compact(root, external, names).map_err(|e| match e {
            Error::Format(e) => Error::Format(format!("{}: {e}", path.display())),
            e => e,
        })?;
        let temp = path.with_extension(format!("tmp{}", leap_sys::fs::unique_name()));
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
    pub fn compact(&mut self, root: crate::obj::Ref<'_>, external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>,
                   closure_name: Option<&mut dyn FnMut(usize) -> O>) -> Result<Compacted, Error> {
        let mut never_reject = |_: usize| false;
        let (mut out, _, root_ptr, _, has_closures, has_mutable_cells, start, part_base) =
            self.compact_inner(root, external, closure_name, &mut never_reject)?;
        let data_size = out.len() - DATA_OFFSET;
        out[..5].copy_from_slice(b"olean");
        out[5] = if has_closures { CLOSURE_VERSION } else { OLEAN_VERSION };
        out[6] = self.header_flags;
        out[7..7 + self.header_version.len()].copy_from_slice(self.header_version.as_bytes());
        let gh = self.header_githash.as_bytes();
        out[40..40 + gh.len().min(40)].copy_from_slice(&gh[..gh.len().min(40)]);
        out[80..88].copy_from_slice(&part_base.to_le_bytes());
        out[HEADER..DATA_OFFSET].copy_from_slice(&data_size.to_le_bytes());
        out[DATA_OFFSET..FIRST_OBJ].copy_from_slice(&root_ptr.to_le_bytes());
        // v4 trailer: `num_closure_offsets: u32 = 0`, `num_libs: u32 = 0`.
        out.extend_from_slice(&[0u8; 8]);
        let end = out.len();
        self.size = start + end;
        Ok(Compacted { bytes: out, has_mutable_cells })
    }

    /// Compact `root` into a two-segment `LEAPKI01` image (`[data: page-aligned immutable][cells: page-aligned refs]`).
    fn compact_kept_segmented(
        &mut self,
        root: crate::obj::Ref<'_>,
        external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>,
        closure_id: &mut dyn FnMut(usize) -> O,
        reject_cell: &mut dyn FnMut(usize) -> bool,
        page: usize,
    ) -> Result<Vec<u8>, Error> {
        let (mut out, mut refs_out, mut root_ptr, root_is_ref, _, _, start, part_base) =
            self.compact_inner(root, external, Some(closure_id), reject_cell)?;
        let (ref_fixups_out, ref_fixups_refs) = self.kept_ref_fixups.take().unwrap_or_default();
        let data_len = out.len().next_multiple_of(page);
        let cells_base = part_base.checked_add(data_len)
            .ok_or_else(|| Error::Format("kept image address overflow".into()))?;
        let patch_word = |buf: &mut [u8], pos: usize| {
            let v = usize::from_le_bytes(buf[pos..pos + 8].try_into().expect("eight bytes"));
            let ref_off = v.checked_sub(REF_PLACEHOLDER_BASE).expect("ref placeholder");
            let addr = cells_base + ref_off;
            buf[pos..pos + 8].copy_from_slice(&addr.to_le_bytes());
        };
        for pos in ref_fixups_out {
            patch_word(&mut out, pos);
        }
        for pos in ref_fixups_refs {
            patch_word(&mut refs_out, pos);
        }
        if root_is_ref {
            let ref_off = (root_ptr as usize).checked_sub(REF_PLACEHOLDER_BASE).expect("root ref placeholder");
            root_ptr = (cells_base + ref_off) as u64;
        }
        out.resize(data_len, 0);
        let cells_len = refs_out.len().next_multiple_of(page);
        refs_out.resize(cells_len, 0);
        out.extend_from_slice(&refs_out);
        out[..8].copy_from_slice(KEPT_MAGIC);
        out[8..16].copy_from_slice(&part_base.to_le_bytes());
        out[16..24].copy_from_slice(&data_len.to_le_bytes());
        out[24..32].copy_from_slice(&cells_len.to_le_bytes());
        out[32..40].copy_from_slice(&page.to_le_bytes());
        out[40..48].copy_from_slice(&root_ptr.to_le_bytes());
        out[80..FIRST_OBJ].fill(0);
        let mut hasher = blake3::Hasher::new();
        hasher.update(&out[..48]);
        hasher.update(&out[80..]);
        let image_hash = *hasher.finalize().as_bytes();
        out[48..80].copy_from_slice(&image_hash);
        self.size = start + out.len();
        Ok(out)
    }

    fn compact_inner(
        &mut self,
        root: crate::obj::Ref<'_>,
        external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>,
        mut closure_name: Option<&mut dyn FnMut(usize) -> O>,
        reject_cell: &mut dyn FnMut(usize) -> bool,
    ) -> Result<(Vec<u8>, Vec<u8>, u64, bool, bool, bool, usize, usize), Error> {
        enum FrameKind {
            Ctor { n: usize, size: usize },
            Array { n: usize },
            Ref { off: usize },
            ThunkTask,
            Closure { fixed: usize, arity: u16, fun_name: O },
            Alias,
        }
        struct Frame {
            o: O,
            tag: u8,
            kind: FrameKind,
            next: usize,
            vals_start: usize,
            at_slot: usize,
            at_cap: usize,
        }

        let root: O = std::ptr::with_exposed_provenance_mut(root.addr());
        let fail = Error::Format;
        let start = self.size.div_ceil(PART_ALIGN) * PART_ALIGN;
        let part_base = self.base + start;
        let mut replaced: Vec<crate::obj::Obj> = Vec::new();
        let mut ref_values: Vec<crate::obj::Obj> = Vec::new();
        let mut shared = SharedMap::new();
        let mut out = Vec::with_capacity(16384);
        out.resize(FIRST_OBJ, 0);
        let mut refs_out: Vec<u8> = Vec::new();
        let mut ref_fixups_out: Vec<usize> = Vec::new();
        let mut ref_fixups_refs: Vec<usize> = Vec::new();
        let mut has_closures = false;
        let mut has_mutable_cells = false;
        let mut frames: Vec<Frame> = Vec::with_capacity(64);
        let mut vals: Vec<u64> = Vec::with_capacity(256);
        let mut val_is_ref: Vec<bool> = Vec::with_capacity(256);
        let mut ref_objs: rustc_hash::FxHashSet<usize> = rustc_hash::FxHashSet::default();
        let mut scratch: Vec<u64> = Vec::with_capacity(64);
        let mut buf: [u64; 16] = [0; 16];

        #[inline(always)]
        fn pack_header(cs_sz: u16, other: u8, tag: u8) -> u64 {
            ((cs_sz as u64) << 32) | ((other as u64) << 48) | ((tag as u64) << 56)
        }

        // `cur` is the next non-scalar object to process, and `cur_slot` is `Some((slot, cap))` if Step B already
        // inserted `(cur, IN_PROGRESS)` in `self.at`, or `None` if `cur` has not yet been checked in `self.at`.
        let mut cur: O = root;
        let mut cur_slot: Option<(usize, usize)> = None;
        let (root_ptr, root_is_ref): (u64, bool) = unsafe {
            'outer: loop {
                // Step A: resolve `cur` to `(compacted_word, is_ref_placeholder)` or push a frame for its children.
                let mut resolved_opt: Option<(u64, bool)> = None;
                'step_a: {
                    if is_scalar(cur) {
                        resolved_opt = Some((cur as u64, false));
                        break 'step_a;
                    }
                    let o = cur;
                    let a = o as usize;
                    let (at_slot, at_cap) = match cur_slot.take() {
                        Some(sc) => sc,
                        None => {
                            if let Some(x) = self.dep_addr(a) {
                                resolved_opt = Some((x as u64, false));
                                break 'step_a;
                            }
                            match self.at.get_or_insert_in_progress(a) {
                                Ok(x) => {
                                    if x == Self::IN_PROGRESS {
                                        return Err(fail("a cycle of objects not through a reference".into()));
                                    }
                                    resolved_opt = Some((x as u64, self.kept_mode && ref_objs.contains(&a)));
                                    break 'step_a;
                                }
                                Err(sc) => sc,
                            }
                        }
                    };
                    let t = tag(o);
                    match t {
                        _ if t <= MAX_CTOR_TAG => {
                            let n = (*o).other as usize;
                            let size = (*o).size() as usize;
                            if n == 0 {
                                let wlen = (size + 7) >> 3;
                                let words: &mut [u64] = if wlen <= buf.len() {
                                    &mut buf[..wlen]
                                } else {
                                    scratch.resize(wlen, 0);
                                    &mut scratch[..wlen]
                                };
                                words[0] = pack_header(size as u16, 0, t);
                                if size > 8 {
                                    words[wlen - 1] = 0;
                                    let dst = words.as_mut_ptr().cast::<u8>().add(8);
                                    std::ptr::copy_nonoverlapping(o.cast::<u8>().add(8), dst, size - 8);
                                }
                                let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                                let off = shared.intern(&mut out, words, bytes)?;
                                let addr = part_base + off;
                                self.at.update_slot(at_slot, at_cap, a, addr);
                                resolved_opt = Some((addr as u64, false));
                                break 'step_a;
                            }
                            let vals_start = vals.len();
                            vals.resize(vals_start + n, 0);
                            val_is_ref.resize(vals_start + n, false);
                            frames.push(Frame { o, tag: t, kind: FrameKind::Ctor { n, size }, next: n, vals_start, at_slot, at_cap });
                        }
                        ARRAY => {
                            let n = Ref::from_word(o as u64).array_size();
                            if n == 0 {
                                buf[0] = pack_header(0, 0, ARRAY);
                                buf[1] = 0;
                                buf[2] = 0;
                                let bytes = std::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), 24);
                                let off = shared.intern(&mut out, &buf[..3], bytes)?;
                                let addr = part_base + off;
                                self.at.update_slot(at_slot, at_cap, a, addr);
                                resolved_opt = Some((addr as u64, false));
                                break 'step_a;
                            }
                            let vals_start = vals.len();
                            vals.resize(vals_start + n, 0);
                            val_is_ref.resize(vals_start + n, false);
                            frames.push(Frame { o, tag: t, kind: FrameKind::Array { n }, next: n, vals_start, at_slot, at_cap });
                        }
                        STRING => {
                            let r_o = Ref::from_word(o as u64);
                            let n = r_o.bytes().len() + 1;
                            let size = 32 + n;
                            let wlen = (size + 7) >> 3;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, 0, STRING);
                            words[1] = n as u64;
                            words[2] = n as u64;
                            words[3] = r_o.str_char_count() as u64;
                            words[wlen - 1] = 0;
                            if n > 0 {
                                let dst = words.as_mut_ptr().cast::<u8>().add(32);
                                std::ptr::copy_nonoverlapping(o.cast::<u8>().add(32), dst, n);
                            }
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(at_slot, at_cap, a, addr);
                            resolved_opt = Some((addr as u64, false));
                            break 'step_a;
                        }
                        SCALAR_ARRAY => {
                            let r_o = Ref::from_word(o as u64);
                            let n = r_o.array_size();
                            let nbytes = r_o.scalar_array().1.len();
                            let size = 24 + nbytes;
                            let wlen = (size + 7) >> 3;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, (*o).other, SCALAR_ARRAY);
                            words[1] = n as u64;
                            words[2] = n as u64;
                            words[wlen - 1] = 0;
                            if nbytes > 0 {
                                let dst = words.as_mut_ptr().cast::<u8>().add(24);
                                std::ptr::copy_nonoverlapping(o.cast::<u8>().add(24), dst, nbytes);
                            }
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(at_slot, at_cap, a, addr);
                            resolved_opt = Some((addr as u64, false));
                            break 'step_a;
                        }
                        MPZ => {
                            let v = Ref::from_word(o as u64).big_number().expect("a big number");
                            let limbs = mpz_limbs(&v);
                            let size = 24 + 8 * limbs.len();
                            let padded = (size + 7) & !7;
                            let off = out.len();
                            out.resize(off + padded, 0);
                            let b = &mut out[off..off + padded];
                            b[7] = MPZ;
                            let n = limbs.len() as i32;
                            b[8..12].copy_from_slice(&n.to_le_bytes());
                            let signed = if v.sign() == num_bigint::Sign::Minus { -n } else { n };
                            b[12..16].copy_from_slice(&signed.to_le_bytes());
                            b[16..24].copy_from_slice(&((part_base + off + 24) as u64).to_le_bytes());
                            for (i, l) in limbs.iter().enumerate() {
                                b[24 + 8 * i..32 + 8 * i].copy_from_slice(&l.to_le_bytes());
                            }
                            let addr = part_base + off;
                            self.at.update_slot(at_slot, at_cap, a, addr);
                            resolved_opt = Some((addr as u64, false));
                            break 'step_a;
                        }
                        THUNK | TASK | REF => {
                            has_mutable_cells = true;
                            let r_o = Ref::from_word(o as u64);
                            let v = if t == REF && r_o.is_shared_cell() {
                                let value = r_o.read_ref_cell(false);
                                let raw: O = std::ptr::with_exposed_provenance_mut(value.borrow().addr());
                                ref_values.push(value);
                                raw
                            } else if t == THUNK {
                                r_o.thunk_value_ref().map_or(std::ptr::null_mut(), |v| std::ptr::with_exposed_provenance_mut(v.addr()))
                            } else if t == TASK {
                                r_o.task_result().map_or(std::ptr::null_mut(), |v| std::ptr::with_exposed_provenance_mut(v.addr()))
                            } else {
                                r_o.try_local_ref_borrow().map_or(std::ptr::null_mut(), |v| std::ptr::with_exposed_provenance_mut(v.addr()))
                            };
                            if v.is_null() {
                                return Err(fail(if t == REF { "an empty reference" } else { "an unforced thunk" }.into()));
                            }
                            let vals_start = vals.len();
                            vals.push(0);
                            val_is_ref.push(false);
                            if t == REF {
                                if reject_cell(a) {
                                    return Err(fail("a pre-existing mutable reference".into()));
                                }
                                let (ref_off, addr) = if self.kept_mode {
                                    let ref_off = refs_out.len();
                                    refs_out.resize(ref_off + 16, 0);
                                    ref_objs.insert(a);
                                    (ref_off, REF_PLACEHOLDER_BASE + ref_off)
                                } else {
                                    let ref_off = out.len();
                                    out.resize(ref_off + 16, 0);
                                    (ref_off, part_base + ref_off)
                                };
                                self.at.update_slot(at_slot, at_cap, a, addr);
                                // Publish the cell's address to any enclosing external aliases before walking its value,
                                // so cycles from the cell back through those externals resolve to this `Ref`.
                                for f in frames.iter().rev() {
                                    if !matches!(f.kind, FrameKind::Alias) {
                                        break;
                                    }
                                    if self.kept_mode {
                                        ref_objs.insert(f.o as usize);
                                    }
                                    self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                                }
                                frames.push(Frame { o, tag: t, kind: FrameKind::Ref { off: ref_off }, next: 0, vals_start, at_slot: 0, at_cap: 0 });
                            } else {
                                frames.push(Frame { o, tag: t, kind: FrameKind::ThunkTask, next: 0, vals_start, at_slot, at_cap });
                            }
                            cur = v;
                            continue 'outer;
                        }
                        EXTERNAL => {
                            let r_obj = external(crate::obj::Ref::from_word(o as u64)).map_err(fail)?;
                            let r: O = std::ptr::with_exposed_provenance_mut(r_obj.borrow().addr());
                            replaced.push(r_obj);
                            if is_scalar(r) {
                                self.at.update_slot(at_slot, at_cap, a, r as usize);
                                resolved_opt = Some((r as u64, false));
                                break 'step_a;
                            }
                            let ra = r as usize;
                            if let Some(x) = self.dep_addr(ra) {
                                self.at.update_slot(at_slot, at_cap, a, x);
                                resolved_opt = Some((x as u64, false));
                                break 'step_a;
                            }
                            match self.at.get_or_insert_in_progress(ra) {
                                Ok(x) => {
                                    if x == Self::IN_PROGRESS {
                                        return Err(fail("a cycle of objects not through a reference".into()));
                                    }
                                    let is_ref = self.kept_mode && ref_objs.contains(&ra);
                                    if is_ref {
                                        ref_objs.insert(a);
                                    }
                                    self.at.update_slot(at_slot, at_cap, a, x);
                                    resolved_opt = Some((x as u64, is_ref));
                                    break 'step_a;
                                }
                                Err(r_slot) => {
                                    let vals_start = vals.len();
                                    vals.push(0);
                                    val_is_ref.push(false);
                                    frames.push(Frame { o, tag: t, kind: FrameKind::Alias, next: 0, vals_start, at_slot, at_cap });
                                    cur = r;
                                    cur_slot = Some(r_slot);
                                    continue 'outer;
                                }
                            }
                        }
                        CLOSURE => {
                            let Some(name_of) = closure_name.as_mut() else {
                                return Err(fail("a closure".into()));
                            };
                            let fun_name = name_of(closure_fun(o));
                            has_closures = true;
                            let fixed = closure_fixed(o);
                            let arity = closure_arity(o) as u16;
                            let vals_start = vals.len();
                            vals.resize(vals_start + fixed + 1, 0);
                            val_is_ref.resize(vals_start + fixed + 1, false);
                            frames.push(Frame {
                                o,
                                tag: t,
                                kind: FrameKind::Closure { fixed, arity, fun_name },
                                next: fixed + 1,
                                vals_start,
                                at_slot,
                                at_cap,
                            });
                        }
                        _ => return Err(fail(format!("an object with tag {t}"))),
                    }
                }

                // Step B: unified advance & finish loop.
                loop {
                    if let Some((val, is_ref)) = resolved_opt.take() {
                        let Some(parent) = frames.last_mut() else {
                            break 'outer (val, is_ref);
                        };
                        vals[parent.vals_start + parent.next] = val;
                        val_is_ref[parent.vals_start + parent.next] = is_ref;
                    }
                    let parent = frames.last_mut().unwrap();
                    let mut descended = false;
                    while parent.next > 0 {
                        parent.next -= 1;
                        let idx = parent.next;
                        let c = match parent.kind {
                            FrameKind::Ctor { .. } => *(parent.o as *const O).add(1 + idx),
                            FrameKind::Array { .. } => std::ptr::with_exposed_provenance_mut(Ref::from_word(parent.o as u64).array_get(idx).addr()),
                            FrameKind::Closure { fun_name, .. } => {
                                if idx == 0 { fun_name } else { *closure_args(parent.o).add(idx - 1) }
                            }
                            FrameKind::Ref { .. } | FrameKind::ThunkTask | FrameKind::Alias => unreachable!(),
                        };
                        if is_scalar(c) {
                            vals[parent.vals_start + idx] = c as u64;
                            val_is_ref[parent.vals_start + idx] = false;
                            continue;
                        }
                        let ca = c as usize;
                        if let Some(x) = self.dep_addr(ca) {
                            vals[parent.vals_start + idx] = x as u64;
                            val_is_ref[parent.vals_start + idx] = false;
                            continue;
                        }
                        // Probe `self.at` before dereferencing `*c` so shared children avoid reading `(*c).tag`.
                        match self.at.get_or_insert_in_progress(ca) {
                            Ok(x) => {
                                if x == Self::IN_PROGRESS {
                                    return Err(fail("a cycle of objects not through a reference".into()));
                                }
                                vals[parent.vals_start + idx] = x as u64;
                                val_is_ref[parent.vals_start + idx] = self.kept_mode && ref_objs.contains(&ca);
                                continue;
                            }
                            Err(slot_cap) => {
                                cur = c;
                                cur_slot = Some(slot_cap);
                                descended = true;
                                break;
                            }
                        }
                    }
                    if descended {
                        continue 'outer;
                    }
                    let f = frames.pop().unwrap();
                    let child_vals = &vals[f.vals_start..];
                    let child_is_ref = &val_is_ref[f.vals_start..];
                    let res = match f.kind {
                        FrameKind::Ctor { n, size } => {
                            let wlen = (size + 7) >> 3;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(size as u16, n as u8, f.tag);
                            words[1..1 + n].copy_from_slice(&child_vals[..n]);
                            let scalar = 8 + 8 * n;
                            if size > scalar {
                                words[wlen - 1] = 0;
                                let dst = words.as_mut_ptr().cast::<u8>().add(scalar);
                                std::ptr::copy_nonoverlapping(f.o.cast::<u8>().add(scalar), dst, size - scalar);
                            }
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let before_len = out.len();
                            let off = shared.intern(&mut out, words, bytes)?;
                            if self.kept_mode && off == before_len {
                                for i in 0..n {
                                    if child_is_ref[i] {
                                        ref_fixups_out.push(off + 8 + 8 * i);
                                    }
                                }
                            }
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            (addr as u64, false)
                        }
                        FrameKind::Array { n } => {
                            let wlen = 3 + n;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, 0, ARRAY);
                            words[1] = n as u64;
                            words[2] = n as u64;
                            words[3..3 + n].copy_from_slice(&child_vals[..n]);
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let before_len = out.len();
                            let off = shared.intern(&mut out, words, bytes)?;
                            if self.kept_mode && off == before_len {
                                for i in 0..n {
                                    if child_is_ref[i] {
                                        ref_fixups_out.push(off + 24 + 8 * i);
                                    }
                                }
                            }
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            (addr as u64, false)
                        }
                        FrameKind::Ref { off } => {
                            let p = child_vals[0];
                            if self.kept_mode {
                                let b = &mut refs_out[off..off + 16];
                                b[4..6].copy_from_slice(&16u16.to_le_bytes());
                                b[6] = 0;
                                b[7] = REF;
                                b[8..16].copy_from_slice(&p.to_le_bytes());
                                if child_is_ref[0] {
                                    ref_fixups_refs.push(off + 8);
                                }
                                ((REF_PLACEHOLDER_BASE + off) as u64, true)
                            } else {
                                let b = &mut out[off..off + 16];
                                b[4..6].copy_from_slice(&16u16.to_le_bytes());
                                b[6] = 0;
                                b[7] = REF;
                                b[8..16].copy_from_slice(&p.to_le_bytes());
                                ((part_base + off) as u64, false)
                            }
                        }
                        FrameKind::ThunkTask => {
                            buf[0] = pack_header(24, 0, f.tag);
                            buf[1] = child_vals[0];
                            buf[2] = 0;
                            let bytes = std::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), 24);
                            let before_len = out.len();
                            let off = shared.intern(&mut out, &buf[..3], bytes)?;
                            if self.kept_mode && off == before_len && child_is_ref[0] {
                                ref_fixups_out.push(off + 8);
                            }
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            (addr as u64, false)
                        }
                        FrameKind::Closure { fixed, arity, .. } => {
                            let wlen = 3 + fixed;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, 0, CLOSURE);
                            words[1] = if self.kept_mode { child_vals[0] >> 1 } else { child_vals[0] };
                            words[2] = (arity as u64) | ((fixed as u64) << 16);
                            words[3..3 + fixed].copy_from_slice(&child_vals[1..1 + fixed]);
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let before_len = out.len();
                            let off = shared.intern(&mut out, words, bytes)?;
                            if self.kept_mode && off == before_len {
                                for i in 0..fixed {
                                    if child_is_ref[1 + i] {
                                        ref_fixups_out.push(off + 24 + 8 * i);
                                    }
                                }
                            }
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            (addr as u64, false)
                        }
                        FrameKind::Alias => {
                            let val = child_vals[0];
                            let is_ref = child_is_ref[0];
                            if self.kept_mode && is_ref {
                                ref_objs.insert(f.o as usize);
                            }
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, val as usize);
                            (val, is_ref)
                        }
                    };
                    vals.truncate(f.vals_start);
                    val_is_ref.truncate(f.vals_start);
                    resolved_opt = Some(res);
                }
            }
        };
        self.replacements.extend(replaced);
        self.replacements.extend(ref_values);
        if self.kept_mode {
            self.kept_ref_fixups = Some((ref_fixups_out, ref_fixups_refs));
        }
        Ok((out, refs_out, root_ptr, root_is_ref, has_closures, has_mutable_cells, start, part_base))
    }
}

/// The 64-bit limbs of `v`'s magnitude, least significant first.
fn mpz_limbs(v: &num_bigint::BigInt) -> Vec<u64> {
    v.magnitude().to_u64_digits()
}

/// `ModuleData`'s fields:`imports`, `constNames`, `constants`, `extraConstNames`, `entries`, `constTrie?`,
/// `extraConstTrie?`, then the scalar `isModule`.
pub mod module_data {
    pub const IMPORTS: usize = 0;
    pub const CONST_NAMES: usize = 1;
    pub const CONSTANTS: usize = 2;
    pub const EXTRA_CONST_NAMES: usize = 3;
    pub const ENTRIES: usize = 4;
    pub const CONST_TRIE: usize = 5;
    pub const EXTRA_CONST_TRIE: usize = 6;
}

/// Compute a canonical BLAKE3 hash of the exported (`.olean`, level 0) slice of a compacted
/// `(exported, server, private)` entries region without running a second compaction pass.
///
/// Filters out any extension named `skip_ext` and any extension with an empty entries array, sorts
/// the surviving `(ext_name, entries)` pairs by extension name, and streams every reachable object
/// in canonical preorder with dense DAG back-reference IDs (independent of `part_base`, extension
/// order, and `server`/`private` siblings, since `Compactor` structurally deduplicates all
/// non-`MPZ`/non-`REF` objects via `SharedMap`).
///
/// Returns `Ok(None)` when the exported slice has no surviving non-empty extensions.
pub fn hash_exported_entries(bytes: &[u8], skip_ext: &[Comp<'_>]) -> Result<Option<[u8; 32]>, Error> {
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    enum Part<'a> { Str(&'a str), Num(Vec<u64>) }
    let fail = |msg: &str| Error::Format(msg.to_owned());
    let read_u64 = |off: usize| -> Result<u64, Error> {
        let slice = bytes.get(off..off + 8).ok_or_else(|| fail("truncated compacted region"))?;
        Ok(u64::from_le_bytes(slice.try_into().expect("8 bytes")))
    };
    let read_u16 = |off: usize| -> Result<u16, Error> {
        let slice = bytes.get(off..off + 2).ok_or_else(|| fail("truncated compacted header"))?;
        Ok(u16::from_le_bytes(slice.try_into().expect("2 bytes")))
    };
    let read_i32 = |off: usize| -> Result<i32, Error> {
        let slice = bytes.get(off..off + 4).ok_or_else(|| fail("truncated compacted mpz"))?;
        Ok(i32::from_le_bytes(slice.try_into().expect("4 bytes")))
    };

    if bytes.len() < FIRST_OBJ {
        return Err(fail("compacted region smaller than header"));
    }
    let part_base = read_u64(80)? as usize;
    let root_word = read_u64(DATA_OFFSET)?;

    let resolve_off = |w: u64| -> Result<usize, Error> {
        if w & 1 == 1 {
            return Err(fail("expected heap object, found scalar"));
        }
        let off = (w as usize)
            .checked_sub(part_base)
            .ok_or_else(|| fail("pointer below part_base"))?;
        if off < FIRST_OBJ || off % 8 != 0 || off + 8 > bytes.len() {
            return Err(fail("pointer outside compacted region"));
        }
        Ok(off)
    };

    let decode_str = |w: u64| -> Result<&str, Error> {
        let off = resolve_off(w)?;
        if bytes[off + 7] != STRING {
            return Err(fail("expected string object"));
        }
        let n = read_u64(off + 8)? as usize;
        if n == 0 {
            return Err(fail("empty NUL-less string"));
        }
        let slice = bytes
            .get(off + 32..off + 32 + n - 1)
            .ok_or_else(|| fail("truncated string payload"))?;
        std::str::from_utf8(slice).map_err(|_| fail("invalid utf-8 in extension name"))
    };

    // A name's components, outermost first: a string's text is not the name it looks like, nor a number the string of its digits.
    let decode_name = |mut w: u64| -> Result<Vec<Part<'_>>, Error> {
        let mut parts = Vec::with_capacity(8);
        while w & 1 == 0 {
            if parts.len() == 4096 { return Err(fail("name depth limit exceeded")); }
            let off = resolve_off(w)?;
            if bytes[off + 6] < 2 { return Err(fail("malformed Name ctor")); }
            let part = read_u64(off + 16)?;
            parts.push(match bytes[off + 7] {
                1 => Part::Str(decode_str(part)?),
                2 if part & 1 == 1 => Part::Num(vec![part >> 1]),
                2 => {
                    let number = resolve_off(part)?;
                    if bytes[number + 7] != MPZ { return Err(fail("expected MPZ in Name.num")); }
                    let limbs = usize::try_from(read_i32(number + 12)?).map_err(|_| fail("a negative number in Name.num"))?;
                    Part::Num((0..limbs).map(|i| read_u64(number + 24 + 8 * i)).collect::<Result<_, _>>()?)
                }
                _ => return Err(fail("unexpected Name ctor tag")),
            });
            w = read_u64(off + 8)?;
        }
        parts.reverse();
        Ok(parts)
    };
    let is_skipped = |name: &[Part<'_>]| name.len() == skip_ext.len() && name.iter().zip(skip_ext).all(|(a, b)| match (a, b) {
        (Part::Str(a), Comp::Str(b)) => a == b,
        (Part::Num(a), Comp::Num(b)) => a[..] == [*b],
        _ => false,
    });

    let root_off = resolve_off(root_word)?;
    if bytes[root_off + 7] > MAX_CTOR_TAG || bytes[root_off + 6] < 1 {
        return Err(fail("compacted entries root is not a ctor"));
    }
    let exported_word = read_u64(root_off + 8)?;
    let exported_off = resolve_off(exported_word)?;
    if bytes[exported_off + 7] != ARRAY {
        return Err(fail("exported entries slice is not an array"));
    }
    let n = read_u64(exported_off + 8)? as usize;
    if n == 0 {
        return Ok(None);
    }

    let mut pairs: Vec<(Vec<Part<'_>>, u64)> = Vec::with_capacity(n);
    for k in 0..n {
        let pair_word = read_u64(exported_off + 24 + 8 * k)?;
        let pair_off = resolve_off(pair_word)?;
        if bytes[pair_off + 7] > MAX_CTOR_TAG || bytes[pair_off + 6] < 2 {
            return Err(fail("exported extension entry is not a pair"));
        }
        let entries_arr_word = read_u64(pair_off + 16)?;
        let entries_arr_off = resolve_off(entries_arr_word)?;
        if bytes[entries_arr_off + 7] != ARRAY {
            return Err(fail("exported extension entries is not an array"));
        }
        if read_u64(entries_arr_off + 8)? == 0 {
            continue;
        }
        let ext_name_word = read_u64(pair_off + 8)?;
        let ext_name = decode_name(ext_name_word)?;
        if is_skipped(&ext_name) {
            continue;
        }
        pairs.push((ext_name, pair_word));
    }
    if pairs.is_empty() {
        return Ok(None);
    }
    pairs.sort_by(|a, b| a.0.cmp(&b.0));

    static H_EXPORTED: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap exported entries v2"));
    let mut h = H_EXPORTED.clone();
    let mut hbuf: Vec<u8> = Vec::with_capacity(16384);
    #[inline(always)]
    fn push_bytes(h: &mut blake3::Hasher, buf: &mut Vec<u8>, data: &[u8]) {
        if buf.len() + data.len() > 8192 {
            if !buf.is_empty() {
                h.update(buf);
                buf.clear();
            }
            if data.len() >= 4096 {
                h.update(data);
                return;
            }
        }
        buf.extend_from_slice(data);
    }

    push_bytes(&mut h, &mut hbuf, &(pairs.len() as u64).to_le_bytes());

    // Direct 8-byte-aligned offset table (`0` = unvisited, `id + 1` = assigned canonical ID); zero-initialized
    // pages avoid hash-table probes and untouched pages stay unmapped.
    let mut visited: Vec<u32> = vec![0u32; (bytes.len() >> 3) + 1];
    let mut next_id: u32 = 0;
    let mut stack: Vec<u64> = Vec::with_capacity(256);

    for (_, pair_word) in pairs {
        stack.push(pair_word);
        while let Some(w) = stack.pop() {
            if w & 1 == 1 {
                let mut tmp = [0u8; 9];
                tmp[0] = 0;
                tmp[1..9].copy_from_slice(&w.to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &tmp);
                continue;
            }
            let off = resolve_off(w)?;
            let tag = bytes[off + 7];
            if tag == MPZ {
                // `MPZ` objects are not interned by `SharedMap`; hash their value inline.
                let signed = read_i32(off + 12)?;
                let nlimbs = signed.unsigned_abs() as usize;
                let end = off
                    .checked_add(24)
                    .and_then(|p| p.checked_add(nlimbs.checked_mul(8)?))
                    .ok_or_else(|| fail("mpz overflow"))?;
                let payload = bytes.get(off + 24..end).ok_or_else(|| fail("truncated mpz limbs"))?;
                let mut hdr = [0u8; 6];
                hdr[0] = 2;
                hdr[1] = MPZ;
                hdr[2..6].copy_from_slice(&signed.to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &hdr);
                push_bytes(&mut h, &mut hbuf, payload);
                continue;
            }
            let slot = &mut visited[off >> 3];
            let prev = *slot;
            if prev != 0 {
                let mut tmp = [0u8; 5];
                tmp[0] = 1;
                tmp[1..5].copy_from_slice(&(prev - 1).to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &tmp);
                continue;
            }
            let id = next_id;
            next_id = next_id.wrapping_add(1);
            *slot = id.wrapping_add(1);

            let other = bytes[off + 6];
            if tag <= MAX_CTOR_TAG {
                let cs_sz = read_u16(off + 4)? as usize;
                let n_fields = other as usize;
                let scalar_start = 8 + 8 * n_fields;
                if cs_sz < scalar_start {
                    return Err(fail("ctor cs_sz smaller than fields"));
                }
                let scalar_len = cs_sz - scalar_start;
                let scalar_end = off.checked_add(cs_sz).ok_or_else(|| fail("ctor overflow"))?;
                let scalars = bytes
                    .get(off + scalar_start..scalar_end)
                    .ok_or_else(|| fail("truncated ctor scalars"))?;
                let mut hdr = [0u8; 7];
                hdr[0] = 2;
                hdr[1] = tag;
                hdr[2] = other;
                hdr[3..7].copy_from_slice(&(scalar_len as u32).to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &hdr);
                if !scalars.is_empty() {
                    push_bytes(&mut h, &mut hbuf, scalars);
                }
                for i in (0..n_fields).rev() {
                    stack.push(read_u64(off + 8 + 8 * i)?);
                }
            } else {
                match tag {
                    ARRAY => {
                        let len = read_u64(off + 8)? as usize;
                        let mut hdr = [0u8; 10];
                        hdr[0] = 2;
                        hdr[1] = ARRAY;
                        hdr[2..10].copy_from_slice(&(len as u64).to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        let data_end = off
                            .checked_add(24)
                            .and_then(|p| p.checked_add(len.checked_mul(8)?))
                            .ok_or_else(|| fail("array overflow"))?;
                        if data_end > bytes.len() {
                            return Err(fail("truncated array elements"));
                        }
                        for i in (0..len).rev() {
                            stack.push(read_u64(off + 24 + 8 * i)?);
                        }
                    }
                    SCALAR_ARRAY => {
                        let len = read_u64(off + 8)? as usize;
                        let nbytes = len.checked_mul(other as usize).ok_or_else(|| fail("scalar array overflow"))?;
                        let end = off.checked_add(24).and_then(|p| p.checked_add(nbytes)).ok_or_else(|| fail("scalar array end overflow"))?;
                        let payload = bytes.get(off + 24..end).ok_or_else(|| fail("truncated scalar array"))?;
                        let mut hdr = [0u8; 11];
                        hdr[0] = 2;
                        hdr[1] = SCALAR_ARRAY;
                        hdr[2] = other;
                        hdr[3..11].copy_from_slice(&(len as u64).to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        push_bytes(&mut h, &mut hbuf, payload);
                    }
                    STRING => {
                        let len = read_u64(off + 8)? as usize;
                        let end = off.checked_add(32).and_then(|p| p.checked_add(len)).ok_or_else(|| fail("string overflow"))?;
                        let payload = bytes.get(off + 32..end).ok_or_else(|| fail("truncated string"))?;
                        let mut hdr = [0u8; 10];
                        hdr[0] = 2;
                        hdr[1] = STRING;
                        hdr[2..10].copy_from_slice(&(len as u64).to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        push_bytes(&mut h, &mut hbuf, payload);
                    }
                    THUNK | TASK | REF => {
                        push_bytes(&mut h, &mut hbuf, &[2, tag]);
                        stack.push(read_u64(off + 8)?);
                    }
                    CLOSURE => {
                        let arity_fixed = read_u64(off + 16)?;
                        let fixed = ((arity_fixed >> 16) & 0xffff) as usize;
                        let data_end = off
                            .checked_add(24)
                            .and_then(|p| p.checked_add(fixed.checked_mul(8)?))
                            .ok_or_else(|| fail("closure overflow"))?;
                        if data_end > bytes.len() {
                            return Err(fail("truncated closure args"));
                        }
                        let mut hdr = [0u8; 10];
                        hdr[0] = 2;
                        hdr[1] = CLOSURE;
                        hdr[2..10].copy_from_slice(&arity_fixed.to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        for i in (0..fixed).rev() {
                            stack.push(read_u64(off + 24 + 8 * i)?);
                        }
                        stack.push(read_u64(off + 8)?);
                    }
                    _ => return Err(Error::Format(format!("unexpected compacted tag {tag}"))),
                }
            }
        }
    }

    if !hbuf.is_empty() {
        h.update(&hbuf);
    }
    Ok(Some(*h.finalize().as_bytes()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unmap(r: Region) {
        crate::obj::unregister_immutable_range(r.begin, r.size);
        unsafe { libc::munmap(r.map_begin as *mut libc::c_void, r.map_len); }
    }

    #[test]
    fn external_replacements_are_released_after_success_and_errors() {
        let dir = std::env::temp_dir().join(format!("leap-region-replacements-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for failure in 0..4 {
            let value = crate::obj::Obj::string("shared replacement");
            let first = crate::obj::Obj::external_word(7, 0);
            let second = crate::obj::Obj::external_word(7, 1);
            let mut fields = vec![first.clone(), first, second];
            if failure == 1 { fields.insert(0, crate::obj::Obj::closure_of(0, 1, Vec::new())); }
            let root = crate::obj::Obj::array(fields.into_iter());
            let path = if failure == 2 { dir.join("missing/entries") } else { dir.join("entries") };
            let mut calls = 0;
            let result = Compactor::new(0x5a5a_0000_0000, Vec::new()).save(&path, root.borrow(), &mut |_| {
                calls += 1;
                if failure == 3 && calls == 2 { return Err("external conversion".into()); }
                Ok(value.clone())
            }, None);
            assert_eq!(result.is_err(), failure != 0);
            assert_eq!(calls, 2, "each external is converted once");
            assert_eq!(value.borrow().ref_count(), 1, "the caller owns the only remaining reference");
            drop(root);
            drop(value);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn image_identity_tracks_replaced_files_and_region_dependencies() {
        let dir = std::env::temp_dir().join(format!("leap-region-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.olean");
        let mut bytes = vec![0; FIRST_OBJ + 8];
        bytes[..5].copy_from_slice(b"olean");
        bytes[5] = OLEAN_VERSION;
        bytes[7..7 + super::BASE_LEAN_VERSION.len()].copy_from_slice(super::BASE_LEAN_VERSION.as_bytes());
        bytes[HEADER..DATA_OFFSET].copy_from_slice(&8usize.to_le_bytes());
        bytes[DATA_OFFSET..FIRST_OBJ].copy_from_slice(&1usize.to_le_bytes());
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
            unmap(region);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A region that Lean code reads and frees has a mapping of its own, also when the regions that the process keeps are copied,
    /// and takes none of their places.
    #[test]
    fn freed_regions_have_their_own_mappings() {
        const CHILD: &str = "LEAP_TEST_FREED_REGIONS";
        if std::env::var_os(CHILD).is_none() {
            // Every place is taken, which other tests would notice.
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "region::tests::freed_regions_have_their_own_mappings", "--nocapture"]).env(CHILD, "1").output().unwrap();
            assert!(output.status.success(), "{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            return;
        }
        let path = std::env::temp_dir().join(format!("leap-region-free-{}.olean", std::process::id()));
        // Larger than a page, so that unmapping a part of a shared block would reach its neighbours.
        let long = "entry".repeat(5000);
        let root = Obj::ctor(1, [Obj::string(&long)], 0);
        let image = compact(root.borrow(), 0x5a5b_0000_0000, &mut |_| Ok(Obj::scalar(0))).unwrap();
        std::fs::write(&path, &image.bytes).unwrap();
        let read_and_free = || {
            let r = CompactedMapping::read(&path, &[], |_| unreachable!()).unwrap();
            assert_eq!(r.root().field(0).str(), long);
            let begin = r.0.map_begin;
            #[cfg(target_os = "linux")]
            {
                let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
                assert!(maps.lines().any(|l| l.starts_with(&format!("{begin:x}-")) && l.ends_with(path.to_str().unwrap())), "{maps}");
            }
            #[cfg(target_os = "macos")]
            {
                assert_eq!(begin % page_size(), 0, "freed region must have its own page-aligned mapping");
                let lsof = if std::path::Path::new("/usr/sbin/lsof").is_file() { "/usr/sbin/lsof" } else { "lsof" };
                let out = std::process::Command::new(lsof)
                    .args(["-Fn", "-p", &std::process::id().to_string()])
                    .output()
                    .unwrap();
                assert!(out.status.success(), "lsof failed: {}", String::from_utf8_lossy(&out.stderr));
                let files = String::from_utf8_lossy(&out.stdout);
                let canon = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
                assert!(files.lines().any(|l| l.strip_prefix('n').is_some_and(|p| p == path.to_str().unwrap() || p == canon.to_str().unwrap())), "{files}");
            }
            let (size, base, offset) = r.layout();
            let mut object = Obj::ctor(0, [Obj::string("file"), r.root().to_owned()], 25);
            object.set_scalar_field(2, 0, size);
            object.set_scalar_field(2, 8, base);
            object.set_scalar_field(2, 16, offset);
            CompactedMapping::of_object(object.borrow()).free(object.borrow());
        };
        let mut places = vec![leap_sys::mmap::Kept::place().expect("a place")];
        for _ in 0..3 { read_and_free(); }
        places.extend(std::iter::from_fn(leap_sys::mmap::Kept::place));
        assert_eq!(places.len(), leap_sys::mmap::max_mappings() / 2, "a freed region kept a place");
        let kept: Vec<Region> = (0..3).map(|_| { let kept = read(&path, &[]).unwrap(); read_and_free(); kept }).collect();
        for r in &kept { assert_eq!(r.root().field(0).str(), long); }
        assert!(kept.iter().all(|r| r.begin % page_size() != 0), "the kept regions were not copied");
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn written_region_reads_back() {
        let dir = std::env::temp_dir().join(format!("leap-region-write-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("entries.olean");
        let s = Obj::string("entry");
        let big = Obj::<crate::containers::Int>::of_int(num_bigint::BigInt::from(-1) << 100).erase();
        let ext = Obj::external_word(7, 3);
        let arr = Obj::array([s.clone(), big, ext, Obj::scalar(5)].into_iter());
        let root = Obj::ctor(1, [arr, s], 0);
        let entries = compact(root.borrow(), 0x5a5a_0000_0000, &mut |o| Ok(if o.external_word().map(|(k, _)| k) == Some(7) { Obj::string("handle") } else { Obj::scalar(0) })).unwrap();
        // The region at a host-page boundary inside a larger file, as module artifacts hold it.
        let page = page_size();
        let mut file = vec![9u8; page];
        file.extend_from_slice(&entries.bytes);
        std::fs::write(&path, &file).unwrap();
        let content = *blake3::hash(&entries.bytes).as_bytes();
        let r = map_section(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content).unwrap();
        assert_eq!(r.begin, r.map_begin);
        assert!(!holds_mutable_cells(&r));
        let root_rel = encode_ptr(&r, r.root).expect("encoded root");
        assert_eq!(decode_ptr(&r, root_rel), Some(r.root));
        assert_eq!(encode_ptr(&r, bx(5)), Some(bx(5) as usize));
        assert_eq!(decode_ptr(&r, bx(5) as usize), Some(bx(5)));
        let cached = CachedHeader { base: r.base, root_rel };
        // Displaced cached map (while `r` still occupies `r.base`) must relocate and match.
        let displaced = map_section_cached(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content, Some(cached)).unwrap();
        assert_ne!(displaced.begin, displaced.base);
        assert_eq!(displaced.root().field(0).array_get(0).str(), "entry");
        // Copied, without a mapping of its own, it is the same.
        let copy = copy_file_range(&File::open(&path).unwrap(), page, entries.bytes.len()).unwrap();
        let copied = region_of(&path, copy, r.size, r.base, r.root, r.fingerprint, &[]).unwrap();
        assert_ne!(copied.begin, copied.base);
        assert_eq!(copied.root().field(0).array_get(0).str(), "entry");
        assert!(copied.root().is_persistent() && copied.root().field(0).array_get(0).same(copied.root().field(1)));
        crate::obj::unregister_immutable_range(copied.begin, copied.size);
        let root = r.root();
        let a = root.field(0);
        assert_eq!(a.array_size(), 4);
        assert!(a.array_get(0).same(root.field(1)));
        assert_eq!(a.array_get(0).str(), "entry");
        assert_eq!(a.array_get(2).str(), "handle");
        assert_eq!(a.array_get(3).unbox(), 5);
        assert!(a.is_persistent());
        assert_eq!(a.array_get(1).big_number(), Some(num_bigint::BigInt::from(-1) << 100));
        unmap(displaced);
        unmap(r);
        // Un-displaced cached map after freeing `r.base` must map at `base` with exact root.
        let direct = map_section_cached(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content, Some(cached)).unwrap();
        assert_eq!(direct.begin, direct.base);
        assert_eq!(direct.root, r.root);
        assert_eq!(direct.root().field(0).array_get(0).str(), "entry");
        unmap(direct);
        // An offset inside a host page still maps, file-backed, and relocates (8192 is one on larger pages than 4 KiB);
        // one that would misalign the region's words is refused. Both with and without a cached header.
        for offset in [8, 8192, 1, 4, page + 1] {
            let path = dir.join(format!("at-{offset}.olean"));
            let mut file = vec![9u8; offset];
            file.extend_from_slice(&entries.bytes);
            std::fs::write(&path, &file).unwrap();
            for cached in [None, Some(cached)] {
                let r = map_section_cached(&path, &File::open(&path).unwrap(), offset, entries.bytes.len(), &content, cached);
                if offset % 8 != 0 {
                    assert!(matches!(r, Err(Error::Format(_))), "offset {offset}");
                    continue;
                }
                let r = r.unwrap();
                assert_eq!(r.map_begin + offset % page, r.begin);
                assert_eq!(r.begin == r.base, offset % page == 0);
                assert_eq!(r.root().field(0).array_get(0).str(), "entry");
                unmap(r);
            }
        }
        // A file cut short of the region's end is refused before any of it is read.
        let whole = page + entries.bytes.len();
        for len in [whole - 1, page + 64, page, 0] {
            File::options().write(true).open(&path).unwrap().set_len(len as u64).unwrap();
            for cached in [None, Some(cached)] {
                let r = map_section_cached(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content, cached);
                assert!(matches!(&r, Err(Error::Format(e)) if e.contains("without all of")), "{len} of {whole} bytes");
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn compacted_references_publish_and_serialize_new_values() {
        let dir = std::env::temp_dir().join(format!("leap-region-ref-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("ref.olean");
        let cell = Obj::new_cell(Obj::scalar(42));
        Compactor::new(0x5a5a_1000_0000, Vec::new()).save(&path, cell.borrow(), &mut |_| unreachable!(), None).unwrap();
        drop(cell);
        let initial = read(&path, &[]).unwrap();
        assert!(holds_mutable_cells(&initial));
        let mut ref_bytes = std::fs::read(&path).unwrap();
        assert!(prepare_packed_section(&mut ref_bytes, 0x5a5d_0000_0000).unwrap().is_none());
        let updated = dir.join("updated.olean");
        assert!(initial.root().is_shared_cell());
        assert_eq!(initial.root().read_ref_cell(true).borrow().unbox(), 42);
        initial.root().put_shared_ref(Obj::string("replacement"));
        Compactor::new(0x5a5a_2000_0000, Vec::new()).save(&updated, initial.root(), &mut |_| unreachable!(), None).unwrap();
        drop(initial.root().read_ref_cell(true));
        unmap(initial);
        let image = read(&updated, &[]).unwrap();
        assert_eq!(image.root().read_ref_cell(false).borrow().str(), "replacement");
        unmap(image);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn closures_are_written_with_their_functions_names() {
        let dir = std::env::temp_dir().join(format!("leap-region-closure-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("closure.olean");
        let name = Obj::<crate::views::Name>::of_str("Test.addCaptured");
        let closure = Obj::closure_of(7, 3, vec![Obj::string("captured"), Obj::scalar(5)]);
        let refused = Compactor::new(0x5a5a_3000_0000, Vec::new()).save(&path, closure.borrow(), &mut |_| unreachable!(), None);
        assert!(refused.is_err());
        let mut name_of = |f: usize| { assert_eq!(f, 7); name.borrow().erase() };
        // Mapped elsewhere than its base, so that the closure's fields are relocated too.
        unsafe {
            #[cfg(target_os = "linux")]
            let blocker_flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE;
            #[cfg(not(target_os = "linux"))]
            let blocker_flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;
            let blocker = libc::mmap(0x5a5a_4000_0000 as *mut libc::c_void, 1 << 16, libc::PROT_NONE,
                blocker_flags, -1, 0);
            assert_ne!(blocker, libc::MAP_FAILED);
            Compactor::new(blocker as usize, Vec::new()).save(&path, closure.borrow(), &mut |_| unreachable!(), Some(&mut name_of)).unwrap();
            drop(closure);
            let image = read(&path, &[]).unwrap();
            assert_ne!(image.begin, image.base);
            assert_eq!(closures(&image), vec![image.root]);
            let c = image.root().closure().expect("a closure");
            assert_eq!((c.arity(), c.fixed()), (3, 2));
            let fn_name = Ref::from_word(closure_fun(image.root) as u64).downcast::<crate::views::Name>().unwrap();
            assert!(crate::name::eq(fn_name, name.borrow()));
            assert_eq!(c.arg(0).unwrap().str(), "captured");
            assert_eq!(c.arg(1).unwrap().unbox(), 5);
            unmap(image);
            libc::munmap(blocker, 1 << 16);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn packed_sections_and_region_arena_relocate_immutable_regions() {
        let dir = std::env::temp_dir().join(format!("leap-region-pack-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let imm_path = dir.join("imm.olean");
        let pair = Obj::ctor(0, [Obj::string("hello packed"), Obj::string("world")], 0);
        Compactor::new(0x5a5b_1000_0000, Vec::new())
            .save(&imm_path, pair.borrow(), &mut |_| unreachable!(), None).unwrap();
        drop(pair);

        // Test prepare_packed_section + map_pack_readonly + packed_region
        let mut imm_bytes = std::fs::read(&imm_path).unwrap();
        let target_base = 0x5a5c_0000_0000usize;
        let (root_rel, _parts) = prepare_packed_section(&mut imm_bytes, target_base).unwrap().expect("immutable section");
        let pack_file_path = dir.join("single.pack");
        std::fs::write(&pack_file_path, &imm_bytes).unwrap();
        let pack_file = std::fs::File::open(&pack_file_path).unwrap();
        let mapped = map_pack_readonly(&pack_file, target_base, imm_bytes.len()).unwrap();
        assert_eq!(mapped.begin(), target_base);
        assert_eq!(mapped.size(), imm_bytes.len());
        let reg = packed_region(mapped.begin(), imm_bytes.len(), root_rel, &[1u8; 32]).unwrap();
        assert_eq!(reg.root().field(0).str(), "hello packed");
        assert_eq!(reg.root().field(1).str(), "world");
        mapped.release_pages();

        // Test RegionArena append_section
        let mut arena = RegionArena::open(&dir, 0x5a5e_0000_0000, 1 << 24).unwrap();
        let imm_f = std::fs::File::open(&imm_path).unwrap();
        let imm_len = imm_f.metadata().unwrap().len() as usize;
        let a_reg = arena.append_section(&imm_f, 0, imm_len, &[2u8; 32]).unwrap().expect("arena immutable");
        assert_eq!(a_reg.root().field(0).str(), "hello packed");
        assert_eq!(a_reg.root().field(1).str(), "world");

        // Test RegionArena::open_bytes + append_bytes + release_arena_slice
        let mut byte_arena = RegionArena::open_bytes(&dir, 0x5a5f_0000_0000, 1 << 24).unwrap();
        let slice = byte_arena.append_bytes(&imm_f, 0, imm_len).unwrap().expect("arena bytes");
        assert_eq!(slice.len(), imm_len);
        assert_eq!(&slice[..5], b"olean");
        release_arena_slice(slice);

        unsafe {
            crate::obj::unregister_immutable_range(mapped.begin(), imm_bytes.len());
            libc::munmap(mapped.begin() as *mut libc::c_void, imm_bytes.len());
            crate::obj::unregister_immutable_range(0x5a5e_0000_0000, 1 << 24);
            libc::munmap(0x5a5e_0000_0000 as *mut libc::c_void, 1 << 24);
            libc::munmap(0x5a5f_0000_0000 as *mut libc::c_void, 1 << 24);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn hash_exported_entries_is_canonical_across_order_base_and_private_siblings() {
        let mk_name = |parts: &[&str]| -> Obj {
            let mut n = Obj::scalar(0);
            for &p in parts {
                n = Obj::ctor(1, [n, Obj::string(p)], 8);
            }
            n
        };
        let mk_skip_name = || -> Obj {
            let n = mk_name(&["_private", "Lean", "OriginalConstKind"]);
            let n = Obj::ctor(2, [n, Obj::scalar(0)], 8);
            Obj::ctor(1, [n, Obj::string("ext")], 8)
        };
        let mk_pair = |name: Obj, vals: Vec<Obj>| -> Obj {
            Obj::ctor(0, [name, Obj::array(vals.into_iter())], 0)
        };
        let mk_root = |exported: Vec<Obj>, server: Vec<Obj>, private: Vec<Obj>| -> Obj {
            Obj::ctor(0, [Obj::array(exported.into_iter()), Obj::array(server.into_iter()), Obj::array(private.into_iter())], 0)
        };

        let shared_val = Obj::ctor(1, [Obj::string("payload"), Obj::scalar(42)], 0);
        let ext_a = || mk_pair(mk_name(&["Lean", "extA"]), vec![shared_val.clone(), Obj::big_int(num_bigint::BigInt::from(1u128 << 80))]);
        let ext_b = || mk_pair(mk_name(&["Lean", "extB"]), vec![Obj::string("hello")]);
        let ext_skip = || mk_pair(mk_skip_name(), vec![Obj::scalar(99)]);
        let ext_empty = || mk_pair(mk_name(&["Lean", "emptyExt"]), Vec::new());

        let r1 = mk_root(vec![ext_a(), ext_b()], Vec::new(), Vec::new());
        let r2 = mk_root(
            vec![ext_b(), ext_skip(), ext_empty(), ext_a()],
            vec![mk_pair(mk_name(&["Srv", "x"]), vec![shared_val.clone()])],
            vec![mk_pair(mk_name(&["Priv", "y"]), vec![shared_val.clone(), Obj::string("extra")])],
        );
        let r3 = mk_root(vec![ext_a(), mk_pair(mk_name(&["Lean", "extB"]), vec![Obj::string("changed")])], Vec::new(), Vec::new());
        let r_empty = mk_root(vec![ext_skip(), ext_empty()], vec![ext_a()], Vec::new());

        let c1 = compact(r1.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();
        let c2 = compact(r2.borrow(), 0x2222_0000_0000, &mut |_| unreachable!()).unwrap();
        let c3 = compact(r3.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();
        let ce = compact(r_empty.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();

        use Comp::{Num, Str};
        let skip = &[Str("_private"), Str("Lean"), Str("OriginalConstKind"), Num(0), Str("ext")];
        let h1 = hash_exported_entries(&c1.bytes, skip).unwrap().expect("non-empty");
        let h2 = hash_exported_entries(&c2.bytes, skip).unwrap().expect("non-empty");
        let h3 = hash_exported_entries(&c3.bytes, skip).unwrap().expect("non-empty");
        let he = hash_exported_entries(&ce.bytes, skip).unwrap();

        assert_eq!(h1, h2, "hash must ignore base, extension order, skipped/empty extensions, and server/private siblings");
        assert_ne!(h1, h3, "hash must change when an exported entry changes");
        assert_eq!(he, None, "skipped + empty extensions only must yield None");

        // The skipped extension is so by its name's components, not by their text.
        let dotted = |k: usize| {
            let root = mk_root(vec![ext_a(), mk_pair(mk_name(&["_private.Lean.OriginalConstKind.0.ext"]), vec![Obj::scalar(k)])], Vec::new(), Vec::new());
            let c = compact(root.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();
            hash_exported_entries(&c.bytes, skip).unwrap().expect("non-empty")
        };
        assert_ne!(dotted(1), dotted(2));
        // The number in a hidden name `x._@.M._hyg.k` counts, also where a term has a binder: an importer can read it.
        let hidden = |k: usize| {
            let name = Obj::ctor(2, [mk_name(&["x", "_@", "M", "_hyg"]), Obj::scalar(k)], 8);
            let root = mk_root(vec![mk_pair(mk_name(&["Lean", "extA"]), vec![Obj::ctor(6, [name, Obj::scalar(1), Obj::scalar(2)], 0)])], Vec::new(), Vec::new());
            let c = compact(root.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();
            hash_exported_entries(&c.bytes, skip).unwrap().expect("non-empty")
        };
        assert_ne!(hidden(5), hidden(6));
    }

    #[test]
    fn compactor_handles_repeated_scalar_chained_externals_and_shared_map_growth() {
        struct Tag(u8);
        impl crate::containers::ExternalKind for Tag {
            const KIND: usize = 243;
        }
        let dir = std::env::temp_dir().join(format!("leap-region-ext-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        // Repeated scalar external (including max 63-bit small nat whose tagged word is `usize::MAX`)
        // and chained external -> external -> heap value.
        let ext_max = Obj::<crate::containers::External<Tag>>::new(Tag(1)).erase();
        let ext_chain_inner = Obj::<crate::containers::External<Tag>>::new(Tag(2)).erase();
        let ext_chain_outer = Obj::<crate::containers::External<Tag>>::new(Tag(3)).erase();
        let root = Obj::ctor(0, [
            ext_max.clone(),
            ext_max.clone(),
            ext_chain_outer.clone(),
            ext_chain_outer.clone(),
        ], 0);
        let max_small = usize::MAX >> 1;
        let calls = std::cell::RefCell::new([0usize; 4]);
        let p1 = dir.join("p1.olean");
        let p2 = dir.join("p2.olean");
        let mut comp = Compactor::new(0x5a60_0000_0000, Vec::new());
        let mut replace = |r: Ref<'_>| -> Result<Obj, String> {
            let tag = r.external::<Tag>().expect("Tag").get().0;
            calls.borrow_mut()[tag as usize] += 1;
            match tag {
                1 => Ok(Obj::scalar(max_small)),
                2 => Ok(Obj::string("chained-leaf")),
                3 => Ok(ext_chain_inner.clone()),
                _ => Err("unexpected".into()),
            }
        };
        comp.save(&p1, root.borrow(), &mut replace, None).unwrap();
        // Each external must be translated once even when referenced twice in the same part.
        assert_eq!(*calls.borrow(), [0, 1, 1, 1]);
        // Second part referencing the same externals reuses `self.at` without calling `replace` again.
        let root2 = Obj::ctor(0, [ext_max.clone(), ext_chain_outer.clone()], 0);
        comp.save(&p2, root2.borrow(), &mut replace, None).unwrap();
        assert_eq!(*calls.borrow(), [0, 1, 1, 1]);

        let r1 = read(&p1, &[]).unwrap();
        let r2 = read(&p2, &[r1.clone()]).unwrap();
        assert_eq!(r1.root().field(0).unbox(), max_small);
        assert_eq!(r1.root().field(1).unbox(), max_small);
        assert_eq!(r1.root().field(2).str(), "chained-leaf");
        assert!(r1.root().field(2).same(r1.root().field(3)));
        assert_eq!(r2.root().field(0).unbox(), max_small);
        assert!(r2.root().field(1).same(r1.root().field(2)));

        // Dependency region fast path: compact a fresh object referencing `r1` and `r2` via `deps`.
        let p3 = dir.join("p3.olean");
        let dep_holder = Obj::ctor(0, [r1.root().field(2).to_owned(), Obj::string("fresh")], 0);
        Compactor::new(0x5a61_0000_0000, vec![r1.clone(), r2.clone()])
            .save(&p3, dep_holder.borrow(), &mut |_| unreachable!(), None)
            .unwrap();
        drop(dep_holder);
        let r3 = read(&p3, &[r1.clone(), r2.clone()]).unwrap();
        assert!(r3.root().field(0).same(r1.root().field(2)));
        assert_eq!(r3.root().field(1).str(), "fresh");

        // Self-replacing external must fail with a cycle error.
        let ext_cycle = Obj::<crate::containers::External<Tag>>::new(Tag(4)).erase();
        let cyc = Compactor::new(0x5a62_0000_0000, Vec::new())
            .compact(ext_cycle.borrow(), &mut |_| Ok(ext_cycle.clone()), None);
        assert!(cyc.is_err());

        // External (including a chain of externals) replaced by a `Ref` cell whose value points back
        // to the outer external must resolve the cycle to the `Ref` cell's address.
        let ext_ref_outer = Obj::<crate::containers::External<Tag>>::new(Tag(5)).erase();
        let ext_ref_inner = Obj::<crate::containers::External<Tag>>::new(Tag(6)).erase();
        let cyclic_cell = Obj::new_cell(Obj::ctor(0, [ext_ref_outer.clone()], 0));
        let p_ref = dir.join("p_ref.olean");
        Compactor::new(0x5a64_0000_0000, Vec::new())
            .save(
                &p_ref,
                ext_ref_outer.borrow(),
                &mut |r| match r.external::<Tag>().expect("Tag").get().0 {
                    5 => Ok(ext_ref_inner.clone()),
                    6 => Ok(cyclic_cell.clone()),
                    _ => Err("unexpected".into()),
                },
                None,
            )
            .unwrap();
        // Break the cycle in the local `Ref` cell before dropping it.
        cyclic_cell.borrow().set_cell(Obj::scalar(0));
        drop(cyclic_cell);
        let r_ref = read(&p_ref, &[]).unwrap();
        assert!(r_ref.root().is_shared_cell());
        let val = r_ref.root().read_ref_cell(false);
        assert!(val.borrow().field(0).same(r_ref.root()));
        drop(val);
        unmap(r_ref);

        // SharedMap growth (> 2048 unique objects) and max-sharing deduplication of identical fresh objects.
        let mut elems = Vec::with_capacity(5000);
        for i in 0..2500usize {
            let s = format!("item-{i}");
            elems.push(Obj::ctor(0, [Obj::string(&s), Obj::scalar(i)], 0));
            elems.push(Obj::ctor(0, [Obj::string(&s), Obj::scalar(i)], 0));
        }
        let arr = Obj::array_of(elems.into_iter());
        let p4 = dir.join("p4.olean");
        Compactor::new(0x5a63_0000_0000, Vec::new())
            .save(&p4, arr.borrow().erase(), &mut |_| unreachable!(), None)
            .unwrap();
        let r4 = read(&p4, &[]).unwrap();
        let out_arr = r4.root();
        assert_eq!(out_arr.array_size(), 5000);
        for i in 0..2500usize {
            let a = out_arr.array_get(2 * i);
            let b = out_arr.array_get(2 * i + 1);
            assert!(a.same(b), "duplicate pair {i} should be max-shared");
            assert_eq!(a.field(1).unbox(), i);
        }

        unmap(r4);
        unmap(r3);
        unmap(r2);
        unmap(r1);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn kept_segmented_separates_immutable_data_from_mutable_refs() {
        let dir = std::env::temp_dir().join(format!("leap-kept-seg-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let dep_val = Obj::ctor(0, [Obj::string("from-dep"), Obj::scalar(11)], 0);
        let dep_path = dir.join("dep.olean");
        Compactor::new(0x5a70_0000_0000, Vec::new())
            .save(&dep_path, dep_val.borrow(), &mut |_| unreachable!(), None)
            .unwrap();
        let dep = read(&dep_path, &[]).unwrap();

        let cell_a = Obj::new_cell(dep.root().to_owned());
        let cell_b = Obj::new_cell(cell_a.clone());
        let clo = Obj::closure_of(7, 3, vec![cell_a.clone(), Obj::string("captured")]);
        // Include a boxed scalar whose bit pattern falls inside `[REF_PLACEHOLDER_BASE, +refs_len)`
        // to ensure cell fixups are recorded at emission sites rather than guessed by value range.
        let tricky_scalar = Obj::scalar(REF_PLACEHOLDER_BASE >> 1);
        let pair = Obj::ctor(1, [Obj::string("immutable-data"), cell_b.clone(), clo.clone(), tricky_scalar.clone()], 0);
        let root = Obj::array_of([pair, cell_a.clone(), cell_b.clone()].into_iter());

        // Rejecting a pre-existing cell address must fail closed.
        let bad_addr = cell_a.borrow().addr();
        assert!(compact_kept(root.borrow().erase(), 0x5a71_0000_0000, vec![dep], &mut |f| f < 10, &mut |a| a == bad_addr).is_err());
        // Rejecting a closure function ID >= imported must fail closed.
        assert!(compact_kept(root.borrow().erase(), 0x5a71_0000_0000, vec![dep], &mut |f| f < 5, &mut |_| false).is_err());

        let bytes = compact_kept(root.borrow().erase(), 0x5a71_0000_0000, vec![dep], &mut |f| f < 10, &mut |_| false).unwrap();
        let kept_path = dir.join("kept.bin");
        std::fs::write(&kept_path, &bytes).unwrap();
        let file = File::open(&kept_path).unwrap();
        let mapped = map_kept(&file).unwrap().expect("mapped kept image");

        let mut imm = crate::obj::SpanLookup::new();
        let out_root = mapped.root.root();
        assert!(imm.is_immutable(out_root.addr()), "data segment must be registered immutable");
        let out_pair = out_root.array_get(0);
        let out_cell_a = out_root.array_get(1);
        let out_cell_b = out_root.array_get(2);
        assert!(imm.is_immutable(out_pair.addr()));
        assert!(!imm.is_immutable(out_cell_a.addr()), "mutable IO.Ref cell must NOT be in IMMUTABLE_RANGES");
        assert!(!imm.is_immutable(out_cell_b.addr()), "mutable IO.Ref cell must NOT be in IMMUTABLE_RANGES");
        assert!(out_cell_a.addr() >= mapped.cells_begin && out_cell_a.addr() < mapped.cells_begin + mapped.cells_len);
        assert!(out_cell_b.addr() >= mapped.cells_begin && out_cell_b.addr() < mapped.cells_begin + mapped.cells_len);
        assert!(out_cell_a.is_shared_cell());
        assert!(out_cell_b.is_shared_cell());
        assert!(out_pair.field(3).is_scalar());
        assert_eq!(out_pair.field(3).unbox(), REF_PLACEHOLDER_BASE >> 1);

        // Pointer into `dep` stays pointing into `dep`.
        let a_val = out_cell_a.read_ref_cell(false);
        assert_eq!(a_val.borrow().addr(), dep.root().addr());
        // Chained cell pointer resolves into the cells segment.
        let b_val = out_cell_b.read_ref_cell(false);
        assert!(b_val.borrow().same(out_cell_a));
        // Closure keeps function id 7 and captured cell pointer.
        let out_clo = out_pair.field(2);
        let (fid, arity, fixed) = out_clo.closure_info().expect("closure");
        assert_eq!((fid, arity, fixed), (7, 3, 2));
        let captures = out_clo.children_slice();
        assert!(captures[0].same(out_cell_a));
        assert_eq!(captures[1].str(), "captured");

        // Mutating an IO.Ref in the cells segment succeeds cleanly without touching PROT_READ data pages.
        let prev = out_cell_a.swap_shared_ref(Obj::string("mutated"));
        assert_eq!(prev.borrow().addr(), dep.root().addr());
        assert_eq!(out_cell_a.read_ref_cell(false).borrow().str(), "mutated");

        // Restore original immutable pointer before unmapping so no heap object leaks.
        drop(out_cell_a.swap_shared_ref(Obj::scalar(0)));
        drop((a_val, b_val, prev, root, clo, cell_b, cell_a, tricky_scalar));
        // Dropping `mapped` unmaps both segments and unregisters `IMMUTABLE_RANGES` so the same base can be mapped again.
        drop(mapped);
        let mapped2 = map_kept(&file).unwrap().expect("second map at same base after drop");
        assert_eq!(mapped2.root.root().array_get(0).field(3).unbox(), REF_PLACEHOLDER_BASE >> 1);
        drop(mapped2);

        // Corrupting `root_ptr` in the header to another in-range 8-byte offset must fail checksum verification.
        let mut bad_header = bytes.clone();
        let orig_root = usize::from_le_bytes(bad_header[40..48].try_into().unwrap());
        let shifted = if orig_root + 8 < 0x5a71_0000_0000 + usize::from_le_bytes(bad_header[16..24].try_into().unwrap()) {
            orig_root + 8
        } else {
            orig_root - 8
        };
        bad_header[40..48].copy_from_slice(&shifted.to_le_bytes());
        let bad_path = dir.join("kept-bad-hdr.bin");
        std::fs::write(&bad_path, &bad_header).unwrap();
        let bad_file = File::open(&bad_path).unwrap();
        assert!(map_kept(&bad_file).unwrap().is_none(), "corrupted header root_ptr must be rejected");

        unmap(dep);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
