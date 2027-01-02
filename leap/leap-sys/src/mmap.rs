//! Reserved memory mappings, copy-on-write snapshot arrays, two-segment slabs, and immutable file mappings.
use std::cell::Cell;
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;
use std::path::Path;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

/// The available memory from which mapped files are read ahead: less may not hold what a build uses together with the
/// pages read around it, and pages pushed out before their use are read again.
const READ_AHEAD_MEMORY: u64 = 4 << 30;

/// Whether the system reads ahead around the faults in mapped files whose readers touch pages scattered over them:
/// with enough memory available when the process first maps one, so that a build whose files are not in memory waits for
/// the disk far less often. With less, or where the system does not tell, only the pages touched are read.
pub fn reads_ahead() -> bool {
    // Atomic cache (0 = unset, 1 = false, 2 = true) avoids `OnceLock` (`queue::Once` on macOS)
    // parking a pre-fork thread if parallel workers race on the first call.
    static READS_AHEAD: AtomicU8 = AtomicU8::new(0);
    match READS_AHEAD.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            let v = reads_ahead_with(crate::memory::try_available_memory());
            READS_AHEAD.store(if v { 2 } else { 1 }, Ordering::Relaxed);
            v
        }
    }
}

fn reads_ahead_with(available: Option<u64>) -> bool {
    available.is_some_and(|available| available >= READ_AHEAD_MEMORY)
}

/// The advice for a mapped file whose readers touch pages scattered over it (see [`reads_ahead`]).
pub fn scattered_reads() -> memmap2::Advice {
    if reads_ahead() { memmap2::Advice::Normal } else { memmap2::Advice::Random }
}

/// Linux's default limit on the mappings of a process, which holds where the system does not tell.
const DEFAULT_MAPPINGS: usize = 65530;

/// How many mappings a process may have (`vm.max_map_count`).
pub fn max_mappings() -> usize {
    static MAX: AtomicUsize = AtomicUsize::new(0);
    let cached = MAX.load(Ordering::Relaxed);
    if cached != 0 {
        return cached;
    }
    let v = std::fs::read_to_string("/proc/sys/vm/max_map_count")
        .ok()
        .and_then(|n| n.trim().parse().ok())
        .filter(|&n| n != 0)
        .unwrap_or(DEFAULT_MAPPINGS);
    MAX.store(v, Ordering::Relaxed);
    v
}

/// The mappings of this process now, where the system tells.
pub fn mappings() -> Option<usize> {
    std::fs::read_to_string("/proc/self/maps").ok().map(|maps| maps.lines().count())
}

/// The mappings of parts of files that this process keeps ([`Kept`]), those it inherited from its parent included.
static KEPT: AtomicUsize = AtomicUsize::new(0);

/// A place for one more mapping of a part of a file that a process keeps while it runs, one per module and section. They
/// take up to half of what a process may have ([`max_mappings`]): the rest is for its memory, its threads and its libraries,
/// whose mappings no one here counts. Without a place, the part is copied ([`copy_kept`]).
pub struct Kept(());

impl Kept {
    pub fn place() -> Option<Kept> {
        Self::place_of(max_mappings() / 2)
    }

    fn place_of(most: usize) -> Option<Kept> {
        KEPT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| (n < most).then_some(n + 1)).ok().map(|_| Kept(()))
    }
}

impl Drop for Kept {
    fn drop(&mut self) { KEPT.fetch_sub(1, Ordering::Relaxed); }
}

/// Copy the `len` bytes at `offset` of `file` into memory that this process keeps while it runs, at a multiple of 64 bytes that
/// does not start a page: a region at the address its file asks for, which starts one, is therefore a mapping of the file, whose
/// pages can be released and read again. The copies share blocks of memory, so that any number of them takes few mappings.
pub fn copy_kept(file: &File, offset: usize, len: usize) -> io::Result<&'static mut [u8]> {
    use std::os::unix::fs::FileExt;
    const BLOCK: usize = 8 << 20;
    const ALIGN: usize = 64;
    static REST: Mutex<&'static mut [u8]> = Mutex::new(&mut []);
    let mut rest = REST.lock().unwrap_or_else(|e| e.into_inner());
    let skipped = |rest: &[u8]| {
        let aligned = rest.as_ptr().align_offset(ALIGN);
        aligned + if (rest.as_ptr().addr() + aligned).is_multiple_of(4096) { ALIGN } else { 0 }
    };
    if rest.len() < skipped(&rest).saturating_add(len) {
        let size = BLOCK.max(len + 2 * ALIGN);
        // Asked for first, so that a machine without the memory gives an error.
        let mut block: Vec<u8> = Vec::new();
        block.try_reserve_exact(size).map_err(|_| io::Error::from_raw_os_error(libc::ENOMEM))?;
        block.resize(size, 0);
        *rest = block.leak();
    }
    let block = std::mem::take(&mut *rest);
    let (_, block) = block.split_at_mut(skipped(block));
    let (copy, left) = block.split_at_mut(len);
    *rest = left;
    drop(rest);
    file.read_exact_at(copy, offset as u64)?;
    Ok(copy)
}

/// Whether `e` says that the process or the system has no more of something (memory or mappings, open files), which says nothing
/// of the file it was about.
pub fn is_limit(e: &io::Error) -> bool {
    matches!(e.raw_os_error(), Some(libc::ENOMEM | libc::EMFILE | libc::ENFILE))
}

/// How the program ends at a limit ([`end_at_limit`]), and an open file that it gives up then.
static AT_LIMIT: OnceLock<(fn(String) -> !, Mutex<Option<File>>)> = OnceLock::new();

/// End this program with `end` at a limit that [`unless_limit`] meets, given what to tell the user. It can then open one file at a
/// time, also when the limit is on open files.
pub fn end_at_limit(end: fn(String) -> !) {
    let _ = AT_LIMIT.set((end, Mutex::new(File::open("/dev/null").ok())));
}

/// The error `e` of opening or mapping a file, or of reserving memory, unless it is a limit ([`is_limit`]) and the program ends at
/// those ([`end_at_limit`]): it would fare no better with another file.
pub fn unless_limit(e: io::Error) -> io::Error {
    if is_limit(&e) && let Some((end, spare)) = AT_LIMIT.get() {
        let advice = limit_advice(&e);
        drop(spare.lock().unwrap_or_else(|e| e.into_inner()).take());
        end(format!("{e}: {advice}"))
    }
    e
}

/// What to do about the error `e`, a limit ([`is_limit`]).
pub fn limit_advice(e: &io::Error) -> String {
    match e.raw_os_error() {
        Some(libc::EMFILE) => "this process has as many files open as it may: allow more with `ulimit -n`".into(),
        Some(libc::ENFILE) => "the system has as many files open as it may (`fs.file-max`)".into(),
        _ => match mappings() {
            Some(n) if n >= max_mappings() / 10 * 9 => format!(
                "this process has {n} memory mappings, and the system allows {}: allow more with `sudo sysctl vm.max_map_count={}`",
                max_mappings(), max_mappings().saturating_mul(4)),
            _ => "the system has no memory left for it: free some, or build with fewer modules at a time (`-j`)".into(),
        },
    }
}

/// The default capacity of a [`MapVec`].
pub const MAPVEC_CAP: usize = 1 << 30;

struct MapAllocation<T: Copy> {
    ptr: *mut T,
    bytes: usize,
    file: Option<memmap2::Mmap>,
}

// SAFETY: owning a reservation confers no access. An array or slab writes its own cells,
// and a published prefix or read-only file mapping only borrows immutable initialized cells.
unsafe impl<T: Copy + Send> Send for MapAllocation<T> {}
unsafe impl<T: Copy + Sync> Sync for MapAllocation<T> {}

impl<T: Copy> Drop for MapAllocation<T> {
    fn drop(&mut self) {
        if self.bytes > 0 {
            // SAFETY: `self.ptr` was allocated by `libc::mmap` with length `self.bytes` and is uniquely owned here.
            unsafe {
                libc::munmap(self.ptr.cast(), self.bytes);
            }
        }
    }
}

impl<T: Copy> MapAllocation<T> {
    fn reserve(cap: usize) -> Arc<Self> {
        Self::try_reserve(cap).unwrap_or_else(|e| panic!("reserving a mapped array: {}", unless_limit(e)))
    }

    fn try_reserve(cap: usize) -> io::Result<Arc<Self>> {
        assert!(align_of::<T>() <= page_size(), "mapped elements must fit the OS page alignment");
        let bytes = cap.checked_mul(size_of::<T>()).expect("mapped array size");
        #[cfg(target_os = "linux")]
        let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE;
        #[cfg(not(target_os = "linux"))]
        let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;
        // SAFETY: an anonymous private mapping, owned by the allocation; pages are committed when written.
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                bytes,
                libc::PROT_READ | libc::PROT_WRITE,
                flags,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED { return Err(io::Error::last_os_error()); }
        Ok(Arc::new(Self { ptr: p.cast(), bytes, file: None }))
    }

    fn map_file(&self, file: &File, cap: usize) -> io::Result<usize>
    where
        T: bytemuck::Pod,
    {
        let bytes = file.metadata().expect("snapshot file").len() as usize;
        assert!(bytes % size_of::<T>() == 0 && bytes / size_of::<T>() <= cap, "bad mapped array length");
        if bytes > 0 {
            // SAFETY: replaces the start of the reservation by a private copy-on-write mapping of the file, which
            // is only ever replaced atomically, never modified in place.
            let p = unsafe {
                libc::mmap(
                    self.ptr as *mut libc::c_void,
                    bytes,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_FIXED,
                    file.as_raw_fd(),
                    0,
                )
            };
            if p == libc::MAP_FAILED { return Err(io::Error::last_os_error()); }
            assert!(p == self.ptr as *mut libc::c_void, "mapping a snapshot array");
        }
        Ok(bytes / size_of::<T>())
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        // SAFETY: callers only request initialized prefixes within `self`'s reservation or mapped file.
        unsafe { std::slice::from_raw_parts(self.ptr.add(start), len) }
    }

    /// Return whole pages in `[min_byte, end_byte)` of this private mapping to the OS; returns the OS page size.
    fn release_pages(&self, min_byte: usize, end_byte: usize) -> usize {
        let page = page_size();
        let begin = min_byte.div_ceil(page) * page;
        let end = end_byte / page * page;
        if begin < end {
            assert!(end <= self.bytes, "release beyond mapped array");
            #[cfg(target_os = "macos")]
            let advice = libc::MADV_FREE_REUSABLE;
            #[cfg(not(target_os = "macos"))]
            let advice = libc::MADV_DONTNEED;
            // SAFETY: only whole pages within the unused range are released. A partial page at either
            // end may also contain live elements of the local prefix or the adjacent persistent segment.
            let result = unsafe { libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, advice) };
            assert_eq!(result, 0, "release unused term pages: {}", io::Error::last_os_error());
        }
        page
    }
}

/// Marks that this process and the copies forked from it share: each can be taken once, by one of them.
pub struct SharedMarks { marks: *const std::sync::atomic::AtomicU8, bytes: usize }

impl SharedMarks {
    /// `count` marks that nobody has taken.
    pub fn new(count: usize) -> Self {
        let bytes = count.max(1);
        // SAFETY: a new anonymous mapping, owned by the value. Its pages read as zero.
        let p = unsafe { libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED | libc::MAP_ANONYMOUS, -1, 0) };
        assert!(p != libc::MAP_FAILED, "marks shared with copies: {}", io::Error::last_os_error());
        Self { marks: p.cast(), bytes }
    }

    fn all(&self) -> &[std::sync::atomic::AtomicU8] {
        // SAFETY: the mapping holds `bytes` initialized bytes until the value is dropped, and every process uses them as atomics.
        unsafe { std::slice::from_raw_parts(self.marks, self.bytes) }
    }

    /// Take mark `i`: whether nobody had.
    pub fn take(&self, i: usize) -> bool { self.all()[i].swap(1, std::sync::atomic::Ordering::AcqRel) == 0 }

    pub fn taken(&self, i: usize) -> bool { self.all()[i].load(std::sync::atomic::Ordering::Acquire) != 0 }
}

impl Drop for SharedMarks {
    fn drop(&mut self) {
        // SAFETY: the mapping that `new` made, which nothing refers to any more.
        unsafe { libc::munmap(self.marks.cast_mut().cast(), self.bytes); }
    }
}

/// The host's page size, which `mmap`'s file offsets and `madvise`'s addresses are multiples of. x86-64 has 4 KiB pages;
/// an AArch64 kernel is built with 4, 16 or 64 KiB ones and says which in the auxiliary vector (`AT_PAGESZ`).
#[inline]
pub fn page_size() -> usize {
    if cfg!(target_arch = "x86_64") { return 4096; }
    if cfg!(all(target_arch = "aarch64", target_os = "macos")) { return 16384; }
    static PAGE: AtomicUsize = AtomicUsize::new(0);
    let cached = PAGE.load(Ordering::Relaxed);
    if cached != 0 {
        return cached;
    }
    let page = aux_page_size();
    PAGE.store(page, Ordering::Relaxed);
    page
}

// The kernel worker cannot open /proc/self/auxv after disabling dumpability.
// libc has the auxiliary vector in memory from process startup.
#[cfg(target_os = "linux")]
fn aux_page_size() -> usize {
    // SAFETY: AT_PAGESZ requests an integer value and takes no pointers.
    let page = unsafe { libc::getauxval(libc::AT_PAGESZ) } as usize;
    assert!(page >= 4096 && page.is_power_of_two(), "the page size in the auxiliary vector");
    page
}

#[cfg(not(target_os = "linux"))]
fn aux_page_size() -> usize {
    // SAFETY: `sysconf(_SC_PAGESIZE)` requests an integer value and takes no pointers.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    assert!(page >= 4096 && page.is_power_of_two(), "the host page size");
    page
}

fn map_read_only(file: &File, options: &memmap2::MmapOptions) -> io::Result<memmap2::Mmap> {
    // SAFETY: callers only pass immutable files replaced atomically by rename, never mutated in place.
    unsafe { options.map(file) }
}

/// Map an immutable file read-only: callers only pass files written atomically by rename and never mutated in place. A limit
/// ends the program ([`unless_limit`]).
pub fn map_immutable(file: &File) -> io::Result<memmap2::Mmap> {
    try_map_immutable(file).map_err(unless_limit)
}

/// [`map_immutable`], for a caller that deals with a limit itself.
pub fn try_map_immutable(file: &File) -> io::Result<memmap2::Mmap> {
    map_read_only(file, &memmap2::MmapOptions::new())
}

/// Map a byte range of an immutable file read-only from the host page it starts in, returning `(mmap, prefix)` where
/// `&mmap[prefix..prefix + len]` is the requested slice. A limit ends the program ([`unless_limit`]).
pub fn map_immutable_range(file: &File, offset: usize, len: usize) -> io::Result<(memmap2::Mmap, usize)> {
    try_map_immutable_range(file, offset, len).map_err(unless_limit)
}

/// [`map_immutable_range`], for a caller that deals with a limit itself.
pub fn try_map_immutable_range(file: &File, offset: usize, len: usize) -> io::Result<(memmap2::Mmap, usize)> {
    let prefix = offset % page_size();
    let aligned = offset - prefix;
    let mmap = map_read_only(file, memmap2::MmapOptions::new().offset(aligned as u64).len(prefix + len))?;
    Ok((mmap, prefix))
}

/// Which pages of the file mapping `map` are in the page cache (`mincore`): the OS page size and one flag per page of
/// it. Nothing of the mapping is read, so the file may change meanwhile.
pub fn resident_pages(map: &memmap2::Mmap) -> io::Result<(usize, Vec<bool>)> {
    let mut flags = Vec::new();
    // SAFETY: `sysconf` queries the OS page size. `map` is a live mapping of `map.len()` bytes, checked to start on a
    // page boundary, and `flags` holds one byte for each page it spans, as `mincore` writes; it writes nothing else.
    let (page, rc) = unsafe {
        let page = libc::sysconf(libc::_SC_PAGESIZE);
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        if !(map.as_ptr() as usize).is_multiple_of(page) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "mapping not page-aligned"));
        }
        flags.resize(map.len().div_ceil(page), 0u8);
        (page, libc::mincore(map.as_ptr().cast_mut().cast(), map.len(), flags.as_mut_ptr().cast()))
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok((page, flags.into_iter().map(|f| f & 1 != 0).collect()))
}

/// Release clean pages of an immutable read-only file mapping back to the OS (`MADV_DONTNEED`),
/// dropping them from this process's page tables while keeping the pages in the kernel page cache.
pub fn release_mmap_pages(image: &memmap2::Mmap) -> io::Result<()> {
    // SAFETY: callers only pass read-only mappings of immutable files (written atomically by rename,
    // never mutated in place), so `MADV_DONTNEED` only unmaps clean file-backed PTEs and subsequent
    // reads fault the identical immutable bytes back from the page cache.
    unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }
}

/// A read-only published prefix of a [`MapVec`] or read-only file mapping.
#[derive(Clone)]
pub struct MapPrefix<T: Copy> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy> MapPrefix<T> {
    pub fn from_static(xs: &'static [T]) -> Self {
        let mapping = Arc::new(MapAllocation { ptr: xs.as_ptr().cast_mut(), bytes: 0, file: None });
        Self { mapping, len: xs.len() }
    }

    pub fn from_mmap(image: memmap2::Mmap, prefix: Option<usize>) -> Self
    where
        T: bytemuck::Pod,
    {
        let slice = bytemuck::cast_slice::<u8, T>(&image[..]);
        let len = prefix.unwrap_or(slice.len());
        assert!(len <= slice.len(), "snapshot slice prefix {len} exceeds {}", slice.len());
        let ptr = slice.as_ptr().cast_mut();
        let mapping = Arc::new(MapAllocation { ptr, bytes: 0, file: Some(image) });
        Self { mapping, len }
    }

    pub fn release_file_pages(&mut self) -> io::Result<()> {
        if let Some(mapping) = Arc::get_mut(&mut self.mapping)
            && let Some(image) = &mapping.file
        {
            release_mmap_pages(image)?;
        }
        Ok(())
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(0, self.len)
    }
}

/// A growable array of plain values in one reserved mapping, starting with a snapshot file's values mapped
/// copy-on-write: the file is not copied, and appending never moves the values.
pub struct MapVec<T: Copy, const CAP: usize = MAPVEC_CAP> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: Cell<usize>,
    /// High-water mark of elements published via [`Self::publish_prefix`]: cells below this index stay immutable.
    published: Cell<usize>,
}

impl<T: Copy, const CAP: usize> MapVec<T, CAP> {
    /// The values of the file at `path`, then room for more.
    pub fn of_file(path: &Path) -> Self
    where
        T: bytemuck::Pod,
    {
        let file = File::open(path).unwrap_or_else(|e| panic!("{}: {}", path.display(), unless_limit(e)));
        Self::from_file(&file)
    }

    /// Fallibly map `path`, returning `None` if the file cannot be opened or mapped or its byte length is invalid.
    pub fn try_of_file(path: &Path) -> Option<Self>
    where
        T: bytemuck::Pod,
    {
        let file = File::open(path).ok()?;
        let bytes = usize::try_from(file.metadata().ok()?.len()).ok()?;
        if size_of::<T>() == 0 || bytes % size_of::<T>() != 0 || bytes / size_of::<T>() > CAP {
            return None;
        }
        Self::try_from_file(&file).ok()
    }

    pub fn from_file(file: &File) -> Self
    where
        T: bytemuck::Pod,
    {
        Self::try_from_file(file).unwrap_or_else(|e| panic!("mapping a snapshot array: {}", unless_limit(e)))
    }

    fn try_from_file(file: &File) -> io::Result<Self>
    where
        T: bytemuck::Pod,
    {
        let mapping = MapAllocation::try_reserve(CAP)?;
        let ptr = mapping.ptr;
        let len = mapping.map_file(file, CAP)?;
        Ok(Self { mapping, ptr, len: Cell::new(len), published: Cell::new(0) })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len.get()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len.get() == 0
    }

    #[inline]
    pub fn push(&mut self, x: T) {
        self.push_shared(x);
    }

    #[inline(always)]
    fn write_at(&self, start: usize, xs: &[T]) {
        // SAFETY: every caller verifies `start..start + xs.len()` lies within `0..CAP` and does not alias live borrows.
        unsafe { std::ptr::copy_nonoverlapping(xs.as_ptr(), self.ptr.add(start), xs.len()) };
    }

    /// Append `x` through a shared reference. Sound because the backing mmap reservation never moves
    /// and appending only writes past the previous length without invalidating existing slices.
    #[inline]
    pub fn push_shared(&self, x: T) {
        self.extend_from_slice_shared(std::slice::from_ref(&x));
    }

    pub fn extend_from_slice(&mut self, xs: &[T]) {
        self.extend_from_slice_shared(xs);
    }

    pub fn extend_from_slice_shared(&self, xs: &[T]) {
        let len = self.len.get();
        let next = len.checked_add(xs.len()).expect("mapped array length overflow");
        assert!(next <= CAP, "mapped array exceeds its capacity of {CAP}");
        self.write_at(len, xs);
        self.len.set(next);
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: `0..self.len.get()` has been initialized and is never moved.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len.get()) }
    }

    /// Keep a prefix initialized and immutable for the lifetime of the returned view.
    pub fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert!(len <= self.len.get());
        self.published.set(self.published.get().max(len));
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub fn truncate(&mut self, len: usize) {
        assert!(len >= self.published.get() && len <= self.len.get(), "truncating past published prefix or length");
        self.len.set(len);
    }

    /// Replace the `i`-th value (a mapped file's page is copied on the first write).
    pub fn set(&mut self, i: usize, x: T) {
        assert!(i >= self.published.get() && i < self.len.get(), "setting published or past the end");
        self.write_at(i, std::slice::from_ref(&x));
    }
}

impl<T: Copy, const CAP: usize> Default for MapVec<T, CAP> {
    fn default() -> Self {
        let mapping = MapAllocation::reserve(CAP);
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: Cell::new(0), published: Cell::new(0) }
    }
}

impl<T: Copy, const CAP: usize> std::ops::Index<usize> for MapVec<T, CAP> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        &self.as_slice()[i]
    }
}

/// A two-segment reserved mapping: a local segment at `0..LOCAL_CAP` that can be truncated and
/// reclaimed, and an append-only persistent segment starting at `LOCAL_CAP`, so one index space
/// covers both.
pub struct Slab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: usize,
    plen: Cell<usize>,
    published: Cell<usize>,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
}

/// A read-only prefix of the entries persisted at the time it was taken.
#[derive(Clone)]
pub struct PersistedSlab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy, const LOCAL_CAP: usize> PersistedSlab<T, LOCAL_CAP> {
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(LOCAL_CAP, self.len)
    }
}

impl<T: Copy, const LOCAL_CAP: usize> Slab<T, LOCAL_CAP> {
    pub fn new(persistent_capacity: usize) -> Self {
        let cap = LOCAL_CAP.checked_add(persistent_capacity).expect("slab capacity overflow");
        let mapping = MapAllocation::reserve(cap);
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: 0, plen: Cell::new(0), published: Cell::new(0), persistent_capacity, truncated: 0 }
    }

    /// Start a new independent pair of segments. A published prefix can
    /// outlive the writer, in which case its reservation stays with it.
    pub fn recycle(mut self, persistent_capacity: usize) -> Self {
        let cap = LOCAL_CAP.checked_add(persistent_capacity).expect("slab capacity overflow");
        if self.published.get() != 0 || Arc::get_mut(&mut self.mapping).is_none()
            || cap > self.mapping.bytes / size_of::<T>()
        {
            return Self::new(persistent_capacity);
        }
        self.truncate(0);
        let persisted = self.plen.replace(0);
        let size = size_of::<T>();
        if self.truncated * size > 1 << 20 {
            self.release_unused();
        }
        if persisted * size > 1 << 20 {
            self.mapping.release_pages(LOCAL_CAP * size + (1 << 20), (LOCAL_CAP + persisted) * size);
        }
        self.persistent_capacity = persistent_capacity;
        self
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        // SAFETY: callers only index initialized elements in the local or persistent segment.
        unsafe { std::slice::from_raw_parts(self.ptr.add(start), len) }
    }

    #[inline(always)]
    fn write_one(&self, idx: usize, x: T) {
        // SAFETY: callers only write to an uninitialized slot strictly past live elements within capacity.
        unsafe { self.ptr.add(idx).write(x) };
    }

    #[inline(always)]
    pub fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen.get()));
        &self.slice(i, 1)[0]
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn plen(&self) -> usize {
        self.plen.get()
    }

    #[inline(always)]
    pub fn persistent_capacity(&self) -> usize {
        self.persistent_capacity
    }

    #[inline(always)]
    pub fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        self.write_one(self.len, x);
        self.len += 1;
    }

    /// Publish the part of the local segment kept across declarations.
    /// No later rewind can make these slots writable again.
    pub fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert!(len <= self.len);
        self.published.set(self.published.get().max(len));
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub fn truncate(&mut self, n: usize) {
        assert!(n >= self.published.get(), "truncating a published slab prefix");
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
    }

    pub fn release_unused(&mut self) -> usize {
        let size = size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let min_byte = (self.len * size).max(1 << 20);
        let end_byte = self.truncated * size;
        let page = self.mapping.release_pages(min_byte, end_byte);
        self.truncated = self.len;
        page
    }

    #[inline(always)]
    pub fn local(&self) -> &[T] {
        self.slice(0, self.len)
    }

    #[inline(always)]
    pub fn persisted(&self) -> &[T] {
        self.slice(LOCAL_CAP, self.plen.get())
    }

    pub fn persisted_prefix(&self) -> PersistedSlab<T, LOCAL_CAP> {
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen.get() }
    }

    pub fn persist(&mut self, x: T) {
        self.persist_shared(x);
    }

    /// Append `x` to the persistent segment through `&self`. Sound because the slab is a fixed
    /// mmap reservation and writes occur strictly past `LOCAL_CAP + plen`.
    #[inline(always)]
    pub fn persist_shared(&self, x: T) {
        let plen = self.plen.get();
        debug_assert!(plen < self.persistent_capacity);
        self.write_one(LOCAL_CAP + plen, x);
        self.plen.set(plen + 1);
    }
}

/// An append-only UTF-8 string table backed by [`MapVec`] byte and end-offset arrays.
#[derive(Default)]
pub struct StrTable {
    bytes: MapVec<u8>,
    ends: MapVec<u32>,
}

/// A read-only published snapshot of a [`StrTable`].
#[derive(Clone)]
pub struct PublishedStrTable {
    bytes: MapPrefix<u8>,
    ends: MapPrefix<u32>,
}

fn try_validate_str_table(bytes: &[u8], ends: &[u32]) -> bool {
    let mut prev = 0usize;
    for &end in ends {
        let end = end as usize;
        if end < prev || end > bytes.len() {
            return false;
        }
        prev = end;
    }
    if prev != bytes.len() {
        return false;
    }
    let Ok(text) = std::str::from_utf8(bytes) else {
        return false;
    };
    for &end in ends {
        if !text.is_char_boundary(end as usize) {
            return false;
        }
    }
    true
}

fn validate_str_table(bytes: &[u8], ends: &[u32]) {
    let mut prev = 0usize;
    for &end in ends {
        let end = end as usize;
        assert!(end >= prev && end <= bytes.len(), "bad string table offsets: {prev}..{end} in {}", bytes.len());
        prev = end;
    }
    let used = &bytes[..prev];
    let text = std::str::from_utf8(used).expect("non-UTF-8 string table entry");
    for &end in ends {
        assert!(text.is_char_boundary(end as usize), "non-UTF-8 string table entry");
    }
}

#[inline(always)]
fn unchecked_entry<'a>(bytes: &'a [u8], ends: &[u32], id: u32) -> &'a str {
    let start = if id == 0 { 0 } else { ends[id as usize - 1] };
    let range = start as usize..ends[id as usize] as usize;
    // SAFETY: every entry in `StrTable` / `PublishedStrTable` is either pushed from `&str` or validated by
    // `validate_str_table` on load.
    unsafe { std::str::from_utf8_unchecked(&bytes[range]) }
}

impl StrTable {
    /// Load a string table from `bytes_path` and `ends_path`, validating UTF-8 and offset monotonicity once.
    pub fn of_files(bytes_path: &Path, ends_path: &Path) -> Self {
        let bytes = MapVec::of_file(bytes_path);
        let ends = MapVec::of_file(ends_path);
        validate_str_table(bytes.as_slice(), ends.as_slice());
        Self { bytes, ends }
    }

    /// Fallibly load and validate a string table, returning `None` on missing, misaligned, out-of-bounds, or non-UTF-8 data.
    pub fn try_of_files(bytes_path: &Path, ends_path: &Path) -> Option<Self> {
        let bytes = MapVec::try_of_file(bytes_path)?;
        let ends = MapVec::try_of_file(ends_path)?;
        if !try_validate_str_table(bytes.as_slice(), ends.as_slice()) {
            return None;
        }
        Some(Self { bytes, ends })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id)
    }

    /// Append `s` and return its new id.
    #[inline]
    pub fn push(&self, s: &str) -> u32 {
        let id = self.ends.len() as u32;
        self.bytes.extend_from_slice_shared(s.as_bytes());
        let end = u32::try_from(self.bytes.len()).expect("string table byte length fits in u32");
        self.ends.push_shared(end);
        id
    }

    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    pub fn truncate(&mut self, len: usize) {
        let byte_len = if len == 0 { 0 } else { self.ends[len - 1] as usize };
        self.bytes.truncate(byte_len);
        self.ends.truncate(len);
    }

    pub fn publish_prefix(&self) -> PublishedStrTable {
        let ends = self.ends.publish_prefix(self.ends.len());
        let bytes = self.bytes.publish_prefix(self.bytes.len());
        PublishedStrTable { bytes, ends }
    }
}

impl PublishedStrTable {
    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_size_in_hardened_kernel_worker() {
        use crate::process::{exit_now, fork_process, harden_kernel_worker, wait, wait_status};
        match fork_process().unwrap() {
            None => {
                if !harden_kernel_worker(None) { exit_now(1); }
                // Exercise the uncached query even on x86-64 and after a parent has populated PAGE.
                // A panic must fail the child process before it can unwind into the test harness.
                let ok = std::panic::catch_unwind(|| aux_page_size() == page_size()).unwrap_or(false);
                exit_now(if ok { 0 } else { 2 });
            }
            Some(pid) => {
                let status = wait_status(wait(pid).unwrap());
                assert!(status.success(), "page size in kernel worker: {status}");
            }
        }
    }

    #[test]
    fn reads_ahead_from_4_gib_available() {
        assert!(!reads_ahead_with(None));
        assert!(!reads_ahead_with(Some((4 << 30) - 1)));
        assert!(reads_ahead_with(Some(4 << 30)));
    }

    #[test]
    #[should_panic(expected = "mapped elements must fit the OS page alignment")]
    fn mapped_elements_cannot_require_more_alignment_than_a_page() {
        #[repr(align(131072))]
        #[derive(Clone, Copy)]
        struct OverAligned { _byte: u8 }
        let _ = MapVec::<OverAligned, 1>::default();
    }

    #[test]
    #[should_panic(expected = "release beyond mapped array")]
    fn release_pages_checks_the_reservation_size() {
        let page = page_size();
        let mapping = MapAllocation::<u8>::reserve(page - 1);
        mapping.release_pages(0, page);
    }

    #[test]
    fn reclaiming_an_unaligned_slab_keeps_the_adjacent_persistent_segment() {
        const LOCAL_CAP: usize = (2 << 20) + 1;
        let mut slab = Slab::<u8, LOCAL_CAP>::new(1);
        for _ in 0..LOCAL_CAP { slab.push(1); }
        slab.persist(42);
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(slab.persisted(), &[42]);
    }

    #[test]
    fn recycling_a_slab_never_reuses_a_live_view() {
        let mut slab = Slab::<u32, 16>::new(4);
        slab.push(1);
        slab.persist(2);
        let view = slab.persisted_prefix();
        let mut slab = slab.recycle(3);
        assert!(slab.is_empty());
        assert_eq!(slab.plen(), 0);
        slab.persist(3);
        assert_eq!(view.as_slice(), &[2]);
        slab.push(4);
        let local = slab.publish_prefix(1);
        let mut slab = slab.recycle(2);
        slab.push(5);
        assert_eq!(local.as_slice(), &[4]);
        let ptr = slab.ptr;
        let mut slab = slab.recycle(1);
        assert_eq!(ptr, slab.ptr);
        assert_eq!(slab.persistent_capacity(), 1);
        slab = slab.recycle(6);
        for i in 0..6 { slab.persist(i); }
        assert_eq!(slab.persisted(), &[0, 1, 2, 3, 4, 5]);
    }

    #[test]
    fn slab_reclamation_preserves_live_partial_pages_and_persisted_terms() {
        const LOCAL_CAP: usize = 1 << 24;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count {
            slab.push(i as u64 + 1);
        }
        slab.persist(0x123456789);
        slab.truncate(kept);
        let page = slab.release_unused();
        for i in 0..kept {
            assert_eq!(*slab.at(i), i as u64 + 1);
        }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // On Linux `MADV_DONTNEED` drops anonymous pages to demand-zero immediately; on macOS
        // `MADV_FREE_REUSABLE` marks them lazily reclaimable until memory pressure.
        let val = slab.mapping.slice(discarded, 1)[0];
        #[cfg(target_os = "linux")]
        assert_eq!(val, 0);
        #[cfg(target_os = "macos")]
        assert!(val == 0 || val == discarded as u64 + 1);
        for i in kept..count {
            slab.push(i as u64 + 2);
        }
        slab.release_unused();
        for i in kept..count {
            assert_eq!(*slab.at(i), i as u64 + 2);
        }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }

    #[test]
    fn str_table_validation_checks_utf8_and_char_boundaries() {
        assert!(try_validate_str_table(b"", &[]));
        assert!(!try_validate_str_table(b"a", &[]));
        validate_str_table(b"", &[]);
        validate_str_table(b"trailing", &[]);

        let s = "fooαβ🙂bar";
        let b = s.as_bytes();
        let e1 = "foo".len() as u32;
        let e2 = "fooαβ".len() as u32;
        let e3 = "fooαβ🙂".len() as u32;
        let e4 = b.len() as u32;
        assert!(try_validate_str_table(b, &[e1, e1, e2, e3, e4]));
        validate_str_table(b, &[e1, e1, e2, e3, e4]);

        // Splitting inside a multi-byte UTF-8 sequence must be rejected.
        assert!(!try_validate_str_table(b, &[e1 + 1, e4]));
        assert!(std::panic::catch_unwind(|| validate_str_table(b, &[e1 + 1, e4])).is_err());

        // Non-monotonic or out-of-bounds ends must be rejected.
        assert!(!try_validate_str_table(b, &[e2, e1, e4]));
        assert!(!try_validate_str_table(b, &[e4 + 1]));
        assert!(std::panic::catch_unwind(|| validate_str_table(b, &[e2, e1, e4])).is_err());

        // Invalid UTF-8 bytes must be rejected.
        let bad = [b'a', 0xff, b'b'];
        assert!(!try_validate_str_table(&bad, &[1, 3]));
        assert!(std::panic::catch_unwind(|| validate_str_table(&bad, &[1, 3])).is_err());

        // Trailing bytes past the last offset are rejected by try_validate_str_table, ignored by validate_str_table.
        assert!(!try_validate_str_table(&bad, &[1]));
        validate_str_table(&bad, &[1]);
    }
}

#[cfg(test)]
mod limit_tests {
    use super::*;

    #[test]
    fn mappings_kept_are_counted_and_copies_share_a_block() {
        let before = KEPT.load(Ordering::Relaxed);
        let places: Vec<Kept> = (0..3).map(|_| Kept::place_of(before + 3).expect("a place")).collect();
        assert!(Kept::place_of(before + 3).is_none());
        drop(places);
        assert!(Kept::place_of(before + 1).is_some());

        let path = std::env::temp_dir().join(format!("leap-copy-kept-{}", std::process::id()));
        std::fs::write(&path, (0..=255u8).cycle().take(5000).collect::<Vec<_>>()).unwrap();
        let file = File::open(&path).unwrap();
        let copies: Vec<&'static mut [u8]> = (0..200).map(|i| copy_kept(&file, i, 1000 + i).unwrap()).collect();
        for (i, copy) in copies.iter().enumerate() {
            assert_eq!((copy.len(), copy[0], copy.as_ptr() as usize % 64), (1000 + i, i as u8, 0));
            assert_eq!(copy[copy.len() - 1], ((i + 999 + i) % 256) as u8);
        }
        assert!(copies.iter().all(|copy| copy.as_ptr() as usize % 4096 != 0));
        for _ in 0..3 { assert_eq!(copy_kept(&file, 0, 4096).unwrap().as_ptr() as usize % 4096 % 64, 0); }
        let starts: Vec<usize> = (0..70).map(|_| copy_kept(&file, 0, 64).unwrap().as_ptr() as usize % 4096).collect();
        assert!(!starts.contains(&0) && starts.contains(&64), "{starts:?}");
        let (first, last) = (copies[0].as_ptr() as usize, copies[199].as_ptr() as usize);
        assert!(last > first && last - first < 200 * 1300, "one block");
        assert_eq!(copy_kept(&file, 4000, 2000).unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn limits_are_told_from_failures_of_a_file() {
        for (code, is) in [(libc::ENOMEM, true), (libc::EMFILE, true), (libc::ENFILE, true), (libc::ENOENT, false), (libc::EIO, false)] {
            assert_eq!(is_limit(&io::Error::from_raw_os_error(code)), is, "{code}");
        }
        assert!(limit_advice(&io::Error::from_raw_os_error(libc::EMFILE)).contains("ulimit -n"));
        assert!(limit_advice(&io::Error::from_raw_os_error(libc::ENOMEM)).contains("no memory left"));
    }
}
