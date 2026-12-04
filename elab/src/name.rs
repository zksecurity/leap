//! Interned hierarchical names. The names of a snapshot are a memory-mapped base with prebuilt hash tables
//! (see [`Names::save`]); names made later are kept in maps above it.
mod set;
pub use set::NameSet;

use hashbrown::HashTable;
use rustc_hash::FxHashMap;
use std::hash::BuildHasher;
use std::path::Path;
use std::sync::Arc;

/// A name: an index into [`Names`]; 0 is the anonymous name.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default, serde::Serialize, serde::Deserialize, bytemuck::Pod, bytemuck::Zeroable)]
pub struct Name(pub u32);

impl Name {
    pub const ANON: Name = Name(0);
    pub fn is_anon(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Str(u32),
    Num(u64),
}

/// A base name as stored: its prefix, whether its last component is a number, and the number or symbol.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct BNode {
    pre: u32,
    num: u32,
    val: u64,
}

impl BNode {
    fn part(self) -> Part {
        if self.num != 0 { Part::Num(self.val) } else { Part::Str(self.val as u32) }
    }

    fn matches(self, pre: Name, p: Part) -> bool {
        self.pre == pre.0 && self.part() == p
    }
}

/// Symbol bytes are appended from UTF-8 strings and indexed by their cumulative lengths.
fn symbol<'a>(bytes: &'a [u8], ends: &[u32], id: u32) -> &'a str {
    let start = if id == 0 { 0 } else { ends[id as usize - 1] };
    let range = start as usize..ends[id as usize] as usize;
    unsafe { std::str::from_utf8_unchecked(&bytes[range]) }
}

/// The hash tables of a snapshot's names and symbols, mapped from its files: open addressing over one more than
/// each id (0 for an empty slot); the anonymous name is not in its table.
#[derive(Default)]
struct Base {
    name_table: &'static [u32],
    sym_table: &'static [u32],
    names: usize,
    symbols: usize,
}

/// A growable array of plain values in one reserved mapping, starting with a snapshot file's values mapped
/// copy-on-write: the file is not copied, and appending never moves the values.
pub(crate) struct MapVec<T: Copy, const CAP: usize = MAPVEC_CAP> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: std::cell::Cell<usize>,
}

struct MapAllocation<T: Copy> { ptr: *mut T, bytes: usize }

// SAFETY: owning a reservation confers no access. An array writes its own cells,
// and a published prefix only borrows initialized cells that the writer never changes.
unsafe impl<T: Copy + Send> Send for MapAllocation<T> {}
unsafe impl<T: Copy + Sync> Sync for MapAllocation<T> {}

impl<T: Copy> Drop for MapAllocation<T> {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.ptr.cast(), self.bytes); }
    }
}

#[derive(Clone)]
pub(crate) struct MapPrefix<T: Copy> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy> MapPrefix<T> {
    pub(crate) fn as_slice(&self) -> &[T] {
        // SAFETY: publication requires the writer to leave the prefix initialized and immutable.
        unsafe { std::slice::from_raw_parts(self.mapping.ptr, self.len) }
    }
}

/// The number of values a [`MapVec`] holds at most.
const MAPVEC_CAP: usize = 1 << 30;

impl<T: Copy, const CAP: usize> MapVec<T, CAP> {
    fn reserve() -> Arc<MapAllocation<T>> {
        let bytes = CAP.checked_mul(size_of::<T>()).expect("mapped array size");
        // SAFETY: an anonymous private mapping, owned by the array; pages are committed when written.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(p != libc::MAP_FAILED, "reserving a name array");
        Arc::new(MapAllocation { ptr: p.cast(), bytes })
    }
    /// The values of the file at `path`, then room for more.
    pub(crate) fn of_file(path: &Path) -> Self where T: bytemuck::Pod {
        let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Self::from_file(&file)
    }

    pub(crate) fn from_file(file: &std::fs::File) -> Self where T: bytemuck::Pod {
        let mapping = Self::reserve();
        let ptr = mapping.ptr;
        let bytes = file.metadata().expect("snapshot file").len() as usize;
        assert!(bytes % size_of::<T>() == 0 && bytes / size_of::<T>() <= CAP, "bad mapped array length");
        if bytes > 0 {
            // SAFETY: replaces the start of the reservation by a private copy-on-write mapping of the file, which
            // is only ever replaced (`env::replace`), never modified in place.
            let p = unsafe {
                libc::mmap(ptr as *mut libc::c_void, bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_FIXED, std::os::fd::AsRawFd::as_raw_fd(file), 0)
            };
            assert!(p == ptr as *mut libc::c_void, "mapping a snapshot array");
        }
        Self { mapping, ptr, len: std::cell::Cell::new(bytes / size_of::<T>()) }
    }
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len.get()
    }
    #[inline]
    pub(crate) fn push(&mut self, x: T) {
        self.push_shared(x);
    }
    /// Append `x` through a shared reference. Sound because `self.ptr` is a fixed mmap reservation
    /// and appending only writes past the previous length without invalidating existing slices.
    #[inline]
    pub(crate) fn push_shared(&self, x: T) {
        let len = self.len.get();
        assert!(len < CAP, "mapped array exceeds its capacity of {CAP}");
        // SAFETY: inside the reservation, strictly past `0..len`.
        unsafe { self.ptr.add(len).write(x) };
        self.len.set(len + 1);
    }
    pub(crate) fn extend_from_slice(&mut self, xs: &[T]) {
        self.extend_from_slice_shared(xs);
    }
    pub(crate) fn extend_from_slice_shared(&self, xs: &[T]) {
        let len = self.len.get();
        let next = len.checked_add(xs.len()).expect("mapped array length overflow");
        assert!(next <= CAP, "mapped array exceeds its capacity of {CAP}");
        // SAFETY: inside the reservation, strictly past `0..len`.
        unsafe { std::ptr::copy_nonoverlapping(xs.as_ptr(), self.ptr.add(len), xs.len()) };
        self.len.set(next);
    }
    #[inline]
    pub(crate) fn as_slice(&self) -> &[T] {
        // SAFETY: the first `len` values are written or mapped.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len.get()) }
    }
    /// Keep a prefix initialized and immutable for the lifetime of the returned view.
    pub(crate) unsafe fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert!(len <= self.len.get());
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        debug_assert!(len <= self.len.get());
        self.len.set(len);
    }

    /// Replace the `i`-th value (a mapped file's page is copied on the first write).
    pub(crate) fn set(&mut self, i: usize, x: T) {
        assert!(i < self.len.get(), "setting past the end");
        // SAFETY: inside the written or mapped values.
        unsafe { self.ptr.add(i).write(x) };
    }
}

impl<T: Copy, const CAP: usize> Default for MapVec<T, CAP> {
    fn default() -> Self {
        let mapping = Self::reserve();
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: std::cell::Cell::new(0) }
    }
}

impl<T: Copy, const CAP: usize> std::ops::Index<usize> for MapVec<T, CAP> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        &self.as_slice()[i]
    }
}

/// A reader's view of the names and their symbol bytes at one elaboration boundary.
pub(crate) struct PublishedNames {
    nodes: MapPrefix<BNode>,
    bytes: MapPrefix<u8>,
    ends: MapPrefix<u32>,
}

pub(crate) enum NameComponent<'a> {
    Str(&'a str),
    Num(u64),
}

impl PublishedNames {
    pub(crate) fn component(&self, name: Name) -> Option<(Name, NameComponent<'_>)> {
        if name.is_anon() { return None; }
        let node = *self.nodes.as_slice().get(name.0 as usize)?;
        let part = match node.part() {
            Part::Str(id) => NameComponent::Str(symbol(self.bytes.as_slice(), self.ends.as_slice(), id)),
            Part::Num(value) => NameComponent::Num(value),
        };
        Some((Name(node.pre), part))
    }
}

#[derive(Default)]
pub struct Names {
    base: Base,
    /// Every name: its prefix and last component.
    nodes: MapVec<BNode>,
    /// Number of components of each name.
    depth: MapVec<u32>,
    /// Names after the base, and in a lane those after the zygote's (`zygote_map`).
    map: std::cell::RefCell<HashTable<Name>>,
    /// In a lane, the names after the base the zygote had when it forked the lane: read, never written, so the lane
    /// does not copy the zygote's pages of the table ([`Names::layer_for_lane`]).
    zygote_map: HashTable<Name>,
    /// Every symbol: symbol `i` is `sym_bytes[sym_end[i - 1]..sym_end[i]]`.
    sym_bytes: MapVec<u8>,
    sym_end: MapVec<u32>,
    /// Symbols after the base, and in a lane those after the zygote's (`zygote_str_map`).
    str_map: std::cell::RefCell<HashTable<u32>>,
    /// In a lane, the zygote's symbols after the base, read only.
    zygote_str_map: HashTable<u32>,
    /// The names `of` made, by their dotted strings, layered for lanes.
    of_map: crate::shared::LaneMap<Box<str>, Name>,
    /// Lean computed hashes for the immutable names whose hash has been read (layered for lanes).
    zygote_lean_hashes: FxHashMap<Name, u64>,
    lean_hashes: std::cell::RefCell<FxHashMap<Name, u64>>,
}

fn part_hash(pre: Name, p: Part) -> u64 {
    let (num, val) = match p {
        Part::Str(s) => (0u64, s as u64),
        Part::Num(k) => (1, k),
    };
    ((pre.0 as u64) << 1 | num).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ val.wrapping_mul(0xC2B2_AE3D_27D4_EB4F)
}
fn str_hash(s: &str) -> u64 {
    // FNV-1a: fixed, as the tables are written to disk.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in s.as_bytes() {
        h = (h ^ b as u64).wrapping_mul(0x0100_0000_01b3);
    }
    h
}
fn slot(h: u64, len: usize) -> usize {
    (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize & (len - 1)
}

#[repr(align(64))]
struct AlignedEmpty([u8; 64]);
static ALIGNED_EMPTY: AlignedEmpty = AlignedEmpty([0; 64]);

fn map(path: &Path) -> &'static [u8] {
    let f = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if f.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
        return &ALIGNED_EMPTY.0[..0];
    }
    // SAFETY: snapshot files are only ever replaced (`env::replace`), never modified in place.
    let m = unsafe { memmap2::Mmap::map(&f) }.expect("mmap");
    m.advise(memmap2::Advice::Random).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let m: &'static memmap2::Mmap = Box::leak(Box::new(m));
    &m[..]
}

impl Names {
    /// The structure census's bytes of an entry: its node and its depth.
    pub fn census_entry_bytes() -> usize { std::mem::size_of::<BNode>() + 4 }

    pub fn new() -> Self {
        let mut n = Names::default();
        n.nodes.push(BNode { pre: 0, num: 1, val: 0 });
        n.depth.push(0);
        n
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    /// In a lane just forked from the zygote: the name and symbol tables the zygote filled become read-only layers
    /// under fresh ones the lane adds to, so that its interning writes no page it shares with the zygote.
    pub(crate) fn layer_for_lane(&mut self) {
        assert!(self.zygote_map.is_empty() && self.zygote_str_map.is_empty(), "a lane forked from a lane");
        self.zygote_map = std::mem::take(self.map.get_mut());
        self.zygote_str_map = std::mem::take(self.str_map.get_mut());
        self.of_map.layer_for_lane();
        self.zygote_lean_hashes = std::mem::take(self.lean_hashes.get_mut());
    }
    pub(crate) fn publish(&self) -> PublishedNames {
        // SAFETY: names, symbol bytes and symbol ends are append-only.
        unsafe {
            PublishedNames { nodes: self.nodes.publish_prefix(self.nodes.len()),
                bytes: self.sym_bytes.publish_prefix(self.sym_bytes.len()),
                ends: self.sym_end.publish_prefix(self.sym_end.len()) }
        }
    }

    /// Lean's cached `Name.hash`, including the hashes of the prefix's components.
    pub fn lean_hash(&self, n: Name) -> u64 {
        fn compute(names: &Names, hashes: &mut FxHashMap<Name, u64>, n: Name) -> u64 {
            if n.is_anon() { return 1723; }
            if let Some(&h) = names.zygote_lean_hashes.get(&n) { return h; }
            if let Some(&h) = hashes.get(&n) { return h; }
            let prefix = compute(names, hashes, names.prefix(n));
            let component = match names.part(n) {
                Part::Str(s) => lean_rt::name::string_hash(names.sym_str(s).as_bytes()),
                Part::Num(v) => v,
            };
            let h = lean_rt::name::mix_hash(prefix, component);
            hashes.insert(n, h);
            h
        }
        if let Some(&h) = self.zygote_lean_hashes.get(&n) { return h; }
        compute(self, &mut self.lean_hashes.borrow_mut(), n)
    }
    /// The base's symbol `s`.
    fn base_sym(&self, s: &str) -> Option<u32> {
        let t = self.base.sym_table;
        if t.is_empty() {
            return None;
        }
        let mut i = slot(str_hash(s), t.len());
        loop {
            if t[i] == 0 {
                return None;
            }
            let id = t[i] - 1;
            if self.sym_str(id) == s {
                return Some(id);
            }
            i = (i + 1) & (t.len() - 1);
        }
    }
    /// The base's name `pre.p`.
    fn base_find(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        let t = self.base.name_table;
        if pre.0 as usize >= self.base.names || matches!(p, Part::Str(s) if s as usize >= self.base.symbols) {
            return None;
        }
        let mut i = slot(hash, t.len());
        loop {
            if t[i] == 0 {
                return None;
            }
            let id = Name(t[i] - 1);
            if self.nodes[id.0 as usize].matches(pre, p) {
                return Some(id);
            }
            i = (i + 1) & (t.len() - 1);
        }
    }
    pub fn find_sym(&self, s: &str) -> Option<u32> {
        if let Some(id) = self.base_sym(s) { return Some(id); }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(&id) = self.zygote_str_map.find(hash, |&id| self.sym_str(id) == s) { return Some(id); }
        self.str_map.borrow().find(hash, |&id| self.sym_str(id) == s).copied()
    }
    pub fn sym(&mut self, s: &str) -> u32 {
        if let Some(id) = self.base_sym(s) { return id; }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(&id) = self.zygote_str_map.find(hash, |&id| self.sym_str(id) == s) { return id; }
        let sym_bytes = &self.sym_bytes;
        let sym_end = &self.sym_end;
        let key = |id| symbol(sym_bytes.as_slice(), sym_end.as_slice(), id);
        let entry = self.str_map.get_mut().entry(hash,
            |&id| key(id) == s, |&id| rustc_hash::FxBuildHasher.hash_one(key(id)));
        *entry.or_insert_with(|| {
            let id = sym_end.len() as u32;
            sym_bytes.extend_from_slice_shared(s.as_bytes());
            sym_end.push_shared(sym_bytes.len() as u32);
            id
        }).get()
    }
    pub(crate) fn sym_shared(&self, s: &str) -> u32 {
        if let Some(id) = self.base_sym(s) { return id; }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(&id) = self.zygote_str_map.find(hash, |&id| self.sym_str(id) == s) { return id; }
        let key = |id| symbol(self.sym_bytes.as_slice(), self.sym_end.as_slice(), id);
        let mut str_map = self.str_map.borrow_mut();
        let entry = str_map.entry(hash,
            |&id| key(id) == s, |&id| rustc_hash::FxBuildHasher.hash_one(key(id)));
        *entry.or_insert_with(|| {
            let id = self.sym_end.len() as u32;
            self.sym_bytes.extend_from_slice_shared(s.as_bytes());
            self.sym_end.push_shared(self.sym_bytes.len() as u32);
            id
        }).get()
    }
    pub fn sym_str(&self, i: u32) -> &str {
        symbol(self.sym_bytes.as_slice(), self.sym_end.as_slice(), i)
    }
    pub fn mk(&mut self, pre: Name, p: Part) -> Name {
        let hash = part_hash(pre, p);
        if let Some(n) = self.base_find(pre, p, hash) { return n; }
        if let Some(&n) = self.zygote_map.find(hash, |id| self.nodes[id.0 as usize].matches(pre, p)) { return n; }
        let nodes = &self.nodes;
        let depth = &self.depth;
        let entry = self.map.get_mut().entry(hash, |id| nodes[id.0 as usize].matches(pre, p), |id| {
            let node = nodes[id.0 as usize];
            part_hash(Name(node.pre), node.part())
        });
        *entry.or_insert_with(|| {
            let name = Name(nodes.len() as u32);
            let (num, val) = match p {
                Part::Str(s) => (0, s as u64),
                Part::Num(k) => (1, k),
            };
            nodes.push_shared(BNode { pre: pre.0, num, val });
            depth.push_shared(depth[pre.0 as usize] + 1);
            name
        }).get()
    }
    pub(crate) fn mk_shared(&self, pre: Name, p: Part) -> Name {
        let hash = part_hash(pre, p);
        if let Some(n) = self.base_find(pre, p, hash) { return n; }
        if let Some(&n) = self.zygote_map.find(hash, |id| self.nodes[id.0 as usize].matches(pre, p)) { return n; }
        let mut map = self.map.borrow_mut();
        let entry = map.entry(hash, |id| self.nodes[id.0 as usize].matches(pre, p), |id| {
            let node = self.nodes[id.0 as usize];
            part_hash(Name(node.pre), node.part())
        });
        *entry.or_insert_with(|| {
            let name = Name(self.nodes.len() as u32);
            let (num, val) = match p {
                Part::Str(s) => (0, s as u64),
                Part::Num(k) => (1, k),
            };
            self.nodes.push_shared(BNode { pre: pre.0, num, val });
            self.depth.push_shared(self.depth[pre.0 as usize] + 1);
            name
        }).get()
    }
    pub(crate) fn str_shared(&self, pre: Name, s: &str) -> Name {
        let i = self.sym_shared(s);
        self.mk_shared(pre, Part::Str(i))
    }
    pub(crate) fn num_shared(&self, pre: Name, k: u64) -> Name {
        self.mk_shared(pre, Part::Num(k))
    }
    pub fn find(&self, pre: Name, p: Part) -> Option<Name> {
        self.find_part(pre, p, part_hash(pre, p))
    }
    fn find_part(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        let matches = |id: &Name| self.nodes[id.0 as usize].matches(pre, p);
        self.base_find(pre, p, hash)
            .or_else(|| self.zygote_map.find(hash, matches).copied())
            .or_else(|| self.map.borrow().find(hash, matches).copied())
    }
    pub fn find_str(&self, pre: Name, s: &str) -> Option<Name> {
        let symbol = self.base_sym(s).or_else(|| {
            let hash = rustc_hash::FxBuildHasher.hash_one(s);
            let matches = |&id: &u32| self.sym_str(id) == s;
            self.zygote_str_map.find(hash, matches).copied()
                .or_else(|| self.str_map.borrow().find(hash, matches).copied())
        })?;
        self.find(pre, Part::Str(symbol))
    }
    pub fn str(&mut self, pre: Name, s: &str) -> Name {
        let i = self.sym(s);
        self.mk(pre, Part::Str(i))
    }
    pub fn num(&mut self, pre: Name, k: u64) -> Name {
        self.mk(pre, Part::Num(k))
    }
    /// The name with the given dot-separated components (no escaping).
    pub fn of(&mut self, s: &str) -> Name {
        if let Some(&n) = self.of_map.get(s) {
            return n;
        }
        let mut n = Name::ANON;
        for c in s.split('.') {
            n = self.str(n, c);
        }
        self.of_map.insert(s.into(), n);
        n
    }
    #[inline]
    pub fn prefix(&self, n: Name) -> Name {
        Name(self.nodes[n.0 as usize].pre)
    }
    #[inline]
    pub fn part(&self, n: Name) -> Part {
        self.nodes[n.0 as usize].part()
    }
    /// The last component as a string, if it is one.
    pub fn last_str(&self, n: Name) -> Option<&str> {
        if n.is_anon() {
            return None;
        }
        match self.part(n) {
            Part::Str(s) => Some(self.sym_str(s)),
            Part::Num(_) => None,
        }
    }
    pub fn parts(&self, mut n: Name) -> Vec<Part> {
        let mut v = Vec::new();
        while !n.is_anon() {
            v.push(self.part(n));
            n = self.prefix(n);
        }
        v.reverse();
        v
    }
    pub fn num_parts(&self, n: Name) -> usize {
        self.depth[n.0 as usize] as usize
    }
    pub fn root(&self, mut n: Name) -> Name {
        while !n.is_anon() && !self.prefix(n).is_anon() {
            n = self.prefix(n);
        }
        n
    }
    /// Lean's `Name.appendCore`: the components of `b` after those of `a`.
    pub fn append(&mut self, a: Name, b: Name) -> Name {
        if a.is_anon() {
            return b;
        }
        if b.is_anon() {
            return a;
        }
        let pre = self.prefix(b);
        let p = self.part(b);
        let pre = self.append(a, pre);
        self.mk(pre, p)
    }
    /// Lean's `Name.append`: append the base names and carry the macro scopes to the end.
    pub fn append_scoped(&mut self, a: Name, b: Name) -> Name {
        let a_base = self.erase_macro_scopes(a);
        let b_base = self.erase_macro_scopes(b);
        let scopes = match (a != a_base, b != b_base) {
            (true, true) => return Name::ANON,
            (true, false) => self.strip_prefix(a_base, a),
            (false, true) => self.strip_prefix(b_base, b),
            (false, false) => None,
        };
        let base = self.append(a_base, b_base);
        self.append(base, scopes.unwrap_or(Name::ANON))
    }
    /// Append an atomic string component, propagating the namespace's macro scopes.
    pub fn str_scoped(&mut self, namespace: Name, suffix: &str) -> Name {
        if !self.has_macro_scopes(namespace) { return self.str(namespace, suffix); }
        let component = self.str(Name::ANON, suffix);
        self.append_scoped(namespace, component)
    }
    /// Look up an existing suffixed name, carrying the namespace's macro scopes to the end.
    pub fn find_str_scoped(&self, namespace: Name, suffix: &str) -> Option<Name> {
        let base = self.erase_macro_scopes(namespace);
        let mut name = self.find_str(base, suffix)?;
        if base != namespace {
            let mut scope = Vec::new();
            let mut n = namespace;
            while n != base {
                scope.push(self.part(n));
                n = self.prefix(n);
            }
            for part in scope.into_iter().rev() { name = self.find(name, part)?; }
        }
        Some(name)
    }
    pub fn is_prefix_of(&self, p: Name, mut n: Name) -> bool {
        let (lp, mut ln) = (self.num_parts(p), self.num_parts(n));
        while ln > lp {
            n = self.prefix(n);
            ln -= 1;
        }
        n == p
    }
    /// `n` with prefix `p` removed, if `p` is a prefix.
    pub fn strip_prefix(&mut self, p: Name, n: Name) -> Option<Name> {
        if n == p {
            return Some(Name::ANON);
        }
        if n.is_anon() {
            return None;
        }
        let pre = self.prefix(n);
        let part = self.part(n);
        let r = self.strip_prefix(p, pre)?;
        Some(self.mk(r, part))
    }
    /// Lean's `Name.appendAfter`: `n`'s last string component extended by `suffix`, in the name before its macro
    /// scopes when it has some (`modifyBase`).
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while !tail.is_anon() && matches!(self.part(tail), Part::Num(_)) {
            tail = self.prefix(tail);
        }
        let mut base = n;
        if self.last_str(tail) == Some("_hyg") {
            let mut p = self.prefix(tail);
            while !p.is_anon() {
                if self.last_str(p) == Some("_@") {
                    base = self.prefix(p);
                    break;
                }
                p = self.prefix(p);
            }
        }
        let out = match self.last_str(base) {
            Some(s) => self.str(self.prefix(base), &format!("{s}{suffix}")),
            None => self.str(base, suffix),
        };
        // `MacroScopesView.review` emits a suffix only when there are numeric scopes.
        if base == n || tail == n {
            return out;
        }
        let scopes = self.strip_prefix(base, n).expect("macro scope prefix");
        self.append(out, scopes)
    }
    pub fn has_macro_scopes(&self, mut n: Name) -> bool {
        // Macro scopes end in a numeral after a `_hyg` marker; check for `_@`.
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s) == "_@"
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    /// The name without macro scopes: the components before `_@`.
    pub fn erase_macro_scopes(&self, n: Name) -> Name {
        let mut m = n;
        let mut cut = None;
        while !m.is_anon() {
            if let Part::Str(s) = self.part(m)
                && self.sym_str(s) == "_@"
            {
                cut = Some(self.prefix(m));
            }
            m = self.prefix(m);
        }
        cut.unwrap_or(n)
    }
    /// Whether some component starts with `_` (Lean's `isInternal`).
    pub fn is_internal(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s).starts_with('_')
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    pub fn is_private(&self, n: Name) -> bool {
        let r = self.root(n);
        self.last_str(r) == Some("_private")
    }
    pub fn display(&self, n: Name) -> String {
        if n.is_anon() {
            return "[anonymous]".into();
        }
        let mut s = String::new();
        for (i, p) in self.parts(n).into_iter().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match p {
                Part::Str(x) => s.push_str(self.sym_str(x)),
                Part::Num(k) => s.push_str(&k.to_string()),
            }
        }
        s
    }

    /// The number of symbols.
    pub fn sym_count(&self) -> usize {
        self.sym_end.len()
    }
    /// The hash tables of every name and symbol, as `map_base` reads them.
    fn tables(&self) -> (Vec<u32>, Vec<u32>) {
        let n = self.len();
        let nsyms = self.sym_end.len() as u32;
        let mut name_table = vec![0u32; (2 * n).next_power_of_two()];
        for i in 1..n as u32 {
            let mut j = slot(part_hash(self.prefix(Name(i)), self.part(Name(i))), name_table.len());
            while name_table[j] != 0 {
                j = (j + 1) & (name_table.len() - 1);
            }
            name_table[j] = i + 1;
        }
        let mut sym_table = vec![0u32; (2 * nsyms as usize).max(2).next_power_of_two()];
        for i in 0..nsyms {
            let mut j = slot(str_hash(self.sym_str(i)), sym_table.len());
            while sym_table[j] != 0 {
                j = (j + 1) & (sym_table.len() - 1);
            }
            sym_table[j] = i + 1;
        }
        (name_table, sym_table)
    }
    /// Write every name and symbol to `dir` as a base for `map_base`, with its hash tables.
    pub fn save(&self, dir: &Path) -> std::io::Result<()> {
        let (name_table, sym_table) = self.tables();
        let write = |f: &str, b: &[u8]| crate::env::replace(&dir.join(f), b);
        write("name_nodes.bin", bytemuck::cast_slice(self.nodes.as_slice()))?;
        write("name_depth.bin", bytemuck::cast_slice(self.depth.as_slice()))?;
        write("sym_end.bin", bytemuck::cast_slice(self.sym_end.as_slice()))?;
        write("sym_bytes.bin", self.sym_bytes.as_slice())?;
        write("name_table.bin", bytemuck::cast_slice(&name_table))?;
        write("sym_table.bin", bytemuck::cast_slice(&sym_table))
    }
    /// The first `names` names and `syms` symbols that `save` wrote to `dir`, mapped, with hash tables of their own.
    pub fn map_prefix(dir: &Path, names: usize, syms: usize) -> Names {
        let mut n = Names {
            nodes: MapVec::of_file(&dir.join("name_nodes.bin")),
            depth: MapVec::of_file(&dir.join("name_depth.bin")),
            sym_bytes: MapVec::of_file(&dir.join("sym_bytes.bin")),
            sym_end: MapVec::of_file(&dir.join("sym_end.bin")),
            ..Default::default()
        };
        assert!(names <= n.nodes.len() && syms <= n.sym_end.len(), "a prefix beyond the snapshot's names");
        n.nodes.truncate(names);
        n.depth.truncate(names);
        n.sym_bytes.truncate(if syms == 0 { 0 } else { n.sym_end[syms - 1] as usize });
        n.sym_end.truncate(syms);
        let (name_table, sym_table) = n.tables();
        n.base = Base { name_table: Vec::leak(name_table), sym_table: Vec::leak(sym_table), names, symbols: syms };
        n
    }
    /// The names `save` wrote to `dir`, mapped.
    pub fn map_base(dir: &Path) -> Names {
        let nodes = MapVec::of_file(&dir.join("name_nodes.bin"));
        let sym_end = MapVec::of_file(&dir.join("sym_end.bin"));
        let base = Base {
            name_table: bytemuck::cast_slice(map(&dir.join("name_table.bin"))),
            sym_table: bytemuck::cast_slice(map(&dir.join("sym_table.bin"))),
            names: nodes.len(),
            symbols: sym_end.len(),
        };
        Names {
            base,
            nodes,
            depth: MapVec::of_file(&dir.join("name_depth.bin")),
            sym_bytes: MapVec::of_file(&dir.join("sym_bytes.bin")),
            sym_end,
            ..Default::default()
        }
    }
}

/// Interned names appended after a shared snapshot, in their allocation order.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct NameDelta(Vec<(Name, Component)>);

#[derive(serde::Serialize, serde::Deserialize)]
enum Component { Str(String), Num(u64) }

impl NameDelta {
    pub(crate) fn capture(names: &Names, first: usize) -> Self {
        Self((first..names.len()).map(|i| {
            let n = Name(i as u32);
            (names.prefix(n), match names.part(n) {
                Part::Str(s) => Component::Str(names.sym_str(s).to_string()), Part::Num(k) => Component::Num(k),
            })
        }).collect())
    }

    pub(crate) fn restore(self, names: &mut Names) {
        let first = names.len();
        for (i, (prefix, part)) in self.0.into_iter().enumerate() {
            let n = match part { Component::Str(s) => names.str(prefix, &s), Component::Num(k) => names.num(prefix, k) };
            assert_eq!(n.0 as usize, first + i, "cached name table");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_hash_matches_runtime_computed_fields_across_name_extensions() {
        use lean_rt::{name::{name_hash, name_node}, obj::{bx, dec, inc, mk_string}};
        let mut names = Names::new();
        let mut prefix = Name::ANON;
        let mut object = bx(0);
        for i in 0..64 {
            let (part, component, kind) = if i % 3 == 0 {
                (Part::Num(i), bx(i as usize), 2)
            } else {
                let text = format!("α_component_{i}");
                (Part::Str(names.sym(&text)), mk_string(&text), 1)
            };
            let prefix_hash = names.lean_hash(prefix);
            prefix = names.mk(prefix, part);
            object = name_node(object, component, kind);
            assert_eq!(names.lean_hash(prefix), unsafe { name_hash(lean_rt::obj::Ref::from_raw(object)) });
            assert_eq!(names.lean_hash(names.prefix(prefix)), prefix_hash);
            assert_eq!(names.lean_hash(prefix), unsafe { name_hash(lean_rt::obj::Ref::from_raw(object)) });
            inc(object);
            let sibling = names.str(prefix, "sibling");
            let sibling_object = name_node(object, mk_string("sibling"), 1);
            assert_eq!(names.lean_hash(sibling), unsafe { name_hash(lean_rt::obj::Ref::from_raw(sibling_object)) });
            dec(sibling_object);
        }
        dec(object);
        assert_eq!(names.lean_hash(Name::ANON), 1723);
    }

    #[test]
    fn mapped_names_and_prefixes_intern_identically_with_appended_components() {
        let dir = std::env::temp_dir().join(format!("leap-names-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let mut names = Names::new();
        let a = names.of("Base.child");
        let count = names.len();
        let symbols = names.sym_end.len();
        names.of("Future.only");
        names.save(&dir).unwrap();
        for mut mapped in [Names::map_base(&dir), Names::map_prefix(&dir, count, symbols)] {
            assert_eq!(mapped.of("Base.child"), a);
            let extension = mapped.of("Added.child");
            let numbered = mapped.num(extension, 73);
            assert_eq!(mapped.append(Name::ANON, numbered), numbered);
            assert_eq!(mapped.append(extension, Name::ANON), extension);
            let tail = mapped.of("Tail.more");
            let appended = mapped.append(extension, tail);
            assert_eq!(mapped.display(appended), "Added.child.Tail.more");
            for name in [a, extension, numbered, appended] {
                assert_eq!(mapped.mk(mapped.prefix(name), mapped.part(name)), name);
                assert_eq!(mapped.find(mapped.prefix(name), mapped.part(name)), Some(name));
            }
            let first = mapped.len();
            assert_eq!(mapped.append(extension, tail), appended);
            assert_eq!(mapped.len(), first);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[cfg(test)]
mod publication_tests {
    use super::*;

    #[test]
    fn published_names_keep_their_spelling_and_exclude_later_names() {
        let mut names = Names::new();
        let prefix = names.str(Name::ANON, "Compiler");
        let old = names.num(prefix, 12);
        let published = names.publish();
        let new = names.str(old, "later");
        drop(names);
        std::thread::spawn(move || {
            assert!(matches!(published.component(old), Some((p, NameComponent::Num(12))) if p == prefix));
            assert!(matches!(published.component(prefix), Some((Name::ANON, NameComponent::Str("Compiler")))));
            assert!(published.component(new).is_none());
        }).join().unwrap();
    }
}
