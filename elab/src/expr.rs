//! Hash-consed expressions in one store: an immutable base holding the
//! environment's terms (mapped from a snapshot) and a growable local part for
//! the terms made while elaborating, discarded after each declaration.
pub(crate) mod syntax_value;
use crate::level::{self, Level, LevelStore, Levels};
use crate::name::Name;
use bytemuck::{Pod, Zeroable};
use num_bigint::BigUint;
use std::hash::BuildHasher;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Expr(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum BI {
    Default,
    Implicit,
    StrictImplicit,
    Inst,
}

impl BI {
    pub fn code(self) -> u8 {
        self as u8
    }
    #[inline]
    pub fn of_code(c: u8) -> BI {
        match c {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    pub fn is_explicit(self) -> bool {
        self == BI::Default
    }
}

/// The view of a node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    BVar(u32),
    FVar(u32),
    MVar(u32),
    Sort(Level),
    Const(Name, Levels),
    App(Expr, Expr),
    Lam(Name, BI, Expr, Expr),
    Pi(Name, BI, Expr, Expr),
    /// A let: name, type, value, body, and whether it is non-dependent.
    Let(Name, Expr, Expr, Expr, bool),
    /// A natural number literal that fits in 64 bits.
    Nat(u64),
    /// A larger natural number literal, an index into the store's big numbers.
    BigNat(u32),
    Str(u32),
    Proj(Name, ProjIndex, Expr),
    /// A term annotated with metadata, an index into the store's metadata maps.
    MData(KV, Expr),
}

/// A projection index, inline when it fits in a word and otherwise interned in `Exprs::bignats`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProjIndex {
    Small(u32),
    Big(u32),
}

impl ProjIndex {
    #[inline]
    pub fn small(self) -> Option<u32> {
        match self {
            Self::Small(i) => Some(i),
            Self::Big(_) => None,
        }
    }
}

/// A metadata map: an index into [`Exprs::kvs`], whose entries keep the order they were given in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KV(pub u32);

/// Lean's `DataValue`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum KVal {
    Str(Box<str>),
    Bool(bool),
    Name(Name),
    Nat(BigUint),
    Int(num_bigint::BigInt),
    Syntax(std::rc::Rc<syntax_value::SyntaxValue>),
}

/// The snapshot form of a node. In local storage, an application's unused `c` and `d` cache its head and arity.
#[derive(Clone, Copy, Eq, Pod, Zeroable, Hash, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl PartialEq for Node {
    /// Field by field, compared in three words.
    #[inline(always)]
    fn eq(&self, o: &Node) -> bool {
        let w = |n: &Node| (n.tag as u64 | (n.a as u64) << 32, n.b as u64 | (n.c as u64) << 32, n.d);
        w(self) == w(o)
    }
}

pub(crate) const T_BVAR: u32 = 0;
pub(crate) const T_FVAR: u32 = 1;
const T_MVAR: u32 = 2;
const T_SORT: u32 = 3;
const T_CONST: u32 = 4;
pub(crate) const T_APP: u32 = 5;
pub(crate) const T_LAM: u32 = 6;
pub(crate) const T_PI: u32 = 7;
pub(crate) const T_LET: u32 = 8;
const T_NAT: u32 = 9;
const T_BIGNAT: u32 = 10;
const T_STR: u32 = 11;
pub(crate) const T_PROJ: u32 = 12;
pub(crate) const T_MDATA: u32 = 13;

impl Node {
    #[inline]
    fn canonical(mut self) -> Self {
        if self.tag == T_APP { self.c = 0; self.d = 0; }
        self
    }

    pub fn of(e: E) -> Node {
        let n = |tag, a, b, c, d| Node { tag, a, b, c, d };
        match e {
            E::BVar(i) => n(T_BVAR, i, 0, 0, 0),
            E::FVar(i) => n(T_FVAR, i, 0, 0, 0),
            E::MVar(i) => n(T_MVAR, i, 0, 0, 0),
            E::Sort(l) => n(T_SORT, l.0, 0, 0, 0),
            E::Const(c, us) => n(T_CONST, c.0, us.0, 0, 0),
            E::App(f, a) => n(T_APP, f.0, a.0, 0, 0),
            E::Lam(x, bi, t, b) => n(T_LAM | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Pi(x, bi, t, b) => n(T_PI | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Let(x, t, v, b, nd) => n(T_LET | (nd as u32) << 8, x.0, t.0, v.0, b.0),
            E::Nat(k) => n(T_NAT, k as u32, (k >> 32) as u32, 0, 0),
            E::BigNat(i) => n(T_BIGNAT, i, 0, 0, 0),
            E::Str(i) => n(T_STR, i, 0, 0, 0),
            E::Proj(s, ProjIndex::Small(i), x) => n(T_PROJ, s.0, i, x.0, 0),
            E::Proj(s, ProjIndex::Big(i), x) => n(T_PROJ, s.0, i, x.0, 1),
            E::MData(kv, x) => n(T_MDATA, kv.0, x.0, 0, 0),
        }
    }
    #[inline]
    pub fn view(&self) -> E { NodeFields::view(self) }
}

/// Read the fields needed by a node operation directly in both representations.
trait NodeFields {
    fn tag(&self) -> u32;
    fn a(&self) -> u32;
    fn b(&self) -> u32;
    fn c(&self) -> u32;
    fn d(&self) -> u32;

    #[inline]
    fn same_term(&self, n: &Node) -> bool {
        let prefix = u64::from(self.tag()) | (u64::from(self.a()) << 32);
        let expected = u64::from(n.tag) | (u64::from(n.a) << 32);
        prefix == expected && self.b() == n.b
            && (n.tag == T_APP || (self.c() == n.c && self.d() == n.d))
    }

    #[inline]
    fn application(&self) -> Option<(Expr, Expr)> {
        (self.tag() == T_APP).then(|| (Expr(self.a()), Expr(self.b())))
    }

    #[inline]
    fn view(&self) -> E {
        let bi = || BI::of_code((self.tag() >> 8) as u8);
        match self.tag() & 0xff {
            T_BVAR => E::BVar(self.a()),
            T_FVAR => E::FVar(self.a()),
            T_MVAR => E::MVar(self.a()),
            T_SORT => E::Sort(Level(self.a())),
            T_CONST => E::Const(Name(self.a()), Levels(self.b())),
            T_APP => E::App(Expr(self.a()), Expr(self.b())),
            T_LAM => E::Lam(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_PI => E::Pi(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_LET => E::Let(Name(self.a()), Expr(self.b()), Expr(self.c()), Expr(self.d()), (self.tag() >> 8) != 0),
            T_NAT => E::Nat(self.a() as u64 | (self.b() as u64) << 32),
            T_BIGNAT => E::BigNat(self.a()),
            T_STR => E::Str(self.a()),
            T_PROJ => {
                let index = if self.d() == 0 { ProjIndex::Small(self.b()) } else { ProjIndex::Big(self.b()) };
                E::Proj(Name(self.a()), index, Expr(self.c()))
            }
            T_MDATA => E::MData(KV(self.a()), Expr(self.b())),
            _ => unreachable!("bad node tag"),
        }
    }
}

impl NodeFields for Node {
    #[inline] fn tag(&self) -> u32 { self.tag }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

/// Live terms need only a 16-bit tag: the opcode is in the low byte and binder
/// information in the next byte. All child IDs and cached spine fields stay full-width.
#[derive(Clone, Copy)]
#[repr(C, packed(2))]
struct StoredNode {
    tag: u16,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

impl StoredNode {
    #[inline]
    fn pack(n: Node) -> Self {
        debug_assert!(u16::try_from(n.tag).is_ok());
        Self { tag: n.tag as u16, a: n.a, b: n.b, c: n.c, d: n.d }
    }

    #[inline]
    fn unpack(self) -> Node {
        Node { tag: u32::from(self.tag), a: self.a, b: self.b, c: self.c, d: self.d }
    }

    /// The hash of the node interned as this one: an application's without its cached spine.
    #[inline]
    fn hash(&self) -> u32 {
        let mut n = self.unpack();
        if n.tag == T_APP { (n.c, n.d) = (0, 0); }
        hash_node(&n)
    }
}

impl NodeFields for StoredNode {
    #[inline] fn tag(&self) -> u32 { u32::from(self.tag) }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

pub const F_FVAR: u32 = 1;
pub const F_MVAR: u32 = 2;
pub const F_LMVAR: u32 = 4;
pub const F_LPARAM: u32 = 8;
pub const F_LET: u32 = 16;
pub const F_PROJ: u32 = 32;
pub const F_MDATA: u32 = 64;
const F_WIDE_PROJ: u32 = 128;

/// Cached data of a node: its hash and `(loose bvar range << 8) | flags`.
#[derive(Clone, Copy, PartialEq, Eq, Pod, Zeroable, Debug, Default)]
#[repr(C)]
pub struct Info {
    pub hash: u32,
    pub data: u32,
}

/// Flags and loose bound variable range used by expression traversals.
#[derive(Clone, Copy)]
pub struct Properties(u32);

impl Properties {
    pub fn lbr(self) -> u32 {
        self.0 >> 8
    }
    pub fn flags(self) -> u32 {
        self.0 & 0xff
    }
}

pub fn hash_node(n: &Node) -> u32 {
    let mut h: u64 = (n.tag as u64) ^ ((n.a as u64) << 32);
    h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= (n.b as u64) | ((n.c as u64) << 32);
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 31;
    h ^= n.d as u64;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^= h >> 29;
    (h >> 32) as u32
}

/// Linear probing over local node indices and hash fingerprints. Empty slots are zero; occupied slots hold
/// the one-based index below the hash bits outside the mask, the smallest power of two minus one that covers the
/// table. A hash's probe starts at its bits under the mask scaled to the table. Full equality resolves collisions.
struct LocalTable {
    slots: Vec<u32>,
    len: usize,
    mask: u32,
    /// The number of bits under `mask`.
    bits: u32,
}

impl LocalTable {
    fn new() -> LocalTable {
        LocalTable::with_capacity(1 << 12)
    }
    fn with_capacity(cap: usize) -> LocalTable {
        let bits = cap.next_power_of_two().trailing_zeros();
        LocalTable { slots: vec![0; cap], len: 0, mask: ((1u64 << bits) - 1) as u32, bits }
    }
    /// The slot where the probe for hash `h` starts.
    #[inline(always)]
    fn home(&self, h: u32) -> usize {
        ((u64::from(h & self.mask) * self.slots.len() as u64) >> self.bits) as usize
    }
    /// The local index of a node equal to `n`, or the slot where it would go.
    #[inline(always)]
    fn find(&self, h: u32, n: &Node, nodes: &[StoredNode]) -> Result<u32, usize> {
        let fingerprint = h & !self.mask;
        let mut i = self.home(h);
        loop {
            let s = self.slots[i];
            if s == 0 {
                return Err(i);
            }
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < nodes.len() && nodes[id].same_term(n) {
                return Ok(id as u32);
            }
            i += 1;
            if i == self.slots.len() { i = 0; }
        }
    }
    /// Record local index `idx` with hash `h` at the empty `slot` returned by `find`.
    #[inline]
    fn insert(&mut self, slot: usize, h: u32, idx: u32, hashes: impl Iterator<Item = u32>) {
        self.slots[slot] = (idx + 1) | (h & !self.mask);
        self.len += 1;
        // Large declarations keep the index at most 75% full, and grow it in steps of half its size or a third, so
        // that a declaration of tens of millions of terms commits at most half again the array it needs. The small
        // tables double and retain spare buckets for their frequent unsuccessful probes.
        let cap = self.slots.len();
        if cap < 1 << 25 {
            if self.len * 2 > cap { self.rebuild(if cap < 1 << 24 { cap * 2 } else { Self::step(cap) }, hashes); }
        } else if self.len * 4 > cap * 3 {
            self.rebuild(Self::step(cap), hashes);
        }
    }
    /// The capacity after `cap` past the doubling sizes: alternately half again a power of two and the next power.
    fn step(cap: usize) -> usize {
        if cap.is_power_of_two() { cap / 2 * 3 } else { cap / 3 * 4 }
    }
    /// Re-insert the nodes in ID order into a table of `cap` slots.
    fn rebuild(&mut self, cap: usize, hashes: impl Iterator<Item = u32>) {
        // Release the old index before allocating its replacement.
        drop(std::mem::take(&mut self.slots));
        *self = LocalTable::with_capacity(cap);
        for (idx, hash) in hashes.enumerate() {
            let mut i = self.home(hash);
            while self.slots[i] != 0 {
                i += 1;
                if i == cap { i = 0; }
            }
            self.slots[i] = (idx as u32 + 1) | (hash & !self.mask);
            self.len += 1;
        }
    }
}

/// Immutable dependency nodes. All node reads borrow this owner, so releasing the
/// mapping between modules cannot overlap a borrow of its contents.
pub struct BaseNodes {
    nodes: std::ptr::NonNull<[Node]>,
    image: Option<memmap2::Mmap>,
}

// SAFETY: a base contains immutable nodes, backed by its owned mapping or by a static slice.
unsafe impl Send for BaseNodes {}
unsafe impl Sync for BaseNodes {}

impl BaseNodes {
    pub fn from_static(nodes: &'static [Node]) -> Self {
        Self { nodes: std::ptr::NonNull::from(nodes), image: None }
    }

    pub(crate) fn from_snapshot(image: Option<memmap2::Mmap>, prefix: Option<usize>) -> Self {
        let nodes: &[Node] = image.as_ref().map_or(&[], |map| bytemuck::cast_slice(&map[..]));
        let nodes = std::ptr::NonNull::from(&nodes[..prefix.unwrap_or(nodes.len())]);
        Self { nodes, image }
    }

    pub(crate) fn release_pages(&mut self) {
        if let Some(image) = &mut self.image {
            // SAFETY: this owner exclusively borrows the mapped range. Snapshot writers
            // replace the file by rename, so subsequent faults restore the same nodes.
            unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }.expect("release dependency node pages");
        }
    }
}

impl Default for BaseNodes {
    fn default() -> Self { Self::from_static(&[]) }
}

impl std::ops::Deref for BaseNodes {
    type Target = [Node];

    #[inline]
    fn deref(&self) -> &[Node] {
        // SAFETY: the node slice is static or comes from the immutable mapping owned by self.
        unsafe { self.nodes.as_ref() }
    }
}

/// The dependency terms and their lookup tables.
#[derive(Default)]
pub struct Base<'a> {
    pub nodes: BaseNodes,
    pub info: &'a [Info],
    pub properties: &'a [u16],
    /// Open-addressing index of `nodes` by hash, with fingerprints above `id + 1`, 0 empty.
    pub table: &'a [u32],
}

/// The first id of the persistent segment of levels, level lists, big numbers and strings: what
/// [`crate::env::Store::persist`] copies there outlives the declaration that made it. Persisted terms have ids
/// from `base + LOCAL_CAP`, after the declaration's own.
pub const PERSIST_BASE: u32 = 1 << 30;
/// The index range reserved for terms local to a declaration or the ingest of an environment.
pub const LOCAL_CAP: usize = 1 << 28;

/// The terms (or their data) made after the environment: a declaration's from index 0, the persisted ones from
/// `LOCAL_CAP`, in one mapping whose pages are committed when written, so one subtraction finds either.
struct Slab<T: Copy> {
    mapping: std::sync::Arc<SlabMapping<T>>,
    ptr: *mut T,
    len: usize,
    plen: std::cell::Cell<usize>,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
}

/// The owner of a slab reservation. A persisted prefix keeps it mapped after the writer leaves.
struct SlabMapping<T> {
    ptr: *mut T,
    bytes: usize,
}

// SAFETY: the mapping owner provides no data access. Slab has exclusive access to its local segment
// and appends its persisted entries. Readers can only borrow initialized persisted entries.
unsafe impl<T: Send> Send for SlabMapping<T> {}
unsafe impl<T: Sync> Sync for SlabMapping<T> {}

impl<T> Drop for SlabMapping<T> {
    fn drop(&mut self) {
        // SAFETY: the reservation is unmapped by its last owner.
        unsafe { libc::munmap(self.ptr.cast(), self.bytes); }
    }
}

/// A read-only prefix of the terms persisted at the time it was taken.
struct PersistedSlab<T> {
    mapping: std::sync::Arc<SlabMapping<T>>,
    len: usize,
}

impl<T> PersistedSlab<T> {
    fn as_slice(&self) -> &[T] {
        // SAFETY: the writer initialized the prefix before it was shared and never overwrites it.
        unsafe { std::slice::from_raw_parts(self.mapping.ptr.add(LOCAL_CAP), self.len) }
    }
}

impl<T: Copy> Slab<T> {
    fn new(persistent_capacity: usize) -> Slab<T> {
        let bytes = (LOCAL_CAP + persistent_capacity) * std::mem::size_of::<T>();
        // SAFETY: an anonymous private mapping, owned by the slab and unmapped when it is dropped.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(p != libc::MAP_FAILED, "mapping the term store");
        let ptr = p.cast::<T>();
        Slab { mapping: std::sync::Arc::new(SlabMapping { ptr, bytes }), ptr, len: 0, plen: std::cell::Cell::new(0), persistent_capacity, truncated: 0 }
    }
    #[inline(always)]
    fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen.get()));
        // SAFETY: `i` is below `len` or in the persisted part, both written and inside the mapping.
        unsafe { &*self.ptr.add(i) }
    }
    fn len(&self) -> usize {
        self.len
    }
    fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        // SAFETY: inside the mapping's local part.
        unsafe { self.ptr.add(self.len).write(x) };
        self.len += 1;
    }
    fn truncate(&mut self, n: usize) {
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
    }
    fn release_unused(&mut self) {
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        let size = std::mem::size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let begin = (self.len * size).max(1 << 20).div_ceil(page) * page;
        let end = (self.truncated * size).div_ceil(page) * page;
        if begin < end {
            // SAFETY: whole pages of this slab's private mapping, beyond its live local prefix and
            // before the persistent segment. Slab elements are Copy and require no destruction.
            let result = unsafe { libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, libc::MADV_DONTNEED) };
            assert_eq!(result, 0, "release unused term pages: {}", std::io::Error::last_os_error());
        }
        self.truncated = self.len;
    }
    fn local(&self) -> &[T] {
        // SAFETY: the first `len` entries are written.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
    fn persisted(&self) -> &[T] {
        // SAFETY: the `plen` entries from `LOCAL_CAP` are written.
        unsafe { std::slice::from_raw_parts(self.ptr.add(LOCAL_CAP), self.plen.get()) }
    }
    fn persisted_prefix(&self) -> PersistedSlab<T> {
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen.get() }
    }

    fn persist(&mut self, x: T) {
        self.persist_shared(x);
    }
    /// Append `x` to the persistent segment through `&self`. Sound because the slab is a fixed
    /// mmap reservation and writes occur strictly past `LOCAL_CAP + plen`.
    fn persist_shared(&self, x: T) {
        let plen = self.plen.get();
        debug_assert!(plen < self.persistent_capacity);
        // SAFETY: the caller reserves this index in the mapping's persistent part.
        unsafe { self.ptr.add(LOCAL_CAP + plen).write(x) };
        self.plen.set(plen + 1);
    }
}

const CHUNK_BASE: usize = 64;
const CHUNK_SLOTS: usize = 26;

/// Append-only fixed-address arena for persisted pool values, allowing `&self` appends without
/// invalidating `&T` references to earlier elements.
struct ChunkedArena<T> {
    chunks: [std::cell::Cell<*mut std::mem::MaybeUninit<T>>; CHUNK_SLOTS],
    len: std::cell::Cell<usize>,
}

impl<T> ChunkedArena<T> {
    fn new() -> Self {
        Self {
            chunks: [const { std::cell::Cell::new(std::ptr::null_mut()) }; CHUNK_SLOTS],
            len: std::cell::Cell::new(0),
        }
    }
    #[inline]
    fn len(&self) -> usize {
        self.len.get()
    }
    #[inline]
    fn chunk_pos(idx: usize) -> (usize, usize) {
        let shifted = idx + CHUNK_BASE;
        let c = (usize::BITS - 1 - shifted.leading_zeros()) as usize - 6;
        let off = shifted - (CHUNK_BASE << c);
        (c, off)
    }
    fn push_shared(&self, val: T) -> usize {
        let idx = self.len.get();
        let (c, off) = Self::chunk_pos(idx);
        let mut ptr = self.chunks[c].get();
        if ptr.is_null() {
            let cap = CHUNK_BASE << c;
            ptr = if std::mem::size_of::<T>() == 0 {
                std::ptr::NonNull::dangling().as_ptr()
            } else {
                let layout = std::alloc::Layout::array::<std::mem::MaybeUninit<T>>(cap).expect("arena layout");
                let raw = unsafe { std::alloc::alloc(layout).cast::<std::mem::MaybeUninit<T>>() };
                if raw.is_null() { std::alloc::handle_alloc_error(layout); }
                raw
            };
            self.chunks[c].set(ptr);
        }
        // SAFETY: `off < (CHUNK_BASE << c)` and `idx == self.len`, so this slot is uninitialized and unaliased.
        unsafe { (*ptr.add(off)).write(val); }
        self.len.set(idx + 1);
        idx
    }
    #[inline]
    fn get(&self, idx: usize) -> &T {
        assert!(idx < self.len.get(), "persisted pool index out of bounds");
        let (c, off) = Self::chunk_pos(idx);
        // SAFETY: `idx < self.len`, so the slot was initialized and is never moved or mutated.
        unsafe { (*self.chunks[c].get().add(off)).assume_init_ref() }
    }
}

impl<T> Drop for ChunkedArena<T> {
    fn drop(&mut self) {
        let len = self.len.get();
        for idx in 0..len {
            let (c, off) = Self::chunk_pos(idx);
            unsafe { (*self.chunks[c].get().add(off)).assume_init_drop(); }
        }
        if std::mem::size_of::<T>() != 0 {
            for (c, cell) in self.chunks.iter().enumerate() {
                let ptr = cell.get();
                if !ptr.is_null() {
                    let layout = std::alloc::Layout::array::<std::mem::MaybeUninit<T>>(CHUNK_BASE << c).expect("arena layout");
                    unsafe { std::alloc::dealloc(ptr.cast(), layout); }
                }
            }
        }
    }
}

/// Big numbers or strings: those of the environment and the current declaration, from 0, and the persisted
/// ones, from `PERSIST_BASE`. Each value has one index, so that equal literals are one term, as Lean's `Expr`
/// equality compares literals by value.
pub struct Pool<T> {
    local: Vec<T>,
    persisted: ChunkedArena<T>,
    /// Pool indices, built on first use; values stay in their owning segments.
    index: std::cell::RefCell<Option<hashbrown::HashTable<u32>>>,
    /// Whether a new value is added to the persistent segment ([`Exprs::persist_closed`]).
    persists_new: bool,
}

impl<T> Pool<T> {
    fn value<'a>(local: &'a [T], persisted: &'a ChunkedArena<T>, i: u32) -> &'a T {
        if i >= PERSIST_BASE { persisted.get((i - PERSIST_BASE) as usize) } else { &local[i as usize] }
    }
}

impl<T: Eq + std::hash::Hash> Pool<T> {
    pub fn new(local: Vec<T>) -> Pool<T> {
        Pool { local, persisted: ChunkedArena::new(), index: std::cell::RefCell::new(None), persists_new: false }
    }
    /// The number of entries outside the persistent segment.
    pub fn len(&self) -> usize {
        self.local.len()
    }
    fn build_index<'a>(local: &[T], persisted: &ChunkedArena<T>, slot: &'a mut Option<hashbrown::HashTable<u32>>) -> &'a mut hashbrown::HashTable<u32> {
        slot.get_or_insert_with(|| {
            let mut index = hashbrown::HashTable::with_capacity(local.len() + persisted.len());
            let value = |i| Self::value(local, persisted, i);
            for i in (0..local.len() as u32).chain((0..persisted.len() as u32).map(|i| PERSIST_BASE + i)) {
                let hash = rustc_hash::FxBuildHasher.hash_one(value(i));
                index.entry(hash, |&j| value(j) == value(i), |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
            }
            index
        })
    }
    /// The index of `x`, added if it is new.
    pub fn intern(&mut self, x: T) -> u32 {
        let index = Self::build_index(&self.local, &self.persisted, self.index.get_mut());
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = index.find(hash, |&i| Self::value(&self.local, &self.persisted, i) == &x) {
            return i;
        }
        let i = if self.persists_new {
            PERSIST_BASE + self.persisted.push_shared(x) as u32
        } else {
            self.local.push(x);
            self.local.len() as u32 - 1
        };
        let (local, persisted) = (&self.local, &self.persisted);
        index.insert_unique(hash, i,
            |&j| rustc_hash::FxBuildHasher.hash_one(Self::value(local, persisted, j)));
        i
    }
    pub fn truncate(&mut self, n: usize) {
        if let Some(index) = self.index.get_mut() {
            for (i, x) in self.local.iter().enumerate().skip(n) {
                // A value persisted since keeps its persisted index.
                if let Ok(entry) = index.find_entry(rustc_hash::FxBuildHasher.hash_one(x), |&j| j == i as u32) {
                    entry.remove();
                }
            }
        }
        self.local.truncate(n)
    }
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.local.iter()
    }
    fn persist(&mut self, x: T) -> u32 {
        let index = Self::build_index(&self.local, &self.persisted, self.index.get_mut());
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = index.find(hash, |&i| Self::value(&self.local, &self.persisted, i) == &x)
            && i >= PERSIST_BASE
        {
            return i;
        }
        let idx = self.persisted.push_shared(x) as u32;
        let i = PERSIST_BASE + idx;
        let (local, persisted) = (&self.local, &self.persisted);
        let value = |j| Self::value(local, persisted, j);
        index.entry(hash, |&j| value(j) == value(i),
            |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
        i
    }
    /// Intern `x` into the persistent segment through `&self`.
    pub(crate) fn persist_shared(&self, x: T) -> u32 {
        let mut slot = self.index.borrow_mut();
        let index = Self::build_index(&self.local, &self.persisted, &mut slot);
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = index.find(hash, |&i| Self::value(&self.local, &self.persisted, i) == &x)
            && i >= PERSIST_BASE
        {
            return i;
        }
        let idx = self.persisted.push_shared(x) as u32;
        let i = PERSIST_BASE + idx;
        let value = |j| Self::value(&self.local, &self.persisted, j);
        index.entry(hash, |&j| value(j) == value(i),
            |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
        i
    }
}

impl<T> std::ops::Index<usize> for Pool<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        if i >= PERSIST_BASE as usize { self.persisted.get(i - PERSIST_BASE as usize) } else { &self.local[i] }
    }
}

impl<'a, T> IntoIterator for &'a Pool<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.local.iter()
    }
}

/// The expressions available to a reader at publication. Persistent IDs keep the same meaning
/// while the writer elaborates later declarations.
pub(crate) struct PublishedExpressions {
    base: std::sync::Arc<BaseNodes>,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    persisted: PersistedSlab<StoredNode>,
    persisted_properties: PersistedSlab<u32>,
}

impl PublishedExpressions {
    pub(crate) fn at(&self, expr: Expr) -> Option<(Node, Properties)> {
        let index = expr.0 as usize;
        if let Some(&node) = self.base.get(index) {
            let short = self.base_properties[index];
            let properties = if short == u16::MAX { self.base_info[index].data } else { u32::from(short) };
            return Some((node, Properties(properties)));
        }
        let index = index.checked_sub(self.base.len() + LOCAL_CAP)?;
        let node = self.persisted.as_slice().get(index)?.unpack();
        let properties = self.persisted_properties.as_slice()[index];
        Some((node, Properties(properties)))
    }
}

pub struct Exprs {
    base_nodes: std::sync::Arc<BaseNodes>,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    base_table: &'static [u32],
    base_id_mask: u32,
    nodes: Slab<StoredNode>,
    properties: Slab<u32>,
    local: LocalTable,
    /// The index of the persisted terms: all of them, or in a lane those it persisted itself (`zygote_index`).
    pindex: std::cell::RefCell<PersistedIndex>,
    /// In a lane, the index of the terms the zygote had persisted when it forked the lane: read, never written, so
    /// the lane does not copy its pages ([`Exprs::layer_for_lane`]).
    zygote_index: Option<PersistedIndex>,
    /// Direct-mapped cache in front of both tables: the last node interned per hash slot, as its id plus one (0 for
    /// none). It starts at `1 << CACHE_MIN_BITS` slots and grows fourfold, emptied, each time interning missed it more
    /// often than it has slots, up to `1 << FRONT_BITS`: a short-lived store (a realization's, a kernel request's)
    /// zeroes a few pages, not a table sized for a module's terms.
    front: Box<[std::cell::Cell<u32>]>,
    /// The shift of a hash that leaves its front slot: 32 minus the front's bits.
    front_shift: u32,
    front_misses: usize,
    /// Results of instantiating one bound variable, by body and value (see [`Exprs::inst1_get`]): grown fourfold
    /// whenever it is half full.
    inst1: Box<[[u32; 4]]>,
    inst1_shift: u32,
    inst1_puts: usize,
    inst1_gen: u32,
    pub bignats: Pool<BigUint>,
    pub strs: Pool<Box<str>>,
    /// The metadata maps (of the environment's terms, the compiler's `borrowed` annotations).
    pub kvs: Pool<Box<[(Name, KVal)]>>,
    base_len: u32,
    /// Counts of the names, levels, level lists, big numbers and strings the
    /// base can mention: a node mentioning a later one is not in the base.
    pub base_limits: [u32; 5],
    checkpoint: (usize, usize, usize, usize),
    /// The persisted terms the current declaration has counted as made: those it persisted and those it used by
    /// interning. Its first use of any other persisted term (made by an earlier declaration, the zygote, a module the
    /// lane elaborated before, or by decoding an imported constant) counts as making it, as it would have made the
    /// term had it not been persisted: what a declaration counts does not depend on what its process did before
    /// (ideas/heartbeats.md, rule 6).
    owned: Vec<u64>,
    /// The words of `owned` with a bit set, to clear.
    owned_words: Vec<u32>,
    /// The current declaration's first uses of persisted terms it did not make.
    first_uses: usize,
    /// Whether a closed node (no free variable or metavariable, all its parts lasting) is made in the persistent
    /// segment ([`Exprs::persist_closed`]).
    closed_persisted: bool,
    /// The closed nodes made in the persistent segment since the checkpoint ([`Exprs::made_len`]).
    closed_made: usize,
}

impl Exprs {
    /// The structure census's bytes of a stored node: the node and its properties.
    pub fn census_node_bytes() -> usize { std::mem::size_of::<StoredNode>() + 4 }

    pub fn new(base: Base<'static>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
        assert_eq!(base.nodes.len(), base.info.len(), "a base with a node count unlike its info count");
        assert_eq!(base.nodes.len(), base.properties.len());
        let base_len = u32::try_from(base.nodes.len()).expect("the base fits in an expression ID");
        let first_persisted = base_len.checked_add(LOCAL_CAP as u32).expect("space for local expression IDs");
        // Keep the rest of the expression ID space available. The reservation and backing file are sparse.
        let persistent_capacity = (EXPR_ID_END - first_persisted) as usize;
        assert!(persistent_capacity > 0, "space for persistent expression IDs");
        let mut e = Exprs {
            base_nodes: std::sync::Arc::new(base.nodes),
            base_info: base.info,
            base_properties: base.properties,
            base_table: base.table,
            base_id_mask: index_mask(base_len),
            nodes: Slab::new(persistent_capacity),
            properties: Slab::new(persistent_capacity),
            local: LocalTable::new(),
            pindex: std::cell::RefCell::new(PersistedIndex::new(0)),
            zygote_index: None,
            front: (0..(1 << CACHE_MIN_BITS)).map(|_| std::cell::Cell::new(0)).collect(),
            front_shift: 32 - CACHE_MIN_BITS,
            front_misses: 0,
            inst1: vec![[0; 4]; 1 << CACHE_MIN_BITS].into_boxed_slice(),
            inst1_shift: 64 - CACHE_MIN_BITS,
            inst1_puts: 0,
            inst1_gen: 1,
            bignats: Pool::new(bignats),
            strs: Pool::new(strs),
            kvs: Pool::new(kvs),
            base_len,
            base_limits: [u32::MAX; 5],
            checkpoint: (0, 0, 0, 0),
            owned: Vec::new(),
            owned_words: Vec::new(),
            first_uses: 0,
            closed_persisted: false,
            closed_made: 0,
        };
        e.checkpoint = (0, e.bignats.len(), e.strs.len(), e.kvs.len());
        e
    }
    #[inline(always)]
    pub fn node(&self, e: Expr) -> Node {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { *self.base_nodes.get_unchecked(e.0 as usize) }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).unpack()
        }
    }
    #[inline(always)]
    pub fn get(&self, e: Expr) -> E {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).view() }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).view()
        }
    }
    #[inline]
    pub(crate) fn app_children(&self, e: Expr) -> Option<(Expr, Expr)> {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).application() }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).application()
        }
    }
    #[inline]
    fn same_term(&self, e: Expr, n: &Node) -> bool {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).same_term(n) }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).same_term(n)
        }
    }
    #[inline(always)]
    pub fn properties(&self, e: Expr) -> Properties {
        if e.0 < self.base_len {
            let id = e.0 as usize;
            // SAFETY: both slices have one entry per base node.
            let short = unsafe { *self.base_properties.get_unchecked(id) };
            if short == u16::MAX {
                return Properties(unsafe { self.base_info.get_unchecked(id).data });
            }
            Properties(u32::from(short))
        } else {
            Properties(*self.properties.at((e.0 - self.base_len) as usize))
        }
    }
    /// The instantiation of `e`'s loose bound variable 0 by `v` made earlier in the declaration, if remembered, as the
    /// same `let` and β-redexes are reduced again and again. The memo is exact (linear probing), so that whether a
    /// traversal runs depends on the declaration's terms alone, not on term numbering or earlier declarations
    /// (ideas/heartbeats.md, rule 6); a probe is a traversal's visit of the root.
    #[inline]
    pub fn inst1_get(&self, e: Expr, v: Expr) -> Option<Expr> {
        crate::units::unit(crate::units::Path::Traverse);
        let mask = self.inst1.len() - 1;
        let mut i = self.inst1_slot(e, v);
        loop {
            let [a, b, r, g] = self.inst1[i];
            if g != self.inst1_gen {
                return None;
            }
            if a == e.0 && b == v.0 {
                return Some(Expr(r));
            }
            i = (i + 1) & mask;
        }
    }
    #[inline]
    pub fn inst1_put(&mut self, e: Expr, v: Expr, r: Expr) {
        // At most half full: a miss scans few slots.
        if (self.inst1_puts + 1) * 2 > self.inst1.len() {
            self.grow_inst1();
        }
        if self.inst1_insert([e.0, v.0, r.0]) {
            self.inst1_puts += 1;
        }
    }
    /// Whether the entry was new.
    #[inline]
    fn inst1_insert(&mut self, [e, v, r]: [u32; 3]) -> bool {
        let mask = self.inst1.len() - 1;
        let mut i = self.inst1_slot(Expr(e), Expr(v));
        loop {
            let [a, b, _, g] = self.inst1[i];
            if g != self.inst1_gen || (a == e && b == v) {
                self.inst1[i] = [e, v, r, self.inst1_gen];
                return g != self.inst1_gen;
            }
            i = (i + 1) & mask;
        }
    }
    #[inline(never)]
    fn grow_inst1(&mut self) {
        let bits = 64 - self.inst1_shift + 2;
        let old = std::mem::replace(&mut self.inst1, vec![[0; 4]; 1 << bits].into_boxed_slice());
        self.inst1_shift = 64 - bits;
        let generation = self.inst1_gen;
        self.inst1_gen = 1;
        for [a, b, r, g] in old.iter().copied() {
            if g == generation {
                self.inst1_insert([a, b, r]);
            }
        }
    }
    #[inline]
    fn inst1_slot(&self, e: Expr, v: Expr) -> usize {
        ((e.0 as u64 | (v.0 as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.inst1_shift) as usize
    }
    /// Cache an application's head and argument count in its otherwise unused fields.
    #[inline]
    fn cache_spine(&self, mut n: Node) -> Node {
        if n.tag == T_APP {
            let (h, k) = self.app_head(Expr(n.a));
            n.c = h.0;
            n.d = k + 1;
        }
        n
    }
    /// The head of `e` and its number of arguments.
    #[inline]
    pub fn app_head(&self, e: Expr) -> (Expr, u32) {
        if e.0 >= self.base_len {
            let n = self.nodes.at((e.0 - self.base_len) as usize);
            return if u32::from(n.tag) == T_APP { (Expr(n.c), n.d) } else { (e, 0) };
        }
        let (mut e, mut k) = (e, 0);
        while let E::App(f, _) = self.get(e) {
            e = f;
            k += 1;
        }
        (e, k)
    }
    pub(crate) fn publish(&self) -> PublishedExpressions {
        PublishedExpressions {
            base: self.base_nodes.clone(), base_info: self.base_info, base_properties: self.base_properties,
            persisted: self.nodes.persisted_prefix(), persisted_properties: self.properties.persisted_prefix(),
        }
    }

    /// The number of terms in the persistent segment.
    pub fn persisted_len(&self) -> usize {
        self.nodes.plen.get()
    }
    /// Whether `e` outlives the declaration: it is in the environment, made before the checkpoint, or persisted.
    pub fn is_lasting(&self, e: Expr) -> bool {
        e.0 < self.base_len + self.checkpoint.0 as u32 || e.0 >= self.persist_start()
    }
    /// Whether `e` was made before the checkpoint (by the environment or before the declarations).
    pub fn is_before_checkpoint(&self, e: Expr) -> bool {
        e.0 < self.base_len + self.checkpoint.0 as u32
    }
    pub fn len(&self) -> usize {
        self.base_len as usize + self.nodes.len()
    }
    /// The size of the base's table.
    pub fn base_table_len(&self) -> usize {
        self.base_table.len()
    }
    /// Write canonical snapshot nodes in id order, excluding application spine caches.
    pub fn write_nodes(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(&self.base_nodes))?;
        let mut buffer = Vec::with_capacity(4096);
        for chunk in self.nodes.local().chunks(4096) {
            buffer.clear();
            buffer.extend(chunk.iter().map(|n| n.unpack().canonical()));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// Write the base's info followed by the local hashes and properties in term-ID order.
    pub fn write_info(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(self.base_info))?;
        let mut buffer = Vec::with_capacity(4096);
        for (nodes, properties) in self.nodes.local().chunks(4096).zip(self.properties.local().chunks(4096)) {
            buffer.clear();
            buffer.extend(nodes.iter().zip(properties).map(|(node, &data)| Info { hash: node.hash(), data }));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// The hashes of the local terms, in ID order.
    pub fn local_hashes(&self) -> impl Iterator<Item = u32> + '_ {
        self.nodes.local().iter().map(StoredNode::hash)
    }
    pub fn snapshot_table(&self) -> Vec<u32> {
        let hashes = self.base_info.iter().map(|info| info.hash).chain(self.local_hashes());
        build_table(self.len(), hashes)
    }
    pub fn local_len(&self) -> usize {
        self.nodes.len()
    }
    /// The nodes made since the store began that `rewind` has not forgotten: the local ones and the closed ones made in
    /// the persistent segment since the checkpoint. The engine's heartbeats count them.
    pub fn made_len(&self) -> usize {
        self.nodes.len() + self.closed_made
    }
    pub fn is_base(&self, e: Expr) -> bool {
        e.0 < self.base_len
    }
    pub(crate) fn is_persisted(&self, e: Expr) -> bool {
        e.0 >= self.persist_start()
    }
    #[inline]
    pub fn lbr(&self, e: Expr) -> u32 {
        self.properties(e).lbr()
    }
    #[inline]
    pub fn flags(&self, e: Expr) -> u32 {
        self.properties(e).flags()
    }
    pub fn has_wide_projection(&self, e: Expr) -> bool {
        self.flags(e) & F_WIDE_PROJ != 0
    }
    pub fn has_fvar(&self, e: Expr) -> bool {
        self.flags(e) & F_FVAR != 0
    }
    pub fn has_mvar(&self, e: Expr) -> bool {
        self.flags(e) & F_MVAR != 0
    }
    pub fn has_lmvar(&self, e: Expr) -> bool {
        self.flags(e) & F_LMVAR != 0
    }
    pub fn has_any_mvar(&self, e: Expr) -> bool {
        self.flags(e) & (F_MVAR | F_LMVAR) != 0
    }
    pub fn has_lparam(&self, e: Expr) -> bool {
        self.flags(e) & F_LPARAM != 0
    }
    pub fn closed(&self, e: Expr) -> bool {
        self.lbr(e) == 0
    }

    /// The cached data of a node from its children's.
    fn compute_properties(&self, lv: &LevelStore, n: &Node) -> u32 {
        let lflags = |f: u8| {
            (if f & level::HAS_MVAR != 0 { F_LMVAR } else { 0 }) | (if f & level::HAS_PARAM != 0 { F_LPARAM } else { 0 })
        };
        let (lbr, flags) = match n.view() {
            E::BVar(i) => (i + 1, 0),
            E::FVar(_) => (0, F_FVAR),
            E::MVar(_) => (0, F_MVAR),
            E::Sort(l) => (0, lflags(lv.flags(l))),
            E::Const(_, us) => (0, lflags(lv.list_flags(us))),
            E::App(f, a) => {
                let (x, y) = (self.properties(f), self.properties(a));
                (x.lbr().max(y.lbr()), x.flags() | y.flags())
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                let (x, y) = (self.properties(t), self.properties(b));
                (x.lbr().max(y.lbr().saturating_sub(1)), x.flags() | y.flags())
            }
            E::Let(_, t, v, b, _) => {
                let (x, y, z) = (self.properties(t), self.properties(v), self.properties(b));
                (x.lbr().max(y.lbr()).max(z.lbr().saturating_sub(1)), x.flags() | y.flags() | z.flags() | F_LET)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => (0, 0),
            E::Proj(_, index, x) => {
                let x = self.properties(x);
                let index_flags = if matches!(index, ProjIndex::Big(_)) { F_WIDE_PROJ } else { 0 };
                (x.lbr(), x.flags() | F_PROJ | index_flags)
            }
            E::MData(_, x) => {
                let x = self.properties(x);
                (x.lbr(), x.flags() | F_MDATA)
            }
        };
        (lbr.min(0xff_ffff) << 8) | flags
    }

    fn base_find(&self, n: &Node, h: u32) -> Option<Expr> {
        let t = self.base_table;
        if t.is_empty() {
            return None;
        }
        let mask = t.len() - 1;
        let fingerprint = h & !self.base_id_mask;
        let mut i = h as usize & mask;
        loop {
            let s = t[i];
            if s == 0 {
                return None;
            }
            // A different fingerprint decodes beyond the base, so the node's bound check rejects it.
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < self.base_nodes.len() && self.base_nodes[id] == *n {
                return Some(Expr(id as u32));
            }
            i = (i + 1) & mask;
        }
    }

    /// Whether `n` can be a node of the base (all its parts are).
    #[inline]
    fn may_be_base(&self, n: &Node) -> bool {
        let b = self.base_len;
        let [names, levels, lists, nats, strs] = self.base_limits;
        match n.tag & 0xff {
            T_BVAR | T_NAT => true,
            T_FVAR | T_MVAR => false,
            T_SORT => n.a < levels,
            T_CONST => n.a < names && n.b < lists,
            T_APP => n.a < b && n.b < b,
            T_LAM | T_PI => n.a < names && n.b < b && n.c < b,
            T_LET => n.a < names && n.b < b && n.c < b && n.d < b,
            T_BIGNAT => n.a < nats,
            T_STR => n.a < strs,
            T_PROJ => n.a < names && n.c < b && (n.d == 0 || n.b < nats),
            T_MDATA => false,
            _ => true,
        }
    }

    #[inline]
    pub fn intern(&mut self, lv: &LevelStore, n: Node) -> Expr {
        crate::units::unit(crate::units::Path::Store);
        let h = hash_node(&n);
        let f = self.front[(h >> self.front_shift) as usize].get();
        // The front holds only the terms the declaration interned or made (it is emptied at each checkpoint and rewind,
        // and decoding an imported constant does not fill it), so a persisted term found there is the declaration's
        // already (`note_persisted_use`).
        if f != 0 && self.same_term(Expr(f - 1), &n) {
            return Expr(f - 1);
        }
        let e = self.intern_slow(lv, n, h);
        self.front_misses += 1;
        if self.front_misses > self.front.len() && self.front.len() < FRONT_SIZE {
            self.grow_front();
        }
        self.front[(h >> self.front_shift) as usize].set(e.0 + 1);
        e
    }

    /// Whether the current declaration counted persisted term `idx` as made, marking it so.
    #[inline(always)]
    fn own(&mut self, idx: usize) -> bool {
        let (word, bit) = (idx / 64, 1u64 << (idx % 64));
        if word >= self.owned.len() {
            self.owned.resize((word + 1).next_power_of_two(), 0);
        }
        let w = self.owned[word];
        if w == 0 {
            self.owned_words.push(word as u32);
        }
        self.owned[word] = w | bit;
        w & bit != 0
    }

    /// A persisted term found by interning: the current declaration's first use of one it did not make counts as
    /// making it.
    #[inline(always)]
    fn note_persisted_use(&mut self, idx: usize) {
        if !self.own(idx) {
            self.first_uses += 1;
            crate::units::unit(crate::units::Path::Store);
        }
    }

    /// The current declaration persisted `e`, a term it made (and counted) or found persisted: its later uses of it
    /// are not first uses.
    pub(crate) fn note_persisted_by_declaration(&mut self, e: Expr) {
        if e.0 >= self.persist_start() {
            self.own((e.0 - self.persist_start()) as usize);
        }
    }

    /// The nodes the current declaration made, for the count: its new nodes and its first uses of persisted ones it did
    /// not make.
    pub fn made_nodes(&self) -> usize {
        self.made_len() + self.first_uses
    }

    #[inline(never)]
    fn grow_front(&mut self) {
        let bits = (32 - self.front_shift + 2).min(FRONT_BITS);
        self.front = (0..(1 << bits)).map(|_| std::cell::Cell::new(0)).collect();
        self.front_shift = 32 - bits;
        self.front_misses = 0;
    }

    #[inline(never)]
    fn intern_slow(&mut self, lv: &LevelStore, n: Node, h: u32) -> Expr {
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return e;
        }
        if self.nodes.plen.get() > 0 && !self.has_local_child(&n) && let Some(idx) = self.persisted_find_mut(h, &n) {
            self.note_persisted_use(idx as usize);
            return Expr(self.persist_start() + idx);
        }
        let slot = match self.local.find(h, &n, self.nodes.local()) {
            Ok(idx) => return Expr(self.base_len + idx),
            Err(slot) => slot,
        };
        crate::units::unit(crate::units::Path::Store);
        if self.closed_persisted && self.is_closed(lv, &n) {
            self.closed_made += 1;
            let e = self.intern_persisted(lv, n).expect("persistent expr segment full");
            // Made and counted by the declaration: its later uses of it are not first uses.
            self.note_persisted_by_declaration(e);
            return e;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = self.nodes.len() as u32;
        self.nodes.push(StoredNode::pack(self.cache_spine(n)));
        self.properties.push(properties);
        debug_assert_eq!(self.nodes.local()[idx as usize].hash(), h, "a stored term's hash is its interned node's");
        self.local.insert(slot, h, idx, self.nodes.local().iter().map(StoredNode::hash));
        Expr(self.base_len + idx)
    }

    /// Whether a child of `n` is a term of the current declaration (so `n` is not persisted).
    #[inline]
    fn has_local_child(&self, n: &Node) -> bool {
        let local = |x: u32| x >= self.base_len && x < self.persist_start();
        match n.tag & 0xff {
            T_APP => local(n.a) || local(n.b),
            T_LAM | T_PI => local(n.b) || local(n.c),
            T_LET => local(n.b) || local(n.c) || local(n.d),
            T_PROJ => local(n.c),
            T_MDATA => (n.a as usize >= self.checkpoint.3 && n.a < PERSIST_BASE) || local(n.b),
            _ => false,
        }
    }

    /// Whether `n` is closed: no free variable or metavariable, and its children, levels, literals and metadata all
    /// outlive the declaration.
    fn is_closed(&self, lv: &LevelStore, n: &Node) -> bool {
        let expr = |x: u32| x < self.base_len + self.checkpoint.0 as u32 || x >= self.persist_start();
        let pooled = |i: u32, at: usize| i >= PERSIST_BASE || (i as usize) < at;
        match n.tag & 0xff {
            T_FVAR | T_MVAR => false,
            T_SORT => lv.is_lasting(crate::level::Level(n.a)),
            T_CONST => lv.list_is_lasting(crate::level::Levels(n.b)),
            T_APP => expr(n.a) && expr(n.b),
            T_LAM | T_PI => expr(n.b) && expr(n.c),
            T_LET => expr(n.b) && expr(n.c) && expr(n.d),
            T_BIGNAT => pooled(n.a, self.checkpoint.1),
            T_STR => pooled(n.a, self.checkpoint.2),
            T_PROJ => expr(n.c) && (n.d == 0 || pooled(n.b, self.checkpoint.1)),
            T_MDATA => pooled(n.a, self.checkpoint.3) && expr(n.b),
            _ => true,
        }
    }
    /// From now on, a closed node, big number, string and metadata map is made in the persistent segment, so that the
    /// declaration's terms hold no copy of one: decoding a constant into the persistent segment mid-declaration
    /// (`Env::at`) or persisting an auxiliary declaration's terms (`Store::persist`) finds the declaration's node, and
    /// equal terms keep one id.
    pub fn persist_closed(&mut self) {
        self.closed_persisted = true;
        self.bignats.persists_new = true;
        self.strs.persists_new = true;
        self.kvs.persists_new = true;
    }

    /// The persisted node equal to `n`, whose children are all lasting, added if missing; `None` when the
    /// segment is full.
    pub(crate) fn intern_persisted(&mut self, lv: &LevelStore, n: Node) -> Option<Expr> {
        let h = hash_node(&n);
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return Some(e);
        }
        if let Some(e) = self.lasting_local(&n, h) {
            return Some(e);
        }
        if let Some(z) = &self.zygote_index
            && let Some(idx) = z.find(h, &n, self.nodes.persisted())
        {
            return Some(Expr(self.persist_start() + idx));
        }
        let slot = match self.pindex.get_mut().find_or_slot(h, &n, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.persist_start() + idx)),
            Err(slot) => slot,
        };
        let plen = self.nodes.plen.get();
        if plen == self.nodes.persistent_capacity {
            return None;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = plen as u32;
        self.nodes.persist(StoredNode::pack(self.cache_spine(n)));
        self.properties.persist(properties);
        self.pindex.get_mut().insert(slot, h, idx, self.nodes.persisted());
        let e = Expr(self.persist_start() + idx);
        // A local copy may sit in the front cache: from now on interning finds the persisted one.
        self.front[(h >> self.front_shift) as usize].set(e.0 + 1);
        Some(e)
    }
    /// The local node equal to `n` (hash `h`) made before the checkpoint, which outlives the declarations. With closed
    /// nodes persisted, no node made since is equal to a node being persisted.
    fn lasting_local(&self, n: &Node, h: u32) -> Option<Expr> {
        let idx = self.local.find(h, n, self.nodes.local()).ok()?;
        debug_assert!(!self.closed_persisted || (idx as usize) < self.checkpoint.0, "a persisted node equal to a node of the declaration");
        ((idx as usize) < self.checkpoint.0).then_some(Expr(self.base_len + idx))
    }
    /// Intern a lasting node into the persistent segment through `&self`, for lazy constant decoding.
    pub(crate) fn intern_persisted_shared(&self, lv: &LevelStore, n: Node) -> Option<Expr> {
        let h = hash_node(&n);
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return Some(e);
        }
        if let Some(e) = self.lasting_local(&n, h) {
            return Some(e);
        }
        if let Some(z) = &self.zygote_index
            && let Some(idx) = z.find(h, &n, self.nodes.persisted())
        {
            return Some(Expr(self.persist_start() + idx));
        }
        let mut pindex = self.pindex.borrow_mut();
        let slot = match pindex.find_or_slot(h, &n, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.persist_start() + idx)),
            Err(slot) => slot,
        };
        let plen = self.nodes.plen.get();
        if plen == self.nodes.persistent_capacity {
            return None;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = plen as u32;
        self.nodes.persist_shared(StoredNode::pack(self.cache_spine(n)));
        self.properties.persist_shared(properties);
        pindex.insert(slot, h, idx, self.nodes.persisted());
        Some(Expr(self.persist_start() + idx))
    }
    /// The position in the persistent segment of the persisted term equal to `n` (hash `h`): the zygote's, then this
    /// process's own.
    #[inline]
    fn persisted_find_mut(&mut self, h: u32, n: &Node) -> Option<u32> {
        let persisted = self.nodes.persisted();
        self.zygote_index.as_ref().and_then(|z| z.find(h, n, persisted)).or_else(|| self.pindex.get_mut().find(h, n, persisted))
    }
    /// In a lane just forked from the zygote: the persisted index becomes a read-only layer under a fresh one for the
    /// terms the lane persists, so that the lane's interning writes no page of the zygote's index.
    pub(crate) fn layer_for_lane(&mut self) {
        assert!(self.zygote_index.is_none(), "a lane forked from a lane");
        let own = PersistedIndex::new(self.nodes.plen.get());
        self.zygote_index = Some(std::mem::replace(self.pindex.get_mut(), own));
    }
    /// The id of the first persisted term.
    #[inline]
    fn persist_start(&self) -> u32 {
        self.base_len + LOCAL_CAP as u32
    }
    /// Intern the exact index. Wide indices share the natural literal pool.
    pub fn proj_index(&mut self, index: BigUint) -> ProjIndex {
        match u32::try_from(&index) {
            Ok(i) => ProjIndex::Small(i),
            Err(_) => ProjIndex::Big(self.bignats.intern(index)),
        }
    }

    pub fn proj_index_value(&self, index: ProjIndex) -> std::borrow::Cow<'_, BigUint> {
        match index {
            ProjIndex::Small(i) => std::borrow::Cow::Owned(i.into()),
            ProjIndex::Big(i) => std::borrow::Cow::Borrowed(&self.bignats[i as usize]),
        }
    }

    pub(crate) fn persist_proj_index(&mut self, index: ProjIndex) -> ProjIndex {
        match index {
            ProjIndex::Small(_) => index,
            ProjIndex::Big(i) => ProjIndex::Big(self.persist_bignat(i)),
        }
    }

    pub fn proj_index_hash(&self, index: ProjIndex) -> u64 {
        match index {
            ProjIndex::Small(i) => u64::from(i),
            ProjIndex::Big(i) => rustc_hash::FxBuildHasher.hash_one(&self.bignats[i as usize]),
        }
    }

    pub fn proj_index_cmp(&self, left: ProjIndex, right: ProjIndex) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (left, right) {
            (ProjIndex::Small(i), ProjIndex::Small(j)) => i.cmp(&j),
            (ProjIndex::Small(_), ProjIndex::Big(_)) => Ordering::Less,
            (ProjIndex::Big(_), ProjIndex::Small(_)) => Ordering::Greater,
            (ProjIndex::Big(i), ProjIndex::Big(j)) => self.bignats[i as usize].cmp(&self.bignats[j as usize]),
        }
    }

    pub fn proj_index_eq(&self, left: ProjIndex, right: ProjIndex) -> bool {
        left == right || match (left, right) {
            (ProjIndex::Big(i), ProjIndex::Big(j)) => self.bignats[i as usize] == self.bignats[j as usize],
            _ => false,
        }
    }

    pub(crate) fn persist_bignat(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.1 {
            return i;
        }
        let v = self.bignats[i as usize].clone();
        self.bignats.persist(v)
    }
    pub(crate) fn persist_str(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.2 {
            return i;
        }
        let v = self.strs[i as usize].clone();
        self.strs.persist(v)
    }
    pub(crate) fn persist_kv(&mut self, kv: KV) -> KV {
        if kv.0 >= PERSIST_BASE || (kv.0 as usize) < self.checkpoint.3 {
            return kv;
        }
        let v = self.kvs[kv.0 as usize].clone();
        KV(self.kvs.persist(v))
    }

    /// The first term id made after the checkpoint, and the numbers of big numbers and strings at it.
    pub fn checkpoint_lens(&self) -> (u32, u32, u32) {
        (self.base_len + self.checkpoint.0 as u32, self.checkpoint.1 as u32, self.checkpoint.2 as u32)
    }
    pub fn set_checkpoint(&mut self) {
        for c in &mut *self.front { *c.get_mut() = 0; }
        self.closed_made = 0;
        self.checkpoint = (self.nodes.len(), self.bignats.len(), self.strs.len(), self.kvs.len());
    }
    /// Forget the terms made since the checkpoint, and the first uses of persisted ones.
    pub fn rewind(&mut self) {
        for w in self.owned_words.drain(..) {
            self.owned[w as usize] = 0;
        }
        self.first_uses = 0;
        self.closed_made = 0;
        let (n, b, s, k) = self.checkpoint;
        self.nodes.truncate(n);
        self.properties.truncate(n);
        // Keep the table's size unless it is far larger than what remains needs.
        let cap = ((self.nodes.len() + 1) * 4).next_power_of_two().max(1 << 12);
        let cap = if self.local.slots.len() > 4 * cap { cap } else { self.local.slots.len() };
        self.local.rebuild(cap, self.nodes.local().iter().map(StoredNode::hash));
        for c in &mut *self.front { *c.get_mut() = 0; }
        // It grows when one declaration's instantiations outnumber its slots.
        self.inst1_puts = 0;
        self.inst1_gen = self.inst1_gen.wrapping_add(1);
        if self.inst1_gen == 0 {
            self.inst1.fill([0; 4]);
            self.inst1_gen = 1;
        }
        self.bignats.truncate(b);
        self.strs.truncate(s);
        self.kvs.truncate(k);
    }

    pub(crate) fn release_file_pages(&mut self) {
        if let Some(base) = std::sync::Arc::get_mut(&mut self.base_nodes) {
            base.release_pages();
        }
    }

    /// Return unused local term pages at a module or kernel-request boundary, keeping live and persisted terms.
    pub fn release_unused_pages(&mut self) {
        self.nodes.release_unused();
        self.properties.release_unused();
    }
}

fn index_mask(len: u32) -> u32 { u32::MAX >> len.leading_zeros().min(31) }

/// Encode hash fingerprints in the index's spare ID bits, keeping its size and probe order.
pub(crate) fn encode_index(raw: &[u32], info: &[Info]) -> Vec<u32> {
    let id_mask = index_mask(u32::try_from(info.len()).expect("dependency term count fits in an ID"));
    raw.iter().map(|&s| {
        if s == 0 { 0 }
        else { s | (info[s as usize - 1].hash & !id_mask) }
    }).collect()
}

const FRONT_BITS: u32 = 18;
/// The bits of a new store's front and `inst1` caches.
const CACHE_MIN_BITS: u32 = 10;
/// The terms an open run of a [`PersistedIndex`] takes before it closes, and its filter, in bits of the hash.
const OPEN_RUN: usize = 1 << 18;
const OPEN_BITS: u32 = 22;
/// The open run's filter starts at these bits and grows fourfold, up to [`OPEN_BITS`], to keep sixteen bits a term.
const OPEN_MIN_BITS: u32 = 12;
/// The filter in front of all of an index's runs, in bits of the hash.
const INDEX_BITS: u32 = 26;

/// An index of the persisted terms from position `from` of the persistent segment, as runs over consecutive ranges of
/// positions, the last open. Only the open run is written: it closes once it holds [`OPEN_RUN`] terms, and the closed
/// runs of about one size merge into a run built in fresh memory, so that no page of a closed run is written again. A
/// process forked from this one (a lane, from the zygote) then keeps sharing those pages while this one grows the
/// index, instead of keeping the old copy of every page an insert writes.
struct PersistedIndex {
    /// A one-bit filter over the closed runs' hashes, allocated only when a run closes (`closed` is non-empty):
    /// a single-module lane rarely closes a run, so it avoids allocating and faulting an 8 MiB filter array.
    bits: Box<[u64]>,
    closed: Vec<Run>,
    open: Run,
}

impl PersistedIndex {
    fn new(from: usize) -> PersistedIndex {
        PersistedIndex { bits: Box::default(), closed: Vec::new(), open: Run::new(from, OPEN_MIN_BITS) }
    }
    /// The position in the persistent segment of a term of this index equal to `n` (hash `h`).
    #[inline]
    fn find(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Option<u32> {
        if !self.closed.is_empty() && self.may_hold(h)
            && let Some(i) = self.closed.iter().find_map(|run| run.find(h, n, persisted))
        {
            return Some(i);
        }
        self.open.find(h, n, persisted)
    }
    #[inline]
    fn may_hold(&self, h: u32) -> bool {
        let b = (h >> (32 - INDEX_BITS)) as usize;
        self.bits.get(b >> 6).is_some_and(|w| w & (1 << (b & 63)) != 0)
    }
    /// The position of a term of the closed runs equal to `n`, else the open run's, else the slot where the open run
    /// takes it.
    #[inline]
    fn find_or_slot(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Result<u32, usize> {
        if !self.closed.is_empty() && self.may_hold(h)
            && let Some(i) = self.closed.iter().find_map(|run| run.find(h, n, persisted))
        {
            return Ok(i);
        }
        let from = self.open.from;
        self.open.table.find(h, n, &persisted[from..]).map(|i| i + from as u32)
    }
    /// Take the term just persisted at `idx` (hash `h`) into the open run at `slot`, closing the run once it is full.
    fn insert(&mut self, slot: usize, h: u32, idx: u32, persisted: &[StoredNode]) {
        let from = self.open.from;
        let hashes = persisted[from..].iter().map(|node| hash_node(&node.unpack().canonical()));
        self.open.table.insert(slot, h, idx - from as u32, hashes);
        self.open.note(h);
        let filter_bits = 32 - self.open.shift;
        if self.open.table.len * 16 > 1 << filter_bits && filter_bits < OPEN_BITS {
            let mut grown = Run::new(from, (filter_bits + 2).min(OPEN_BITS));
            for node in &persisted[from..] { grown.note(hash_node(&node.unpack().canonical())); }
            self.open.bits = grown.bits;
            self.open.shift = grown.shift;
        }
        if self.open.table.len < OPEN_RUN { return; }
        if self.bits.is_empty() { self.bits = vec![0; (1 << INDEX_BITS) / 64].into_boxed_slice(); }
        for node in &persisted[from..] {
            let b = (hash_node(&node.unpack().canonical()) >> (32 - INDEX_BITS)) as usize;
            self.bits[b >> 6] |= 1 << (b & 63);
        }
        let next = Run::new(persisted.len(), OPEN_MIN_BITS);
        self.closed.push(std::mem::replace(&mut self.open, next));
        // As a binary counter: two runs of one size become one of twice it, so a run holds a power of two of
        // `OPEN_RUN` terms and there are at most as many runs as the bits of the count.
        while let [.., a, b] = self.closed.as_slice() && a.table.len <= b.table.len {
            let merged = Run::build(a.from, b.from + b.table.len, persisted);
            self.closed.truncate(self.closed.len() - 2);
            self.closed.push(merged);
        }
    }
}

/// The terms at positions from `from` of the persistent segment that a run of a [`PersistedIndex`] holds: hash slots
/// (positions relative to `from`) and a one-bit filter of their hashes, which most lookups of other terms stop at, empty
/// until the run's first term.
struct Run {
    from: usize,
    table: LocalTable,
    bits: Box<[u64]>,
    shift: u32,
}

impl Run {
    fn new(from: usize, bits: u32) -> Run {
        Run { from, table: LocalTable::new(), bits: Box::default(), shift: 32 - bits }
    }
    /// The closed run of the terms at positions `from..to`, its table two-thirds full and its filter of eight bits per
    /// term.
    fn build(from: usize, to: usize, persisted: &[StoredNode]) -> Run {
        let n = to - from;
        let bits = (n * 8).next_power_of_two().trailing_zeros().clamp(12, 30);
        let mut run = Run::new(from, bits);
        let hashes: Vec<u32> = persisted[from..to].iter().map(|node| hash_node(&node.unpack().canonical())).collect();
        run.table.rebuild((n + n / 2).max(1 << 12), hashes.iter().copied());
        for &h in &hashes { run.note(h); }
        run
    }
    #[inline]
    fn may_hold(&self, h: u32) -> bool {
        let b = (h >> self.shift) as usize;
        self.bits.get(b >> 6).is_some_and(|w| w & (1 << (b & 63)) != 0)
    }
    fn note(&mut self, h: u32) {
        let b = (h >> self.shift) as usize;
        if self.bits.is_empty() { self.bits = vec![0; (1usize << (32 - self.shift)) / 64].into_boxed_slice(); }
        self.bits[b >> 6] |= 1 << (b & 63);
    }
    /// The position in the persistent segment of a term of this run equal to `n` (hash `h`).
    #[inline]
    fn find(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Option<u32> {
        if !self.may_hold(h) { return None; }
        self.table.find(h, n, &persisted[self.from..]).ok().map(|i| i + self.from as u32)
    }
}
const FRONT_SIZE: usize = 1 << FRONT_BITS;
/// The end of the expression id space.
const EXPR_ID_END: u32 = u32::MAX;

/// Build the open-addressing table from term hashes in ID order.
pub fn build_table(len: usize, hashes: impl Iterator<Item = u32>) -> Vec<u32> {
    let mut t = vec![0u32; table_cap(len)];
    for (id, hash) in hashes.enumerate() {
        table_insert(&mut t, id as u32, hash);
    }
    t
}

/// The size of the table of `len` nodes.
pub fn table_cap(len: usize) -> usize {
    // Large immutable dependency indexes use their fingerprints to reject collisions before touching
    // nodes. Keep them below three-quarter occupancy without reserving another large array early.
    let slots = if len >= 1 << 24 { len.div_ceil(3) * 4 } else { len * 2 };
    slots.next_power_of_two().max(16)
}

/// Add node `id`, whose hash is `hash`, to a table built by inserting ids in order.
pub fn table_insert(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != 0 {
        i = (i + 1) & mask;
    }
    t[i] = id + 1;
}

/// Undo `table_insert` of the last id inserted: the table is then the one built without it.
pub fn table_remove_last(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != id + 1 {
        i = (i + 1) & mask;
    }
    t[i] = 0;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_pool_indexes_values_without_cloning_and_preserves_persisted_shadows() {
        struct Value(u32, std::rc::Rc<std::cell::Cell<usize>>);
        impl Clone for Value {
            fn clone(&self) -> Self { self.1.set(self.1.get() + 1); Self(self.0, self.1.clone()) }
        }
        impl PartialEq for Value { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
        impl Eq for Value {}
        impl std::hash::Hash for Value {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u32(0); }
        }
        let clones = std::rc::Rc::new(std::cell::Cell::new(0));
        let value = |n| Value(n, clones.clone());
        let mut initial: Vec<_> = (0..512).map(value).collect();
        initial.push(value(12));
        let mut pool = Pool::new(initial);
        assert_eq!(pool.intern(value(12)), 512);
        assert_eq!(pool.persist(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 513);
        pool.truncate(512);
        assert_eq!(pool.intern(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 512);
        assert_eq!(pool.persist(value(1000)), PERSIST_BASE + 1);
        pool.truncate(512);
        assert_eq!(pool.intern(value(1000)), PERSIST_BASE + 1);
        assert_eq!(pool.persist(value(12)), PERSIST_BASE);
        assert_eq!(pool[PERSIST_BASE as usize].0, 12);
        assert_eq!(pool[(PERSIST_BASE + 1) as usize].0, 1000);
        for n in 2000..2500 { assert_eq!(pool.intern(value(n)), 512 + n - 2000); }
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), 512);
        assert_eq!(pool.persist(value(2300)), PERSIST_BASE + 2);
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), PERSIST_BASE + 2);
        let mut cold = Pool::new((0..10).map(value).collect());
        cold.truncate(3);
        assert_eq!(cold.intern(value(8)), 3);
        assert_eq!(clones.get(), 0);
    }

    #[test]
    fn dependency_fingerprints_preserve_collisions_empty_slots_and_missing_nodes() {
        let nodes: Vec<_> = (0..3072).map(|n| Node::of(E::Nat(n))).collect();
        let infos: Vec<_> = (0..nodes.len()).map(|i| Info {
            hash: [0, u32::MAX, 0x4000_0000, 0x8000_0000][i % 4], data: 0,
        }).collect();
        let nodes = Vec::leak(nodes);
        let infos = Vec::leak(infos);
        for capacity in [table_cap(nodes.len()), 4096] {
            let mut raw = vec![0; capacity];
            for (i, info) in infos.iter().enumerate() { table_insert(&mut raw, i as u32, info.hash); }
            let encoded = encode_index(&raw, infos);
            assert_eq!(raw.len(), encoded.len());
            for (&s, &e) in raw.iter().zip(&encoded) { assert_eq!(s == 0, e == 0); }
            let ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: Vec::leak(vec![0; infos.len()]), table: Vec::leak(encoded) }, Vec::new(), Vec::new(), Vec::new());
            for (i, n) in nodes.iter().enumerate() {
                assert_eq!(ex.base_find(n, infos[i].hash), Some(Expr(i as u32)));
                assert_eq!(ex.base_find(&Node::of(E::Nat(i as u64 + nodes.len() as u64)), infos[i].hash), None);
            }
        }
        for len in [1, 2, 255, 256, 1 << 26, 1 << 28, u32::MAX] {
            let mask = index_mask(len);
            for s in [1, len] {
                for h in [0u32, u32::MAX, 0x1234_5678] {
                    let encoded = s | (h & !mask);
                    assert_eq!(encoded & mask, s);
                }
            }
        }
    }

    #[test]
    fn application_spines_share_node_storage_and_preserve_canonical_snapshot_bytes() {
        let lv = LevelStore::new();
        let nodes = Box::leak(vec![Node::of(E::Nat(7)), Node::of(E::App(Expr(0), Expr(0)))].into_boxed_slice());
        let infos = Box::leak(vec![Info::default(); nodes.len()].into_boxed_slice());
        let mut ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: &[0, 0], table: &[] }, Vec::new(), Vec::new(), Vec::new());
        assert_eq!(ex.app_head(Expr(1)), (Expr(0), 1));
        let kept = ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0))));
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        ex.set_checkpoint();
        let mut expected = nodes.to_vec();
        expected.push(Node::of(ex.get(kept)));
        let mut e = kept;
        for k in 3..8192 {
            let n = Node::of(E::App(e, Expr(0)));
            expected.push(n);
            e = ex.intern(&lv, n);
            assert_eq!(ex.app_head(e), (Expr(0), k));
            assert_eq!(ex.get(e), n.view());
        }
        let mut bytes = Vec::new();
        ex.write_nodes(&mut bytes).unwrap();
        assert_eq!(bytes, bytemuck::cast_slice::<Node, u8>(&expected));
        for (i, n) in expected.iter().enumerate().skip(nodes.len()) {
            assert_eq!(ex.intern(&lv, *n), Expr(i as u32));
        }
        ex.rewind();
        ex.release_unused_pages();
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), kept);
        let persisted = ex.intern_persisted(&lv, Node::of(E::App(Expr(1), Expr(0)))).unwrap();
        assert_eq!(ex.app_head(persisted), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), persisted);
        let next = ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))).unwrap();
        ex.rewind();
        assert_eq!(ex.app_head(next), (Expr(0), 3));
        assert_eq!(ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))), Some(next));
    }

    #[test]
    fn the_persisted_index_finds_every_term_across_closed_and_merged_runs() {
        let mut st = crate::env::Store::empty();
        let n = 5 * OPEN_RUN as u32 + 17;
        let first: Vec<_> = (0..n).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        // Five closed runs became one of four and one of one; the sixth is open.
        let sizes: Vec<usize> = st.ex.pindex.get_mut().closed.iter().map(|run| run.table.len).collect();
        assert_eq!(sizes, [4 * OPEN_RUN, OPEN_RUN]);
        assert_eq!(st.ex.pindex.get_mut().open.table.len, 17);
        for (i, &e) in first.iter().enumerate() {
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i as u32))), Some(e));
        }
        // A lane's terms go to an index of its own over the zygote's, which it only reads.
        st.ex.layer_for_lane();
        let own: Vec<_> = (n..n + 2 * OPEN_RUN as u32).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        assert_eq!(st.ex.zygote_index.as_ref().unwrap().closed.len(), 2);
        for (i, &e) in first.iter().chain(&own).enumerate() {
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i as u32))), Some(e));
        }
        assert_eq!(st.ex.nodes.plen.get(), (n + 2 * OPEN_RUN as u32) as usize);
    }

    #[test]
    fn persisted_applications_keep_large_bound_variable_ranges_across_index_growth() {
        let mut st = crate::env::Store::empty();
        let variable = st.bvar(1024);
        let proof = st.app(variable, variable);
        let persisted = st.persist(proof).unwrap();
        for literal in 0..8192 {
            let term = st.nat_lit(literal);
            st.persist(term).unwrap();
        }
        st.ex.rewind();
        st.ex.release_unused_pages();
        assert_eq!(st.ex.lbr(persisted), 1025);
        let variable = st.bvar(1024);
        assert_eq!(st.app(variable, variable), persisted);
        assert_eq!(st.ex.app_head(persisted), (variable, 1));
    }

    #[test]
    fn stored_terms_preserve_tag_flags_and_all_payload_bits() {
        assert_eq!(std::mem::size_of::<StoredNode>(), 18);
        let n = Node::of(E::Let(Name(u32::MAX), Expr(17), Expr(91), Expr(u32::MAX), true));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node::of(E::Lam(Name(4), BI::Inst, Expr(3), Expr(u32::MAX)));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node { tag: T_APP, a: 5, b: 7, c: u32::MAX, d: u32::MAX };
        assert_eq!(StoredNode::pack(n).unpack(), n);
    }

    #[test]
    fn local_table_resolves_fingerprint_collisions_through_growth_and_rebuild() {
        let mut table = LocalTable::new();
        let mut nodes = Vec::new();
        let mut infos = Vec::new();
        for i in 0..32768 {
            let n = Node::of(E::Nat(i));
            // The first chain collides even in the full hash, including the zero fingerprint.
            let h = if i < 64 { 0 } else { hash_node(&n) };
            let slot = table.find(h, &n, &nodes).unwrap_err();
            nodes.push(StoredNode::pack(n));
            infos.push(Info { hash: h, data: 0 });
            table.insert(slot, h, i as u32, infos.iter().map(|info| info.hash));
        }
        for _ in 0..2 {
            for (i, (n, info)) in nodes.iter().zip(&infos).enumerate() {
                assert_eq!(table.find(info.hash, &n.unpack(), &nodes), Ok(i as u32));
            }
            assert!(table.find(0, &Node::of(E::Nat(u64::MAX)), &nodes).is_err());
            // Through half again a power of two and back.
            table.rebuild(LocalTable::step(table.slots.len()), infos.iter().map(|info| info.hash));
        }
    }

    #[test]
    fn published_expressions_exclude_local_and_later_ids() {
        let mut store = crate::env::Store::empty();
        let scratch = store.bvar(12);
        let before = store.persist(scratch).unwrap();
        let expected = store.ex.node(before);
        let view = store.ex.publish();
        let later = store.bvar(29);
        let later = store.persist(later).unwrap();
        drop(store);
        std::thread::spawn(move || {
            let (node, info) = view.at(before).unwrap();
            assert_eq!(node, expected);
            assert_eq!(info.lbr(), 13);
            assert!(view.at(scratch).is_none());
            assert!(view.at(later).is_none());
        }).join().unwrap();
    }

    #[test]
    fn wide_projection_index_survives_persistence_and_substitution() {
        let mut st = crate::env::Store::empty();
        let structure = st.names.of("P");
        let body = st.bvar(0);
        let wide = BigUint::from(1u32) << 80usize;
        let index = st.ex.proj_index(wide.clone());
        let e = st.mk(E::Proj(structure, index, body));
        assert_ne!(e, st.proj(structure, 0, body));
        assert_ne!(e, st.proj(structure, u32::MAX, body));

        let persisted = st.persist(e).unwrap();
        st.ex.rewind();
        let operand = st.nat_lit(7);
        let substituted = st.instantiate1(persisted, operand);
        let E::Proj(s, index, argument) = st.get(substituted) else { panic!("expected projection") };
        assert_eq!(s, structure);
        assert_eq!(argument, operand);
        assert_eq!(*st.ex.proj_index_value(index), wide);
        assert_eq!(index, st.ex.proj_index(wide));
    }

    #[test]
    fn persisted_slab_prefix_is_stable_across_append_and_release() {
        let mut slab = Slab::<u64>::new(2);
        slab.persist(17);
        let prefix = slab.persisted_prefix();
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let ready_ref = &ready;
            let read = scope.spawn(move || {
                ready_ref.wait();
                assert_eq!(prefix.as_slice(), &[17]);
            });
            slab.persist(29);
            assert_eq!(slab.persisted(), &[17, 29]);
            drop(slab);
            ready.wait();
            read.join().unwrap();
        });
    }

    #[test]
    fn slab_reclamation_preserves_live_partial_pages_and_persisted_terms() {
        let mut slab = Slab::<u64>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count { slab.push(i as u64 + 1); }
        slab.persist(0x123456789);
        slab.truncate(kept);
        slab.release_unused();
        for i in 0..kept { assert_eq!(*slab.at(i), i as u64 + 1); }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // The discarded page remains mapped and is demand-zero memory.
        assert_eq!(unsafe { *slab.ptr.add(discarded) }, 0);
        for i in kept..count { slab.push(i as u64 + 2); }
        slab.release_unused();
        for i in kept..count { assert_eq!(*slab.at(i), i as u64 + 2); }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }
}
