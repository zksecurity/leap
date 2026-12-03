//! Shared storage contract for trusted flat bases and private mutable overlays.
//!
//! A base denotes a fixed sequence. `get` returns its exact indexed value,
//! with a stable reference for the base's lifetime. Decoding a page does not
//! change that sequence. An arena appends above its base; forks share the base
//! and have independent suffixes. Rewinding cannot remove trusted base values.
//! Maps compare complete keys after probing and overlays shadow base entries,
//! including deletions. Hashes affect lookup speed, never key equality.
//!
//! Packed-page decoding and mapped index backing form the opaque checking-path
//! boundary for Aeneas: `packed::Pages<T>` denotes a fixed sequence and `get(i)`
//! returns its ith value. Base selection, overlay reads and table probing are
//! translated. Whole-map enumeration is an opaque trusted-producer operation.
use rustc_hash::{FxHashMap, FxHashSet};
use std::{
    borrow::Borrow,
    hash::Hash,
    ops::Index,
    sync::Arc,
};
#[path = "storage/packed.rs"]
pub(crate) mod packed;
#[path = "storage/producer.rs"]
mod producer;

pub struct Base<T> {
    values: Vec<T>,
    len: usize,
    flat: Option<Flat<T>>,
}
const TAIL_CHUNK_SHIFT: u32 = 15;
const TAIL_CHUNK_LEN: usize = 1 << TAIL_CHUNK_SHIFT;
const TAIL_CHUNK_MASK: usize = TAIL_CHUNK_LEN - 1;

/// Append-only chunked tail for [`Flat`], bounding slack capacity to at most one chunk (`TAIL_CHUNK_LEN`).
/// Every chunk before the last has length `TAIL_CHUNK_LEN`; no trailing empty chunk is kept.
struct ChunkedTail<T> {
    chunks: Vec<Vec<T>>,
    len: usize,
}

impl<T> ChunkedTail<T> {
    fn new() -> Self {
        Self { chunks: Vec::new(), len: 0 }
    }
    fn is_empty(&self) -> bool {
        self.len == 0
    }
    fn capacity(&self) -> usize {
        self.chunks.iter().map(Vec::capacity).sum()
    }
    #[inline]
    fn get(&self, rel: usize) -> Option<&T> {
        self.chunks.get(rel >> TAIL_CHUNK_SHIFT)?.get(rel & TAIL_CHUNK_MASK)
    }
    fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        if let Some(last) = self.chunks.last_mut()
            && last.len() < TAIL_CHUNK_LEN
        {
            let target = (last.len() + additional).min(TAIL_CHUNK_LEN);
            if last.capacity() < target {
                last.reserve_exact(target - last.len());
            }
        }
    }
    fn push(&mut self, value: T) {
        if self.chunks.last().is_none_or(|c| c.len() == TAIL_CHUNK_LEN) {
            self.chunks.push(Vec::new());
        }
        let last = self.chunks.last_mut().unwrap();
        if last.len() == last.capacity() {
            let next_cap = if last.capacity() == 0 {
                64
            } else {
                (last.capacity() * 2).min(TAIL_CHUNK_LEN)
            };
            last.reserve_exact(next_cap - last.len());
        }
        last.push(value);
        self.len += 1;
    }
    fn append(&mut self, other: &mut Vec<T>) {
        if other.is_empty() {
            return;
        }
        if self.chunks.is_empty() && other.len() <= TAIL_CHUNK_LEN && other.capacity() <= TAIL_CHUNK_LEN {
            let chunk = std::mem::take(other);
            self.len = chunk.len();
            self.chunks.push(chunk);
            return;
        }
        let mut iter = other.drain(..);
        while iter.len() > 0 {
            if self.chunks.last().is_none_or(|c| c.len() == TAIL_CHUNK_LEN) {
                let cap = iter.len().min(TAIL_CHUNK_LEN);
                self.chunks.push(Vec::with_capacity(cap));
            }
            let last = self.chunks.last_mut().unwrap();
            let room = TAIL_CHUNK_LEN - last.len();
            let take = iter.len().min(room);
            if last.capacity() < last.len() + take {
                let target = (last.len() + take).next_power_of_two().min(TAIL_CHUNK_LEN);
                last.reserve_exact(target - last.len());
            }
            last.extend((&mut iter).take(take));
            self.len += take;
        }
    }
    fn pop(&mut self) -> Option<T> {
        let last = self.chunks.last_mut()?;
        let value = last.pop()?;
        if last.is_empty() {
            self.chunks.pop();
        }
        self.len -= 1;
        Some(value)
    }
    fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len {
            return;
        }
        let full = new_len >> TAIL_CHUNK_SHIFT;
        let rem = new_len & TAIL_CHUNK_MASK;
        if rem == 0 {
            self.chunks.truncate(full);
        } else {
            self.chunks.truncate(full + 1);
            self.chunks[full].truncate(rem);
        }
        self.len = new_len;
    }
    fn split_off(&mut self, at: usize) -> Vec<T> {
        assert!(at <= self.len, "split_off out of bounds");
        if at == self.len {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(self.len - at);
        let full = at >> TAIL_CHUNK_SHIFT;
        let rem = at & TAIL_CHUNK_MASK;
        if rem == 0 {
            for chunk in self.chunks.drain(full..) {
                out.extend(chunk);
            }
        } else {
            out.extend(self.chunks[full].drain(rem..));
            for chunk in self.chunks.drain(full + 1..) {
                out.extend(chunk);
            }
        }
        self.len = at;
        out
    }
    fn take_chunks(&mut self) -> Vec<Vec<T>> {
        self.len = 0;
        std::mem::take(&mut self.chunks)
    }
}

/// A base over an image's records (`pages`, the first `prefix_len`), then sealed chunks shared with the bases a
/// freeze gave out, then a private tail from `sealed_len`.
struct Flat<T> {
    prefix_len: usize,
    chunks: Vec<Chunk<T>>,
    sealed_len: usize,
    tail: ChunkedTail<T>,
    pages: Option<packed::Pages<T>>,
}
/// Values `start..start + values.len()` of a base, sealed: no base writes them again.
struct Chunk<T> {
    start: usize,
    values: Arc<Vec<T>>,
}
impl<T> Default for Base<T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T> Base<T> {
    pub fn new() -> Self {
        Self {
            values: Vec::new(),
            len: 0,
            flat: None,
        }
    }
    pub(crate) fn from_packed(len: usize, pages: packed::Pages<T>) -> Self {
        Self {
            values: Vec::new(),
            len,
            flat: Some(Flat {
                prefix_len: len,
                chunks: Vec::new(),
                sealed_len: len,
                tail: ChunkedTail::new(),
                pages: Some(pages),
            }),
        }
    }
    /// Seal the values written so far: they become a chunk shared with the bases `share` gives, and later writes go
    /// to a new private tail. The sequence does not change.
    pub(crate) fn seal(&mut self) {
        let flat = self.flat.get_or_insert_with(|| Flat {
            prefix_len: 0,
            chunks: Vec::new(),
            sealed_len: 0,
            tail: ChunkedTail::new(),
            pages: None,
        });
        // An imageless base's values come first: they are the sequence's prefix.
        if !self.values.is_empty() {
            let values = std::mem::take(&mut self.values);
            let start = flat.sealed_len;
            flat.sealed_len += values.len();
            flat.chunks.push(Chunk { start, values: Arc::new(values) });
        }
        for mut chunk in flat.tail.take_chunks() {
            if chunk.len() < chunk.capacity() {
                chunk.shrink_to_fit();
            }
            let start = flat.sealed_len;
            flat.sealed_len += chunk.len();
            flat.chunks.push(Chunk { start, values: Arc::new(chunk) });
        }
    }
    /// A base denoting the same sequence, sharing this one's image decode cache and sealed chunks, with a private
    /// tail of its own. All of this base must be sealed.
    pub(crate) fn share(&self) -> Self {
        assert!(self.values.is_empty(), "share an unsealed base");
        let Some(flat) = &self.flat else { return Self::new() };
        assert!(flat.tail.is_empty(), "share an unsealed base");
        Self {
            values: Vec::new(),
            len: self.len,
            flat: Some(Flat {
                prefix_len: flat.prefix_len,
                chunks: flat.chunks.iter().map(|c| Chunk { start: c.start, values: Arc::clone(&c.values) }).collect(),
                sealed_len: flat.sealed_len,
                tail: ChunkedTail::new(),
                pages: flat.pages.as_ref().map(packed::Pages::share),
            }),
        }
    }
    /// The bytes decoded in this base's image cache when another base reads through it too, else 0.
    pub(crate) fn shared_page_bytes(&self) -> usize {
        match &self.flat {
            Some(Flat { pages: Some(pages), .. }) if pages.is_shared() => pages.bytes(),
            _ => 0,
        }
    }
    /// Read the image through an empty decode cache of this base's own: the old one stays with the bases reading it.
    pub(crate) fn renew_pages(&mut self) {
        if let Some(Flat { pages: Some(pages), .. }) = &mut self.flat {
            *pages = pages.renewed();
        }
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }
    /// Direct slice for ordinary frozen terms; packed bases use indexed access.
    #[inline]
    pub fn contiguous(&self) -> &[T] {
        &self.values
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<&T> {
        if let Some(value) = self.values.get(i) { return Some(value); }
        if self.flat.is_none() { return None; }
        self.get_packed(i)
    }
    /// Lookup in the frozen sequence followed by an arena's private suffix.
    /// Subtracting with wrap lets out-of-range packed-prefix indices miss the
    /// suffix bounds check before the cold lookup; a well-formed arena cannot
    /// span that wrap.
    #[inline(always)]
    pub fn get_with_tail<'a>(&'a self, i: usize, tail: &'a [T]) -> Option<&'a T> {
        if let Some(value) = self.values.get(i) { return Some(value); }
        if let Some(value) = tail.get(i.wrapping_sub(self.len)) { return Some(value); }
        self.get_packed(i)
    }
    #[cold]
    fn get_packed(&self, i: usize) -> Option<&T> {
        let flat = self.flat.as_ref()?;
        if i >= flat.sealed_len { return flat.tail.get(i - flat.sealed_len); }
        if i < flat.prefix_len { return Some(flat.pages.as_ref()?.get(i)); }
        // The last chunk starting at or before `i` holds it: chunks are contiguous from `prefix_len`.
        let at = flat.chunks.partition_point(|c| c.start <= i).checked_sub(1)?;
        let chunk = &flat.chunks[at];
        chunk.values.get(i - chunk.start)
    }
    pub fn capacity(&self) -> usize {
        match &self.flat {
            Some(flat) => flat.sealed_len + flat.tail.capacity(),
            None => self.values.capacity(),
        }
    }
    #[inline]
    pub fn is_empty(&self) -> bool { self.len == 0 }
    pub fn reserve(&mut self, n: usize) {
        match &mut self.flat {
            Some(flat) => flat.tail.reserve(n),
            None => self.values.reserve(n),
        }
    }
    pub fn append(&mut self, tail: &mut Vec<T>) {
        self.len += tail.len();
        match &mut self.flat {
            Some(flat) => flat.tail.append(tail),
            None => {
                // Keep the larger allocation in the frozen base for subsequent batches.
                if self.values.is_empty() && tail.capacity() >= self.values.capacity() {
                    std::mem::swap(&mut self.values, tail);
                } else {
                    self.values.append(tail);
                }
            }
        }
    }
    pub fn push(&mut self, value: T) {
        match &mut self.flat {
            Some(flat) => flat.tail.push(value),
            None => self.values.push(value),
        }
        self.len += 1;
    }
    /// Take the last value back, which must not be sealed.
    pub fn pop(&mut self) -> Option<T> {
        let value = match &mut self.flat {
            Some(flat) => {
                if self.len > 0 && self.len == flat.sealed_len { panic!("pop a sealed value"); }
                flat.tail.pop()
            }
            None => self.values.pop(),
        };
        if value.is_some() { self.len -= 1; }
        value
    }
    pub fn can_rewind(&self, n: usize) -> bool {
        match &self.flat {
            None => true,
            Some(flat) => n >= flat.sealed_len,
        }
    }
    pub fn truncate(&mut self, n: usize) {
        match &mut self.flat {
            Some(flat) => flat.tail.truncate(n.checked_sub(flat.sealed_len).expect("rewind below base")),
            None => self.values.truncate(n),
        }
        self.len = self.len.min(n);
    }
    pub fn split_off(&mut self, n: usize) -> Vec<T> {
        let result = match &mut self.flat {
            Some(flat) => flat.tail.split_off(n.checked_sub(flat.sealed_len).expect("rewind below base")),
            None => self.values.split_off(n),
        };
        self.len = n;
        result
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..self.len()).map(|i| &self[i])
    }
    #[cfg(test)]
    pub fn decoded_pages(&self) -> usize {
        self.flat
            .as_ref()
            .and_then(|f| f.pages.as_ref())
            .map_or(0, |p| p.decoded_pages())
    }
    #[cfg(test)]
    pub fn as_ptr(&self) -> *const T {
        self.values.as_ptr()
    }
    #[cfg(test)]
    pub fn as_slice(&self) -> &[T] {
        assert!(self.flat.is_none());
        &self.values
    }
}
impl<T> Index<usize> for Base<T> {
    type Output = T;
    #[inline(always)]
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("base index out of bounds")
    }
}

/// Stable, kernel-owned `leap-splitmix32-v1` hashing. Equal borrowed and owned
/// keys have equal hashes. The on-disk algorithm is independent of crate Hash.
pub trait StableHash {
    fn stable_hash(&self) -> u32;
    fn dense_id(&self) -> Option<usize> {
        None
    }
}
pub fn mix(mut h: u64, word: u64) -> u64 {
    h ^= word;
    h = h.wrapping_mul(0x9e3779b97f4a7c15);
    h ^= h >> 31;
    h = h.wrapping_mul(0xbf58476d1ce4e5b9);
    h ^= h >> 29;
    h.wrapping_mul(0x94d049bb133111eb)
}
pub fn words_hash(words: &[u32]) -> u32 {
    let mut h = 0u64;
    for &word in words {
        h = mix(h, word as u64);
    }
    (h >> 32) as u32
}
impl StableHash for u64 {
    fn stable_hash(&self) -> u32 {
        (mix(0, *self) >> 32) as u32
    }
}
impl StableHash for u32 {
    fn stable_hash(&self) -> u32 {
        (*self as u64).stable_hash()
    }
    fn dense_id(&self) -> Option<usize> {
        Some(*self as usize)
    }
}
impl StableHash for str {
    fn stable_hash(&self) -> u32 {
        let mut h = 0;
        for &b in self.as_bytes() {
            h = mix(h, b as u64);
        }
        (h >> 32) as u32
    }
}
impl StableHash for Arc<str> {
    fn stable_hash(&self) -> u32 {
        (**self).stable_hash()
    }
}
pub fn slot(hash: u32, len: usize) -> usize {
    ((hash as u64).wrapping_mul(0x9e3779b97f4a7c15) >> 32) as usize & (len - 1)
}
pub fn table(hashes: &[u32]) -> Vec<u64> {
    let cap = hashes
        .len()
        .checked_mul(2)
        .and_then(usize::checked_next_power_of_two)
        .expect("table too large")
        .max(16);
    let mut slots = vec![0; cap];
    for (i, &hash) in hashes.iter().enumerate() {
        let id = u32::try_from(i)
            .expect("table exhausted")
            .checked_add(1)
            .expect("table exhausted");
        let mut s = slot(hash, cap);
        while slots[s] != 0 {
            s = (s + 1) & (cap - 1);
        }
        slots[s] = (hash as u64) << 32 | id as u64;
    }
    slots
}

#[derive(Clone)]
enum Lookup {
    Hash(Arc<Vec<u64>>),
    Dense(Arc<Vec<u32>>),
    MappedHash(packed::HashSlots),
}
pub struct FlatMap<K, V> {
    entries: Base<(K, V)>,
    lookup: Lookup,
}
pub struct Map<K, V> {
    flat: Option<Arc<FlatMap<K, V>>>,
    local: FxHashMap<K, V>,
    removed: FxHashSet<K>,
    len: usize,
    undo: Option<MapUndo<K, V>>,
}
#[derive(Clone)]
struct MapUndo<K, V> {
    len: usize,
    entries: Vec<(K, Option<V>, bool)>,
    checkpoints: Vec<(usize, usize)>,
}
impl<K, V> Default for Map<K, V> {
    fn default() -> Self {
        Self {
            flat: None,
            local: FxHashMap::default(),
            removed: FxHashSet::default(),
            len: 0,
            undo: None,
        }
    }
}
impl<K: Clone, V: Clone> Clone for Map<K, V> {
    fn clone(&self) -> Self {
        Self {
            flat: self.flat.clone(),
            local: self.local.clone(),
            removed: self.removed.clone(),
            len: self.len,
            undo: self.undo.clone(),
        }
    }
}
/// A packed page can be evicted only through exclusive access to its backing
/// store. A frozen view or a cloned map can still hold references into it.
pub(crate) trait PageCache {
    type Record;
    fn pages(&self) -> Option<&packed::Pages<Self::Record>>;
    fn pages_mut(&mut self) -> Option<&mut packed::Pages<Self::Record>>;
}

impl<T> PageCache for Base<T> {
    type Record = T;
    fn pages(&self) -> Option<&packed::Pages<T>> {
        self.flat.as_ref()?.pages.as_ref()
    }
    fn pages_mut(&mut self) -> Option<&mut packed::Pages<T>> {
        match &mut self.flat {
            Some(flat) => flat.pages.as_mut(),
            None => None,
        }
    }
}

impl<K, V> PageCache for Map<K, V> {
    type Record = (K, V);
    fn pages(&self) -> Option<&packed::Pages<(K, V)>> {
        self.flat.as_ref()?.entries.pages()
    }
    fn pages_mut(&mut self) -> Option<&mut packed::Pages<(K, V)>> {
        let Some(flat) = &mut self.flat else { return None };
        match Arc::get_mut(flat) {
            Some(flat) => flat.entries.pages_mut(),
            None => None,
        }
    }
}

impl<C: PageCache> PageCache for Arc<C> {
    type Record = C::Record;
    fn pages(&self) -> Option<&packed::Pages<Self::Record>> {
        (**self).pages()
    }
    fn pages_mut(&mut self) -> Option<&mut packed::Pages<Self::Record>> {
        match Arc::get_mut(self) {
            Some(cache) => cache.pages_mut(),
            None => None,
        }
    }
}

/// Name interning holds one ordinary hash-table probe while building its value.
pub(crate) enum Entry<'a, K, V> {
    Occupied(V),
    Vacant(VacantEntry<'a, K, V>),
}
pub(crate) enum VacantEntry<'a, K, V> {
    Local(std::collections::hash_map::VacantEntry<'a, K, V>),
    Overlay(&'a mut Map<K, V>, K),
}
impl<K: Hash + Eq + StableHash + Clone, V> VacantEntry<'_, K, V> {
    pub fn with_key(self) -> (K, Self) {
        match self {
            Self::Local(entry) => {
                let key = entry.key().clone();
                (key, Self::Local(entry))
            }
            Self::Overlay(map, key) => (key.clone(), Self::Overlay(map, key)),
        }
    }
    pub fn insert(self, value: V) {
        match self {
            Self::Local(entry) => { entry.insert(value); }
            Self::Overlay(map, key) => map.insert(key, value),
        }
    }
}
impl<K: Hash + Eq + StableHash + Clone, V: Clone> Map<K, V> {
    #[inline]
    pub(crate) fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        if self.flat.is_none() && self.undo.is_none() {
            self.local_entry(key)
        } else {
            self.overlay_entry(key)
        }
    }
    #[inline]
    fn local_entry(&mut self, key: K) -> Entry<'_, K, V> {
        match self.local.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => Entry::Occupied(entry.get().clone()),
            std::collections::hash_map::Entry::Vacant(entry) => Entry::Vacant(VacantEntry::Local(entry)),
        }
    }
    #[inline]
    fn overlay_entry(&mut self, key: K) -> Entry<'_, K, V> {
        match self.get(&key) {
            Some(value) => Entry::Occupied(value.clone()),
            None => Entry::Vacant(VacantEntry::Overlay(self, key)),
        }
    }

}
impl<K: Hash + Eq + StableHash, V> Map<K, V> {
    /// The bytes decoded in this map's image cache when another map reads through it too, else 0.
    pub(crate) fn shared_page_bytes(&self) -> usize {
        match &self.flat {
            // Maps cloned from one share its flat part, and its cache with it.
            Some(flat) if Arc::strong_count(flat) > 1 => flat.entries.pages().map_or(0, |pages| pages.bytes()),
            Some(flat) => flat.entries.shared_page_bytes(),
            None => 0,
        }
    }
    /// Read this map's image entries through an empty decode cache of its own: the old one stays with the maps
    /// reading it.
    pub(crate) fn renew_pages(&mut self) {
        let renewed = match &self.flat {
            Some(flat) if flat.entries.pages().is_some() => {
                let mut entries = flat.entries.share();
                entries.renew_pages();
                Arc::new(FlatMap { entries, lookup: flat.lookup.clone() })
            }
            _ => return,
        };
        self.flat = Some(renewed);
    }
    pub fn from_flat(entries: Base<(K, V)>, slots: Arc<Vec<u64>>) -> Self {
        Self::from_lookup(entries, Lookup::Hash(slots))
    }
    pub fn from_dense(entries: Base<(K, V)>, index: Arc<Vec<u32>>) -> Self {
        Self::from_lookup(entries, Lookup::Dense(index))
    }
    pub(crate) fn from_mapped_hash(entries: Base<(K, V)>, slots: packed::HashSlots) -> Self {
        Self::from_lookup(entries, Lookup::MappedHash(slots))
    }
    fn from_lookup(entries: Base<(K, V)>, lookup: Lookup) -> Self {
        let len = entries.len();
        Self {
            flat: Some(Arc::new(FlatMap { entries, lookup })),
            local: FxHashMap::default(),
            removed: FxHashSet::default(),
            len,
            undo: None,
        }
    }
    pub fn len(&self) -> usize {
        if self.flat.is_none() { self.local.len() } else { self.len }
    }
    pub fn reserve(&mut self, additional: usize) {
        self.local.reserve(additional);
    }
    pub fn is_local_only(&self) -> bool {
        self.flat.is_none()
    }
    /// The entries of a map without a flat base ([`Map::is_local_only`]).
    pub(crate) fn local_entries(&self) -> std::collections::hash_map::Iter<'_, K, V> {
        assert!(self.flat.is_none(), "the local entries of a map with a flat base are not all of it");
        self.local.iter()
    }
    pub fn capacity(&self) -> usize {
        self.local.capacity()
            + self.flat.as_ref().map_or(0, |f| match &f.lookup {
                Lookup::Hash(s) => s.len(),
                Lookup::Dense(s) => s.len(),
                Lookup::MappedHash(s) => s.as_slice().len(),
            })
    }
    #[inline(always)]
    pub fn get<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        if let Some(value) = self.local.get(key) {
            return Some(value);
        }
        if self.flat.is_none() || self.removed.contains(key) {
            return None;
        }
        self.get_base(key)
    }
    #[cold]
    fn get_base<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        let flat = self.flat.as_ref()?;
        let slots = match &flat.lookup {
            Lookup::Hash(slots) => slots.as_slice(),
            Lookup::MappedHash(slots) => slots.as_slice(),
            Lookup::Dense(index) => {
                let id = *index.get(key.dense_id()?)?;
                if id == 0 {
                    return None;
                }
                let (k, v) = &flat.entries[id as usize - 1];
                return if k.borrow() == key { Some(v) } else { None };
            }
        };
        let hash = key.stable_hash();
        let mut s = slot(hash, slots.len());
        // A malformed trusted file cannot make probing loop forever.
        let mut remaining = slots.len();
        while remaining > 0 {
            let entry = slots[s];
            if entry == 0 {
                return None;
            }
            if (entry >> 32) as u32 == hash {
                let id = (entry as u32).checked_sub(1).expect("invalid flat slot");
                let (k, v) = &flat.entries[id as usize];
                if k.borrow() == key {
                    return Some(v);
                }
            }
            s = (s + 1) & (slots.len() - 1);
            remaining -= 1;
        }
        None
    }
    pub fn contains_key<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.get(key).is_some()
    }
    #[inline]
    pub fn insert(&mut self, key: K, value: V) where K: Clone {
        if self.flat.is_none() && self.undo.is_none() {
            self.local.insert(key, value);
            return;
        }
        if self.flat.is_some() && !self.contains_key(&key) {
            self.len += 1;
        }
        let undo_key = self.undo.as_ref().map(|_| key.clone());
        let removed = self.removed.remove(&key);
        let old = self.local.insert(key, value);
        if let Some(key) = undo_key {
            self.undo.as_mut().unwrap().entries.push((key, old, removed));
        }
    }
    pub fn remove(&mut self, key: &K) -> bool
    where
        K: Clone,
    {
        if self.flat.is_none() && self.undo.is_none() {
            return self.local.remove(key).is_some();
        }
        if !self.contains_key(key) {
            return false;
        }
        let removed = self.removed.contains(key);
        if self.get_base(key).is_some() {
            self.removed.insert(key.clone());
        }
        let old = self.local.remove(key);
        if self.flat.is_some() { self.len -= 1; }
        if let Some(undo) = &mut self.undo {
            undo.entries.push((key.clone(), old, removed));
        }
        true
    }
    pub(crate) fn begin(&mut self) {
        if let Some(undo) = &mut self.undo {
            undo.checkpoints.push((self.len, undo.entries.len()));
        } else {
            self.undo = Some(MapUndo { len: self.len, entries: Vec::new(), checkpoints: Vec::new() });
        }
    }
    pub(crate) fn commit(&mut self) {
        let undo = self.undo.as_mut().expect("missing map checkpoint");
        if undo.checkpoints.pop().is_none() {
            self.undo = None;
        }
    }
    pub(crate) fn rollback(&mut self) where K: Clone {
        let undo = self.undo.as_mut().expect("missing map checkpoint");
        let checkpoint = undo.checkpoints.pop();
        let (len, start) = checkpoint.unwrap_or((undo.len, 0));
        while undo.entries.len() > start {
            let (key, old, removed) = undo.entries.pop().unwrap();
            if removed { self.removed.insert(key.clone()); }
            else { self.removed.remove(&key); }
            match old {
                Some(value) => { self.local.insert(key, value); }
                None => { self.local.remove(&key); }
            }
        }
        self.len = len;
        if checkpoint.is_none() {
            self.undo = None;
        }
    }

}
impl<K: Hash + Eq + StableHash, Q: Hash + Eq + StableHash + ?Sized, V> Index<&Q> for Map<K, V>
where
    K: Borrow<Q>,
{
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("missing map key")
    }
}
impl<K: Hash + Eq + StableHash + Clone, V> FromIterator<(K, V)> for Map<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut map = Self::default();
        for (key, value) in entries {
            map.insert(key, value);
        }
        map
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[derive(Clone, Hash, PartialEq, Eq)]
    struct Key(u32);
    impl StableHash for Key {
        fn stable_hash(&self) -> u32 {
            7
        }
    }
    #[test]
    fn first_append_preserves_reserved_base_capacity() {
        let mut base = Base::new();
        base.reserve(1024);
        let capacity = base.capacity();
        let mut tail = vec![1, 2, 3];
        base.append(&mut tail);
        assert!(tail.is_empty());
        assert_eq!(base.contiguous(), &[1, 2, 3]);
        assert_eq!(base.capacity(), capacity);
    }

    #[test]
    fn probing_compares_full_keys_and_overlays_shadow_shared_entries() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_flat(base, Arc::new(table(&[7, 7, 7])));
        let fork = map.clone();
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(4)), None);
        map.insert(Key(2), 99);
        map.remove(&Key(1));
        map.insert(Key(4), 40);
        assert_eq!(map.get(&Key(2)), Some(&99));
        assert_eq!(map.get(&Key(1)), None);
        assert_eq!(fork.get(&Key(2)), Some(&20));
        assert_eq!(fork.get(&Key(1)), Some(&10));
        assert_eq!(map.len(), 3);
        assert_eq!(map.iter().count(), 3);
        assert!(map.remove(&Key(4)));
        assert!(!map.local.contains_key(&Key(4)));
        assert!(map.removed.contains(&Key(1)));
    }
    #[test]
    fn transaction_restores_shadows_tombstones_and_copy_on_write_changes() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_flat(base, Arc::new(table(&[7, 7, 7])));
        map.remove(&Key(1));
        map.insert(Key(2), 22);
        map.insert(Key(4), 40);
        let mut expected = map.iter().map(|(k, v)| (k.0, *v)).collect::<Vec<_>>();
        expected.sort();
        map.begin();
        map.insert(Key(1), 11);
        map.insert(Key(2), 99);
        map.remove(&Key(3));
        map.remove(&Key(4));
        // Copy-on-write during checking and nested-inductive generation keeps
        // the transaction's complete inverse, including earlier changes.
        let mut fork = map.clone();
        fork.insert(Key(5), 50);
        fork.remove(&Key(1));
        fork.rollback();
        let mut actual = fork.iter().map(|(k, v)| (k.0, *v)).collect::<Vec<_>>();
        actual.sort();
        assert_eq!(actual, expected);
        assert_eq!(fork.len(), expected.len());
        assert!(Arc::ptr_eq(map.flat.as_ref().unwrap(), fork.flat.as_ref().unwrap()));
    }

    #[test]
    fn nested_journals_restore_repeated_writes_and_flat_tombstones() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_flat(base, Arc::new(table(&[7, 7, 7])));
        map.begin();
        map.insert(Key(1), 11);
        map.begin();
        map.remove(&Key(1));
        map.insert(Key(2), 22);
        map.begin();
        map.insert(Key(1), 111);
        map.remove(&Key(3));
        map.commit();
        assert_eq!(map.get(&Key(1)), Some(&111));
        map.rollback();
        assert_eq!(map.get(&Key(1)), Some(&11));
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(3)), Some(&30));
        map.begin();
        map.remove(&Key(2));
        map.insert(Key(4), 40);
        map.commit();
        map.rollback();
        assert_eq!(map.len(), 3);
        assert_eq!(map.get(&Key(1)), Some(&10));
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(3)), Some(&30));
        assert_eq!(map.get(&Key(4)), None);
    }

    /// Sealing keeps the sequence; a shared base reads the sealed values and the image through the same cache and
    /// chunks, and writes a tail of its own; the sealer's later writes reach neither.
    #[test]
    fn sealed_bases_share_their_prefix_and_keep_private_tails() {
        use crate::flat::Image;
        let image = std::sync::Arc::new(Image { count: 0, sections: Vec::new() });
        let mut base = Base::from_packed(100, packed::Pages::new(image, 100, |_, i| i as u64, std::mem::size_of_val));
        base.append(&mut (100..110).collect());
        base.seal();
        let mut shared = base.share();
        base.append(&mut (110..120).collect());
        base.seal();
        base.append(&mut vec![999]);
        shared.append(&mut vec![555, 556]);
        assert_eq!((base.len(), shared.len()), (121, 112));
        for i in 0..110 {
            assert_eq!((base[i], shared[i]), (i as u64, i as u64));
        }
        assert_eq!((base[110], base[119], base[120]), (110, 119, 999));
        assert_eq!((shared[110], shared[111], shared.get(112)), (555, 556, None));
        assert_eq!(std::ptr::from_ref(&base[3]), std::ptr::from_ref(&shared[3]));
        assert_eq!(std::ptr::from_ref(&base[105]), std::ptr::from_ref(&shared[105]));
        assert!(!shared.can_rewind(109) && shared.can_rewind(110));
        shared.truncate(111);
        assert_eq!((shared.len(), shared[110]), (111, 555));

        let mut imageless = Base::new();
        imageless.append(&mut vec![7u64, 8, 9]);
        imageless.seal();
        let copy = imageless.share();
        imageless.append(&mut vec![10]);
        assert_eq!((copy.len(), copy[2], imageless[3]), (3, 9, 10));
        assert!(copy.contiguous().is_empty());
    }

    #[test]
    fn chunked_flat_tail_bounds_slack_and_supports_rewind_and_split_off() {
        use crate::flat::Image;
        let image = std::sync::Arc::new(Image { count: 0, sections: Vec::new() });
        let mut base = Base::from_packed(10, packed::Pages::new(image, 10, |_, i| i as u64, std::mem::size_of_val));
        let total = TAIL_CHUNK_LEN * 2 + 123;
        let mut batch: Vec<u64> = (10..10 + TAIL_CHUNK_LEN as u64 + 7).collect();
        base.append(&mut batch);
        assert!(batch.is_empty());
        for i in (10 + TAIL_CHUNK_LEN + 7)..(10 + total) {
            base.push(i as u64);
        }
        assert_eq!(base.len(), 10 + total);
        assert!(base.capacity() - base.len() <= TAIL_CHUNK_LEN, "slack {} > {}", base.capacity() - base.len(), TAIL_CHUNK_LEN);
        for &i in &[0, 9, 10, 10 + TAIL_CHUNK_LEN - 1, 10 + TAIL_CHUNK_LEN, 10 + total - 1] {
            assert_eq!(base[i], i as u64);
        }
        assert_eq!(base.pop(), Some((10 + total - 1) as u64));
        let split_at = 10 + TAIL_CHUNK_LEN - 5;
        let split = base.split_off(split_at);
        assert_eq!(split.len(), total - 1 - (TAIL_CHUNK_LEN - 5));
        assert_eq!(split[0], split_at as u64);
        assert_eq!(*split.last().unwrap(), (10 + total - 2) as u64);
        assert_eq!(base.len(), split_at);
        base.truncate(10 + 17);
        assert_eq!(base.len(), 27);
        assert_eq!(base[26], 26);
        base.seal();
        let copy = base.share();
        assert_eq!(copy.len(), 27);
        assert_eq!(copy[26], 26);
        assert!(!copy.can_rewind(26) && copy.can_rewind(27));
    }
}
