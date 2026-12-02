//! Copy-on-write data in immutable environment snapshots.
use std::{ops::{Deref, DerefMut}, rc::Rc};

#[derive(Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct Shared<T>(Rc<T>);

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
impl<T: Default> Default for Shared<T> {
    fn default() -> Self { Self(Rc::new(T::default())) }
}
impl<T> From<T> for Shared<T> {
    fn from(value: T) -> Self { Self(Rc::new(value)) }
}
impl<T> Shared<T> {
    /// Whether `a` and `b` are the same value, not copies: no change made through either since one was cloned from
    /// the other.
    pub fn ptr_eq(a: &Self, b: &Self) -> bool { Rc::ptr_eq(&a.0, &b.0) }
    /// The identity of this value, which does not keep it: a change made through the value's only owner makes it
    /// another value, as a clone does.
    pub fn identity(this: &Self) -> Identity<T> { Identity(Rc::downgrade(&this.0)) }
}

/// A value's identity ([`Shared::identity`]): its allocation stays reserved, so no other value takes its address.
pub struct Identity<T>(std::rc::Weak<T>);

impl<T> Identity<T> {
    /// Whether `value` is the value this identifies.
    pub fn is(&self, value: &Shared<T>) -> bool { std::ptr::eq(self.0.as_ptr(), Rc::as_ptr(&value.0)) }
}
impl<T> Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}
impl<T: Clone> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T { Rc::make_mut(&mut self.0) }
}
impl<'a, T: 'a> IntoIterator for &'a Shared<T> where &'a T: IntoIterator {
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&**self).into_iter() }
}
impl<'a, T: Clone + 'a> IntoIterator for &'a mut Shared<T> where &'a mut T: IntoIterator {
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&mut **self).into_iter() }
}

impl<T, A> FromIterator<A> for Shared<T> where T: FromIterator<A> {
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Self { T::from_iter(iter).into() }
}

/// A flat immutable prefix and a persistent append tail for declaration-time environment snapshots.
#[derive(Clone)]
pub struct AppendVec<T: Clone> {
    base: Shared<Vec<T>>,
    tail: im::Vector<T>,
}

impl<T: Clone> Default for AppendVec<T> {
    fn default() -> Self { Vec::new().into() }
}

impl<T: Clone> From<Vec<T>> for AppendVec<T> {
    fn from(base: Vec<T>) -> Self { Self { base: base.into(), tail: im::Vector::new() } }
}
impl<T: Clone> AppendVec<T> {
    pub fn len(&self) -> usize { self.base.len() + self.tail.len() }
    pub fn is_empty(&self) -> bool { self.base.is_empty() && self.tail.is_empty() }
    pub fn get(&self, i: usize) -> Option<&T> {
        if i < self.base.len() { self.base.get(i) } else { self.tail.get(i - self.base.len()) }
    }
    pub fn push(&mut self, value: T) { self.tail.push_back(value); }
    pub fn iter(&self) -> impl Iterator<Item = &T> { self.base.iter().chain(self.tail.iter()) }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> { self.base.iter_mut().chain(self.tail.iter_mut()) }
    pub fn pop(&mut self) -> Option<T> {
        if self.tail.is_empty() { self.base.pop() } else { self.tail.pop_back() }
    }
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len() { return; }
        if len < self.base.len() {
            self.base.truncate(len);
            self.tail.clear();
        } else {
            self.tail.truncate(len - self.base.len());
        }
    }
}
impl<T: Clone> std::ops::Index<usize> for AppendVec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T { self.get(i).expect("environment vector index") }
}
impl<T: Clone> std::ops::IndexMut<usize> for AppendVec<T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        if i < self.base.len() { &mut self.base[i] } else { &mut self.tail[i - self.base.len()] }
    }
}
impl<T: Clone + serde::Serialize> serde::Serialize for AppendVec<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.base.iter().chain(self.tail.iter()))
    }
}
impl<'de, T: Clone + serde::Deserialize<'de>> serde::Deserialize<'de> for AppendVec<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<T>::deserialize(deserializer).map(Self::from)
    }
}

/// A map that a lane forked from the zygote holds in two layers: the entries the zygote had at the fork, read and never
/// written, so the lane does not copy their pages, and its own, which it inserts into. Outside a lane, one layer.
pub struct LaneMap<K, V> {
    zygote: rustc_hash::FxHashMap<K, V>,
    own: rustc_hash::FxHashMap<K, V>,
}

impl<K, V> Default for LaneMap<K, V> {
    fn default() -> Self { Self { zygote: Default::default(), own: Default::default() } }
}

impl<K: Eq + std::hash::Hash, V> LaneMap<K, V> {
    #[inline]
    pub fn get<Q: Eq + std::hash::Hash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        if !self.own.is_empty() && let Some(v) = self.own.get(key) {
            return Some(v);
        }
        self.zygote.get(key)
    }
    pub fn insert(&mut self, key: K, value: V) {
        self.own.insert(key, value);
    }
    pub fn remove_own(&mut self, key: &K) -> Option<V> {
        self.own.remove(key)
    }
    pub fn len(&self) -> usize { self.zygote.len() + self.own.len() }
    /// In a lane just forked from the zygote: the entries so far become the zygote's layer.
    pub fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
    }
}

/// Immutable imported metadata with persistent overrides for saved declaration environments.
#[derive(Clone)]
pub struct LayeredMap<K, V> {
    base: Rc<rustc_hash::FxHashMap<K, V>>,
    changes: im::HashMap<K, Option<Rc<V>>, rustc_hash::FxBuildHasher>,
    /// 64-bit two-bit Bloom filter over keys in `changes`, avoiding `im::HashMap` lookups on the
    /// common miss path when a frozen lane records a handful of local updates.
    bloom: u64,
    len: usize,
    /// Set in a forked lane so updates always go into `changes` instead of mutating `base` in place.
    frozen: bool,
}

#[inline]
fn bloom_mask<K: std::hash::Hash>(key: &K) -> u64 {
    use std::hash::Hasher;
    let mut h = rustc_hash::FxHasher::default();
    key.hash(&mut h);
    let x = h.finish();
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> Default for LayeredMap<K, V> {
    fn default() -> Self { Self::from(rustc_hash::FxHashMap::default()) }
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> From<rustc_hash::FxHashMap<K, V>> for LayeredMap<K, V> {
    fn from(base: rustc_hash::FxHashMap<K, V>) -> Self {
        Self { len: base.len(), base: Rc::new(base), changes: Default::default(), bloom: 0, frozen: false }
    }
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> LayeredMap<K, V> {
    /// Leave spare buckets for failed lookups before sharing imported metadata.
    pub fn reserve_imported(&mut self) {
        assert!(self.changes.is_empty());
        let base = Rc::get_mut(&mut self.base).expect("unshared imported metadata");
        base.reserve(base.len());
    }

    /// Freeze `base` for a forked lane so writes go into `changes` without touching inherited zygote pages.
    pub fn freeze_for_lane(&mut self) {
        self.frozen = true;
    }

    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        if self.bloom == 0 { return self.base.get(key); }
        let mask = bloom_mask(key);
        if (self.bloom & mask) != mask { return self.base.get(key); }
        if let Some(value) = self.changes.get(key) { value.as_deref() }
        else { self.base.get(key) }
    }

    #[inline]
    pub fn contains_key(&self, key: &K) -> bool { self.get(key).is_some() }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if !self.frozen && self.changes.is_empty() && let Some(base) = Rc::get_mut(&mut self.base) {
            let old = base.insert(key, value);
            self.len += usize::from(old.is_none());
            return old;
        }
        let old = self.get(&key).cloned();
        self.len += usize::from(old.is_none());
        self.bloom |= bloom_mask(&key);
        self.changes.insert(key, Some(Rc::new(value)));
        old
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        if !self.frozen && self.changes.is_empty() && let Some(base) = Rc::get_mut(&mut self.base) {
            let old = base.remove(key);
            self.len -= usize::from(old.is_some());
            return old;
        }
        let old = self.get(key)?.clone();
        if self.base.contains_key(key) {
            self.bloom |= bloom_mask(key);
            self.changes.insert(key.clone(), None);
        } else {
            self.changes.remove(key);
        }
        self.len -= 1;
        Some(old)
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.base.iter().filter(|(key, _)| !self.changes.contains_key(*key))
            .chain(self.changes.iter().filter_map(|(key, value)| value.as_deref().map(|value| (key, value))))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> { self.iter().map(|(key, _)| key) }
}

impl<K: Clone + Eq + std::hash::Hash, V: Clone> std::ops::Index<&K> for LayeredMap<K, V> {
    type Output = V;
    fn index(&self, key: &K) -> &V { self.get(key).expect("environment metadata key") }
}

impl<K: Clone + Eq + std::hash::Hash + serde::Serialize, V: Clone + serde::Serialize> serde::Serialize for LayeredMap<K, V> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.len))?;
        for (key, value) in self.iter() { map.serialize_entry(key, value)?; }
        map.end()
    }
}

impl<'de, K: Clone + Eq + std::hash::Hash + serde::Deserialize<'de>, V: Clone + serde::Deserialize<'de>> serde::Deserialize<'de> for LayeredMap<K, V> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        rustc_hash::FxHashMap::<K, V>::deserialize(deserializer).map(Self::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn metadata_branches_share_imports_and_isolate_replacements_and_removals() {
        let mut current = LayeredMap::from([(1, vec![10]), (2, vec![20])].into_iter().collect::<rustc_hash::FxHashMap<_, _>>());
        let saved = current.clone();
        assert_eq!(current.insert(1, vec![11]), Some(vec![10]));
        assert_eq!(current.insert(3, vec![30]), None);
        assert_eq!(current.remove(&2), Some(vec![20]));
        assert_eq!(current.remove(&2), None);
        assert_eq!(current.remove(&3), Some(vec![30]));
        assert_eq!(current.insert(2, vec![21]), None);
        assert!(Rc::ptr_eq(&current.base, &saved.base));
        assert_eq!(saved[&1], vec![10]);
        assert_eq!(saved[&2], vec![20]);
        assert!(!saved.contains_key(&3));
        let restored: LayeredMap<i32, Vec<i32>> = bincode::deserialize(&bincode::serialize(&current).unwrap()).unwrap();
        assert_eq!(restored.len, 2);
        assert_eq!(restored[&1], vec![11]);
        assert_eq!(restored[&2], vec![21]);
        let decoded: rustc_hash::FxHashMap<i32, Vec<i32>> = bincode::deserialize(&bincode::serialize(&current).unwrap()).unwrap();
        assert_eq!(decoded, [(1, vec![11]), (2, vec![21])].into_iter().collect());
    }

    #[test]
    fn frozen_layered_map_isolates_writes_when_unshared() {
        let mut map = LayeredMap::from([(1, 10), (2, 20)].into_iter().collect::<rustc_hash::FxHashMap<_, _>>());
        let base_ptr = Rc::as_ptr(&map.base);
        map.freeze_for_lane();
        assert_eq!(map.insert(1, 11), Some(10));
        assert_eq!(map.insert(3, 30), None);
        assert_eq!(map.remove(&2), Some(20));
        assert_eq!(Rc::as_ptr(&map.base), base_ptr);
        assert_eq!(map.base.get(&1), Some(&10));
        assert_eq!(map.base.get(&2), Some(&20));
        assert_eq!(map.base.get(&3), None);
        assert_eq!(map.get(&1), Some(&11));
        assert_eq!(map.get(&2), None);
        assert_eq!(map.get(&3), Some(&30));
    }

    #[test]
    fn environment_vector_branches_share_prefix_and_isolate_updates() {
        let mut current = AppendVec::from(vec![1u32, 2, 3]);
        current.push(4);
        let saved = current.clone();
        current.push(5);
        current[3] = 40;
        assert!(Rc::ptr_eq(&current.base.0, &saved.base.0));
        assert_eq!(saved.len(), 4);
        assert_eq!(saved[3], 4);
        assert_eq!(current[3], 40);
        current[0] = 10;
        assert_eq!(saved[0], 1);
        let bytes = bincode::serialize(&current).unwrap();
        assert_eq!(bytes, bincode::serialize(&vec![10u32, 2, 3, 40, 5]).unwrap());
        let restored: AppendVec<u32> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(restored.len(), 5);
        assert_eq!(restored[4], 5);
    }

    #[test]
    fn scoped_vector_changes_preserve_saved_environments_and_the_flat_encoding() {
        let mut current = AppendVec::from((0..4096u32).collect::<Vec<_>>());
        current.push(4096);
        current.push(4097);
        let saved = current.clone();
        assert_eq!(current.pop(), Some(4097));
        current.truncate(4096);
        assert!(Rc::ptr_eq(&current.base.0, &saved.base.0));
        current.push(99);
        current.truncate(3);
        current.push(10);
        for value in current.iter_mut() { *value += 1; }
        assert_eq!(current.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3, 11]);
        assert_eq!(bincode::serialize(&current).unwrap(), bincode::serialize(&vec![1u32, 2, 3, 11]).unwrap());
        assert_eq!(saved.len(), 4098);
        assert_eq!(saved[4097], 4097);
    }

    /// An identity does not own its value: the owner changes it without a copy, and the changed value is another.
    #[test]
    fn identity_does_not_keep_the_value() {
        let mut elements = Vec::with_capacity(4);
        elements.extend([1, 2]);
        let mut value: Shared<Vec<u32>> = elements.into();
        let identity = Shared::identity(&value);
        assert!(identity.is(&value));
        let buffer = value.as_ptr();
        value.push(3);
        assert_eq!(value.as_ptr(), buffer, "no copy of the vector's elements");
        assert!(!identity.is(&value));
        let copy = value.clone();
        let identity = Shared::identity(&copy);
        assert!(identity.is(&value));
    }

    #[test]
    fn lane_map_own_shadows_zygote() {
        let mut map = LaneMap::default();
        map.insert(1u32, "z1");
        map.insert(2u32, "z2");
        map.layer_for_lane();
        assert_eq!(map.get(&1), Some(&"z1"));
        map.insert(1u32, "lane1");
        map.insert(3u32, "lane3");
        assert_eq!(map.get(&1), Some(&"lane1"));
        assert_eq!(map.get(&2), Some(&"z2"));
        assert_eq!(map.get(&3), Some(&"lane3"));
    }
}

/// Scratch tables retain ordinary declaration-sized storage; unusually large declarations release theirs
/// when their entries are discarded. This bounds retained capacity without limiting a live computation.
pub(crate) fn clear_map<K, V>(map: &mut rustc_hash::FxHashMap<K, V>) {
    if map.capacity() > 1 << 16 { *map = Default::default(); }
    else { map.clear(); }
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>) {
    if values.capacity() > 1 << 16 { *values = Vec::new(); }
    else { values.clear(); }
}

pub(crate) fn clear_set<T>(values: &mut rustc_hash::FxHashSet<T>) {
    if values.capacity() > 1 << 16 { *values = Default::default(); }
    else { values.clear(); }
}
