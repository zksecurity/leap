//! Sets and maps of observed paths, compared by their bytes. `Path` compares two paths component by component, which costs
//! far more on paths that share most of their directories, as a workspace's do, and takes `p` and `p/` for the same path,
//! which the system does not when `p` is a file.
#![forbid(unsafe_code)]
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

fn bytes(p: &Path) -> &[u8] { p.as_os_str().as_bytes() }

/// A path that compares by its bytes.
#[derive(Clone, Debug)]
pub struct Key(PathBuf);

impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool { bytes(&self.0) == bytes(&other.0) }
}
impl Eq for Key {}
impl Ord for Key {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering { bytes(&self.0).cmp(bytes(&other.0)) }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}
impl Borrow<[u8]> for Key {
    fn borrow(&self) -> &[u8] { bytes(&self.0) }
}

/// A set of paths, in the order of their bytes.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct PathSet(BTreeSet<Key>);

impl PathSet {
    pub fn insert(&mut self, p: PathBuf) -> bool { self.0.insert(Key(p)) }
    pub fn contains(&self, p: impl AsRef<Path>) -> bool { self.0.contains(bytes(p.as_ref())) }
    pub fn remove(&mut self, p: impl AsRef<Path>) -> bool { self.0.remove(bytes(p.as_ref())) }
    pub fn retain(&mut self, mut keep: impl FnMut(&PathBuf) -> bool) { self.0.retain(|k| keep(&k.0)); }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &PathBuf> + DoubleEndedIterator { self.0.iter().map(key_path) }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn clear(&mut self) { self.0.clear(); }
}

fn key_path(k: &Key) -> &PathBuf { &k.0 }

impl Extend<PathBuf> for PathSet {
    fn extend<I: IntoIterator<Item = PathBuf>>(&mut self, paths: I) { self.0.extend(paths.into_iter().map(Key)); }
}
impl FromIterator<PathBuf> for PathSet {
    fn from_iter<I: IntoIterator<Item = PathBuf>>(paths: I) -> Self { Self(paths.into_iter().map(Key).collect()) }
}
impl IntoIterator for PathSet {
    type Item = PathBuf;
    type IntoIter = std::iter::Map<std::collections::btree_set::IntoIter<Key>, fn(Key) -> PathBuf>;
    fn into_iter(self) -> Self::IntoIter { self.0.into_iter().map(|k| k.0) }
}
impl<'a> IntoIterator for &'a PathSet {
    type Item = &'a PathBuf;
    type IntoIter = std::iter::Map<std::collections::btree_set::Iter<'a, Key>, fn(&'a Key) -> &'a PathBuf>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter().map(key_path) }
}
impl Serialize for PathSet {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_seq(self.iter()) }
}
impl<'de> Deserialize<'de> for PathSet {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> { Ok(Vec::<PathBuf>::deserialize(d)?.into_iter().collect()) }
}

/// A map from paths, in the order of their bytes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PathMap<V>(BTreeMap<Key, V>);

impl<V> Default for PathMap<V> {
    fn default() -> Self { Self(BTreeMap::new()) }
}

impl<V> PathMap<V> {
    pub fn insert(&mut self, p: PathBuf, v: V) -> Option<V> { self.0.insert(Key(p), v) }
    /// Inserts what `v` gives when `p` has no value.
    pub fn insert_new(&mut self, p: PathBuf, v: impl FnOnce() -> V) { self.0.entry(Key(p)).or_insert_with(v); }
    pub fn get(&self, p: impl AsRef<Path>) -> Option<&V> { self.0.get(bytes(p.as_ref())) }
    pub fn get_mut(&mut self, p: impl AsRef<Path>) -> Option<&mut V> { self.0.get_mut(bytes(p.as_ref())) }
    pub fn contains_key(&self, p: impl AsRef<Path>) -> bool { self.get(p).is_some() }
    pub fn remove(&mut self, p: impl AsRef<Path>) -> Option<V> { self.0.remove(bytes(p.as_ref())) }
    pub fn retain(&mut self, mut keep: impl FnMut(&PathBuf, &mut V) -> bool) { self.0.retain(|k, v| keep(&k.0, v)); }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&PathBuf, &V)> + DoubleEndedIterator { self.0.iter().map(|(k, v)| (&k.0, v)) }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn clear(&mut self) { self.0.clear(); }
}

impl<V> FromIterator<(PathBuf, V)> for PathMap<V> {
    fn from_iter<I: IntoIterator<Item = (PathBuf, V)>>(entries: I) -> Self { Self(entries.into_iter().map(|(p, v)| (Key(p), v)).collect()) }
}
impl<V> IntoIterator for PathMap<V> {
    type Item = (PathBuf, V);
    type IntoIter = std::iter::Map<std::collections::btree_map::IntoIter<Key, V>, fn((Key, V)) -> (PathBuf, V)>;
    fn into_iter(self) -> Self::IntoIter { self.0.into_iter().map(|(k, v)| (k.0, v)) }
}
impl<V: Serialize> Serialize for PathMap<V> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_map(self.iter()) }
}
impl<'de, V: Deserialize<'de>> Deserialize<'de> for PathMap<V> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Entries<V>(std::marker::PhantomData<V>);
        impl<'de, V: Deserialize<'de>> serde::de::Visitor<'de> for Entries<V> {
            type Value = PathMap<V>;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("a map from paths") }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut entries: A) -> Result<Self::Value, A::Error> {
                let mut map = PathMap::default();
                while let Some((p, v)) = entries.next_entry()? { map.insert(p, v); }
                Ok(map)
            }
        }
        d.deserialize_map(Entries(std::marker::PhantomData))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_spelling_of_a_path_is_its_own() {
        let mut set = PathSet::default();
        assert!(set.insert("/a/b".into()) && set.insert("/a/b/".into()) && !set.insert("/a/b".into()));
        assert!(set.contains("/a/b/") && !set.contains("/a//b"));
        assert!(set.remove("/a/b/") && set.contains("/a/b") && set.len() == 1);
    }

    #[test]
    fn a_set_and_a_map_keep_one_order() {
        let paths = ["/w/B/x.lean", "/w/A.lean", "/w/A/x.lean", "/w/A-b/y.lean", "/w/A"];
        let set: PathSet = paths.iter().map(PathBuf::from).collect();
        let map: PathMap<usize> = paths.iter().enumerate().map(|(i, p)| (PathBuf::from(p), i)).collect();
        assert!(set.iter().eq(map.iter().map(|(p, _)| p)));
        assert!(set.iter().is_sorted_by_key(|p| bytes(p)));
    }
}
