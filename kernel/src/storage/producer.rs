//! Whole-map enumeration and immutable image prefix access for trusted snapshot production.
use super::{Base, Map, PageRecord, StableHash};
use crate::flat::Image;
use std::hash::Hash;
use std::sync::Arc;

/// One entry read without populating packed page caches: either borrowed from in-memory storage or freshly decoded.
pub(crate) enum EntryRef<'a, T> {
    Borrowed(&'a T),
    Owned(T),
}

impl<T> EntryRef<'_, T> {
    pub(crate) fn as_ref(&self) -> &T {
        match self {
            Self::Borrowed(value) => value,
            Self::Owned(value) => value,
        }
    }
}

/// Where a live sorted entry returned by [`Map::sorted_sources_uncached`] lives.
#[derive(Clone, Copy)]
pub(crate) enum SortedSource {
    Flat(usize),
    /// A live post-image binding, private or sealed.
    Local,
}

impl<T> Base<T> {
    /// If this base's prefix `0..prefix_len` is backed directly by a flat image, return that image and `prefix_len`.
    pub(crate) fn image_prefix(&self) -> Option<(&Arc<Image>, usize)> {
        if !self.values.is_empty() {
            return None;
        }
        let flat = self.flat.as_ref()?;
        let pages = flat.pages.as_ref()?;
        Some((pages.image(), flat.prefix_len))
    }

    /// Read entry `i` without populating packed page caches.
    pub(crate) fn get_uncached(&self, i: usize) -> EntryRef<'_, T>
    where
        T: PageRecord,
    {
        if let Some(value) = self.values.get(i) {
            return EntryRef::Borrowed(value);
        }
        let flat = self.flat.as_ref().expect("base index out of bounds");
        if i >= flat.prefix_len {
            return EntryRef::Borrowed(self.get_packed(i).expect("base index out of bounds"));
        }
        EntryRef::Owned(flat.pages.as_ref().expect("an image prefix has its pages").decode_uncached(i))
    }
}

impl<T> crate::arena::Arena<T> {
    /// If this arena's prefix `0..prefix_len` is backed directly by a flat image, return that image and `prefix_len`.
    pub(crate) fn image_prefix(&self) -> Option<(&Arc<Image>, usize)> {
        self.base().image_prefix()
    }

    /// Read entry `i` without populating packed page caches in the frozen base.
    pub(crate) fn get_uncached(&self, i: usize) -> EntryRef<'_, T>
    where
        T: PageRecord,
    {
        if i < self.base_len() {
            self.base().get_uncached(i)
        } else {
            EntryRef::Borrowed(&self[i])
        }
    }
}

impl<K: Hash + Eq + StableHash, V> Map<K, V> {
    /// If this map's base entries are backed directly by a flat image, return that image and entry count.
    pub(crate) fn image_prefix(&self) -> Option<(&Arc<Image>, usize)> {
        let flat = self.flat.as_ref()?;
        flat.entries.image_prefix()
    }

    /// Whether `key` is shadowed by an insertion or removal since the image.
    pub(crate) fn is_overridden_or_removed(&self, key: &K) -> bool {
        self.local.contains_key(key) || self.removed.contains_key(key) || super::lookup_layer(&self.layers, key).is_some()
    }

    /// Does a newer binding (including a removal) hide this layer's entry?
    fn shadowed(&self, key: &K, mut newer: usize) -> bool {
        if self.local.contains_key(key) || self.removed.contains_key(key) {
            return true;
        }
        while let Some(layer) = self.layers.get(newer) {
            if layer.contains_key(key) {
                return true;
            }
            newer += 1;
        }
        false
    }

    /// Live sealed entries in layer order. Only the newest binding of each key can contribute.
    fn sealed_entries(&self) -> Vec<(K, V)>
    where
        K: Clone,
        V: Clone,
    {
        let mut entries = Vec::new();
        let mut i = 0;
        while let Some(layer) = self.layers.get(i) {
            i += 1;
            for (key, value) in layer.iter() {
                if let Some(value) = value {
                    if !self.shadowed(key, i) {
                        entries.push((key.clone(), value.clone()));
                    }
                }
            }
        }
        entries
    }

    /// Live post-image bindings in key order.
    pub(crate) fn sorted_local_entries(&self) -> Vec<(K, V)>
    where
        K: Ord + Clone,
        V: Clone,
    {
        let mut entries = self.sealed_entries();
        for (key, value) in &self.local {
            entries.push((key.clone(), value.clone()));
        }
        entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        entries
    }

    /// Owned copy of every live entry, for snapshot production without returning a vector of borrows.
    pub(crate) fn entries_cloned(&self) -> Vec<(K, V)>
    where
        K: Clone,
        V: Clone,
        (K, V): PageRecord,
    {
        let mut entries = Vec::with_capacity(self.len());
        if let Some(flat) = &self.flat {
            let mut i = 0;
            while i < flat.entries.len() {
                let (k, v) = &flat.entries[i];
                if !self.is_overridden_or_removed(k) {
                    entries.push((k.clone(), v.clone()));
                }
                i += 1;
            }
        }
        for entry in self.sealed_entries() {
            entries.push(entry);
        }
        for (key, value) in &self.local {
            entries.push((key.clone(), value.clone()));
        }
        entries
    }

    /// Every live key in ascending order with its source, without populating packed page caches.
    pub(crate) fn sorted_sources_uncached(&self) -> Vec<(K, SortedSource)>
    where
        K: Ord + Clone,
        (K, V): PageRecord,
    {
        let mut order: Vec<(K, SortedSource)> = Vec::with_capacity(self.len());
        if let Some(flat) = &self.flat {
            let mut i = 0;
            while i < flat.entries.len() {
                let entry = flat.entries.get_uncached(i);
                let k = &entry.as_ref().0;
                if !self.is_overridden_or_removed(k) {
                    order.push((k.clone(), SortedSource::Flat(i)));
                }
                i += 1;
            }
        }
        let mut i = 0;
        while let Some(layer) = self.layers.get(i) {
            i += 1;
            for (key, value) in layer.iter() {
                if value.is_some() && !self.shadowed(key, i) {
                    order.push((key.clone(), SortedSource::Local));
                }
            }
        }
        for key in self.local.keys() {
            order.push((key.clone(), SortedSource::Local));
        }
        order.sort_by(|a, b| a.0.cmp(&b.0));
        order
    }

    /// Read the value for `(key, source)` from [`Self::sorted_sources_uncached`] without populating packed page caches.
    pub(crate) fn get_sorted_value_uncached(&self, key: &K, source: SortedSource) -> EntryRef<'_, V>
    where
        (K, V): PageRecord,
    {
        match source {
            SortedSource::Flat(i) => {
                let flat = self.flat.as_ref().expect("flat base");
                match flat.entries.get_uncached(i) {
                    EntryRef::Borrowed((_, v)) => EntryRef::Borrowed(v),
                    EntryRef::Owned((_, v)) => EntryRef::Owned(v),
                }
            }
            SortedSource::Local => {
                if !self.local.contains_key(key) {
                    if let Some(Some(value)) = super::lookup_layer(&self.layers, key) {
                        return EntryRef::Borrowed(value);
                    }
                }
                EntryRef::Borrowed(&self.local[key])
            }
        }
    }
}

#[cfg(test)]
include!("../../tests/unit/storage/producer.rs");
