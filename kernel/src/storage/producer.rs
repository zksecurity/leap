//! Whole-map enumeration and immutable image prefix access for trusted snapshot production.
use super::{Base, Map, StableHash};
use crate::flat::Image;
use std::hash::Hash;
use std::sync::Arc;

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
    pub(crate) fn with_uncached<R>(&self, i: usize, f: impl FnOnce(&T) -> R) -> R {
        if let Some(value) = self.values.get(i) {
            return f(value);
        }
        let flat = self.flat.as_ref().expect("base index out of bounds");
        if i >= flat.prefix_len {
            return f(self.get_packed(i).expect("base index out of bounds"));
        }
        let decoded = flat.pages.as_ref().expect("an image prefix has its pages").decode_uncached(i);
        f(&decoded)
    }
}

impl<T> crate::arena::Arena<T> {
    /// If this arena's prefix `0..prefix_len` is backed directly by a flat image, return that image and `prefix_len`.
    pub(crate) fn image_prefix(&self) -> Option<(&Arc<Image>, usize)> {
        self.base().image_prefix()
    }

    /// Read entry `i` without populating packed page caches in the frozen base.
    pub(crate) fn with_uncached<R>(&self, i: usize, f: impl FnOnce(&T) -> R) -> R {
        if i < self.base_len() {
            self.base().with_uncached(i, f)
        } else {
            f(&self[i])
        }
    }
}

impl<K: Hash + Eq + StableHash, V> Map<K, V> {
    /// If this map's base entries are backed directly by a flat image, return that image and entry count.
    pub(crate) fn image_prefix(&self) -> Option<(&Arc<Image>, usize)> {
        let flat = self.flat.as_ref()?;
        flat.entries.image_prefix()
    }

    /// Whether `key` is shadowed by a local insertion or marked removed relative to the flat base.
    pub(crate) fn is_overridden_or_removed(&self, key: &K) -> bool {
        self.local.contains_key(key) || self.removed.contains(key)
    }

    /// Sorted local overlay keys (those inserted or updated since the flat base).
    pub(crate) fn sorted_local_entries(&self) -> Vec<(&K, &V)>
    where
        K: Ord,
    {
        let mut entries: Vec<(&K, &V)> = self.local.iter().collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
        entries
    }
    /// Enumerating the whole map is a producer operation, not a loading step.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let mut entries = Vec::with_capacity(self.len());
        if let Some(flat) = &self.flat {
            let mut i = 0;
            while i < flat.entries.len() {
                let (k, v) = &flat.entries[i];
                if !self.local.contains_key(k) && !self.removed.contains(k) {
                    entries.push((k, v));
                }
                i += 1;
            }
        }
        for (k, v) in &self.local {
            entries.push((k, v));
        }
        entries.into_iter()
    }

    /// Visit every live entry in ascending key order without populating packed page caches.
    pub(crate) fn try_for_each_sorted_uncached<E>(
        &self,
        mut f: impl FnMut(&K, &V) -> Result<(), E>,
    ) -> Result<(), E>
    where
        K: Ord + Clone,
    {
        enum Source {
            Flat(usize),
            Local,
        }
        let mut order: Vec<(K, Source)> = Vec::with_capacity(self.len());
        if let Some(flat) = &self.flat {
            for i in 0..flat.entries.len() {
                flat.entries.with_uncached(i, |(k, _)| {
                    if !self.local.contains_key(k) && !self.removed.contains(k) {
                        order.push((k.clone(), Source::Flat(i)));
                    }
                });
            }
        }
        for k in self.local.keys() {
            order.push((k.clone(), Source::Local));
        }
        order.sort_by(|a, b| a.0.cmp(&b.0));
        for (k, source) in order {
            match source {
                Source::Flat(i) => {
                    let flat = self.flat.as_ref().expect("flat base");
                    flat.entries.with_uncached(i, |(fk, fv)| f(fk, fv))?;
                }
                Source::Local => f(&k, &self.local[&k])?,
            }
        }
        Ok(())
    }
}
