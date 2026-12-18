impl<T> Base<T> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &T>
    where
        T: PageRecord,
    {
        (0..self.len()).map(|i| &self[i])
    }

    pub(crate) fn decoded_pages(&self) -> usize {
        self.flat
            .as_ref()
            .and_then(|f| f.pages.as_ref())
            .map_or(0, |p| p.decoded_pages())
    }

    pub(crate) fn as_ptr(&self) -> *const T {
        self.values.as_ptr()
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        assert!(self.flat.is_none());
        &self.values
    }
}

mod tests {
    use super::*;
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct Key(u32);
    impl Hash for Key {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            state.write_u32(7);
        }
    }
    impl StableHash for Key {
        fn stable_hash(&self) -> u32 {
            7
        }
    }
    impl PageRecord for (Key, i32) {
        fn decode(_: &crate::flat::Image, _: usize) -> Self {
            unreachable!("imageless test map has no packed pages")
        }
        fn decoded_bytes(_: &[Self]) -> usize {
            unreachable!("imageless test map has no packed pages")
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
    #[should_panic(expected = "base length overflow")]
    fn push_rejects_exhausted_base_length() {
        let mut base = Base {
            values: Vec::new(),
            len: usize::MAX,
            flat: Some(Flat {
                prefix_len: usize::MAX,
                chunks: Vec::new(),
                sealed_len: usize::MAX,
                tail: Vec::new(),
                pages: None,
            }),
        };
        base.push(1u32);
    }

    #[test]
    fn probing_compares_full_keys_and_overlays_shadow_shared_entries() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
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
        assert!(map.removed.contains_key(&Key(1)));
    }
    #[test]
    fn transaction_restores_shadows_tombstones_and_copy_on_write_changes() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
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
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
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
        /// Record `i` is `i`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct Ordinal(u64);
        impl PageRecord for Ordinal {
            fn decode(_: &Image, i: usize) -> Self {
                Self(i as u64)
            }
            fn decoded_bytes(page: &[Self]) -> usize {
                std::mem::size_of_val(page)
            }
        }
        let image = std::sync::Arc::new(Image { count: 0, sections: Vec::new() });
        let mut base = Base::from_packed(100, page_cache::Pages::<Ordinal>::new(image, 100));
        base.append(&mut (100..110).map(Ordinal).collect());
        base.seal();
        let mut shared = base.share();
        base.append(&mut (110..120).map(Ordinal).collect());
        base.seal();
        base.append(&mut vec![Ordinal(999)]);
        shared.append(&mut vec![Ordinal(555), Ordinal(556)]);
        assert_eq!((base.len(), shared.len()), (121, 112));
        for i in 0..110 {
            assert_eq!((base[i], shared[i]), (Ordinal(i as u64), Ordinal(i as u64)));
        }
        assert_eq!((base[110], base[119], base[120]), (Ordinal(110), Ordinal(119), Ordinal(999)));
        assert_eq!((shared[110], shared[111], shared.get(112)), (Ordinal(555), Ordinal(556), None));
        assert_eq!(std::ptr::from_ref(&base[3]), std::ptr::from_ref(&shared[3]));
        assert_eq!(std::ptr::from_ref(&base[105]), std::ptr::from_ref(&shared[105]));
        assert!(!shared.can_rewind(109) && shared.can_rewind(110));
        shared.truncate(111);
        assert_eq!((shared.len(), shared[110]), (111, Ordinal(555)));

        let mut imageless = Base::new();
        imageless.append(&mut vec![7u64, 8, 9]);
        imageless.seal();
        let copy = imageless.share();
        imageless.append(&mut vec![10]);
        assert_eq!((copy.len(), copy[2], imageless[3]), (3, 9, 10));
        assert!(copy.contiguous().is_empty());
    }

    #[test]
    fn sealed_layers_preserve_collisions_tombstones_and_journals() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
        map.insert(Key(1), 11);
        map.insert(Key(4), 40);
        let reader = map.sealed();
        map = reader.clone();
        assert!(map.remove(&Key(1)));
        assert!(map.remove(&Key(4)));
        map = map.sealed();
        for n in 0..10 {
            map.insert(Key(2), n);
            map = map.sealed();
            assert!(map.layers.len() <= MAX_LAYERS);
            assert!(map.local.is_empty() && map.removed.is_empty());
            assert_eq!(map.len(), 2);
            assert_eq!(map.get(&Key(1)), None);
            assert_eq!(map.get(&Key(4)), None);
            assert_eq!(map.get(&Key(2)), Some(&n));
        }
        assert_eq!(reader.get(&Key(1)), Some(&11));
        assert_eq!(reader.get(&Key(4)), Some(&40));
        map.begin();
        assert!(map.insert_if_absent(Key(1), 101));
        assert!(!map.insert_if_absent(Key(2), 99));
        map.begin();
        assert!(map.remove(&Key(2)));
        let mut fork = map.sealed();
        fork.rollback();
        assert_eq!(fork.get(&Key(2)), Some(&9));
        assert_eq!(fork.len(), 3);
        fork.rollback();
        assert_eq!(fork.len(), 2);
        assert_eq!(fork.get(&Key(1)), None);
        map.commit();
        map.commit();
        map = map.sealed();
        map.insert(Key(4), 44);
        let mut entries = map.entries_cloned();
        entries.sort();
        assert_eq!(entries, [(Key(1), 101), (Key(3), 30), (Key(4), 44)]);
        assert_eq!(map.sorted_local_entries(), [(Key(1), 101), (Key(4), 44)]);
        let sorted: Vec<_> = map.sorted_sources_uncached().into_iter()
            .map(|(key, source)| {
                let value = *map.get_sorted_value_uncached(&key, source).as_ref();
                (key, value)
            }).collect();
        assert_eq!(sorted, entries);
    }

    #[test]
    fn sharing_a_full_stack_copies_no_entries() {
        let mut map = Map::default();
        for i in 0..MAX_LAYERS as u32 {
            map.insert(i, Arc::<str>::from("value"));
            map = map.sealed();
        }
        assert_eq!(map.len(), MAX_LAYERS);
        assert_eq!(map.layers.len(), MAX_LAYERS);
        let fork = map.clone();
        let shared = map.sealed();
        for i in 0..MAX_LAYERS {
            assert!(Arc::ptr_eq(&map.layers[i], &fork.layers[i]));
            assert!(Arc::ptr_eq(&map.layers[i], &shared.layers[i]));
            assert_eq!(Arc::strong_count(&map[&(i as u32)]), 1);
        }
        match map.entry(0) {
            Entry::Occupied(value) => assert_eq!(&*value, "value"),
            Entry::Vacant(_) => panic!("missing sealed binding"),
        }
        assert!(map.remove(&0));
        match map.entry(0) {
            Entry::Vacant(entry) => entry.insert(Arc::from("new")),
            Entry::Occupied(_) => panic!("removed binding"),
        }
        assert_eq!(map.len(), MAX_LAYERS);
        assert_eq!(&*map[&0], "new");
        assert_eq!(&*shared[&0], "value");
    }

}

impl<K, V> Map<K, V> {
    /// Count private entries and entries in layers other than the frozen handles.
    pub(crate) fn unshared_entries(&self, frozen: &Self) -> usize {
        assert_eq!(self.layers.len(), frozen.layers.len());
        self.local.len() + self.removed.len() + self.layers.iter().zip(&frozen.layers)
            .filter(|(a, b)| !Arc::ptr_eq(a, b)).map(|(layer, _)| layer.len()).sum::<usize>()
    }
}

// Isolate concurrent tests and count entries copied even if the resulting table is immediately dropped.
thread_local! {
    static MAP_COPIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn count_map_copies(entries: usize) {
    MAP_COPIES.with(|n| n.set(n.get() + entries));
}

pub(crate) fn take_map_copies() -> usize {
    MAP_COPIES.with(|n| n.replace(0))
}
