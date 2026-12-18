impl OwnerMap {
    pub(crate) fn declaration_rows_count(&self) -> usize {
        let mut names = rustc_hash::FxHashSet::default();
        if let Some(base) = &self.base {
            for (i, &slot) in base.decl_index.as_slice().iter().enumerate() {
                if slot != 0 {
                    names.insert(i as u32);
                }
            }
        }
        for layer in &self.layers {
            names.extend(layer.keys().copied());
        }
        names.extend(self.local.keys().copied());
        names.into_iter().filter(|&n| self.declaration_row(n).is_some()).count()
    }
}

impl HashSlots {
    /// The hash index `slots`, held in memory.
    pub(crate) fn owned(slots: Vec<u64>) -> Self {
        Self(Data::U64(std::sync::Arc::new(slots)))
    }
}

mod tests {
    use super::*;

    #[test]
    fn owner_map_mapped_overlay_and_rollback_roundtrip() {
        // DECL_INDEX: name 1 -> record 0 (slot 1), name 3 -> record 1 (slot 2), others 0.
        let decl_index = DenseIndex(Data::U32(Arc::new(vec![0, 1, 0, 2, 0])));
        // Owners: record 0 -> (mod 10, row 0), record 1 -> (mod 20, NO_DECLARATION_ROW).
        let owners_data = Data::U32(Arc::new(vec![10, 0, 20, NO_DECLARATION_ROW]));
        let mut map = OwnerMap::from_mapped(decl_index, owners_data, 0..16, 2);
        assert_eq!(map.len(), 2);
        assert_eq!(map.owner(0), None);
        assert_eq!(map.owner(1), Some(10));
        assert_eq!(map.declaration_row(1), Some((10, 0)));
        assert_eq!(map.owner(3), Some(20));
        assert_eq!(map.declaration_row(3), None);
        assert_eq!(map.declaration_rows_count(), 1);

        map.begin();
        map.insert(2, (30, 5));
        assert_eq!(map.len(), 3);
        assert_eq!(map.declaration_row(2), Some((30, 5)));
        assert_eq!(map.declaration_rows_count(), 2);
        map.begin();
        map.insert(4, (30, NO_DECLARATION_ROW));
        assert_eq!(map.len(), 4);
        assert_eq!(map.owner(4), Some(30));
        assert_eq!(map.declaration_row(4), None);
        map.rollback();
        assert_eq!(map.len(), 3);
        assert_eq!(map.owner(4), None);
        map.commit();
        assert_eq!(map.len(), 3);
        assert_eq!(map.declaration_row(2), Some((30, 5)));
    }

    #[test]
    fn ownership_sentinel_masks_a_mapped_row_across_merges() {
        let index = DenseIndex(Data::U32(Arc::new(vec![0, 1])));
        let data = Data::U32(Arc::new(vec![10, 7]));
        let mut map = OwnerMap::from_mapped(index, data, 0..8, 1);
        map.insert(1, (11, NO_DECLARATION_ROW));
        let reader = map.sealed();
        map = reader.clone();
        for n in 2..12 {
            map.insert(n, (20, n));
            map = map.sealed();
            assert_eq!(map.len(), n as usize);
            assert_eq!(map.owner(1), Some(11));
            assert_eq!(map.declaration_row(1), None);
            assert!(map.layers.len() <= crate::storage::MAX_LAYERS);
        }
        map.begin();
        map.insert(1, (21, 8));
        let mut copy = map.sealed();
        copy.rollback();
        assert_eq!(copy.declaration_row(1), None);
        map.commit();
        assert_eq!(map.sealed().declaration_row(1), Some((21, 8)));
        assert_eq!(reader.len(), 1);
        assert_eq!(reader.declaration_row(1), None);
    }

    #[test]
    fn mapped_artifact_rows_from_owned_roundtrips_tables() {
        let addr = ([7u8; 32], 3u32);
        let rows = MappedArtifactRows::from_owned(
            &[1, 4],
            &[0, 2],
            &[false, true],
            &[5, 6, 7],
            &[4],
            &[1],
            &[addr],
            10,
            10,
            10,
        );
        assert_eq!(rows.name(0), Some(1));
        assert_eq!(rows.name(1), Some(4));
        assert_eq!(rows.name(2), None);
        assert_eq!(rows.level(0), Some((0, false)));
        assert_eq!(rows.level(1), Some((2, true)));
        assert_eq!(rows.level(2), None);
        assert_eq!(rows.term(0), Some(5));
        assert_eq!(rows.term(2), Some(7));
        assert_eq!(rows.term(3), None);
        assert_eq!(rows.declaration_count(), 1);
        assert_eq!(rows.declaration(0), Some(4));
        assert_eq!(rows.address(0), Some(addr));
        assert_eq!(rows.encoded_tables().len(), 4 + 8 + 4 + 10 + 4 + 12 + 4 + 44);
    }
}

impl OwnerMap {
    pub(crate) fn unshared_entries(&self, frozen: &Self) -> usize {
        assert_eq!(self.layers.len(), frozen.layers.len());
        self.local.len() + self.layers.iter().zip(&frozen.layers)
            .filter(|(a, b)| !Arc::ptr_eq(a, b)).map(|(layer, _)| layer.len()).sum::<usize>()
    }
}
