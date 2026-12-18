impl<K: Hash + Eq + StableHash, V> Map<K, V> {
    /// Enumerating the whole map is a producer operation, not a loading step.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&K, &V)>
    where
        (K, V): PageRecord,
    {
        let mut entries = Vec::with_capacity(self.len());
        if let Some(flat) = &self.flat {
            let mut i = 0;
            while i < flat.entries.len() {
                let (k, v) = &flat.entries[i];
                if !self.is_overridden_or_removed(k) {
                    entries.push((k, v));
                }
                i += 1;
            }
        }
        entries.extend(self.sealed_entries());
        for (k, v) in &self.local {
            entries.push((k, v));
        }
        entries.into_iter()
    }
}
