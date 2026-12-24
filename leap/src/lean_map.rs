//! Lean's `Std.HashMap` (`DHashMap.Internal`), kept as Lean keeps it so that iterating it visits its entries in
//! Lean's order.
#![forbid(unsafe_code)]

/// A key's Lean `hash`.
pub trait LeanHash {
    fn lean_hash(&self) -> u64;
}

/// Buckets of association lists, a power of two of them (16 for `∅`), the entry of hash `h` in bucket
/// `scrambleHash h &&& (buckets - 1)`, a new key consed onto its bucket's head, and the buckets doubled once
/// `size * 4 / 3` exceeds their number, their entries reinserted bucket by bucket from each head. Iteration (`fold`,
/// `for in`) visits the buckets in order, each from its head. A bucket's head is its `Vec`'s last element.
#[derive(Clone, Debug)]
pub struct LeanMap<K, V> {
    size: usize,
    buckets: Vec<Vec<(K, V)>>,
}

impl<K, V> Default for LeanMap<K, V> {
    fn default() -> Self {
        LeanMap { size: 0, buckets: (0..16).map(|_| Vec::new()).collect() }
    }
}

impl<K, V> LeanMap<K, V> {
    #[inline]
    fn bucket_index(h: u64, nbuckets: usize) -> usize {
        let f = h ^ (h >> 32);
        ((f ^ (f >> 16)) as usize) & (nbuckets - 1)
    }
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }
    pub fn get_by(&self, x: &K, mut hash: impl FnMut(&K) -> u64, mut eq: impl FnMut(&K, &K) -> bool) -> Option<&V> {
        let i = Self::bucket_index(hash(x), self.buckets.len());
        self.buckets[i].iter().find(|(k, _)| eq(k, x)).map(|(_, v)| v)
    }
    pub fn contains_by(&self, x: &K, hash: impl FnMut(&K) -> u64, eq: impl FnMut(&K, &K) -> bool) -> bool {
        self.get_by(x, hash, eq).is_some()
    }
    /// `insert` with caller-supplied Lean hash and equality.
    pub fn insert_by(&mut self, x: K, v: V, mut hash: impl FnMut(&K) -> u64, mut eq: impl FnMut(&K, &K) -> bool) {
        let i = Self::bucket_index(hash(&x), self.buckets.len());
        if let Some(e) = self.buckets[i].iter_mut().find(|(k, _)| eq(k, &x)) {
            *e = (x, v);
            return;
        }
        self.insert_fresh(i, x, v, hash);
    }
    /// `HashSet.insert` (`insertIfNew`) with caller-supplied Lean hash and equality: a present key is left as it is.
    pub fn insert_if_new_by(&mut self, x: K, v: V, mut hash: impl FnMut(&K) -> u64, mut eq: impl FnMut(&K, &K) -> bool) {
        let i = Self::bucket_index(hash(&x), self.buckets.len());
        if self.buckets[i].iter().any(|(k, _)| eq(k, &x)) {
            return;
        }
        self.insert_fresh(i, x, v, hash);
    }
    fn insert_fresh(&mut self, i: usize, x: K, v: V, mut hash: impl FnMut(&K) -> u64) {
        self.buckets[i].push((x, v));
        self.size += 1;
        if self.size * 4 / 3 > self.buckets.len() {
            let n = self.buckets.len() * 2;
            let old = std::mem::replace(&mut self.buckets, (0..n).map(|_| Vec::new()).collect());
            for bucket in old {
                for (k, v) in bucket.into_iter().rev() {
                    let j = Self::bucket_index(hash(&k), n);
                    self.buckets[j].push((k, v));
                }
            }
        }
    }
    /// The entries in Lean's iteration order.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.buckets.iter().flat_map(|b| b.iter().rev().map(|(k, v)| (k, v)))
    }
}

impl<K: LeanHash + Eq, V> LeanMap<K, V> {
    pub fn get(&self, x: &K) -> Option<&V> {
        self.get_by(x, LeanHash::lean_hash, PartialEq::eq)
    }
    pub fn contains(&self, x: &K) -> bool {
        self.contains_by(x, LeanHash::lean_hash, PartialEq::eq)
    }
    /// `insert`: a present key's value replaced in place, a new key consed onto its bucket.
    pub fn insert(&mut self, x: K, v: V) {
        self.insert_by(x, v, LeanHash::lean_hash, PartialEq::eq);
    }
    /// `HashSet.insert` (`insertIfNew`): a present key left as it is.
    pub fn insert_if_new(&mut self, x: K, v: V) {
        self.insert_if_new_by(x, v, LeanHash::lean_hash, PartialEq::eq);
    }
}
