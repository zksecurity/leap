//! Addresses of immutable converted objects whose owners made them persistent. Runtime allocations are
//! eight-byte aligned; each bitmap covers a 4 KiB address range without retaining the objects themselves.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

#[derive(Default)]
pub(super) struct Persistent {
    pages: FxHashMap<usize, [u64; 8]>,
    len: usize,
}

impl Persistent {
    pub(super) fn len(&self) -> usize { self.len }

    pub(super) fn contains(&self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        let bit = address >> 3 & 511;
        self.pages.get(&(address >> 12)).is_some_and(|page| page[bit >> 6] & (1 << (bit & 63)) != 0)
    }

    pub(super) fn insert(&mut self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        let bit = address >> 3 & 511;
        let word = &mut self.pages.entry(address >> 12).or_default()[bit >> 6];
        let mask = 1 << (bit & 63);
        let fresh = *word & mask == 0;
        *word |= mask;
        self.len += usize::from(fresh);
        fresh
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_addresses_keep_distinct_bits_across_sparse_pages() {
        let mut addresses = Persistent::default();
        let mut expected = rustc_hash::FxHashSet::default();
        let mut seed = 0x123456789abcdefusize;
        let mut samples = vec![0, 8, 504, 512, 4088, 4096, usize::MAX & !7];
        for i in 0..8192 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            samples.push(if i % 2 == 0 { seed & !7 } else { seed & 0xfff8 });
        }
        for &address in &samples {
            assert_eq!(addresses.contains(address), expected.contains(&address));
            assert_eq!(addresses.insert(address), expected.insert(address));
            assert_eq!(addresses.len(), expected.len());
            assert!(addresses.contains(address));
        }
        for &address in &samples {
            for bit in 0..512 {
                let adjacent = address & !4095 | bit * 8;
                assert_eq!(addresses.contains(adjacent), expected.contains(&adjacent));
            }
        }
    }
}
