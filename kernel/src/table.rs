//! An open-addressing hash table for keys packed into a `u64`.
//!
//! Lookups hash with one multiplication and probe linearly through slots that
//! hold key and value side by side, so a hit usually touches one cache line.
//! `u64::MAX` marks an empty slot and is not a valid key. The table stays at
//! most 77% full; clearing keeps the allocation.

const EMPTY: [u32; 2] = [u32::MAX; 2];
const MIN_SLOTS: usize = 1 << 10;

/// Two words keep a key beside a 32-bit value without rounding the slot up
/// to the alignment of a `u64`.
#[derive(Clone, Copy)]
struct Slot<T> {
    key: [u32; 2],
    value: T,
}

#[derive(Clone)]
pub(crate) struct Table<T: Copy> {
    slots: Vec<Slot<T>>,
    len: usize,
    /// The length at which the table grows.
    limit: usize,
    shift: u32,
    filler: T,
}

/// Where a lookup ended: the value found, or the empty slot to insert into.
pub(crate) enum Probe<T> {
    Found(T),
    Vacant(usize),
}

#[inline]
pub(crate) fn pack(a: u32, b: u32) -> u64 {
    (u64::from(a) << 32) | u64::from(b)
}

#[inline]
fn words(key: u64) -> [u32; 2] {
    [(key >> 32) as u32, key as u32]
}

impl<T: Copy + Default> Default for Table<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit: 0,
            shift: 64,
            filler: T::default(),
        }
    }
}

impl<T: Copy + Default> Table<T> {
    #[inline]
    fn home(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    /// Look `key` up; on a miss, return the slot `insert_at` fills, valid
    /// until the next insertion.
    #[inline(always)]
    pub(crate) fn probe(&mut self, key: u64) -> Probe<T> {
        debug_assert!(key != u64::MAX);
        if self.len >= self.limit {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        let key = words(key);
        loop {
            let slot = self.slots[i];
            if slot.key == EMPTY {
                return Probe::Vacant(i);
            }
            if slot.key == key {
                return Probe::Found(slot.value);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline(always)]
    pub(crate) fn insert_at(&mut self, slot: usize, key: u64, value: T) {
        debug_assert!(self.slots[slot].key == EMPTY);
        debug_assert!(key != u64::MAX);
        self.slots[slot] = Slot {
            key: words(key),
            value,
        };
        self.len += 1;
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: u64) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        let key = words(key);
        loop {
            let slot = self.slots[i];
            if slot.key == EMPTY {
                return None;
            }
            if slot.key == key {
                return Some(slot.value);
            }
            i = (i + 1) & mask;
        }
    }

    pub(crate) fn insert(&mut self, key: u64, value: T) {
        debug_assert!(key != u64::MAX);
        if self.len >= self.limit {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        let key_words = words(key);
        loop {
            let slot = self.slots[i].key;
            if slot == EMPTY {
                self.insert_at(i, key, value);
                return;
            }
            if slot == key_words {
                self.slots[i].value = value;
                return;
            }
            i = (i + 1) & mask;
        }
    }

    /// Retain the working table's allocation size across a reduction rollback.
    pub(crate) fn match_capacity(&mut self, working: &Self) {
        while self.slots.len() < working.slots.len() {
            self.grow();
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(crate) fn all_entries(&self, valid: impl Fn(u32, u32, T) -> bool) -> bool {
        self.slots.iter().all(|slot| slot.key == EMPTY || valid(slot.key[0], slot.key[1], slot.value))
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn size(&self) -> usize {
        self.len * std::mem::size_of::<Slot<T>>()
    }

    pub(crate) fn clear(&mut self) {
        if self.len > 0 {
            if self.slots.len() > (1 << 16) && self.len * 4 < self.slots.len() {
                self.slots = Vec::new();
                self.limit = 0;
                self.shift = 64;
            } else {
                for slot in &mut self.slots {
                    slot.key = EMPTY;
                }
            }
            self.len = 0;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let size = (2 * self.slots.len()).max(MIN_SLOTS);
        let empty = Slot {
            key: EMPTY,
            value: self.filler,
        };
        let old = std::mem::replace(&mut self.slots, vec![empty; size]);
        self.shift = 64 - size.trailing_zeros();
        self.limit = size / 64 * 49;
        let mask = size - 1;
        for slot in old {
            if slot.key != EMPTY {
                let mut i = self.home(pack(slot.key[0], slot.key[1]));
                while self.slots[i].key != EMPTY {
                    i = (i + 1) & mask;
                }
                self.slots[i] = slot;
            }
        }
    }
}

/// Fixed-size direct-mapped cache with O(1) epoch clearing.
/// Allocated lazily on first insertion so empty stores use zero heap memory.
#[derive(Clone, Copy)]
struct LossySlot<T: Copy> {
    key: u64,
    epoch: u32,
    value: T,
}

#[derive(Clone)]
pub(crate) struct Lossy<T: Copy, const BITS: u32> {
    slots: Vec<LossySlot<T>>,
    epoch: u32,
}

impl<T: Copy + Default, const BITS: u32> Default for Lossy<T, BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }
}

impl<T: Copy + Default, const BITS: u32> Lossy<T, BITS> {
    #[inline(always)]
    fn idx(key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - BITS)) as usize
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: u64) -> Option<T> {
        if self.slots.is_empty() {
            return None;
        }
        let slot = self.slots[Self::idx(key)];
        if slot.epoch == self.epoch && slot.key == key {
            Some(slot.value)
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, key: u64, value: T) {
        if self.slots.is_empty() {
            self.alloc();
        }
        let i = Self::idx(key);
        self.slots[i] = LossySlot {
            key,
            epoch: self.epoch,
            value,
        };
    }

    #[cold]
    #[inline(never)]
    fn alloc(&mut self) {
        self.slots = vec![
            LossySlot {
                key: 0,
                epoch: 0,
                value: T::default(),
            };
            1usize << BITS
        ];
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            for slot in &mut self.slots {
                slot.epoch = 0;
            }
            self.epoch = 1;
        }
    }

    pub(crate) fn size(&self) -> usize {
        self.slots.len() * std::mem::size_of::<LossySlot<T>>()
    }

    #[cfg(any(debug_assertions, test))]
    pub(crate) fn all_entries(&self, valid: impl Fn(u32, u32, T) -> bool) -> bool {
        let epoch = self.epoch;
        self.slots.iter().all(|slot| {
            slot.epoch != epoch || valid((slot.key >> 32) as u32, slot.key as u32, slot.value)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn behaves_like_a_map() {
        let mut t = Table::<u32>::default();
        let mut m = std::collections::HashMap::new();
        let mut x: u64 = 1;
        for i in 0..20_000u32 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let key = pack((x % 31) as u32, (x % 997) as u32);
            match t.probe(key) {
                Probe::Found(v) => assert_eq!(Some(&v), m.get(&key)),
                Probe::Vacant(slot) => {
                    assert!(!m.contains_key(&key));
                    t.insert_at(slot, key, i);
                    m.insert(key, i);
                }
            }
            assert_eq!(t.get(key), m.get(&key).copied());
        }
        assert_eq!(t.len(), m.len());
        t.clear();
        assert_eq!(t.len(), 0);
        assert_eq!(t.get(1), None);
        t.insert(1, 42);
        assert_eq!(t.get(u64::MAX), None);
    }
}
