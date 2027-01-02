//! A number for each of many terms. A command's or module's lasting terms lie close together in the store, so a table of
//! theirs is made of pages, about four bytes a term where a hash map takes sixteen. A batch can also touch just a few
//! terms in each of many places: pages are small, and two levels lead to them.
use crate::env::Store;
use crate::expr::Expr;
use rustc_hash::FxHashMap;

const PAGE: usize = 128;
const CHUNK: usize = 256;
const NONE: u32 = u32::MAX;

/// The pages of `CHUNK * PAGE` = 32,768 terms.
type Chunk = Box<[Option<Box<[u32; PAGE]>>; CHUNK]>;

pub(crate) struct ExprTable {
    /// The first term that has a place in the pages.
    start: u32,
    chunks: Vec<Option<Chunk>>,
    /// The numbers of the terms before `start`: those of the base, and a declaration's own.
    others: FxHashMap<Expr, u32>,
}

impl ExprTable {
    pub(crate) fn new(st: &Store) -> Self {
        Self { start: st.ex.persist_start(), chunks: Vec::new(), others: FxHashMap::default() }
    }

    #[inline(always)]
    fn place(&self, e: Expr) -> Option<(usize, usize, usize)> {
        let i = e.0.checked_sub(self.start)? as usize;
        Some((i / (PAGE * CHUNK), i / PAGE % CHUNK, i % PAGE))
    }

    #[inline(always)]
    pub(crate) fn get(&self, e: Expr) -> Option<u32> {
        let Some((chunk, page, i)) = self.place(e) else { return self.others.get(&e).copied() };
        let n = self.chunks.get(chunk)?.as_deref()?[page].as_deref()?[i];
        (n != NONE).then_some(n)
    }

    /// Give `e` the number `n`, which isn't `u32::MAX`.
    #[inline(always)]
    pub(crate) fn insert(&mut self, e: Expr, n: u32) {
        debug_assert_ne!(n, NONE);
        let Some((chunk, page, i)) = self.place(e) else {
            self.others.insert(e, n);
            return;
        };
        if chunk >= self.chunks.len() { self.chunks.resize_with(chunk + 1, || None); }
        let pages = self.chunks[chunk].get_or_insert_with(|| Box::new([const { None }; CHUNK]));
        pages[page].get_or_insert_with(|| Box::new([NONE; PAGE]))[i] = n;
    }

    /// The same table with each term among the `others`.
    #[cfg(test)]
    pub(crate) fn hashed() -> Self {
        Self { start: u32::MAX, chunks: Vec::new(), others: FxHashMap::default() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_span_sparse_pages_and_the_terms_before_them() {
        let st = Store::empty();
        let start = st.ex.persist_start();
        let mut t = ExprTable::new(&st);
        let offsets = [0, PAGE - 1, PAGE, PAGE * 3, 4_096_000 - 1, 4_096_000, 12_000_000];
        for (i, offset) in offsets.into_iter().enumerate() {
            let e = Expr(start + offset as u32);
            assert_eq!(t.get(e), None);
            t.insert(e, i as u32);
        }
        t.insert(Expr(start - 1), NONE - 1);
        assert_eq!(t.get(Expr(start - 1)), Some(NONE - 1));
        assert_eq!(t.get(Expr(start + 1)), None);
        assert_eq!(t.get(Expr(start + 2 * PAGE as u32)), None);
        for (i, offset) in offsets.into_iter().enumerate() {
            assert_eq!(t.get(Expr(start + offset as u32)), Some(i as u32));
        }
    }
}
