//! A memo over the store's node or level handles, sized by what a checker visits rather than by the store: the
//! handles are grouped in pages, and a page is allocated when one of its handles is first written. A module that
//! reaches a few regions of a large store holds those pages; one that reaches all of it holds what a vector over the
//! store would, and a directory of an entry per page.

const PAGE: usize = 4096;

/// A total map from the handles below `len` to `T`, `T::default()` where nothing was written.
#[derive(Clone)]
pub(crate) struct NodeMemo<T> {
    len: usize,
    pages: Vec<Option<Vec<T>>>,
}

impl<T> Default for NodeMemo<T> {
    fn default() -> Self {
        Self { len: 0, pages: Vec::new() }
    }
}

impl<T: Copy + Default> NodeMemo<T> {
    /// The handles the memo covers: those below it.
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Cover the handles below `len`.
    pub(crate) fn cover(&mut self, len: usize) {
        if self.len < len {
            self.len = len;
        }
    }

    /// The value at `i`, which the memo covers.
    pub(crate) fn get(&self, i: usize) -> T {
        assert!(i < self.len, "node memo read beyond its handles");
        match self.pages.get(i / PAGE) {
            Some(Some(page)) => page[i % PAGE],
            _ => T::default(),
        }
    }

    /// Write `value` at `i`, which the memo covers, and return what was there.
    pub(crate) fn replace(&mut self, i: usize, value: T) -> T {
        assert!(i < self.len, "node memo write beyond its handles");
        let at = i / PAGE;
        while self.pages.len() <= at {
            self.pages.push(None);
        }
        if self.pages[at].is_none() {
            self.pages[at] = Some(vec![T::default(); PAGE]);
        }
        match &mut self.pages[at] {
            Some(page) => std::mem::replace(&mut page[i % PAGE], value),
            None => unreachable!("the page was just written"),
        }
    }

    /// Forget the handles from `len` on: covered again, they read the default.
    pub(crate) fn truncate(&mut self, len: usize) {
        if len >= self.len {
            return;
        }
        self.len = len;
        // The page holding `len` keeps the handles below it; the pages after it go.
        let at = len / PAGE;
        let keep = if len % PAGE == 0 { at } else { at + 1 };
        self.pages.truncate(keep);
        if len % PAGE != 0 {
            if let Some(Some(page)) = self.pages.get_mut(at) {
                let mut k = len % PAGE;
                while k < PAGE {
                    page[k] = T::default();
                    k += 1;
                }
            }
        }
    }

    /// Forget every handle.
    pub(crate) fn clear(&mut self) {
        self.len = 0;
        self.pages = Vec::new();
    }

    /// The pages written.
    #[cfg(test)]
    pub(crate) fn pages_held(&self) -> usize {
        self.pages.iter().filter(|page| page.is_some()).count()
    }

    /// The value at every handle the memo covers.
    #[cfg(test)]
    pub(crate) fn values(&self) -> Vec<T> {
        (0..self.len).map(|i| self.get(i)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::{NodeMemo, PAGE};

    #[test]
    fn a_memo_holds_the_pages_written_and_reads_default_elsewhere() {
        let mut m = NodeMemo::<u8>::default();
        assert!(m.is_empty());
        m.cover(100 * PAGE);
        assert_eq!((m.len(), m.pages_held()), (100 * PAGE, 0));
        assert_eq!(m.get(7), 0);
        assert_eq!(m.replace(7, 3), 0);
        assert_eq!(m.replace(50 * PAGE + 1, 9), 0);
        assert_eq!((m.get(7), m.get(8), m.get(50 * PAGE + 1), m.get(99 * PAGE)), (3, 0, 9, 0));
        assert_eq!(m.pages_held(), 2);
        m.cover(10);
        assert_eq!(m.len(), 100 * PAGE);
    }

    #[test]
    fn truncating_forgets_the_handles_from_the_length_on() {
        let mut m = NodeMemo::<bool>::default();
        m.cover(3 * PAGE);
        m.replace(3, true);
        m.replace(PAGE + 5, true);
        m.replace(PAGE + 6, true);
        m.replace(2 * PAGE + 1, true);
        m.truncate(PAGE + 6);
        assert_eq!((m.len(), m.pages_held()), (PAGE + 6, 2));
        m.cover(3 * PAGE);
        assert!(m.get(3) && m.get(PAGE + 5));
        assert!(!m.get(PAGE + 6) && !m.get(2 * PAGE + 1));
        m.truncate(PAGE);
        assert_eq!(m.pages_held(), 1);
        m.truncate(0);
        assert!(m.is_empty());
        m.cover(10);
        assert!(!m.get(3));
    }

    /// A cut past every written page keeps them all, whole: no earlier page is taken for the cut's.
    #[test]
    fn truncating_beyond_the_written_pages_keeps_them() {
        let mut m = NodeMemo::<u8>::default();
        m.cover(3 * PAGE);
        m.replace(PAGE - 1, 7);
        m.truncate(2 * PAGE + 5);
        assert_eq!(m.get(PAGE - 1), 7);
        m.cover(3 * PAGE);
        assert_eq!(m.get(PAGE - 1), 7);
        assert_eq!(m.get(2 * PAGE + 5), 0);
    }

    /// Cuts at a page's last handle, at a page boundary and just past it.
    #[test]
    fn truncating_at_page_boundaries_keeps_the_handles_below() {
        for (cut, kept, gone) in [(PAGE - 1, PAGE - 2, PAGE - 1), (PAGE, PAGE - 1, PAGE), (PAGE + 1, PAGE, PAGE + 1)] {
            let mut m = NodeMemo::<u8>::default();
            m.cover(3 * PAGE);
            for i in [PAGE - 2, PAGE - 1, PAGE, PAGE + 1] {
                m.replace(i, 1);
            }
            m.truncate(cut);
            m.cover(3 * PAGE);
            assert_eq!((m.get(kept), m.get(gone)), (1, 0), "cut {cut}");
        }
    }

    #[test]
    fn clearing_forgets_every_handle() {
        let mut m = NodeMemo::<u64>::default();
        m.cover(10);
        m.replace(2, 5);
        m.clear();
        assert!(m.is_empty());
        m.cover(20);
        assert_eq!((m.get(2), m.pages_held()), (0, 0));
    }
}
