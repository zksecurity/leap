use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy)]
pub(super) enum ListKind { Declarations, Lemmas, Matchers }

impl ListKind {
    fn index(&self) -> usize {
        match self { ListKind::Declarations => 0, ListKind::Lemmas => 1, ListKind::Matchers => 2 }
    }
}

#[derive(Default)]
struct Marks {
    next: usize,
    active: FxHashMap<usize, [usize; 3]>,
}

/// The marks held by the tasks that run on one fiber, each inside the one before it. Every fiber has lists of its own.
#[derive(Clone, Default)]
pub(super) struct ModuleMarks(Rc<RefCell<Marks>>);

impl ModuleMarks {
    pub(super) fn mark(&self, lengths: [usize; 3]) -> TaskEntryMark {
        let mut marks = self.0.borrow_mut();
        let id = marks.next;
        marks.next += 1;
        marks.active.insert(id, lengths);
        TaskEntryMark { marks: self.clone(), id }
    }

    fn update(&self, list: &ListKind, update: impl Fn(usize) -> usize) {
        let index = list.index();
        for positions in self.0.borrow_mut().active.values_mut() {
            positions[index] = update(positions[index]);
        }
    }
}

pub(super) struct TaskEntryMark {
    marks: ModuleMarks,
    id: usize,
}

impl TaskEntryMark {
    pub(super) fn positions(&self) -> [usize; 3] {
        self.marks.0.borrow().active[&self.id]
    }
}

impl Drop for TaskEntryMark {
    fn drop(&mut self) {
        self.marks.0.borrow_mut().active.remove(&self.id);
    }
}

/// A list of module entries. Each running task keeps a mark separating the entries it began with from later ones.
/// Removing an entry also removes it from the prefix of every live mark that included it.
pub struct ModuleList<T> {
    entries: Vec<T>,
    marks: ModuleMarks,
    kind: ListKind,
}

impl<T> std::ops::Deref for ModuleList<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.entries
    }
}

/// The entries of a list while another declaration uses it, with the prefix of each live mark.
pub(super) struct SuspendedList<T> {
    entries: Vec<T>,
    marks: FxHashMap<usize, usize>,
}

impl<T> ModuleList<T> {
    /// Set the entries aside: the list is empty until `resume`.
    pub(super) fn suspend(&mut self) -> SuspendedList<T> {
        let index = self.kind.index();
        let marks = self.marks.0.borrow().active.iter().map(|(&id, positions)| (id, positions[index])).collect();
        SuspendedList { entries: self.take(), marks }
    }

    /// Go back to the entries set aside, without those added since. A task that began in between began with all of them.
    pub(super) fn resume(&mut self, suspended: SuspendedList<T>) {
        let index = self.kind.index();
        self.entries = suspended.entries;
        for (id, positions) in &mut self.marks.0.borrow_mut().active {
            positions[index] = suspended.marks.get(id).copied().unwrap_or(self.entries.len());
        }
    }

    pub(super) fn new(marks: &ModuleMarks, kind: ListKind) -> Self {
        Self { entries: Vec::new(), marks: marks.clone(), kind }
    }

    /// The list of another fiber, which starts with these entries and has the marks `marks`.
    pub(super) fn fork(&self, marks: &ModuleMarks) -> Self where T: Clone {
        Self { entries: self.entries.clone(), marks: marks.clone(), kind: self.kind }
    }

    pub fn push(&mut self, entry: T) {
        self.entries.push(entry);
    }

    pub fn extend(&mut self, entries: impl IntoIterator<Item = T>) {
        self.entries.extend(entries);
    }

    pub fn clear(&mut self) {
        self.truncate(0);
    }

    pub(super) fn truncate(&mut self, len: usize) {
        self.entries.truncate(len);
        self.marks.update(&self.kind, |mark| mark.min(len));
    }

    pub(crate) fn take(&mut self) -> Vec<T> {
        self.marks.update(&self.kind, |_| 0);
        std::mem::take(&mut self.entries)
    }

    pub(super) fn drain_from(&mut self, start: usize) -> std::vec::Drain<'_, T> {
        let drain = self.entries.drain(start..);
        self.marks.update(&self.kind, |mark| mark.min(start));
        drain
    }

    pub(super) fn splice_at(&mut self, index: usize, entries: impl IntoIterator<Item = T>) {
        let index = index.min(self.entries.len());
        let before = self.entries.len();
        self.entries.splice(index..index, entries);
        let added = self.entries.len() - before;
        if added > 0 {
            self.marks.update(&self.kind, |mark| if mark >= index { mark + added } else { mark });
        }
    }

    pub(super) fn replace_all(&mut self, entries: Vec<T>) {
        let len = entries.len();
        self.entries = entries;
        self.marks.update(&self.kind, |mark| mark.min(len));
    }

    pub(super) fn extract_from(&mut self, start: usize, mut remove: impl FnMut(&T) -> bool) -> impl Iterator<Item = T> {
        let mut position = start;
        let marks = &self.marks;
        let kind = &self.kind;
        self.entries.extract_if(start.., move |entry| {
            if remove(entry) {
                marks.update(kind, |mark| mark - usize::from(mark > position));
                true
            } else {
                position += 1;
                false
            }
        })
    }

}

/// The module-local matcher and auxiliary-lemma caches have a branch at
/// every theorem signature. A reader extends its own path through the
/// vector while the owner keeps advancing. Task marks are runtime-local.
pub struct ModuleCache<T: Copy> {
    entries: im::Vector<T>,
    marks: ModuleMarks,
    kind: ListKind,
}

impl<T: Copy> std::ops::Deref for ModuleCache<T> {
    type Target = im::Vector<T>;
    fn deref(&self) -> &Self::Target { &self.entries }
}

impl<T: Copy> ModuleCache<T> {
    pub(super) fn new(marks: &ModuleMarks, kind: ListKind) -> Self {
        Self { entries: im::Vector::new(), marks: marks.clone(), kind }
    }

    /// The cache of another fiber, which starts with these entries and has the marks `marks`.
    pub(super) fn fork(&self, marks: &ModuleMarks) -> Self {
        Self { entries: self.entries.clone(), marks: marks.clone(), kind: self.kind }
    }

    pub(super) fn install(&mut self, entries: im::Vector<T>) {
        assert!(self.entries.is_empty());
        self.entries = entries;
    }

    pub fn push(&mut self, entry: T) { self.entries.push_back(entry); }

    pub fn extend(&mut self, entries: impl IntoIterator<Item = T>) { self.entries.extend(entries); }

    pub fn clear(&mut self) { self.truncate(0); }

    pub(super) fn truncate(&mut self, len: usize) {
        if self.len() > len {
            self.entries.truncate(len);
            self.marks.update(&self.kind, |mark| mark.min(len));
        }
    }

    pub(super) fn extract_from(&mut self, mut start: usize, mut remove: impl FnMut(&T) -> bool) -> impl Iterator<Item = T> {
        std::iter::from_fn(move || {
            while let Some(entry) = self.entries.get(start) {
                if remove(entry) {
                    self.marks.update(&self.kind, |mark| mark - usize::from(mark > start));
                    return Some(self.entries.remove(start));
                }
                start += 1;
            }
            None
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_proof_extends_its_own_matcher_cache() {
        let marks = ModuleMarks::default();
        let mut owner = ModuleCache::new(&marks, ListKind::Matchers);
        owner.extend(0..150);
        let mut proof = ModuleCache::new(&ModuleMarks::default(), ListKind::Matchers);
        proof.install(owner.clone());
        let mark = marks.mark([0, 0, owner.len()]);
        owner.push(150);
        proof.truncate(100);
        proof.push(151);
        assert!(owner.extract_from(20, |&i| i == 30 || i == 150).eq([30, 150]));
        assert_eq!(mark.positions()[2], 149);
        assert_eq!(owner[30], 31);
        assert_eq!(proof[30], 30);
        assert_eq!(proof[100], 151);
    }

    #[test]
    fn task_marks_follow_entries_removed_while_either_task_runs() {
        let marks = ModuleMarks::default();
        let mut entries = ModuleList::new(&marks, ListKind::Declarations);
        entries.extend([1, 2, 3]);
        let first = marks.mark([entries.len(), 0, 0]);
        entries.extend([4, 5]);
        let second = marks.mark([entries.len(), 0, 0]);

        drop(first);
        entries.extract_from(3, |entry| *entry == 4).for_each(drop);
        assert_eq!(second.positions()[0], 4);
        entries.truncate(2);
        assert_eq!(second.positions()[0], 2);
        entries.push(6);
        assert_eq!(&entries[second.positions()[0]..], &[6]);
    }

    /// Another declaration uses the list between `suspend` and `resume`. A task that runs across keeps the prefix it
    /// began with, and one that begins in between has all of the entries that come back, however many the list had then.
    #[test]
    fn task_marks_keep_their_prefix_of_a_suspended_list() {
        for inner in [0, 2, 6] {
            let marks = ModuleMarks::default();
            let mut entries = ModuleList::new(&marks, ListKind::Declarations);
            entries.extend([1, 2, 3]);
            let before = marks.mark([2, 7, 8]);
            let suspended = entries.suspend();
            assert!(entries.is_empty());
            let early = marks.mark([entries.len(), 7, 8]);
            entries.extend(10..10 + inner);
            let late = marks.mark([entries.len(), 7, 8]);
            entries.truncate(1);
            entries.resume(suspended);
            assert_eq!(&*entries, &[1, 2, 3]);
            assert_eq!(before.positions(), [2, 7, 8]);
            assert_eq!(early.positions(), [3, 7, 8]);
            assert_eq!(late.positions(), [3, 7, 8]);
            entries.push(4);
            assert_eq!(&entries[early.positions()[0]..], &[4]);
        }
    }
}
