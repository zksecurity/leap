//! Borrows lent to code the borrower calls back: a `&mut` value held for the duration of a call into code (Lean code
//! run by the interpreter, say) that reaches it again from the same thread, through the runtime rather than through
//! the call's arguments.

use std::cell::RefCell;
use std::marker::PhantomData;
use std::ptr::NonNull;

/// A family of borrowed values, by lifetime: `Value<'a>` is what a lender lends for `'a` (a trait object
/// `dyn Trait + 'a`, typically).
pub trait Family: 'static {
    type Value<'a>: ?Sized + 'a;
}

/// The values lent by the lenders in progress on this slot, innermost last; each `None` while its borrower uses it.
pub struct LentSlot<F: Family> {
    lent: RefCell<Vec<Option<NonNull<F::Value<'static>>>>>,
    family: PhantomData<F>,
}

impl<F: Family> Default for LentSlot<F> {
    fn default() -> Self {
        LentSlot { lent: RefCell::new(Vec::new()), family: PhantomData }
    }
}

/// Takes the lender's entry off the slot when the lend ends, also when it unwinds.
struct Lend<'s, F: Family> {
    slot: &'s LentSlot<F>,
    depth: usize,
}

impl<F: Family> Drop for Lend<'_, F> {
    fn drop(&mut self) {
        self.slot.lent.borrow_mut().truncate(self.depth);
    }
}

impl<F: Family> LentSlot<F> {
    /// Run `f` with `value` lent on this slot: [`LentSlot::with`] reaches it from within `f`.
    pub fn lend<'a, R>(&self, value: &'a mut F::Value<'a>, f: impl FnOnce() -> R) -> R {
        let ptr: NonNull<F::Value<'a>> = NonNull::from(value);
        // SAFETY: the same pointer, its lifetime erased: `Value<'a>` and `Value<'static>` differ only in lifetime, so
        // the pointer has the same layout (a thin or fat pointer alike). The erased pointer is used only by `with`
        // while this entry is on the slot, which `Lend` removes before `lend` returns, so within `'a`.
        let ptr: NonNull<F::Value<'static>> = unsafe { std::mem::transmute_copy(&ptr) };
        let depth = {
            let mut lent = self.lent.borrow_mut();
            lent.push(Some(ptr));
            lent.len() - 1
        };
        let _lend = Lend { slot: self, depth };
        f()
    }

    /// Run `f` on the innermost value lent on this slot, which is taken from the slot meanwhile (a call back into
    /// the same lender from `f` finds none): `None` when nothing is lent, or the innermost value is in use.
    pub fn with<R>(&self, f: impl for<'b> FnOnce(&'b mut F::Value<'b>) -> R) -> Option<R> {
        let (depth, ptr) = {
            let mut lent = self.lent.borrow_mut();
            let depth = lent.len().checked_sub(1)?;
            (depth, lent[depth].take()?)
        };
        /// Puts the value back when `f` ends, also when it unwinds.
        struct Restore<'s, F: Family> {
            slot: &'s LentSlot<F>,
            depth: usize,
            ptr: NonNull<F::Value<'static>>,
        }
        impl<F: Family> Drop for Restore<'_, F> {
            fn drop(&mut self) {
                if let Some(entry) = self.slot.lent.borrow_mut().get_mut(self.depth) {
                    *entry = Some(self.ptr);
                }
            }
        }
        let restore = Restore { slot: self, depth, ptr };
        // SAFETY: the value a `lend` in progress on this thread lends (its entry is on the slot, so its `'a` has not
        // ended), and no other reference to it is live: its lender passed it in as `&mut` and does not use it until
        // `lend` returns, and the entry is taken while this borrow lives, so no other `with` hands it out.
        Some(f(unsafe { reborrow::<F>(restore.ptr) }))
    }
}

/// The value behind `ptr`, borrowed for `'b`, within the lend that put it on the slot.
///
/// # Safety
/// `ptr` is a lent value's, its lend still in progress and `'b` within it, and no other reference to it is live for
/// `'b`.
unsafe fn reborrow<'b, F: Family>(ptr: NonNull<F::Value<'static>>) -> &'b mut F::Value<'b> {
    // SAFETY: the pointer at the lifetime it was lent at or shorter (the caller's), same layout as `lend` argues.
    let ptr: NonNull<F::Value<'b>> = unsafe { std::mem::transmute_copy(&ptr) };
    // SAFETY: the caller's: a live value, not otherwise referenced for `'b`.
    unsafe { &mut *ptr.as_ptr() }
}

#[cfg(test)]
mod tests {
    use super::*;

    trait Count {
        fn bump(&mut self) -> usize;
    }
    struct Counter<'a>(&'a mut usize);
    impl Count for Counter<'_> {
        fn bump(&mut self) -> usize {
            *self.0 += 1;
            *self.0
        }
    }
    struct Counts;
    impl Family for Counts {
        type Value<'a> = dyn Count + 'a;
    }

    #[test]
    fn a_lent_value_is_reached_once_at_a_time_and_innermost_first() {
        let slot = LentSlot::<Counts>::default();
        assert!(slot.with(|c| c.bump()).is_none());
        let (mut outer, mut inner) = (0, 10);
        slot.lend(&mut Counter(&mut outer), || {
            assert_eq!(slot.with(|c| c.bump()), Some(1));
            // A callback that reaches the slot again while the value is in use finds none.
            assert_eq!(slot.with(|c| { c.bump(); slot.with(|c| c.bump()) }), Some(None));
            slot.lend(&mut Counter(&mut inner), || assert_eq!(slot.with(|c| c.bump()), Some(11)));
            assert_eq!(slot.with(|c| c.bump()), Some(3));
        });
        assert!(slot.with(|c| c.bump()).is_none());
        assert_eq!((outer, inner), (3, 11));
    }
}
