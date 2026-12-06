//! Typed access to Lean values. A handle's type parameter ([`Obj<T>`], [`Ref<'a, T>`]) names the value's Lean type;
//! this module gives Lean core's built-in containers their accessors, and [`crate::views`] (generated from stock's
//! constructor layouts) every other type the host reads. Accessors read a field by its name at the offset the type's
//! layout gives it, borrowed for as long as the value, so reading takes no reference counts; under the `rc-check`
//! feature every read also checks that the value is live and built by the constructor it is read as.
//!
//! A hosted type's values may be host handles (external objects whose fields the host materializes on demand, `Host`'s
//! `ext_*` hooks): its accessors take the runtime and may fail.
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use std::marker::PhantomData;

/// `Array T`.
pub struct Array<T>(PhantomData<fn() -> T>);
/// `List T`.
pub struct List<T>(PhantomData<fn() -> T>);
/// `Option T`.
pub struct Opt<T>(PhantomData<fn() -> T>);
/// `Prod A B`.
pub struct Prod<A, B>(PhantomData<fn() -> (A, B)>);
/// `Nat`: a boxed scalar when small, else a big number.
pub enum Nat {}
/// `String`.
pub enum Str {}
/// `Bool`, as an object (boxed).
pub enum Bool {}

/// `ST.Ref σ T` (`IO.Ref T`): a cell.
pub struct StRef<T>(PhantomData<fn() -> T>);
/// The result of an `IO` (`EIO`, `BaseIO`, `ST`) action of value `T`, `EST.Out`: `ok` (tag 0) or `error` (tag 1).
pub type IoResult<T> = crate::views::EstOut<Any, Any, T>;

/// A scalar field's Rust type, read from the word a host's scalar projection gives.
pub trait Scalar: Copy {
    fn from_word(w: u64) -> Self;
}

macro_rules! scalar {
    ($($t:ty),*) => {$(impl Scalar for $t { #[inline(always)] fn from_word(w: u64) -> Self { w as $t } })*};
}
scalar!(u8, u16, u32, u64, usize);

impl Scalar for bool {
    #[inline(always)]
    fn from_word(w: u64) -> Self { w as u8 != 0 }
}
impl Scalar for f64 {
    #[inline(always)]
    fn from_word(w: u64) -> Self { f64::from_bits(w) }
}
impl Scalar for f32 {
    #[inline(always)]
    fn from_word(w: u64) -> Self { f32::from_bits(w as u32) }
}

/// The checks of the `rc-check` feature on a read of a constructor with tag `cidx` and `size` object fields.
#[inline(always)]
fn checked(o: O, cidx: u8, size: usize) {
    #[cfg(feature = "rc-check")]
    {
        check_live(o, "view");
        assert!(!is_scalar(o) && unsafe { tag(o) } == cidx && unsafe { ctor_num_objs(o) } == size,
            "a view of constructor {cidx} with {size} object fields reads {}", if is_scalar(o) { "a scalar".to_string() } else { format!("tag {}", unsafe { tag(o) }) });
    }
    let _ = (o, cidx, size);
}

impl<'a, T> Ref<'a, T> {
    /// Object field `i` of a value built by constructor `cidx` of `size` object fields.
    #[inline(always)]
    pub(crate) unsafe fn obj_field<F>(self, cidx: u8, size: usize, i: usize) -> Ref<'a, F> {
        checked(self.raw(), cidx, size);
        unsafe { Ref::from_raw(ctor_get(self.raw(), i)).cast() }
    }
    /// Word `i` (counting the object fields) of a value built by constructor `cidx`: a `USize` field.
    #[inline(always)]
    pub(crate) unsafe fn usize_field(self, cidx: u8, size: usize, i: usize) -> usize {
        checked(self.raw(), cidx, size);
        unsafe { *(ctor_objs(self.raw()).add(i) as *const usize) }
    }
    /// The scalar at byte `off` past the first `n` words of a value built by constructor `cidx`.
    #[inline(always)]
    pub(crate) unsafe fn scalar_at<S: Copy>(self, cidx: u8, size: usize, n: usize, off: usize) -> S {
        checked(self.raw(), cidx, size);
        unsafe { (ctor_scalar(self.raw(), n, off) as *const S).read_unaligned() }
    }
    /// The constructor index of a value of a hosted type (the interpreter's `case`).
    #[inline(always)]
    pub(crate) fn hosted_tag<H: Host>(self, rt: &mut Rt<H>) -> R<usize> {
        if self.is_external() { H::ext_tag(rt, self.raw()) } else { Ok(self.obj_tag()) }
    }
    /// [`Ref::obj_field`] of a value of a hosted type.
    #[inline(always)]
    pub(crate) unsafe fn hosted_field<F, H: Host>(self, rt: &mut Rt<H>, cidx: u8, size: usize, i: usize) -> R<Ref<'a, F>> {
        if self.is_external() {
            return H::ext_proj(rt, self.raw(), i).map(|f| unsafe { Ref::from_raw(f).cast() });
        }
        Ok(unsafe { self.obj_field(cidx, size, i) })
    }
    /// [`Ref::scalar_at`] of a value of a hosted type.
    #[inline(always)]
    pub(crate) unsafe fn hosted_scalar<S: Scalar, H: Host>(self, rt: &mut Rt<H>, cidx: u8, size: usize, n: usize, off: usize) -> R<S> {
        if self.is_external() {
            return H::ext_sproj(rt, self.raw(), n, off).map(S::from_word);
        }
        Ok(unsafe { self.scalar_at(cidx, size, n, off) })
    }
}

impl<T> Obj<T> {
    /// The same object as an untyped handle, in place.
    #[inline(always)]
    fn untyped(&mut self) -> &mut Obj {
        // `Obj<T>` is `repr(transparent)` over the object pointer for every `T`.
        unsafe { &mut *(self as *mut Obj<T> as *mut Obj) }
    }
    /// The constructor itself when exclusive, else a copy sharing its fields.
    #[inline(always)]
    pub(crate) fn unshared_obj(self) -> Obj<T> {
        unsafe { self.erase().unshared().cast() }
    }
    /// Replace object field `i` of an exclusive constructor by `v`, giving back the old value.
    #[inline(always)]
    pub(crate) fn replace_field(&mut self, i: usize, v: Obj) -> Obj {
        self.untyped().replace(i, v)
    }
    /// Run `f` on object field `i` of an exclusive constructor and store what it gives.
    #[inline(always)]
    pub(crate) fn update_field(&mut self, i: usize, f: impl FnOnce(Obj) -> Obj) {
        self.untyped().update(i, f)
    }
    /// Run `f` on object field `i` of an exclusive constructor and store the value it gives. On its error the field
    /// holds a boxed 0, which only a caller that drops the whole value may allow.
    #[inline(always)]
    pub(crate) fn try_update_field<E>(&mut self, i: usize, f: impl FnOnce(Obj) -> Result<Obj, E>) -> Result<(), E> {
        self.untyped().try_update(i, f)
    }
    /// Replace object field `i` of an exclusive constructor, releasing the old value.
    #[inline(always)]
    pub(crate) fn set_field(&mut self, i: usize, v: Obj) {
        self.untyped().set(i, v)
    }
    /// Write `USize` word `i` of an exclusive constructor.
    #[inline(always)]
    pub(crate) fn set_usize_at(&mut self, i: usize, v: usize) {
        self.untyped().set_usize_field(i, v)
    }
    /// Write the scalar at byte `off` past the first `n` words of an exclusive constructor.
    #[inline(always)]
    pub(crate) fn set_scalar_at<S: Copy>(&mut self, n: usize, off: usize, v: S) {
        self.untyped().set_scalar_field(n, off, v)
    }
}

impl<T> Obj<Array<T>> {
    /// The empty array, the persistent literal `#[]`: a value of every array type that allocates nothing, which a
    /// field holds while its array is rebuilt.
    #[inline(always)]
    pub fn empty() -> Obj<Array<T>> {
        // SAFETY: the literal is persistent, so the handle owns no count, and an empty array is an `Array T`.
        unsafe { Obj::from_raw(empty_array_literal()).cast() }
    }
    /// Replace element `i` of the array, made exclusive, by `v`, giving back the old value.
    #[inline]
    pub fn replace(&mut self, i: usize, v: Obj<T>) -> Obj<T> {
        self.swap_at(i, v.erase())
    }
    /// Run `f` on element `i` of the array, made exclusive, and store what it gives.
    #[inline]
    pub fn update(&mut self, i: usize, f: impl FnOnce(Obj<T>) -> Obj<T>) {
        let old = self.swap_at(i, Obj::scalar(0));
        // The element holds no value of its type while `f` runs: unwinding out of it would leave the hole behind.
        let guard = crate::obj::AbortOnUnwind;
        let new = f(old);
        std::mem::forget(guard);
        drop(self.swap_at(i, new.erase()));
    }
    /// Element `i` of the array, made exclusive, given to `f`, which gives the new value or an error, which drops the
    /// whole array.
    #[inline]
    pub fn try_update<E>(mut self, i: usize, f: impl FnOnce(Obj<T>) -> Result<Obj<T>, E>) -> Result<Self, E> {
        let new = f(self.swap_at(i, Obj::scalar(0)))?;
        drop(self.swap_at(i, new.erase()));
        Ok(self)
    }
    /// Element `i` of the array, made exclusive, at its type, `v` (which need not have it) in its place.
    #[inline]
    fn swap_at(&mut self, i: usize, v: Obj) -> Obj<T> {
        assert!(i < self.borrow().len(), "an element of the array");
        let a = std::mem::replace(self.untyped(), Obj::scalar(0)).into_raw();
        // SAFETY: `exclusive` gives the array, or its copy, exclusive and with its elements, `i` among them; the old
        // element is an `Array T`'s.
        unsafe {
            let a = crate::containers::exclusive_array(a, 0);
            let old = std::mem::replace(&mut *array_data(a).add(i), v.into_raw());
            *self.untyped() = Obj::from_raw(a);
            Obj::from_raw(old).cast()
        }
    }
    /// Replace element `i` of the array, made exclusive, releasing the old value.
    pub fn put(&mut self, i: usize, v: Obj<T>) {
        drop(self.replace(i, v));
    }
}

impl<'a, T: 'a> Ref<'a, Array<T>> {
    /// The elements, borrowed as long as the array is.
    #[inline(always)]
    pub fn as_slice(self) -> &'a [Ref<'a, T>] {
        // SAFETY: the array's elements, each a `T` it holds while borrowed; `Ref` is a transparent object pointer.
        unsafe { std::slice::from_raw_parts(array_data(self.raw()) as *const Ref<'a, T>, self.len()) }
    }
}

impl<'a, T> Ref<'a, Array<T>> {
    #[inline(always)]
    pub fn len(self) -> usize {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == ARRAY, "an array view of another value");
        unsafe { array_size(self.raw()) }
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    /// Element `i`, when the array has it.
    #[inline(always)]
    pub fn get(self, i: usize) -> Option<Ref<'a, T>> {
        (i < self.len()).then(|| self.at(i))
    }
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Ref<'a, T>> + ExactSizeIterator {
        (0..self.len()).map(move |i| self.at(i))
    }
    /// Element `i`, which the array has.
    #[inline(always)]
    fn at(self, i: usize) -> Ref<'a, T> {
        // SAFETY: an element of the array, a `T` it holds while borrowed.
        unsafe { Ref::from_raw(*array_data(self.raw()).add(i)).cast() }
    }
    /// `Array.binSearchAux`: an element between `lo` and `hi` (inclusive, `hi` below the size) that `compare` finds
    /// equal, halving the range by `compare`'s order.
    pub fn bin_search(self, mut lo: usize, mut hi: usize, mut compare: impl FnMut(Ref<'a, T>) -> std::cmp::Ordering) -> Option<Ref<'a, T>> {
        assert!(lo <= hi && hi < self.len(), "a binary search within the array");
        loop {
            let mid = lo + (hi - lo) / 2;
            let entry = self.get(mid).expect("an element within the range");
            match compare(entry) {
                std::cmp::Ordering::Less => {
                    if mid == hi { return None; }
                    lo = mid + 1;
                }
                std::cmp::Ordering::Greater => {
                    if mid == lo { return None; }
                    hi = mid - 1;
                }
                std::cmp::Ordering::Equal => return Some(entry),
            }
        }
    }
}

impl<'a, T> Ref<'a, List<T>> {
    /// The head and tail of a `cons`, or `None` for `nil`.
    #[inline(always)]
    pub fn uncons(self) -> Option<(Ref<'a, T>, Ref<'a, List<T>>)> {
        if self.is_scalar() { return None; }
        unsafe { Some((self.obj_field(1, 2, 0), self.obj_field(1, 2, 1))) }
    }
    pub fn iter(self) -> impl Iterator<Item = Ref<'a, T>> {
        let mut l = self;
        std::iter::from_fn(move || {
            let (h, t) = l.uncons()?;
            l = t;
            Some(h)
        })
    }
}

/// A closure: the function it applies and the arguments it holds.
#[derive(Clone, Copy)]
pub struct ClosureView<'a>(Ref<'a>);

impl<'a> Ref<'a> {
    /// The closure this value is, when it is one.
    pub fn closure(self) -> Option<ClosureView<'a>> {
        (self.object_kind() == ObjKind::Closure).then_some(ClosureView(self))
    }
}

impl<'a> ClosureView<'a> {
    /// The function's index in the runtime's function table.
    pub fn fun_id(self) -> u32 {
        // SAFETY: a closure's header.
        unsafe { closure_fun(self.0.raw()) as u32 }
    }
    /// How many arguments the function takes.
    pub fn arity(self) -> usize {
        // SAFETY: a closure's header.
        unsafe { closure_arity(self.0.raw()) }
    }
    /// How many of them the closure holds.
    pub fn fixed(self) -> usize {
        // SAFETY: a closure's header.
        unsafe { closure_fixed(self.0.raw()) }
    }
    /// Its `i`th held argument, borrowed with the closure.
    pub fn arg(self, i: usize) -> Option<Ref<'a>> {
        // SAFETY: one of the closure's held arguments, which the closure keeps.
        (i < self.fixed()).then(|| unsafe { Ref::from_raw(*closure_args(self.0.raw()).add(i)) })
    }
}

impl<'a, T> Ref<'a, Opt<T>> {
    #[inline(always)]
    pub fn get(self) -> Option<Ref<'a, T>> {
        if self.is_scalar() { None } else { Some(unsafe { self.obj_field(1, 1, 0) }) }
    }
}

impl<'a, A, B> Ref<'a, Prod<A, B>> {
    #[inline(always)]
    pub fn fst(self) -> Ref<'a, A> {
        unsafe { self.obj_field(0, 2, 0) }
    }
    #[inline(always)]
    pub fn snd(self) -> Ref<'a, B> {
        unsafe { self.obj_field(0, 2, 1) }
    }
}

impl<'a> Ref<'a, Nat> {
    /// The number when it is small (a boxed scalar).
    #[inline(always)]
    pub fn small(self) -> Option<usize> {
        self.is_scalar().then(|| unbx(self.raw()))
    }

    /// The number modulo 2^64, as `UInt64.ofNat` and `USize.ofNat` (on 64-bit targets) take it; narrower wrapping
    /// conversions (`UInt32.ofNat`, …) truncate this.
    #[inline]
    pub fn to_u64_wrapping(self) -> u64 {
        match self.small() {
            Some(value) => value as u64,
            None => unsafe { mpz_low_u64(self.raw()) },
        }
    }

    /// The number as a machine integer when the entire number fits, as index and size uses take it.
    #[inline]
    pub fn to_machine<T: TryFrom<u64>>(self) -> Option<T> {
        let value = match self.small() {
            Some(value) => value as u64,
            None => unsafe { mpz_to_u64(self.raw()) }?,
        };
        T::try_from(value).ok()
    }

    /// The number, small or big.
    pub fn big(self) -> num_bigint::BigInt {
        crate::prims::num::big(self.raw())
    }
    /// `<` on natural numbers.
    pub fn lt(self, other: Ref<'_, Nat>) -> bool {
        match (self.small(), other.small()) {
            (Some(a), Some(b)) => a < b,
            _ => self.big() < other.big(),
        }
    }
    /// `==` on natural numbers.
    pub fn eq(self, other: Ref<'_, Nat>) -> bool {
        self.same(other) || (!self.is_scalar() && !other.is_scalar() && self.big() == other.big())
    }
}

#[cfg(test)]
mod nat_tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn wide_nat_conversions_check_the_entire_value() {
        let max_u32 = Obj::of_big(BigInt::from(u32::MAX));
        assert_eq!(max_u32.borrow().to_machine(), Some(u32::MAX));

        let more_than_u32 = Obj::of_big(BigInt::from(u32::MAX) + 1u32);
        assert_eq!(more_than_u32.borrow().to_machine::<u32>(), None);
        assert_eq!(more_than_u32.borrow().to_machine::<u64>(), Some(1 << 32));

        let max_word = Obj::of_big(BigInt::from(usize::MAX));
        assert_eq!(max_word.borrow().small(), None);
        assert_eq!(max_word.borrow().to_machine(), Some(usize::MAX));

        let more_than_u64 = Obj::of_big(BigInt::from(u64::MAX) + 1u32);
        assert_eq!(more_than_u64.borrow().to_machine::<u64>(), None);
        assert_eq!(more_than_u64.borrow().to_machine::<usize>(), None);
        assert_eq!(more_than_u64.borrow().to_u64_wrapping(), 0);

        let wide = Obj::of_big((BigInt::from(7u32) << 64u32) + 5u32);
        assert_eq!(wide.borrow().to_u64_wrapping(), 5);
        assert_eq!(max_word.borrow().to_u64_wrapping(), u64::MAX);
        assert_eq!(Obj::<Nat>::small(42).borrow().to_u64_wrapping(), 42);
    }
}

impl<'a> Ref<'a, Str> {
    #[inline(always)]
    pub fn as_str(self) -> &'a str {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == STRING, "a string view of another value");
        unsafe { str_ref(self.raw()) }
    }
    /// The string's bytes, without the terminator.
    #[inline(always)]
    pub fn bytes(self) -> &'a [u8] {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == STRING, "a string view of another value");
        unsafe { str_bytes(self.raw()) }
    }
}

impl<'a, T> Ref<'a, StRef<T>> {
    /// Lend the cell's own value during `f` for a local cell, without taking a reference. A shared cell lends an
    /// owned snapshot, since another thread may replace its value while `f` runs.
    #[inline(always)]
    pub fn with_value<H: Host, U>(self, rt: &Rt<H>, f: impl for<'b> FnOnce(Ref<'b, T>) -> U) -> U {
        let cell = self.raw();
        assert!(!is_scalar(cell) && unsafe { tag(cell) } == REF, "a cell view of another value");
        if unsafe { shared_ref(cell) } {
            let value = self.get_owned();
            f(value.borrow())
        } else {
            let value = self.get(rt);
            debug_assert!(!value.raw().is_null(), "a local cell's value is present during a read");
            f(value)
        }
    }

    /// Read an owned value as `ST.Ref.get` does, including for a shared cell.
    #[inline(always)]
    pub fn get_owned(self) -> Obj<T> {
        let cell = self.raw();
        assert!(!is_scalar(cell) && unsafe { tag(cell) } == REF, "a cell view of another value");
        unsafe { Obj::from_raw(read_ref(cell, false)).cast() }
    }

    /// The value of a thread-local reference, borrowed while its runtime is.
    #[inline(always)]
    pub fn get<'r, H: Host>(self, _rt: &'r Rt<H>) -> Ref<'r, T> where 'a: 'r {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == REF, "a cell view of another value");
        unsafe {
            assert!(!shared_ref(self.raw()), "a shared reference requires an owning read");
            Ref::from_raw(*cell_val(self.raw())).cast()
        }
    }

    /// Replace the cell's value, taking ownership of the reference the cell held.
    #[inline(always)]
    pub fn swap<H: Host>(self, rt: &mut Rt<H>, value: Obj<T>) -> R<Obj<T>> {
        let cell = self.raw();
        assert!(!is_scalar(cell) && unsafe { tag(cell) } == REF, "a cell view of another value");
        crate::prims::sys::swap_ref(rt, cell, value.erase()).map(|v| unsafe { v.cast() })
    }

    /// Move the value out of this cell, update it without running Lean code, and put it back through
    /// `ST.Ref.set`. The cell is empty while `f` runs; it can read no runtime state.
    pub fn modify<H: Host, U>(self, rt: &mut Rt<H>, f: impl FnOnce(Obj<T>) -> (Obj<T>, U)) -> R<U> {
        self.take_with(rt, |_, value| Ok(f(value)))
    }

    /// Move the value out of this cell, owned, give it to `f`, which may run Lean code that does not read this cell
    /// (it is empty meanwhile), and put back what `f` gives through `ST.Ref.set`: Lean's `ST.Ref.take` then `set`. An
    /// error of `f` leaves it empty.
    pub fn take_with<H: Host, U>(self, rt: &mut Rt<H>, f: impl FnOnce(&mut Rt<H>, Obj<T>) -> R<(Obj<T>, U)>) -> R<U> {
        let cell = self.raw();
        assert!(!is_scalar(cell) && unsafe { tag(cell) } == REF, "a cell view of another value");
        // SAFETY: a cell's value, moved out. As `ST.Ref.take` does, a converted cell remembers it, which the write
        // that puts the new value back shares its conversion with.
        let value = unsafe {
            let value = read_ref(cell, true);
            if shared_ref(cell) || cell_context(cell) == ESCAPED_CONTEXT { rt.taken.insert(cell as usize, value); }
            Obj::from_raw(value).cast()
        };
        let (value, result) = match f(rt, value) {
            Ok(r) => r,
            Err(e) => {
                rt.taken.remove(&(cell as usize));
                return Err(e);
            }
        };
        crate::prims::sys::ref_set(rt, cell, value.into_raw())?;
        Ok(result)
    }
}

impl<H: Host> Rt<H> {
    /// A new cell holding `v`, in the host's current cell context (`ST.Ref.mk`).
    pub fn new_ref<T>(&mut self, v: Obj<T>) -> Obj<StRef<T>> {
        unsafe { Obj::from_raw(crate::prims::sys::cell(self, REF, v.into_raw(), bx(0))).cast() }
    }
}

impl<'a, E, S, T> Ref<'a, crate::views::EstOut<E, S, T>> {
    /// The value of an `ok` result.
    #[inline(always)]
    pub fn ok(self) -> Option<Ref<'a, T>> {
        if self.tag() == 0 { Some(unsafe { self.obj_field(0, 1, 0) }) } else { None }
    }

    /// The exception of an `error` result.
    #[inline(always)]
    pub fn error(self) -> Option<Ref<'a>> {
        if self.tag() == 1 { Some(unsafe { self.obj_field(1, 1, 0) }) } else { None }
    }
}

impl<E, S, T> Obj<crate::views::EstOut<E, S, T>> {
    /// Move the value or error from an IO result. A shared result keeps its field; the caller gets its own reference to it.
    pub fn into_result(self) -> Result<Obj<T>, Obj> {
        let tag = self.borrow().tag();
        assert!(tag <= 1, "an IO result constructor");
        if self.is_exclusive() {
            let mut cell = self.erase();
            // The result is released right after, with the scalar in its place.
            let field = cell.replace(0, Obj::scalar(0));
            if tag == 0 { Ok(unsafe { field.cast() }) } else { Err(field) }
        } else {
            let field = if tag == 0 {
                self.borrow().ok().expect("ok result").to_owned().erase()
            } else {
                self.borrow().error().expect("error result").to_owned()
            };
            drop(self);
            if tag == 0 { Ok(unsafe { field.cast() }) } else { Err(field) }
        }
    }
    /// An `error` result, as a result of an action of any value.
    #[inline(always)]
    pub fn rethrow<U>(self) -> Obj<crate::views::EstOut<E, S, U>> {
        assert!(self.borrow().tag() == 1, "rethrowing an ok result");
        unsafe { self.cast() }
    }
}

impl<T> Obj<Opt<T>> {
    pub fn none() -> Self {
        unsafe { Obj::scalar(0).cast() }
    }
    pub fn some(v: Obj<T>) -> Self {
        unsafe { Obj::ctor(1, [v.erase()], 0).cast() }
    }
}

impl<A, B> Obj<Prod<A, B>> {
    pub fn pair(a: Obj<A>, b: Obj<B>) -> Self {
        unsafe { Obj::ctor(0, [a.erase(), b.erase()], 0).cast() }
    }

    /// The exclusive pair cell, sharing its fields only when this pair was shared.
    pub fn into_mut(self) -> ProdMut<A, B> {
        ProdMut(self.unshared_obj())
    }
}

/// An exclusive pair whose fields are replaced, updated and set in place.
pub struct ProdMut<A, B>(Obj<Prod<A, B>>);

impl<A, B> ProdMut<A, B> {
    pub fn get(&self) -> Ref<'_, Prod<A, B>> { self.0.borrow() }
    pub fn into_obj(self) -> Obj<Prod<A, B>> { self.0 }
    pub fn replace_fst(&mut self, v: Obj<A>) -> Obj<A> { unsafe { self.0.replace_field(0, v.erase()).cast() } }
    pub fn update_fst(&mut self, f: impl FnOnce(Obj<A>) -> Obj<A>) { unsafe { self.0.update_field(0, |old| f(old.cast()).erase()) } }
    pub fn set_fst(&mut self, v: Obj<A>) { unsafe { self.0.set_field(0, v.erase()) } }
    pub fn replace_snd(&mut self, v: Obj<B>) -> Obj<B> { unsafe { self.0.replace_field(1, v.erase()).cast() } }
    pub fn update_snd(&mut self, f: impl FnOnce(Obj<B>) -> Obj<B>) { unsafe { self.0.update_field(1, |old| f(old.cast()).erase()) } }
    /// The first component, given to `f`, which gives the new value or an error, which drops the whole pair.
    pub fn try_update_fst<E>(mut self, f: impl FnOnce(Obj<A>) -> Result<Obj<A>, E>) -> Result<Self, E> { unsafe { self.0.try_update_field(0, |old| f(old.cast()).map(Obj::erase))?; } Ok(self) }
    /// The second component, given to `f`, which gives the new value or an error, which drops the whole pair.
    pub fn try_update_snd<E>(mut self, f: impl FnOnce(Obj<B>) -> Result<Obj<B>, E>) -> Result<Self, E> { unsafe { self.0.try_update_field(1, |old| f(old.cast()).map(Obj::erase))?; } Ok(self) }
    pub fn set_snd(&mut self, v: Obj<B>) { unsafe { self.0.set_field(1, v.erase()) } }
}

impl<T> Obj<List<T>> {
    pub fn list_of(items: impl DoubleEndedIterator<Item = Obj<T>>) -> Self {
        unsafe { Obj::list(items.map(Obj::erase)).cast() }
    }
    /// `head :: tail`.
    pub fn cons(head: Obj<T>, tail: Self) -> Self {
        unsafe { Obj::ctor(1, [head.erase(), tail.erase()], 0).cast() }
    }
}

impl Obj<Nat> {
    pub fn small(n: usize) -> Self {
        assert!(n <= usize::MAX >> 1, "a small natural number");
        unsafe { Obj::scalar(n).cast() }
    }
    /// A total `Nat` conversion; values above the scalar range use an mpz object.
    pub fn of_u64(n: u64) -> Self {
        unsafe { Obj::from_raw(crate::prims::num::mk_nat_u64(n)).cast() }
    }
    pub fn of_big(n: num_bigint::BigInt) -> Self {
        unsafe { Obj::from_raw(crate::prims::num::mk_nat(n)).cast() }
    }
}

impl Obj<crate::views::Name> {
    /// The name of the dotted string `s` (`String.toName`'s components, without escapes).
    pub fn of_str(s: &str) -> Self {
        unsafe { Obj::from_raw(crate::images::mk_name(s)).cast() }
    }
    /// `Name.str p s`, with its computed hash.
    pub fn str(p: Obj<crate::views::Name>, s: Obj<Str>) -> Self {
        crate::name::str_node(p, s)
    }
    /// `Name.num p n`, with its computed hash.
    pub fn num(p: Obj<crate::views::Name>, n: Obj<Nat>) -> Self {
        crate::name::num_node(p, n)
    }
}

impl<'a> Ref<'a, crate::views::Name> {
    /// `Name.hash`.
    #[inline(always)]
    pub fn hash(self) -> u64 {
        crate::name::hash(self)
    }
    /// `Name.beq`.
    #[inline(always)]
    pub fn eq(self, other: Ref<'_, crate::views::Name>) -> bool {
        crate::name::eq(self, other)
    }
    /// `Name.quickCmp`.
    #[inline(always)]
    pub fn quick_cmp(self, other: Ref<'_, crate::views::Name>) -> std::cmp::Ordering {
        crate::name::quick_cmp(self, other)
    }
    /// `Name.appendCore self suffix`.
    pub fn append(self, suffix: Ref<'_, crate::views::Name>) -> Obj<crate::views::Name> {
        crate::name::append(self, suffix)
    }
    /// The name as Lean prints it.
    pub fn to_string(self) -> String {
        crate::name::to_string(self)
    }
}

impl Obj<Bool> {
    pub fn bool_of(b: bool) -> Self {
        unsafe { Obj::scalar(b as usize).cast() }
    }
}

impl<'a> Ref<'a, Bool> {
    #[inline(always)]
    pub fn get(self) -> bool {
        unbx(self.raw()) != 0
    }
}

impl Obj<Str> {
    pub fn string_of(s: &str) -> Self {
        unsafe { Obj::string(s).cast() }
    }
}

impl<'a> Ref<'a, crate::views::Expr> {
    /// Remove type annotations by following fields of this expression. External projections are kept alive
    /// by their parent under `Host::ext_proj`'s contract, so the result remains borrowed from this root.
    pub fn cleanup_annotations<H: Host>(self, rt: &mut Rt<H>) -> R<Ref<'a, crate::views::Expr>> {
        rt.cleanup_annotations_borrowed(self.raw()).map(|o| unsafe { Ref::from_raw(o).cast() })
    }
}

impl<H: Host> Rt<H> {
    /// `Expr.app f a`: a host handle when either is one (`Host::ext_expr_app`), else Lean's object.
    pub fn mk_app(&mut self, f: Obj<crate::views::Expr>, a: Obj<crate::views::Expr>) -> R<Obj<crate::views::Expr>> {
        self.expr_app(f.into_raw(), a.into_raw()).map(|o| unsafe { Obj::from_raw(o).cast() })
    }
}

/// A constructor every compiled use must build as the host reads it: its name, index, object fields, `USize` fields
/// and scalar bytes (the IR's `CtorInfo`).
pub struct Layout {
    pub name: &'static str,
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// Lean core's constructors this module reads.
pub const CORE: &[Layout] = &[
    Layout { name: "List.cons", cidx: 1, size: 2, usize: 0, ssize: 0 },
    Layout { name: "Option.some", cidx: 1, size: 1, usize: 0, ssize: 0 },
    Layout { name: "Prod.mk", cidx: 0, size: 2, usize: 0, ssize: 0 },
];

/// The layouts the host reads, by the hash of the constructor's name.
fn layouts() -> &'static rustc_hash::FxHashMap<u64, &'static Layout> {
    static TABLE: std::sync::OnceLock<rustc_hash::FxHashMap<u64, &'static Layout>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| CORE.iter().chain(crate::views::LAYOUTS).map(|l| {
        let name = unsafe { Obj::from_raw(crate::images::mk_name(l.name)) };
        (crate::name::name_hash(name.borrow()), l)
    }).collect())
}

/// Refuse code that builds a constructor the host reads at a layout other than the one the host reads it at: an IR
/// image compiled from other sources than the host's views.
pub fn check_layout(info: &crate::ir::CtorInfo) {
    let Some(l) = layouts().get(&crate::name::name_hash(unsafe { Ref::from_raw(info.name) })) else { return };
    let name = crate::name::name_string(info.name);
    if name != l.name { return; }
    assert!((info.cidx, info.size, info.usize, info.ssize) == (l.cidx, l.size, l.usize, l.ssize),
        "the IR builds {name} as constructor {} with {} object fields, {} USize fields and {} scalar bytes; the host reads it as constructor {} with {}, {} and {}",
        info.cidx, info.size, info.usize, info.ssize, l.cidx, l.size, l.usize, l.ssize);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn io_result_moves_exclusive_fields_and_copies_shared_fields() {
        let child = Obj::ctor::<0>(0, [], 0);
        let raw = child.borrow().raw();
        let count = || unsafe { (*raw).rc };
        let exclusive = Obj::<IoResult<Any>>::ok(child.clone());
        assert_eq!(count(), 2);
        let value = exclusive.into_result().unwrap_or_else(|_| panic!("ok"));
        assert_eq!(value.borrow().raw(), raw);
        assert_eq!(count(), 2);
        drop(value);

        let shared = Obj::<IoResult<Any>>::ok(child.clone());
        let holder = shared.clone();
        let value = shared.into_result().unwrap_or_else(|_| panic!("ok"));
        assert_eq!(holder.borrow().ok().expect("ok").raw(), raw);
        assert_eq!(count(), 3);
        drop(value);
        drop(holder);

        let error = Obj::<IoResult<Any>>::error(child.clone().erase());
        let holder = error.clone();
        let value = match error.into_result() { Err(e) => e, Ok(_) => panic!("error") };
        assert_eq!(holder.borrow().error().expect("error").raw(), raw);
        assert_eq!(count(), 3);
        drop(value);
        drop(holder);
        assert_eq!(count(), 1);
    }

    #[test]
    fn array_extend_from_preserves_aliases_capacity_and_element_counts() {
        let child = Obj::ctor::<0>(0, [], 0);
        let item = child.borrow().raw();
        let count = || unsafe { (*item).rc };

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let source = array.clone();
        let original = source.borrow().raw();
        let appended = array.extend_from(source.borrow());
        assert_ne!(appended.borrow().raw(), original);
        assert_eq!(source.borrow().len(), 1);
        assert_eq!(appended.borrow().len(), 2);
        assert!(appended.borrow().iter().all(|value| value.raw() == item));
        assert_eq!(count(), 4);
        drop(source);
        drop(appended);
        assert_eq!(count(), 1);

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let held = array.clone();
        let source = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let appended = array.extend_from(source.borrow());
        assert_ne!(appended.borrow().raw(), held.borrow().raw());
        assert_eq!(held.borrow().len(), 1);
        assert_eq!(appended.borrow().len(), 2);
        assert_eq!(count(), 5);
        drop(held);
        drop(source);
        drop(appended);
        assert_eq!(count(), 1);

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter()).push(child.clone());
        let original = array.borrow().raw();
        let source = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let appended = array.extend_from(source.borrow());
        assert_eq!(appended.borrow().raw(), original);
        assert_eq!(appended.borrow().len(), 3);
        assert_eq!(count(), 5);
        drop(source);
        drop(appended);
        assert_eq!(count(), 1);

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let empty = Obj::<Array<Any>>::array_of(std::iter::empty());
        let original = array.borrow().raw();
        let unchanged = array.extend_from(empty.borrow());
        assert_eq!(unchanged.borrow().raw(), original);
        drop(unchanged);
        assert_eq!(count(), 1);
    }
}
