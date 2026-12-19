module
public import KernelModel.Std
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel
open core.iter.traits.iterator core.iter.traits.collect

/-!
## Additional pure deterministic Rust stdlib models

Covers pure operations beyond `KernelModel.Std` (`NonZeroUsize`, `core.mem.drop`,
`Shared0U64.bitand`, `String.{new,ne}`, `Option.{is_none,is_some,map_or_else,unwrap_or_default}`,
`Vec.{reserve,extend_from_within}`, `Range.{start_bound,end_bound}`,
`SharedABoxSlice.into_iter`, `TakeWhile`, `Rev`, and `Iterator.count`).
-/

/-! ### `NonZero` and `NonZeroUsizeInner` -/

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroUsizeInner>}::clone"]
def core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone.clone
  : core.num.niche_types.NonZeroUsizeInner → Result core.num.niche_types.NonZeroUsizeInner :=
  fun x => ok x

@[rust_fun "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get
  {T : Type _} {Clause0_NonZeroInner : Type _}
  (ZeroablePrimitiveInst : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) :
  core.num.nonzero.NonZero T Clause0_NonZeroInner → Result T
  | .mkUsize inner => ok inner.val

@[rust_const
  "core::num::nonzero::{core::num::nonzero::NonZero<usize, core::num::niche_types::NonZeroUsizeInner>}::MIN"]
def core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN
  : Result (core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner) :=
  ok (.mkUsize ⟨1#usize, by decide⟩)

/-! ### Pure `core` / `alloc` helpers -/

@[rust_fun "core::mem::drop"]
def core.mem.drop {T : Type _} : T → Result Unit :=
  fun _ => ok ()

@[rust_fun "core::ops::bit::{core::ops::bit::BitAnd<&'0 u64, u64, u64>}::bitand"]
def Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand
  : Std.U64 → Std.U64 → Result Std.U64 :=
  fun a b => ok (a &&& b)

@[rust_fun "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::start_bound"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  {T : Type _} : core.ops.range.Range T → Result (core.ops.range.Bound T) :=
  fun r => ok (.Included r.start)

@[rust_fun "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::end_bound"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
  {T : Type _} : core.ops.range.Range T → Result (core.ops.range.Bound T) :=
  fun r => ok (.Excluded r.end)

@[rust_fun "core::option::{core::option::Option<@T0>}::is_none"]
def core.option.Option.is_none0Mut1T0 {T0 : Type _} : Option T0 → Bool :=
  Option.isNone

@[rust_fun "core::option::{core::option::Option<@T0>}::is_some"]
def core.option.Option.is_some0Mut1T0 {T0 : Type _} : Option T0 → Bool :=
  Option.isSome

@[rust_fun "core::option::{core::option::Option<@T>}::map_or_else"]
def core.option.Option.map_or_else
  {T : Type _} {U : Type _} {D : Type _} {F : Type _}
  (opsfunctionFnOnceDTupleUInst : core.ops.function.FnOnce D Unit U)
  (opsfunctionFnOnceFTupleTUInst : core.ops.function.FnOnce F T U) :
  Option T → D → F → Result U :=
  fun opt default f =>
    match opt with
    | none => opsfunctionFnOnceDTupleUInst.call_once default ()
    | some x => opsfunctionFnOnceFTupleTUInst.call_once f x

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default
  {T : Type _} (defaultDefaultInst : core.default.Default T) :
  Option T → Result T :=
  fun opt =>
    match opt with
    | none => defaultDefaultInst.default
    | some x => ok x

@[rust_fun "alloc::string::{alloc::string::String}::new"]
def alloc.string.String.new : Result String := ok ""

@[rust_fun "alloc::string::{core::cmp::PartialEq<alloc::string::String, &'0 str>}::ne"]
def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne
  : String → Str → Result Bool :=
  fun s bytes => do
    let eq ← alloc.string.String.Insts.CoreCmpPartialEqStr.eq s bytes
    ok (!eq)

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T, @A>}::reserve"]
noncomputable def alloc.vec.Vec.reserve
  {T : Type _} (_ : Type _) : alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T) :=
  fun v additional => do
    let sz ← core.mem.size_of T
    let needed := v.val.length + additional.val
    let isizeMax := Usize.max / 2
    if needed ≤ Usize.max ∧ (sz.val = 0 ∨ needed * sz.val ≤ isizeMax) then
      ok v
    else
      fail maximumSizeExceeded

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T, @A>}::extend_from_within"]
def alloc.vec.Vec.extend_from_within
  {T : Type _} (_ : Type _) {R : Type _}
  (corecloneCloneInst : core.clone.Clone T)
  (coreopsrangeRangeBoundsRUsizeInst : core.ops.range.RangeBounds R Std.Usize) :
  alloc.vec.Vec T → R → Result (alloc.vec.Vec T) :=
  fun v r => do
    let loBound ← coreopsrangeRangeBoundsRUsizeInst.start_bound r
    let hiBound ← coreopsrangeRangeBoundsRUsizeInst.end_bound r
    let lo : Nat ← match loBound with
      | .Unbounded => ok 0
      | .Included x => ok x.val
      | .Excluded x => if x.val < Usize.max then ok (x.val + 1) else fail panic
    let hi : Nat ← match hiBound with
      | .Unbounded => ok v.val.length
      | .Excluded x => ok x.val
      | .Included x => if x.val < Usize.max then ok (x.val + 1) else fail panic
    if lo ≤ hi ∧ hi ≤ v.val.length then
      let sub := (v.val.drop lo).take (hi - lo)
      let cloned ← StdModel.cloneList corecloneCloneInst sub
      let combined := v.val ++ cloned
      if h : combined.length ≤ Usize.max then
        ok (.from combined h)
      else fail maximumSizeExceeded
    else fail panic

@[rust_fun "alloc::boxed::{core::iter::traits::collect::IntoIterator<&'a alloc::boxed::Box<[@T], @A>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  {T : Type _} (_ : Type _) : Slice T → Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter

/-! ### `Iterator.count`, `Iterator.take_while`, `TakeWhile`, and `Rev` -/

namespace StdModel

def countLoop {I T : Type _} (it : Iterator I T) (self : I) (acc : Usize) : Result Usize := do
  let (item, self) ← it.next self
  match item with
  | none => .ok acc
  | some _ =>
    let acc := Usize.wrapping_add acc 1#usize
    countLoop it self acc
partial_fixpoint

def count {I T : Type _} (it : Iterator I T) (self : I) : Result Usize :=
  countLoop it self 0#usize

def takeWhileNext {I P T : Type _} (it : Iterator I T) (p : core.ops.function.FnMut P T Bool)
    (self : core.iter.adapters.take_while.TakeWhile I P) :
    Result (Option T × core.iter.adapters.take_while.TakeWhile I P) := do
  if self.flag then .ok (none, self)
  else
    let (item, iter) ← it.next self.source
    match item with
    -- An exhausted source ends this call only: as in `self.iter.next()?`, the flag is set by the predicate alone.
    | none => .ok (none, { self with source := iter })
    | some x =>
      let (keep, predicate) ← p.call_mut self.predicate x
      if keep then .ok (some x, ⟨iter, false, predicate⟩)
      else .ok (none, ⟨iter, true, predicate⟩)

def takeWhileIterator {I P T : Type _} (it : Iterator I T) (p : core.ops.function.FnMut P T Bool) :
    Iterator (core.iter.adapters.take_while.TakeWhile I P) T :=
  { next := takeWhileNext it p }

end StdModel

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::count"]
def core.iter.traits.iterator.Iterator.count.default
  {Self : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item) :
  Self → Result Std.Usize :=
  StdModel.count IteratorInst

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::take_while"]
def core.iter.traits.iterator.Iterator.take_while.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _}
  (_ : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (_ : core.ops.function.FnMut P Clause0_Item Bool) :
  Self → P → Result (core.iter.adapters.take_while.TakeWhile Self P) :=
  fun self p => ok ⟨self, false, p⟩

/-! #### `TakeWhile` iterator methods -/

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::next"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next
  {I : Type _} {P : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P →
    Result ((Option Clause0_Item) × (core.iter.adapters.take_while.TakeWhile I P)) :=
  StdModel.takeWhileNext traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::count"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.count
  {I : Type _} {P : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → Result Std.Usize :=
  StdModel.count (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::chain"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.chain
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (_ : core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut P Clause0_Item Bool)
  (traitscollectIntoIteratorInst : core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.take_while.TakeWhile I P → U →
    Result (core.iter.adapters.chain.Chain (core.iter.adapters.take_while.TakeWhile I P) Clause0_IntoIter) :=
  fun self other => do
    let second ← traitscollectIntoIteratorInst.into_iter other
    ok ⟨some self, second⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::map"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.map
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {B : Type _} {F : Type _}
  (_ : core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut P Clause0_Item Bool)
  (_ : core.ops.function.FnMut F Clause0_Item B) :
  core.iter.adapters.take_while.TakeWhile I P → F →
    Result (core.iter.adapters.map.Map (core.iter.adapters.take_while.TakeWhile I P) F) :=
  fun self f => ok ⟨self, f⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::filter"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.filter
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (_ : core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut P Clause0_Item Bool)
  (_ : core.ops.function.FnMut P1 Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → P1 →
    Result (core.iter.adapters.filter.Filter (core.iter.adapters.take_while.TakeWhile I P) P1) :=
  fun self p => ok ⟨self, p⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::take_while"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.take_while'
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (_ : core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut P Clause0_Item Bool)
  (_ : core.ops.function.FnMut P1 Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → P1 →
    Result (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.take_while.TakeWhile I P) P1) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::all"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.all
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → F →
    Result (Bool × (core.iter.adapters.take_while.TakeWhile I P)) :=
  StdModel.all (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst)
    opsfunctionFnMutFTupleClause0_ItemBoolInst

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::any"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.any
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → F →
    Result (Bool × (core.iter.adapters.take_while.TakeWhile I P)) :=
  StdModel.any (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst)
    opsfunctionFnMutFTupleClause0_ItemBoolInst

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::find"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.find
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 : core.ops.function.FnMut P1 Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → P1 →
    Result ((Option Clause0_Item) × (core.iter.adapters.take_while.TakeWhile I P)) :=
  StdModel.find (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst)
    opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::position"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.position
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P1 Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → P1 →
    Result ((Option Std.Usize) × (core.iter.adapters.take_while.TakeWhile I P)) :=
  StdModel.position (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst)
    opsfunctionFnMutPTupleClause0_ItemBoolInst

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::sum"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.sum
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (traitsaccumSumInst : core.iter.traits.accum.Sum S Clause0_Item) :
  core.iter.adapters.take_while.TakeWhile I P → Result S :=
  traitsaccumSumInst.sum (StdModel.takeWhileIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)

/-! #### `Rev` iterator methods -/

/-! #### Remaining `*.count` and `*.take_while` adapter methods -/

@[rust_fun "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::count"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count
  {T : Type _} {N : Std.Usize} : core.array.iter.IntoIter T N → Result Std.Usize :=
  StdModel.count (StdModel.arrayIterator T N)

@[rust_fun "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::take_while"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.take_while
  {T : Type _} {P : Type _} {N : Std.Usize}
  (_ : core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result (core.iter.adapters.take_while.TakeWhile (core.array.iter.IntoIter T N) P) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::count"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.count
  {T : Type _} : core.slice.iter.Iter T → Result Std.Usize :=
  StdModel.count (core.iter.traits.iterator.IteratorSliceIter T)

@[rust_fun "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::count"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.count
  {A : Type _} {B : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result Std.Usize :=
  StdModel.count (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1)

@[rust_fun "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::take_while"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.take_while
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {P : Type _}
  (_ : core.iter.traits.iterator.Iterator A Clause0_Item)
  (_ : core.iter.traits.iterator.Iterator B Clause0_Item)
  (_ : core.ops.function.FnMut P Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.chain.Chain A B) P) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::iter::adapters::enumerate::{core::iter::traits::iterator::Iterator<core::iter::adapters::enumerate::Enumerate<@I>, (usize, @Clause0_Item)>}::count"]
def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.count
  {I : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item) :
  core.iter.adapters.enumerate.Enumerate I → Result Std.Usize :=
  StdModel.count (core.iter.traits.iterator.IteratorEnumerate traitsiteratorIteratorInst)

@[rust_fun "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::count"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
  {I : Type _} {P : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → Result Std.Usize :=
  StdModel.count (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)

@[rust_fun "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::count"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.count
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F Clause0_Item B) :
  core.iter.adapters.map.Map I F → Result Std.Usize :=
  StdModel.count (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst)

@[rust_fun "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::take_while"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.take_while
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (_ : core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut F Clause0_Item B)
  (_ : core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.map.Map I F) P) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::count"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.count
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B Clause1_Item) :
  core.iter.adapters.zip.Zip A B → Result Std.Usize :=
  StdModel.count (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1)

@[rust_fun "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::take_while"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.take_while
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P : Type _}
  (_ : core.iter.traits.iterator.Iterator A Clause0_Item)
  (_ : core.iter.traits.iterator.Iterator B Clause1_Item)
  (_ : core.ops.function.FnMut P (Clause0_Item × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.zip.Zip A B) P) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::ops::range::{core::iter::traits::iterator::Iterator<core::ops::range::Range<@A>, @A>}::count"]
def core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.count
  {A : Type _} (StepInst : core.iter.range.Step A) :
  core.ops.range.Range A → Result Std.Usize :=
  StdModel.count (core.iter.traits.iterator.IteratorRange StepInst)

@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::ChunksExact<'a, @T>, &'a [@T]>}::count"]
def core.slice.iter.ChunksExact.Insts.CoreIterTraitsIteratorIteratorSharedASlice.count
  {T : Type _} : core.slice.iter.ChunksExact T → Result Std.Usize :=
  StdModel.count (core.iter.traits.iterator.IteratorChunksExact T)

@[rust_fun "alloc::vec::into_iter::{core::iter::traits::iterator::Iterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>}::count"]
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count
  {T : Type _} {_ : Type _} : alloc.vec.into_iter.IntoIter T → Result Std.Usize :=
  StdModel.count (core.iter.traits.iterator.IteratorVecIntoIter T)

@[rust_fun "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'a, @T, @A>, @T>}::count"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.count
  {T : Type _} {A : Type _} : alloc.vec.drain.Drain T A → Result Std.Usize :=
  StdModel.count (StdModel.drainIterator T A)

@[rust_fun "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'a, @T, @A>, @T>}::take_while"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.take_while
  {T : Type _} {A : Type _} {P : Type _}
  (_ : core.ops.function.FnMut P T Bool) :
  alloc.vec.drain.Drain T A → P → Result (core.iter.adapters.take_while.TakeWhile (alloc.vec.drain.Drain T A) P) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Chars<'a>, char>}::count"]
def core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.count
  : core.str.iter.Chars → Result Std.Usize :=
  StdModel.count core.iter.traits.iterator.IteratorChars

@[rust_fun "leap_kernel::json::{core::iter::traits::iterator::Iterator<leap_kernel::json::Elements<'a>, leap_kernel::json::Value<'a>>}::count"]
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.count
  : json.Elements → Result Std.Usize :=
  StdModel.count StdModel.jsonIterator

@[rust_fun "leap_kernel::json::{core::iter::traits::iterator::Iterator<leap_kernel::json::Elements<'a>, leap_kernel::json::Value<'a>>}::take_while"]
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.take_while
  {P : Type _} (_ : core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result (core.iter.adapters.take_while.TakeWhile json.Elements P) :=
  fun self p => ok ⟨self, false, p⟩

/-! ### Additional pure deterministic stdlib models for whole-crate M1–M3 -/

@[rust_fun "core::num::{u32}::saturating_mul"]
def core.num.U32.saturating_mul : Std.U32 → Std.U32 → Result Std.U32 :=
  fun a b =>
    let prod := min (a.val * b.val) U32.max
    ok (U32.ofNatCore prod (by
      have hle : prod ≤ U32.max := Nat.min_le_right _ _
      simp only [U32.max, U32.numBits, UScalarTy.numBits] at hle ⊢
      omega))

@[rust_fun "core::option::{core::option::Option<@T>}::is_none_or"]
def core.option.Option.is_none_or
  {T : Type _} {T1 : Type _}
  (opsfunctionFnOnceT1TupleTBoolInst : core.ops.function.FnOnce T1 T Bool) :
  Option T → T1 → Result Bool :=
  fun opt f =>
    match opt with
    | none => ok true
    | some x => opsfunctionFnOnceT1TupleTBoolInst.call_once f x

@[rust_fun "core::result::{core::result::Result<@T, @E>}::err"]
def core.result.Result.err
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option E) :=
  fun r =>
    match r with
    | .Ok _ => Std.Result.ok none
    | .Err e => Std.Result.ok (some e)

namespace StdModel

def cmpByteList : List Std.U8 → List Std.U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    if a.val < b.val then .lt
    else if b.val < a.val then .gt
    else cmpByteList xs ys

/-- Rust slice search compares each midpoint, including equal midpoints, then compares the final base. -/
def binarySearchAux {T : Type _} (cmp : T → T → Result Ordering) (xs : List T)
    (target : T) (base size : Nat) (bound : base + size ≤ xs.length) :
    Result (core.result.Result Nat Nat) :=
  if empty : size = 0 then ok (.Err base)
  else if more : 1 < size then do
    let half := size / 2
    let mid := base + half
    let ord ← cmp (xs[mid]'(by dsimp [mid, half]; omega)) target
    let next := if ord == .gt then base else mid
    binarySearchAux cmp xs target next (size - half) (by dsimp [next, mid, half]; split <;> omega)
  else do
    let ord ← cmp (xs[base]'(by omega)) target
    match ord with
    | .eq => ok (.Ok base)
    | .lt => ok (.Err (base + 1))
    | .gt => ok (.Err base)
termination_by size
decreasing_by omega

def insertByKey {T K : Type _} (cmpK : K → K → Result Ordering)
    (item : T × K) : List (T × K) → Result (List (T × K))
  | [] => ok [item]
  | h :: t => do
    let ord ← cmpK item.2 h.2
    match ord with
    | .lt => ok (item :: h :: t)
    | .eq => do
      let rest ← insertByKey cmpK item t
      ok (h :: rest)
    | .gt => do
      let rest ← insertByKey cmpK item t
      ok (h :: rest)

def insertionSortByKeyGo {T K : Type _} (cmpK : K → K → Result Ordering)
    (acc : List (T × K)) : List (T × K) → Result (List (T × K))
  | [] => ok acc
  | y :: ys => do
    let acc' ← insertByKey cmpK y acc
    insertionSortByKeyGo cmpK acc' ys

def insertionSortByKey {T K : Type _} (cmpK : K → K → Result Ordering) :
    List (T × K) → Result (List (T × K))
  | [] => ok []
  | x :: xs => insertionSortByKeyGo cmpK [x] xs

def mapKeys {T K F : Type _} (callMut : F → T → Result (K × F))
    (f : F) : List T → Result (List (T × K) × F)
  | [] => ok ([], f)
  | x :: xs => do
    let (k, f1) ← callMut f x
    let (rest, f2) ← mapKeys callMut f1 xs
    ok ((x, k) :: rest, f2)

end StdModel

@[rust_fun "core::str::traits::{core::cmp::Ord<str>}::cmp"]
def Str.Insts.CoreCmpOrd.cmp : Str → Str → Result Ordering :=
  fun a b => ok (StdModel.cmpByteList a.val b.val)

@[rust_fun "core::str::traits::{core::cmp::PartialOrd<str, str>}::partial_cmp"]
def Str.Insts.CoreCmpPartialOrdStr.partial_cmp : Str → Str → Result (Option Ordering) :=
  fun a b => ok (some (StdModel.cmpByteList a.val b.val))

@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first
  {T : Type _} : Slice T → Result (Option (T × (Slice T))) :=
  fun s =>
    match h : s.val with
    | [] => ok none
    | x :: xs =>
      ok (some (x, Slice.from xs (by
        have hs := s.property; rw [h] at hs; simp only [List.length_cons] at hs; omega)))

@[rust_fun "core::slice::{[@T]}::last_mut"]
def core.slice.Slice.last_mut
  {T : Type _} : Slice T → Result ((Option T) × (Option T → Slice T)) :=
  fun s =>
    match h : s.val.reverse with
    | [] => ok (none, fun _ => s)
    | x :: revInit =>
      ok (some x, fun o =>
        match o with
        | none => s
        | some y =>
          Slice.from (revInit.reverse ++ [y]) (by
            have hlen : (revInit.reverse ++ [y]).length = s.val.length := by
              have hrev := congrArg List.length h
              simp at hrev ⊢; omega
            rw [hlen]; exact s.property))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::swap_remove"]
def alloc.vec.Vec.swap_remove
  {T : Type _} (_ : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (T × (alloc.vec.Vec T)) :=
  fun v idx =>
    if hlt : idx.val < v.val.length then
      match hrev : v.val.reverse with
      | [] => fail .panic
      | last :: revInit =>
        let elem := v.val[idx.val]'hlt
        let init := revInit.reverse
        let newList := if idx.val < init.length then init.set idx.val last else init
        ok (elem, .from newList (by
          have hrevLen := congrArg List.length hrev
          simp at hrevLen
          have hnewLen : newList.length = init.length := by
            dsimp [newList]; split <;> simp
          have hv := v.property
          have hinit : init.length = revInit.length := List.length_reverse
          omega))
    else fail .panic

def core.slice.Slice.binary_search
  {T : Type _} (cmpOrdInst : core.cmp.Ord T) :
  Slice T → T → Result (core.result.Result Std.Usize Std.Usize) :=
  fun s target => do
    let r ← StdModel.binarySearchAux cmpOrdInst.cmp s.val target 0 s.val.length (by simp)
    match r with
    | .Ok idx =>
      if h : idx < 2 ^ UScalarTy.Usize.numBits then
        ok (.Ok (Usize.ofNatCore idx h))
      else fail .panic
    | .Err idx =>
      if h : idx < 2 ^ UScalarTy.Usize.numBits then
        ok (.Err (Usize.ofNatCore idx h))
      else fail .panic

def alloc.slice.Slice.sort_by_key
  {T : Type _} {K : Type _} {F : Type _}
  (coreopsfunctionFnMutFTupleShared0TKInst : core.ops.function.FnMut F T K)
  (corecmpOrdInst : core.cmp.Ord K) :
  Slice T → F → Result (Slice T) :=
  fun s f => do
    let (keyed, _) ← StdModel.mapKeys coreopsfunctionFnMutFTupleShared0TKInst.call_mut f s.val
    let sorted ← StdModel.insertionSortByKey corecmpOrdInst.cmp keyed
    let out := sorted.map Prod.fst
    if h : out.length ≤ Usize.max then
      ok (Slice.from out h)
    else fail .panic

/-- Stable insertion sort; every comparison calls the closure as passed. -/
@[rust_fun "alloc::slice::{[@T]}::sort_by"]
def alloc.slice.Slice.sort_by
  {T : Type _} {F : Type _}
  (coreopsfunctionFnMutFPairShared0TSharedTOrderingInst :
  core.ops.function.FnMut F (T × T) Ordering) :
  Slice T → F → Result (Slice T) :=
  fun s f => do
    let cmp := fun (a b : T) => do
      let (ord, _) ← coreopsfunctionFnMutFPairShared0TSharedTOrderingInst.call_mut f (a, b)
      ok ord
    let sorted ← StdModel.insertionSortByKey cmp (s.val.map fun x => (x, x))
    let out := sorted.map Prod.fst
    if h : out.length ≤ Usize.max then
      ok (Slice.from out h)
    else fail .panic

namespace StdModel

/-- The nonempty window of Rust's slice binary search. The callback at its last
remaining index is invoked even when that index was visited in an earlier round. -/
def partitionPointLoop {T P : Type _} (call : P → T → Result (Bool × P))
    (xs : List T) (state : P) (base size : Nat) (npos : 0 < size)
    (bound : base + size ≤ xs.length) : Result (Fin (xs.length + 1)) := do
  if more : 1 < size then
    let mid := base + size / 2
    let (keep, next) ← call state (xs[mid]'(by dsimp [mid]; omega))
    let start := if keep then mid else base
    partitionPointLoop call xs next start (size - size / 2) (by omega)
      (by dsimp only [start, mid]; split <;> omega)
  else
    let (keep, _) ← call state (xs[base]'(by omega))
    ok ⟨if keep then base + 1 else base, by split <;> omega⟩
termination_by size
decreasing_by omega

theorem partitionPointLoop_cut {T P : Type _} {call : P → T → Result (Bool × P)}
    {xs : List T} (cut : Fin (xs.length + 1)) (Inv : P → Prop)
    (step : ∀ p, Inv p → ∀ i : Fin xs.length,
      ∃ q, call p xs[i.val] = ok (decide (i.val < cut.val), q) ∧ Inv q)
    (p : P) (hp : Inv p) (base size : Nat) (npos : 0 < size)
    (bound : base + size ≤ xs.length) (lo : base ≤ cut.val) (hi : cut.val ≤ base + size) :
    partitionPointLoop call xs p base size npos bound = ok cut := by
  rw [partitionPointLoop]
  split <;> rename_i hsize
  · obtain ⟨q, hstep, hq⟩ := step p hp ⟨base + size / 2, by omega⟩
    simp only [hstep, bind_ok]
    apply partitionPointLoop_cut cut Inv step q hq
    · split <;> simp_all; omega
    · split <;> simp_all <;> omega
  · obtain ⟨q, hstep, _⟩ := step p hp ⟨base, by omega⟩
    simp only [hstep, bind_ok]
    apply congrArg Result.ok
    apply Fin.ext
    dsimp
    split <;> simp_all <;> omega
termination_by size
decreasing_by omega

end StdModel

/-- The stateful predicate is consumed by the search. Only the resulting index escapes. -/
@[rust_fun "core::slice::{[@T]}::partition_point"]
def core.slice.Slice.partition_point {T P : Type _} (pred : core.ops.function.FnMut P T Bool)
    (s : Slice T) (state : P) : Result Usize := do
  if nonempty : 0 < s.val.length then
    let i ← StdModel.partitionPointLoop pred.call_mut s.val state 0 s.val.length nonempty (by omega)
    ok (Usize.ofNatCore i.val (by
      have hlen : s.val.length < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      have := i.isLt
      omega))
  else ok 0#usize

/-- A predicate separating the slice at `cut` computes that exact index. -/
theorem StdModel.partitionPoint_cut {T P : Type _} (pred : core.ops.function.FnMut P T Bool)
    (s : Slice T) (state : P) (cut : Fin (s.val.length + 1)) (Inv : P → Prop)
    (hp : Inv state) (step : ∀ p, Inv p → ∀ i : Fin s.val.length,
      ∃ q, pred.call_mut p s.val[i.val] = ok (decide (i.val < cut.val), q) ∧ Inv q) :
    ∃ r, core.slice.Slice.partition_point pred s state = ok r ∧ r.val = cut.val := by
  unfold core.slice.Slice.partition_point
  split
  · rename_i h
    rw [StdModel.partitionPointLoop_cut cut Inv step state hp 0 _ h _ (Nat.zero_le _) (by have := cut.isLt; omega)]
    simp [bind_ok]
  · have := cut.isLt
    have hc : cut.val = 0 := by omega
    exact ⟨_, rfl, by simp [hc]⟩

@[rust_fun "alloc::string::{core::cmp::PartialEq<alloc::string::String, &'0 str>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq : String → Str → Result Bool :=
  alloc.string.String.Insts.CoreCmpPartialEqStr.eq

@[rust_fun "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone_from"]
def core.option.Option.Insts.CoreCloneClone.clone_from
    {T : Type _} (inst : core.clone.Clone T) : Option T → Option T → Result (Option T)
  | some dst, some src => do
    let value ← inst.clone_from dst src
    ok (some value)
  | _, src => core.option.Option.Insts.CoreCloneClone.clone inst src

/-- Rust's slice-to-vector clone updates the overlapping prefix with element `clone_from`
and clones the remaining source elements into the destination. -/
def StdModel.cloneIntoList {T : Type _} (inst : core.clone.Clone T) :
    List T → (src : List T) → Result {ys : List T // ys.length = src.length}
  | _, [] => ok ⟨[], rfl⟩
  | [], x :: xs => StdModel.cloneList inst (x :: xs)
  | y :: ys, x :: xs => do
    let z ← inst.clone_from y x
    let zs ← StdModel.cloneIntoList inst ys xs
    ok ⟨z :: zs.val, congrArg Nat.succ zs.property⟩

@[rust_fun "alloc::vec::{core::clone::Clone<alloc::vec::Vec<@T, @A>>}::clone_from"]
def alloc.vec.Vec.Insts.CoreCloneClone.clone_from {T A : Type _}
    (inst : core.clone.Clone T) (_ : core.clone.Clone A)
    (dst src : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := do
  let ys ← StdModel.cloneIntoList inst dst.val src.val
  ok (.from ys.val (by rw [ys.property]; exact src.property))

def Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type _} {N : Usize} (eq : core.cmp.PartialEq T U)
    (s : Slice T) (a : Array U N) : Result Bool :=
  StdModel.sliceEq eq s (Array.to_slice a)

def Slice.Insts.CoreCmpPartialEqArray.ne {T U : Type _} {N : Usize} (eq : core.cmp.PartialEq T U)
    (s : Slice T) (a : Array U N) : Result Bool :=
  Shared0Slice.Insts.CoreCmpPartialEqArray.ne eq s a

def core.ops.range.Range.Insts.CoreCloneClone.clone {Idx : Type _} (clone : core.clone.Clone Idx)
    (r : core.ops.range.Range Idx) : Result (core.ops.range.Range Idx) := do
  let start ← clone.clone r.start
  let stop ← clone.clone r.end
  ok ⟨start, stop⟩

def alloc.string.String.from_utf8 (bytes : alloc.vec.Vec U8) :
    Result (core.result.Result String alloc.string.FromUtf8Error) := do
  let result ← core.str.converts.from_utf8 (alloc.vec.Vec.deref bytes)
  match result with
  | .Err e => ok (.Err ⟨bytes, e⟩)
  | .Ok s => do
    let text ← StdModel.stringOfStr s
    ok (.Ok text)

/-- Rust's slice iterator calls the stateful reducer once per remaining element in order. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
    {T B F : Type _} (op : core.ops.function.FnMut F (B × T) B)
    (it : core.slice.iter.Iter T) (init : B) (f : F) : Result B := do
  let (acc, _) ← (it.slice.val.drop it.i).foldlM
    (fun (state : B × F) item => op.call_mut state.2 (state.1, item)) (init, f)
  ok acc

@[rust_fun "core::marker::{core::clone::Clone<core::marker::PhantomData<@T>>}::clone"]
def core.marker.PhantomData.Insts.CoreCloneClone.clone
    {T : Type _} (p : core.marker.PhantomData T) : Result (core.marker.PhantomData T) :=
  ok p

@[rust_fun "core::num::{usize}::saturating_mul"]
def core.num.Usize.saturating_mul (a b : Std.Usize) : Result Std.Usize :=
  let prod := min (a.val * b.val) Usize.max
  ok (Usize.ofNatCore prod (by
    have hle : prod ≤ Usize.max := Nat.min_le_right _ _
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at hle ⊢
    have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
    omega))

@[rust_fun "core::num::{usize}::next_power_of_two"]
def core.num.Usize.next_power_of_two (value : Std.Usize) : Result Std.Usize :=
  let power := value.val.nextPowerOfTwo
  if h : power < 2 ^ UScalarTy.Usize.numBits then ok (Usize.ofNatCore power h)
  else ok 0#usize

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::into_boxed_slice"]
def alloc.vec.Vec.into_boxed_slice {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (Slice T) :=
  ok v.slice

@[rust_fun "alloc::string::{alloc::string::String}::clear"]
def alloc.string.String.clear (_ : String) : Result String :=
  ok ""

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_else"]
def core.result.Result.unwrap_or_else
    {T E F : Type _} (op : core.ops.function.FnOnce F E T)
    (r : core.result.Result T E) (f : F) : Result T :=
  match r with
  | .Ok v => Std.Result.ok v
  | .Err e => op.call_once f e

@[rust_fun "core::iter::range::{core::iter::traits::exact_size::ExactSizeIterator<core::ops::range::Range<usize>, usize>}::len"]
def core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len
    (r : core.ops.range.Range Std.Usize) : Result Std.Usize :=
  ok (UScalar.ofNatCore (r.end.val - r.start.val) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.end.hBounds))

@[rust_fun "core::slice::{core::slice::SlicePattern<[@T], @T>}::as_slice"]
def Slice.Insts.CoreSliceSlicePattern.as_slice {T : Type _} (s : Slice T) : Result (Slice T) :=
  ok s

@[rust_fun "core::slice::{core::slice::SlicePattern<[@T; @N], @T>}::as_slice"]
def Array.Insts.CoreSliceSlicePattern.as_slice {T : Type _} {N : Std.Usize} (a : Array T N) :
    Result (Slice T) :=
  ok (Array.to_slice a)

@[rust_fun "core::slice::{[@T]}::strip_prefix"]
def core.slice.Slice.strip_prefix
    {T P : Type _} (pat : core.slice.SlicePattern P T) (eq : core.cmp.PartialEq T T)
    (s : Slice T) (p : P) : Result (Option (Slice T)) := do
  let pfx ← pat.as_slice p
  let n := pfx.val.length
  if s.val.length < n then
    ok none
  else
    let head : Slice T := Slice.from (s.val.take n) (by
      have hs := s.property
      simp only [List.length_take]
      omega)
    let matches_ ← StdModel.sliceEq eq head pfx
    if matches_ then
      ok (some (Slice.from (s.val.drop n) (by
        have hs := s.property
        simp only [List.length_drop]
        omega)))
    else
      ok none

@[rust_fun "core::tuple::{core::cmp::Ord<(@V, @U, @T)>}::cmp"]
def TupleVUT.Insts.CoreCmpOrd.cmp
    {V U T : Type _} (ordV : core.cmp.Ord V) (ordU : core.cmp.Ord U) (ordT : core.cmp.Ord T)
    (a b : V × U × T) : Result Ordering := do
  let first ← ordV.cmp a.1 b.1
  match first with
  | .eq =>
    let second ← ordU.cmp a.2.1 b.2.1
    match second with
    | .eq => ordT.cmp a.2.2 b.2.2
    | o => ok o
  | o => ok o

@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@V, @U, @T), (@V, @U, @T)>}::partial_cmp"]
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp
    {V U T : Type _} (poV : core.cmp.PartialOrd V V) (poU : core.cmp.PartialOrd U U)
    (poT : core.cmp.PartialOrd T T) (a b : V × U × T) : Result (Option Ordering) := do
  let first ← poV.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poU.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq => poT.partial_cmp a.2.2 b.2.2
    | o => ok o
  | o => ok o

/-- `lt` on 3-tuples: lexicographic through `partial_cmp` on the leading components and `lt` on the last. This equals std's `__chaining_lt` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@V, @U, @T), (@V, @U, @T)>}::lt"]
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.lt
    {V U T : Type _} (poV : core.cmp.PartialOrd V V) (poU : core.cmp.PartialOrd U U)
    (poT : core.cmp.PartialOrd T T) (a b : V × U × T) : Result Bool := do
  let first ← poV.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poU.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq => poT.lt a.2.2 b.2.2
    | some .lt => ok true
    | _ => ok false
  | some .lt => ok true
  | _ => ok false

/-- `le` on 3-tuples: lexicographic through `partial_cmp` on the leading components and `le` on the last. This equals std's `__chaining_le` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@V, @U, @T), (@V, @U, @T)>}::le"]
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.le
    {V U T : Type _} (poV : core.cmp.PartialOrd V V) (poU : core.cmp.PartialOrd U U)
    (poT : core.cmp.PartialOrd T T) (a b : V × U × T) : Result Bool := do
  let first ← poV.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poU.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq => poT.le a.2.2 b.2.2
    | some .lt => ok true
    | _ => ok false
  | some .lt => ok true
  | _ => ok false

/-- `gt` on 3-tuples: lexicographic through `partial_cmp` on the leading components and `gt` on the last. This equals std's `__chaining_gt` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@V, @U, @T), (@V, @U, @T)>}::gt"]
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.gt
    {V U T : Type _} (poV : core.cmp.PartialOrd V V) (poU : core.cmp.PartialOrd U U)
    (poT : core.cmp.PartialOrd T T) (a b : V × U × T) : Result Bool := do
  let first ← poV.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poU.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq => poT.gt a.2.2 b.2.2
    | some .gt => ok true
    | _ => ok false
  | some .gt => ok true
  | _ => ok false

/-- `ge` on 3-tuples: lexicographic through `partial_cmp` on the leading components and `ge` on the last. This equals std's `__chaining_ge` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@V, @U, @T), (@V, @U, @T)>}::ge"]
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.ge
    {V U T : Type _} (poV : core.cmp.PartialOrd V V) (poU : core.cmp.PartialOrd U U)
    (poT : core.cmp.PartialOrd T T) (a b : V × U × T) : Result Bool := do
  let first ← poV.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poU.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq => poT.ge a.2.2 b.2.2
    | some .gt => ok true
    | _ => ok false
  | some .gt => ok true
  | _ => ok false

@[rust_fun "core::tuple::{core::cmp::Ord<(@W, @V, @U, @T)>}::cmp"]
def TupleWVUT.Insts.CoreCmpOrd.cmp
    {W V U T : Type _} (ordW : core.cmp.Ord W) (ordV : core.cmp.Ord V) (ordU : core.cmp.Ord U)
    (ordT : core.cmp.Ord T) (a b : W × V × U × T) : Result Ordering := do
  let first ← ordW.cmp a.1 b.1
  match first with
  | .eq =>
    let second ← ordV.cmp a.2.1 b.2.1
    match second with
    | .eq =>
      let third ← ordU.cmp a.2.2.1 b.2.2.1
      match third with
      | .eq => ordT.cmp a.2.2.2 b.2.2.2
      | o => ok o
    | o => ok o
  | o => ok o

@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::partial_cmp"]
def TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp
    {W V U T : Type _} (poW : core.cmp.PartialOrd W W) (poV : core.cmp.PartialOrd V V)
    (poU : core.cmp.PartialOrd U U) (poT : core.cmp.PartialOrd T T) (a b : W × V × U × T) : Result (Option Ordering) := do
  let first ← poW.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poV.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq =>
      let third ← poU.partial_cmp a.2.2.1 b.2.2.1
      match third with
      | some .eq => poT.partial_cmp a.2.2.2 b.2.2.2
      | o => ok o
    | o => ok o
  | o => ok o

/-- `lt` on 4-tuples: lexicographic through `partial_cmp` on the leading components and `lt` on the last. This equals std's `__chaining_lt` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::lt"]
def TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.lt
    {W V U T : Type _} (poW : core.cmp.PartialOrd W W) (poV : core.cmp.PartialOrd V V)
    (poU : core.cmp.PartialOrd U U) (poT : core.cmp.PartialOrd T T) (a b : W × V × U × T) : Result Bool := do
  let first ← poW.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poV.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq =>
      let third ← poU.partial_cmp a.2.2.1 b.2.2.1
      match third with
      | some .eq => poT.lt a.2.2.2 b.2.2.2
      | some .lt => ok true
      | _ => ok false
    | some .lt => ok true
    | _ => ok false
  | some .lt => ok true
  | _ => ok false

/-- `le` on 4-tuples: lexicographic through `partial_cmp` on the leading components and `le` on the last. This equals std's `__chaining_le` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::le"]
def TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.le
    {W V U T : Type _} (poW : core.cmp.PartialOrd W W) (poV : core.cmp.PartialOrd V V)
    (poU : core.cmp.PartialOrd U U) (poT : core.cmp.PartialOrd T T) (a b : W × V × U × T) : Result Bool := do
  let first ← poW.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poV.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq =>
      let third ← poU.partial_cmp a.2.2.1 b.2.2.1
      match third with
      | some .eq => poT.le a.2.2.2 b.2.2.2
      | some .lt => ok true
      | _ => ok false
    | some .lt => ok true
    | _ => ok false
  | some .lt => ok true
  | _ => ok false

/-- `gt` on 4-tuples: lexicographic through `partial_cmp` on the leading components and `gt` on the last. This equals std's `__chaining_gt` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::gt"]
def TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.gt
    {W V U T : Type _} (poW : core.cmp.PartialOrd W W) (poV : core.cmp.PartialOrd V V)
    (poU : core.cmp.PartialOrd U U) (poT : core.cmp.PartialOrd T T) (a b : W × V × U × T) : Result Bool := do
  let first ← poW.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poV.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq =>
      let third ← poU.partial_cmp a.2.2.1 b.2.2.1
      match third with
      | some .eq => poT.gt a.2.2.2 b.2.2.2
      | some .gt => ok true
      | _ => ok false
    | some .gt => ok true
    | _ => ok false
  | some .gt => ok true
  | _ => ok false

/-- `ge` on 4-tuples: lexicographic through `partial_cmp` on the leading components and `ge` on the last. This equals std's `__chaining_ge` chain (core/src/tuple.rs:74-86, 194-205) for any component type with the default chaining methods or std's primitive specializations. -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ge"]
def TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.ge
    {W V U T : Type _} (poW : core.cmp.PartialOrd W W) (poV : core.cmp.PartialOrd V V)
    (poU : core.cmp.PartialOrd U U) (poT : core.cmp.PartialOrd T T) (a b : W × V × U × T) : Result Bool := do
  let first ← poW.partial_cmp a.1 b.1
  match first with
  | some .eq =>
    let second ← poV.partial_cmp a.2.1 b.2.1
    match second with
    | some .eq =>
      let third ← poU.partial_cmp a.2.2.1 b.2.2.1
      match third with
      | some .eq => poT.ge a.2.2.2 b.2.2.2
      | some .gt => ok true
      | _ => ok false
    | some .gt => ok true
    | _ => ok false
  | some .gt => ok true
  | _ => ok false
