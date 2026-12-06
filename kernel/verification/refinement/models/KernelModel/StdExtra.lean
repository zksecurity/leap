module
public import KernelModel.Std
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel
open core.iter.traits.iterator core.iter.traits.collect
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-!
## Additional pure deterministic Rust stdlib models

Covers pure operations beyond `KernelModel.Std` (`NonZeroUsize`, `core.mem.drop`,
`Shared0U64.bitand`, `String.{new,ne}`, `Option.{is_none,is_some,map_or_else,unwrap_or_default}`,
`Result.or`, `Vec.{reserve,extend_from_within}`, `Into.into`, `Range.{start_bound,end_bound}`,
`SharedABoxSlice.into_iter`, `Vec.into_iter.next_back`, `TakeWhile`, `Rev`, and `Iterator.count`).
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

@[rust_fun "core::convert::{core::ops::function::FnOnce<core::convert::Into::into<@T, @U>, (@T,), @U>}::call_once"]
def core.convert.Into.into.Insts.CoreOpsFunctionFnOnceTupleTU.call_once
  {T : Type _} {U : Type _} (FromInst : core.convert.From U T) :
  Unit → T → Result U :=
  fun _ x => FromInst.from x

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

@[rust_fun "core::result::{core::result::Result<@T, @E>}::or"]
def core.result.Result.or
  {T : Type _} {E : Type _} {F : Type _} :
  core.result.Result T E → core.result.Result T F → Result (core.result.Result T F) :=
  fun r res =>
    match r with
    | .Ok x => Std.Result.ok (.Ok x)
    | .Err _ => Std.Result.ok res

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
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T) :=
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
  {T : Type _} (A : Type _) {R : Type _}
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
  {T : Type _} (A : Type _) : Slice T → Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter

@[rust_fun "alloc::vec::into_iter::{core::iter::traits::double_ended::DoubleEndedIterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>}::next_back"]
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back
  {T : Type _} {A : Type _} :
  alloc.vec.into_iter.IntoIter T → Result ((Option T) × alloc.vec.into_iter.IntoIter T) :=
  fun iter =>
    if h : 0 < iter.val.length then
      let n := iter.val.length - 1
      let last := iter.val[n]'(by omega)
      ok (some last, .from (iter.val.take n) (by have := iter.property; simp; omega))
    else ok (none, iter)

/-! ### `Iterator.count`, `Iterator.take_while`, `TakeWhile`, and `Rev` -/

namespace StdModel

def countLoop {I T : Type _} (it : Iterator I T) (self : I) (acc : Usize) : Result Usize := do
  let (item, self) ← it.next self
  match item with
  | none => .ok acc
  | some _ =>
    let acc ← acc + 1#usize
    countLoop it self acc
partial_fixpoint

def count {I T : Type _} (it : Iterator I T) (self : I) : Result Usize :=
  countLoop it self 0#usize

def takeWhileNext {I P T : Type _} (it : Iterator I T) (p : core.ops.function.FnMut P T Bool)
    (self : core.iter.adapters.take_while.TakeWhile I P) :
    Result (Option T × core.iter.adapters.take_while.TakeWhile I P) := do
  if self.flag then .ok (none, self)
  else
    let (item, iter) ← it.next self.iter
    match item with
    | none => .ok (none, { self with iter, flag := true })
    | some x =>
      let (keep, predicate) ← p.call_mut self.predicate x
      if keep then .ok (some x, ⟨iter, false, predicate⟩)
      else .ok (none, ⟨iter, true, predicate⟩)

def takeWhileIterator {I P T : Type _} (it : Iterator I T) (p : core.ops.function.FnMut P T Bool) :
    Iterator (core.iter.adapters.take_while.TakeWhile I P) T :=
  { next := takeWhileNext it p }

def revIterator {I T : Type _}
    (de : core.iter.traits.double_ended.DoubleEndedIterator I T) :
    Iterator (core.iter.adapters.rev.Rev I) T :=
  { next := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next de }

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
  (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool) :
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
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (traitscollectIntoIteratorInst : core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.take_while.TakeWhile I P → U →
    Result (core.iter.adapters.chain.Chain (core.iter.adapters.take_while.TakeWhile I P) Clause0_IntoIter) :=
  fun self other => do
    let second ← traitscollectIntoIteratorInst.into_iter other
    ok ⟨some self, second⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::map"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.map
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {B : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F Clause0_Item B) :
  core.iter.adapters.take_while.TakeWhile I P → F →
    Result (core.iter.adapters.map.Map (core.iter.adapters.take_while.TakeWhile I P) F) :=
  fun self f => ok ⟨self, f⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::filter"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.filter
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst1 : core.ops.function.FnMut P1 Clause0_Item Bool) :
  core.iter.adapters.take_while.TakeWhile I P → P1 →
    Result (core.iter.adapters.filter.Filter (core.iter.adapters.take_while.TakeWhile I P) P1) :=
  fun self p => ok ⟨self, p⟩

@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::take_while"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.take_while
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst1 : core.ops.function.FnMut P1 Clause0_Item Bool) :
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

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::count"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.count
  {I : Type _} {Clause0_Clause0_Item : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item) :
  core.iter.adapters.rev.Rev I → Result Std.Usize :=
  StdModel.count (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst)

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::chain"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.chain
  {I : Type _} {Clause0_Clause0_Item : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (traitscollectIntoIteratorInst :
    core.iter.traits.collect.IntoIterator U Clause0_Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.rev.Rev I → U →
    Result (core.iter.adapters.chain.Chain (core.iter.adapters.rev.Rev I) Clause0_IntoIter) :=
  fun self other => do
    let second ← traitscollectIntoIteratorInst.into_iter other
    ok ⟨some self, second⟩

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::map"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.map
  {I : Type _} {Clause0_Clause0_Item : Type _} {B : Type _} {F : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutFTupleClause0_Clause0_ItemBInst :
    core.ops.function.FnMut F Clause0_Clause0_Item B) :
  core.iter.adapters.rev.Rev I → F →
    Result (core.iter.adapters.map.Map (core.iter.adapters.rev.Rev I) F) :=
  fun self f => ok ⟨self, f⟩

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::filter"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.filter
  {I : Type _} {Clause0_Clause0_Item : Type _} {P : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_Clause0_ItemBoolInst :
    core.ops.function.FnMut P Clause0_Clause0_Item Bool) :
  core.iter.adapters.rev.Rev I → P →
    Result (core.iter.adapters.filter.Filter (core.iter.adapters.rev.Rev I) P) :=
  fun self p => ok ⟨self, p⟩

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::take_while"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.take_while
  {I : Type _} {Clause0_Clause0_Item : Type _} {P : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_Clause0_ItemBoolInst :
    core.ops.function.FnMut P Clause0_Clause0_Item Bool) :
  core.iter.adapters.rev.Rev I → P →
    Result (core.iter.adapters.take_while.TakeWhile (core.iter.adapters.rev.Rev I) P) :=
  fun self p => ok ⟨self, false, p⟩

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::all"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.all
  {I : Type _} {Clause0_Clause0_Item : Type _} {F : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst :
    core.ops.function.FnMut F Clause0_Clause0_Item Bool) :
  core.iter.adapters.rev.Rev I → F → Result (Bool × (core.iter.adapters.rev.Rev I)) :=
  StdModel.all (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst)
    opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::any"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.any
  {I : Type _} {Clause0_Clause0_Item : Type _} {F : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst :
    core.ops.function.FnMut F Clause0_Clause0_Item Bool) :
  core.iter.adapters.rev.Rev I → F → Result (Bool × (core.iter.adapters.rev.Rev I)) :=
  StdModel.any (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst)
    opsfunctionFnMutFTupleClause0_Clause0_ItemBoolInst

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::find"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find
  {I : Type _} {P : Type _} {Clause0_Clause0_Item : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_Clause0_ItemBoolInst :
    core.ops.function.FnMut P Clause0_Clause0_Item Bool) :
  core.iter.adapters.rev.Rev I → P →
    Result ((Option Clause0_Clause0_Item) × (core.iter.adapters.rev.Rev I)) :=
  StdModel.find (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst)
    opsfunctionFnMutPTupleShared0Clause0_Clause0_ItemBoolInst

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::position"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.position
  {I : Type _} {Clause0_Clause0_Item : Type _} {P : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (opsfunctionFnMutPTupleClause0_Clause0_ItemBoolInst :
    core.ops.function.FnMut P Clause0_Clause0_Item Bool) :
  core.iter.adapters.rev.Rev I → P →
    Result ((Option Std.Usize) × (core.iter.adapters.rev.Rev I)) :=
  StdModel.position (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst)
    opsfunctionFnMutPTupleClause0_Clause0_ItemBoolInst

@[rust_fun "core::iter::adapters::rev::{core::iter::traits::iterator::Iterator<core::iter::adapters::rev::Rev<@I>, @Clause0_Clause0_Item>}::sum"]
def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.sum
  {I : Type _} {Clause0_Clause0_Item : Type _} {S : Type _}
  (traitsdouble_endedDoubleEndedIteratorInst :
    core.iter.traits.double_ended.DoubleEndedIterator I Clause0_Clause0_Item)
  (traitsaccumSumInst : core.iter.traits.accum.Sum S Clause0_Clause0_Item) :
  core.iter.adapters.rev.Rev I → Result S :=
  traitsaccumSumInst.sum (StdModel.revIterator traitsdouble_endedDoubleEndedIteratorInst)

/-! #### Remaining `*.count` and `*.take_while` adapter methods -/

@[rust_fun "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::count"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count
  {T : Type _} {N : Std.Usize} : core.array.iter.IntoIter T N → Result Std.Usize :=
  StdModel.count (StdModel.arrayIterator T N)

@[rust_fun "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::take_while"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.take_while
  {T : Type _} {P : Type _} {N : Std.Usize}
  (opsfunctionFnMutPTupleSharedTBoolInst : core.ops.function.FnMut P T Bool) :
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
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool) :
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
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F Clause0_Item B)
  (opsfunctionFnMutPTupleSharedBBoolInst : core.ops.function.FnMut P B Bool) :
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
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutPTupleSharedPairBoolInst : core.ops.function.FnMut P (Clause0_Item × Clause1_Item) Bool) :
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
  {T : Type _} {A : Type _} : alloc.vec.into_iter.IntoIter T → Result Std.Usize :=
  StdModel.count (core.iter.traits.iterator.IteratorVecIntoIter T)

@[rust_fun "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'a, @T, @A>, @T>}::count"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.count
  {T : Type _} {A : Type _} : alloc.vec.drain.Drain T A → Result Std.Usize :=
  StdModel.count (StdModel.drainIterator T A)

@[rust_fun "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'a, @T, @A>, @T>}::take_while"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.take_while
  {T : Type _} {A : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleShared0TBoolInst : core.ops.function.FnMut P T Bool) :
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
  {P : Type _} (coreopsfunctionFnMutPTupleSharedAValueBoolInst : core.ops.function.FnMut P json.Value Bool) :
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

def binarySearchAux {T : Type _} (cmp : T → T → Result Ordering)
    (xs : List T) (target : T) : Nat → Nat → Nat → Result (core.result.Result Nat Nat)
  | 0, lo, _ => ok (.Err lo)
  | fuel + 1, lo, hi =>
    if lo ≥ hi then ok (.Err lo)
    else
      let mid := lo + (hi - lo) / 2
      match xs[mid]? with
      | none => ok (.Err lo)
      | some v => do
        let ord ← cmp v target
        match ord with
        | .eq => ok (.Ok mid)
        | .lt => binarySearchAux cmp xs target fuel (mid + 1) hi
        | .gt => binarySearchAux cmp xs target fuel lo mid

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
  {T : Type _} (A : Type _) :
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
    let r ← StdModel.binarySearchAux cmpOrdInst.cmp s.val target (s.val.length + 1) 0 s.val.length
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
