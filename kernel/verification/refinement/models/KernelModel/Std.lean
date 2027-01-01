module
public import Kernel.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel

namespace Shared0F.Insts

/-- Calling a shared borrow uses the original closure without mutating it. -/
def CoreOpsFunctionFn.call {A F T : Type _}
    (inst : core.ops.function.Fn F A T) (closure : F) (args : A) : Result T :=
  inst.call closure args

def CoreOpsFunctionFnOnce.call_once {A F T : Type _}
    (inst : core.ops.function.Fn F A T) (closure : F) (args : A) : Result T :=
  inst.call closure args

def CoreOpsFunctionFnMut.call_mut {A F T : Type _}
    (inst : core.ops.function.Fn F A T) (closure : F) (args : A) : Result (T × F) := do
  let result ← inst.call closure args
  ok (result, closure)

end Shared0F.Insts

namespace StdModel
/-- Slice equality checks the length before calling element equality, left to right. -/
def sliceEq {T U : Type _} (cmp : core.cmp.PartialEq T U) (a : Slice T) (b : Slice U) : Result Bool :=
  if a.val.length = b.val.length then
    List.allM (fun (x, y) => cmp.eq x y) (a.val.zip b.val)
  else .ok false
end StdModel
namespace StdModel
open core.iter.traits.iterator core.iter.traits.collect

/-- Consume until a predicate fails, carrying its updated state to each call. -/
def all {I P T : Type _} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (self : I) (p : P) : Result (Bool × I) := do
  let (item, self) ← it.next self
  match item with
  | none => .ok (true, self)
  | some x =>
    let (keep, p) ← pred.call_mut p x
    if keep then all it pred self p else .ok (false, self)
partial_fixpoint

/-- Consume until a predicate succeeds, carrying its updated state to each call. -/
def any {I P T : Type _} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (self : I) (p : P) : Result (Bool × I) := do
  let (item, self) ← it.next self
  match item with
  | none => .ok (false, self)
  | some x =>
    let (keep, p) ← pred.call_mut p x
    if keep then .ok (true, self) else any it pred self p
partial_fixpoint

/-- Find calls its predicate once per yielded element and stops on success. -/
def find {I P T : Type _} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (self : I) (p : P) : Result (Option T × I) := do
  let (item, self) ← it.next self
  match item with
  | none => .ok (none, self)
  | some x =>
    let (keep, p) ← pred.call_mut p x
    if keep then .ok (some x, self) else find it pred self p
partial_fixpoint

def positionLoop {I P T : Type _} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (self : I) (p : P) (index : Usize) : Result (Option Usize × I) := do
  let (item, self) ← it.next self
  match item with
  | none => .ok (none, self)
  | some x =>
    let (keep, p) ← pred.call_mut p x
    if keep then .ok (some index, self)
    else
      let nextIndex := Usize.wrapping_add index 1#usize
      positionLoop it pred self p nextIndex
partial_fixpoint

def position {I P T : Type _} (it : Iterator I T) (pred : core.ops.function.FnMut P T Bool)
    (self : I) (p : P) : Result (Option Usize × I) := positionLoop it pred self p 0#usize

/-- A chain stops polling its first iterator after its first `None`. -/
def chainNext {A B T : Type _} (a : Iterator A T) (b : Iterator B T)
    (self : core.iter.adapters.chain.Chain A B) :
    Result (Option T × core.iter.adapters.chain.Chain A B) := do
  match self.first with
  | some first =>
    let (item, first) ← a.next first
    match item with
    | some x => .ok (some x, {self with first := some first})
    | none =>
      let (item, second) ← b.next self.second
      .ok (item, ⟨none, second⟩)
  | none =>
    let (item, second) ← b.next self.second
    .ok (item, ⟨none, second⟩)

def chainIterator {A B T : Type _} (a : Iterator A T) (b : Iterator B T) :
    Iterator (core.iter.adapters.chain.Chain A B) T := {next := chainNext a b}

/-- Map calls its closure only for `Some`, preserving the resulting closure state. -/
def mapNext {I F T U : Type _} (it : Iterator I T) (f : core.ops.function.FnMut F T U)
    (self : core.iter.adapters.map.Map I F) : Result (Option U × core.iter.adapters.map.Map I F) := do
  let (item, iter) ← it.next self.iter
  match item with
  | none => .ok (none, {self with iter})
  | some x =>
    let (y, nextF) ← f.call_mut self.f x
    .ok (some y, ⟨iter, nextF⟩)

def mapIterator {I F T U : Type _} (it : Iterator I T) (f : core.ops.function.FnMut F T U) :
    Iterator (core.iter.adapters.map.Map I F) U := {next := mapNext it f}

/-- Filter preserves its predicate after both successful and rejected elements. -/
def filterNext {I P T : Type _} (it : Iterator I T) (p : core.ops.function.FnMut P T Bool)
    (self : core.iter.adapters.filter.Filter I P) : Result (Option T × core.iter.adapters.filter.Filter I P) := do
  let (item, iter) ← it.next self.source
  match item with
  | none => .ok (none, {self with source := iter})
  | some x =>
    let (keep, predicate) ← p.call_mut self.predicate x
    let self := {self with source := iter, predicate}
    if keep then .ok (some x, self) else filterNext it p self
partial_fixpoint

def filterIterator {I P T : Type _} (it : Iterator I T) (p : core.ops.function.FnMut P T Bool) :
    Iterator (core.iter.adapters.filter.Filter I P) T := {next := filterNext it p}

def zipIterator {A B T U : Type _} (a : Iterator A T) (b : Iterator B U) :
    Iterator (core.iter.adapters.zip.Zip A B) (T × U) :=
  {next := core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next a b}

def arrayNext {T : Type _} {N : Usize} (self : core.array.iter.IntoIter T N) :
    Result (Option T × core.array.iter.IntoIter T N) :=
  match self.remaining with
  | [] => .ok (none, self)
  | x :: xs => .ok (some x, ⟨xs⟩)

def arrayIterator (T : Type _) (N : Usize) : Iterator (core.array.iter.IntoIter T N) T :=
  {next := arrayNext}

def drainNext {T A : Type _} (self : alloc.vec.drain.Drain T A) :
    Result (Option T × alloc.vec.drain.Drain T A) :=
  match self.remaining with
  | [] => .ok (none, self)
  | x :: xs => .ok (some x, ⟨xs⟩)

def drainIterator (T A : Type _) : Iterator (alloc.vec.drain.Drain T A) T :=
  {next := drainNext}

def sumLoop {I : Type _} (it : Iterator I Usize) (self : I) (acc : Usize) : Result Usize := do
  let (item, self) ← it.next self
  match item with
  | none => .ok acc
  | some x =>
    let acc := Usize.wrapping_add acc x
    sumLoop it self acc
partial_fixpoint

def extendLoop {I T : Type _} (it : Iterator I T) (self : I) (acc : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) := do
  let (item, self) ← it.next self
  match item with
  | none => .ok acc
  | some x =>
    let acc ← alloc.vec.Vec.push acc x
    extendLoop it self acc
partial_fixpoint

/-- The generated JSON iterator's step, expressed directly over its representation. -/
def jsonNext (self : json.Elements) : Result (Option json.Value × json.Elements) := do
  if self.next = self.end then .ok (none, self)
  else
    let index ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) self.array.doc.links self.next
    let next := Usize.wrapping_add self.next 1#usize
    .ok (some {self.array with index}, {self with next})

def jsonIterator : Iterator json.Elements json.Value := {next := jsonNext}
end StdModel
/-- [core::mem::size_of]: ABI type size in bytes (host constant; used by allocation-overflow checks
and store accounting). -/
@[rust_fun "core::mem::size_of"]
axiom core.mem.size_of (T : Type _) : Result Std.Usize

namespace StdModel

/-- Bytewise UTF-8 validation, with the same error prefix and sequence lengths as Rust. -/
def utf8Error : List U8 → Nat → Option core.str.error.Utf8Error
  | [], _ => none
  | a :: rest, offset =>
    if a.val < 0x80 then utf8Error rest (offset + 1)
    else if 0xC2 ≤ a.val ∧ a.val ≤ 0xDF then
      match rest with
      | [] => some ⟨offset, none⟩
      | b :: tail =>
        if 0x80 ≤ b.val ∧ b.val ≤ 0xBF then utf8Error tail (offset + 2)
        else some ⟨offset, some 1⟩
    else if 0xE0 ≤ a.val ∧ a.val ≤ 0xEF then
      match rest with
      | [] => some ⟨offset, none⟩
      | b :: tail =>
        if (if a.val = 0xE0 then 0xA0 ≤ b.val ∧ b.val ≤ 0xBF
            else if a.val = 0xED then 0x80 ≤ b.val ∧ b.val ≤ 0x9F
            else 0x80 ≤ b.val ∧ b.val ≤ 0xBF) then
          match tail with
          | [] => some ⟨offset, none⟩
          | c :: tail =>
            if 0x80 ≤ c.val ∧ c.val ≤ 0xBF then utf8Error tail (offset + 3)
            else some ⟨offset, some 2⟩
        else some ⟨offset, some 1⟩
    else if 0xF0 ≤ a.val ∧ a.val ≤ 0xF4 then
      match rest with
      | [] => some ⟨offset, none⟩
      | b :: tail =>
        if (if a.val = 0xF0 then 0x90 ≤ b.val ∧ b.val ≤ 0xBF
            else if a.val = 0xF4 then 0x80 ≤ b.val ∧ b.val ≤ 0x8F
            else 0x80 ≤ b.val ∧ b.val ≤ 0xBF) then
          match tail with
          | [] => some ⟨offset, none⟩
          | c :: tail =>
            if 0x80 ≤ c.val ∧ c.val ≤ 0xBF then
              match tail with
              | [] => some ⟨offset, none⟩
              | d :: tail =>
                if 0x80 ≤ d.val ∧ d.val ≤ 0xBF then utf8Error tail (offset + 4)
                else some ⟨offset, some 3⟩
            else some ⟨offset, some 2⟩
        else some ⟨offset, some 1⟩
    else some ⟨offset, some 1⟩

/-- Convert a byte slice to a Lean string, rejecting invalid UTF-8. -/
def stringOfStr (s : Str) : Result String :=
  match String.fromUTF8? ⟨(s.val.map (fun b => UInt8.ofNat b.val)).toArray⟩ with
  | some text => .ok text
  | none => .fail .panic

/-- Encode a Lean string as bytes, respecting the addressable slice bound. -/
def strOfString (s : String) : Result Str :=
  let bytes := s.toByteArray.toList.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))
  if h : bytes.length ≤ Usize.max then .ok (.from bytes h)
  else .fail .panic

/-- A UTF-8 boundary is either the end or a byte other than a continuation byte. -/
def charBoundary (s : Str) (i : Nat) : Bool :=
  if i = s.val.length then true
  else match s.val[i]? with
    | none => false
    | some b => decide (b.val < 0x80 ∨ 0xC0 ≤ b.val)

/-- String ranges require ordered endpoints at UTF-8 boundaries. -/
def strGet (r : core.ops.range.Range Usize) (s : Str) : Result (Option Str) :=
  if h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length ∧
      charBoundary s r.start.val ∧ charBoundary s r.end.val then
    .ok (some (.from ((s.val.take r.end.val).drop r.start.val) (by have := s.property; simp; omega)))
  else .ok none

/-- Parse one ASCII digit of an unsigned integer. -/
def digit (b : U8) : Option Nat :=
  if 48 ≤ b.val ∧ b.val ≤ 57 then some (b.val - 48)
  else if 97 ≤ b.val ∧ b.val ≤ 122 then some (b.val - 97 + 10)
  else if 65 ≤ b.val ∧ b.val ≤ 90 then some (b.val - 65 + 10)
  else none

/-- Accumulate digits, reporting the first invalid digit or arithmetic overflow. -/
def parseDigits (radix bound : Nat) : List U8 → Nat → core.result.Result Nat core.num.error.ParseIntError
  | [], acc => .Ok acc
  | b :: rest, acc =>
    match digit b with
    | none => .Err .invalidDigit
    | some digit =>
      if digit < radix then
        let value := acc * radix + digit
        if value ≤ bound then parseDigits radix bound rest value
        else .Err .posOverflow
      else .Err .invalidDigit

def parseUnsigned (radix bound : Nat) (s : Str) : core.result.Result Nat core.num.error.ParseIntError :=
  match s.val with
  | [] => .Err .empty
  | first :: rest =>
    if first.val = 43 then
      if rest.isEmpty then .Err .invalidDigit else parseDigits radix bound rest 0
    else parseDigits radix bound s.val 0

/-- Stateful mapping preserves the number of elements and calls the closure in order. -/
def mapList {T U F : Type _} (fn : core.ops.function.FnMut F T U) :
    (xs : List T) → F → Result {ys : List U // ys.length = xs.length}
  | [], _ => .ok ⟨[], rfl⟩
  | x :: xs, f => do
    let (y, nextF) ← fn.call_mut f x
    let ys ← mapList fn xs nextF
    .ok ⟨y :: ys.val, by simpa only [List.length_cons, Nat.add_right_cancel_iff] using ys.property⟩

end StdModel
namespace StdModel

/-- Read a UTF-8 range as an exclusive mutable borrow, using the slice model's update. -/
def strIndexMut (r : core.ops.range.Range Usize) (s : Str) : Result (Str × (Str → Str)) := do
  let value ← strGet r s
  match value with
  | none => .fail .panic
  | some _ => core.slice.index.SliceIndexRangeUsizeSlice.index_mut r s

def strGetMut (r : core.ops.range.Range Usize) (s : Str) : Result (Option Str × (Option Str → Str)) := do
  let value ← strGet r s
  match value with
  | none => .ok (none, fun _ => s)
  | some _ => core.slice.index.SliceIndexRangeUsizeSlice.get_mut r s

/-- Count low zero bits, bounded by the scalar's width, including the zero case. -/
def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, n => if n % 2 = 0 then 1 + trailingZeros width (n / 2) else 0

def countOnes : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, n => n % 2 + countOnes width (n / 2)

/-- Clone elements in order, preserving the slice's length. -/
def cloneList {T : Type _} (clone : core.clone.Clone T) :
    (xs : List T) → Result {ys : List T // ys.length = xs.length}
  | [] => .ok ⟨[], rfl⟩
  | x :: xs => do
    let y ← clone.clone x
    let ys ← cloneList clone xs
    .ok ⟨y :: ys.val, by simpa only [List.length_cons, Nat.add_right_cancel_iff] using ys.property⟩
end StdModel

/-- [core::bool::{bool}::then_some]:
    Source: '/rustc/library/core/src/bool.rs', lines 36:4-36:72
    Name pattern: [core::bool::{bool}::then_some]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} : Bool → T → Result (Option T) :=
  fun b x => Std.Result.ok (if b then some x else none)

/-- [core::borrow::{impl core::borrow::Borrow<T> for T}::borrow]:
    Source: '/rustc/library/core/src/borrow.rs', lines 214:4-214:26
    Name pattern: [core::borrow::{core::borrow::Borrow<@T, @T>}::borrow]
    Visibility: public -/
@[rust_fun "core::borrow::{core::borrow::Borrow<@T, @T>}::borrow"]
def core.borrow.Borrow.Blanket.borrow' {T : Type _} : T → Result T :=
  fun x => Std.Result.ok x

/-- [core::cmp::impls::{impl core::cmp::PartialEq<bool> for bool}::ne]:
    Source: '/rustc/library/core/src/cmp.rs', lines 2188:16-2188:50; this code is generated from a macro invocation at: '/rustc/library/core/src/cmp.rs', lines 2193:4-2195:5
    Name pattern: [core::cmp::impls::{core::cmp::PartialEq<bool, bool>}::ne]
    Visibility: public -/
@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<bool, bool>}::ne"]
def Bool.Insts.CoreCmpPartialEqBool.ne : Bool → Bool → Result Bool :=
  fun x y => Std.Result.ok (x != y)

/-- [core::convert::{impl core::convert::AsRef<U> for &'_0 T}::as_ref]:
    Source: '/rustc/library/core/src/convert/mod.rs', lines 719:4-719:26
    Name pattern: [core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref]
    Visibility: public -/
@[rust_fun "core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref"]
def Shared0T.Insts.CoreConvertAsRef.as_ref
  {T : Type _} {U : Type _} (AsRefInst : core.convert.AsRef T U) : T → Result U :=
  AsRefInst.as_ref

/-- [core::default::{impl core::default::Default for ()}::default]:
    Source: '/rustc/library/core/src/default.rs', lines 157:12-157:30; this code is generated from a macro invocation at: '/rustc/library/core/src/default.rs', lines 164:0-164:61
    Name pattern: [core::default::{core::default::Default<()>}::default]
    Visibility: public -/
@[rust_fun "core::default::{core::default::Default<()>}::default"]
def Tuple.Insts.CoreDefaultDefault.default : Result Unit :=
  Std.Result.ok ()

/-- [core::hint::must_use]:
    Source: '/rustc/library/core/src/hint.rs', lines 613:0-613:39
    Name pattern: [core::hint::must_use]
    Visibility: public -/
@[rust_fun "core::hint::must_use"]
def core.hint.must_use {T : Type _} : T → Result T :=
  fun x => Std.Result.ok x

/-- [core::mem::take]:
    Source: '/rustc/library/core/src/mem/mod.rs', lines 894:0-894:56
    Name pattern: [core::mem::take]
    Visibility: public -/
@[rust_fun "core::mem::take"]
def core.mem.take
  {T : Type _} (defaultDefaultInst : core.default.Default T) :
  T → Result (T × T) :=
  fun x => do
  let replacement ← defaultDefaultInst.default
  Std.Result.ok (x, replacement)

/-- [core::ops::arith::{impl core::ops::arith::Add<&'_0 usize, usize> for &'_1 usize}::add]:
    Source: '/rustc/library/core/src/internal_macros.rs', lines 49:12-49:68; this code is generated from a macro invocation at: '/rustc/library/core/src/ops/arith.rs', lines 113:0-113:82
    Name pattern: [core::ops::arith::{core::ops::arith::Add<&'1 usize, &'0 usize, usize>}::add]
    Visibility: public
    `#[rustc_inherit_overflow_checks]` (ops/arith.rs): with the kernel's and the extraction's
    `-Coverflow-checks=no` the addition wraps. -/
@[rust_fun
  "core::ops::arith::{core::ops::arith::Add<&'1 usize, &'0 usize, usize>}::add"]
def Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add
  : Std.Usize → Std.Usize → Result Std.Usize :=
  fun x y => ok (Usize.wrapping_add x y)

/-- [core::ops::arith::{impl core::ops::arith::Add<&'_0 usize, usize> for usize}::add]:
    Source: '/rustc/library/core/src/internal_macros.rs', lines 38:12-38:68; this code is generated from a macro invocation at: '/rustc/library/core/src/ops/arith.rs', lines 113:0-113:82
    Name pattern: [core::ops::arith::{core::ops::arith::Add<usize, &'0 usize, usize>}::add]
    Visibility: public
    `#[rustc_inherit_overflow_checks]` (ops/arith.rs): with the kernel's and the extraction's
    `-Coverflow-checks=no` the addition wraps. -/
@[rust_fun
  "core::ops::arith::{core::ops::arith::Add<usize, &'0 usize, usize>}::add"]
def Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add
  : Std.Usize → Std.Usize → Result Std.Usize :=
  fun x y => ok (Usize.wrapping_add x y)

/-- [core::ops::bit::{impl core::ops::bit::Shl<&'_0 u32, u64> for u64}::shl]:
    Source: '/rustc/library/core/src/internal_macros.rs', lines 38:12-38:68; this code is generated from a macro invocation at: '/rustc/library/core/src/ops/bit.rs', lines 518:0-518:69
    Name pattern: [core::ops::bit::{core::ops::bit::Shl<u64, &'0 u32, u64>}::shl]
    Visibility: public
    `#[rustc_inherit_overflow_checks]` (ops/bit.rs): with `-Coverflow-checks=no` the primitive `<<`
    takes its amount modulo 64, as `wrapping_shl` (num/uint_macros.rs) does. -/
@[rust_fun "core::ops::bit::{core::ops::bit::Shl<u64, &'0 u32, u64>}::shl"]
def U64.Insts.CoreOpsBitShlShared0U32U64.shl
  : Std.U64 → Std.U32 → Result Std.U64 :=
  fun x n => ok (U64.wrapping_shl x n)

/-- [core::ops::range::{core::ops::range::Range<Idx>}::contains]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 127:4-130:44
    Name pattern: [core::ops::range::{core::ops::range::Range<@Idx>}::contains]
    Visibility: public -/
@[rust_fun "core::ops::range::{core::ops::range::Range<@Idx>}::contains"]
def core.ops.range.Range.contains
  {Idx : Type _} {U : Type _} (_ : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx) :
  core.ops.range.Range Idx → U → Result Bool :=
  fun r x => do
  let lower ← cmpPartialOrdInst1.le r.start x
  if lower then cmpPartialOrdInst2.lt x r.end else Std.Result.ok false

/-- [core::ops::range::{core::ops::range::RangeInclusive<Idx>}::contains]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 539:4-542:44
    Name pattern: [core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains]
    Visibility: public -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains
  {Idx : Type _} {U : Type _} (_ : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx) :
  core.ops.range.RangeInclusive Idx → U → Result Bool :=
  fun r x => do
  let lower ← cmpPartialOrdInst1.le r.start x
  if lower then cmpPartialOrdInst2.le x r.end else Std.Result.ok false

/-- [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFrom<T>}::start_bound]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 1086:4-1086:38
    Name pattern: [core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::start_bound]
    Visibility: public -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::start_bound"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
  {T : Type _} : core.ops.range.RangeFrom T → Result (core.ops.range.Bound T) :=
  fun r => Std.Result.ok (.Included r.start)

/-- [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFrom<T>}::end_bound]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 1089:4-1089:36
    Name pattern: [core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::end_bound]
    Visibility: public -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::end_bound"]
def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
  {T : Type _} : core.ops.range.RangeFrom T → Result (core.ops.range.Bound T) :=
  fun _ => Std.Result.ok .Unbounded

/-- The full range has no lower bound. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>}::start_bound"]
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound
    (T : Type _) (_ : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

/-- The full range has no upper bound. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFull, @T>}::end_bound"]
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound
    (T : Type _) (_ : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

/-- [core::option::Option::Some]:
    Source: '/rustc/library/core/src/option.rs', lines 606:4-606:8
    Name pattern: [core::option::Option::Some] -/
@[rust_fun "core::option::Option::Some"]
def core.option.Option.Some.constructor {T : Type _} : T → Result (Option T) :=
  fun x => Std.Result.ok (some x)

/-- [core::option::Option::{impl core::ops::function::FnOnce<(T,), core::option::Option<T>> for core::option::Option::Some<T>}::call_once]:
    Source: '/rustc/library/core/src/option.rs', lines 606:4-606:8
    Name pattern: [core::option::Option::{core::ops::function::FnOnce<@, (@T), core::option::Option<@T>>}::call_once] -/
@[rust_fun
  "core::option::Option::{core::ops::function::FnOnce<@, (@T), core::option::Option<@T>>}::call_once"]
def core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once
  {T : Type _} : Unit → T → Result (Option T) :=
  fun _ x => Std.Result.ok (some x)

/-- [core::option::{core::option::Option<T>}::map_or]:
    Source: '/rustc/library/core/src/option.rs', lines 1224:4-1227:28
    Name pattern: [core::option::{core::option::Option<@T>}::map_or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTUInst :
  core.ops.function.FnOnce F T U) :
  Option T → U → F → Result U :=
  fun o d f => match o with
  | none => Std.Result.ok d
  | some x => opsfunctionFnOnceFTupleTUInst.call_once f x

/-- [core::option::{core::option::Option<T>}::ok_or_else]:
    Source: '/rustc/library/core/src/option.rs', lines 1361:4-1363:52
    Name pattern: [core::option::{core::option::Option<@T>}::ok_or_else]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else
  {T : Type _} {E : Type _} {F : Type _} (opsfunctionFnOnceFTupleEInst :
  core.ops.function.FnOnce F Unit E) :
  Option T → F → Result (core.result.Result T E) :=
  fun o f => match o with
  | some x => Std.Result.ok (.Ok x)
  | none => do
    let e ← opsfunctionFnOnceFTupleEInst.call_once f ()
    Std.Result.ok (.Err e)

/-- [core::option::{core::option::Option<T>}::as_deref]:
    Source: '/rustc/library/core/src/option.rs', lines 1388:4-1390:25
    Name pattern: [core::option::{core::option::Option<@T>}::as_deref]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_deref"]
def core.option.Option.as_deref
  {T : Type _} {Clause0_Target : Type _} (opsderefDerefInst :
  core.ops.deref.Deref T Clause0_Target) :
  Option T → Result (Option Clause0_Target) :=
  fun o => match o with
  | none => Std.Result.ok none
  | some x => do
    let y ← opsderefDerefInst.deref x
    Std.Result.ok (some y)

/-- [core::option::{core::option::Option<T>}::and_then]:
    Source: '/rustc/library/core/src/option.rs', lines 1539:4-1541:61
    Name pattern: [core::option::{core::option::Option<@T>}::and_then]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTOptionInst :
  core.ops.function.FnOnce F T (Option U)) :
  Option T → F → Result (Option U) :=
  fun o f => match o with
  | none => Std.Result.ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x

/-- [core::option::{core::option::Option<T>}::filter]:
    Source: '/rustc/library/core/src/option.rs', lines 1576:4-1579:28
    Name pattern: [core::option::{core::option::Option<@T>}::filter]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter
  {T : Type _} {P : Type _} (opsfunctionFnOncePTupleSharedTBoolInst :
  core.ops.function.FnOnce P T Bool) :
  Option T → P → Result (Option T) :=
  fun o f => match o with
  | none => Std.Result.ok none
  | some x => do
    let keep ← opsfunctionFnOncePTupleSharedTBoolInst.call_once f x
    Std.Result.ok (if keep then some x else none)

/-- [core::option::{core::option::Option<T>}::or]:
    Source: '/rustc/library/core/src/option.rs', lines 1619:4-1621:28
    Name pattern: [core::option::{core::option::Option<@T>}::or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::or"]
def core.option.Option.or
  {T : Type _} : Option T → Option T → Result (Option T) :=
  fun x y => Std.Result.ok (match x with | some v => some v | none => y)

/-- The default closure runs only when the option is empty. -/
@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_else"]
def core.option.Option.unwrap_or_else {T F : Type _}
    (call : core.ops.function.FnOnce F Unit T) (value : Option T) (fallback : F) : Result T :=
  match value with
  | some present => Std.Result.ok present
  | none => call.call_once fallback ()

/-- Rust `Option::get_or_insert_with` runs the constructor for an empty slot.
The returned mutable borrow writes its final value back as an occupied slot. -/
def core.option.Option.get_or_insert_with {T F : Type _}
    (call : core.ops.function.FnOnce F Unit T) (value : Option T) (create : F) :
    Result (T × (T → Option T)) := do
  let chosen ← core.option.Option.unwrap_or_else call value create
  ok (chosen, some)

/-- The fallback closure runs only when the option is empty. -/
@[rust_fun "core::option::{core::option::Option<@T>}::or_else"]
def core.option.Option.or_else {T F : Type _}
    (call : core.ops.function.FnOnce F Unit (Option T)) (value : Option T) (fallback : F) : Result (Option T) :=
  match value with
  | some present => Std.Result.ok (some present)
  | none => call.call_once fallback ()

/-- [core::option::{core::option::Option<&'_0 T>}::copied]:
    Source: '/rustc/library/core/src/option.rs', lines 2135:4-2137:16
    Name pattern: [core::option::{core::option::Option<&'0 @T>}::copied]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
  {T : Type _} (_ : core.marker.Copy T) :
  Option T → Result (Option T) :=
  fun x => Std.Result.ok x

/-- [core::option::{core::option::Option<&'_0 T>}::cloned]:
    Source: '/rustc/library/core/src/option.rs', lines 2162:4-2164:17
    Name pattern: [core::option::{core::option::Option<&'0 @T>}::cloned]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::cloned"]
def core.option.OptionShared0T.cloned
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T) :=
  fun o => match o with
  | none => Std.Result.ok none
  | some x => do
    let y ← cloneCloneInst.clone x
    Std.Result.ok (some y)

/-- [core::option::{impl core::clone::Clone for core::option::Option<T>}::clone]:
    Source: '/rustc/library/core/src/option.rs', lines 2278:4-2278:27
    Name pattern: [core::option::{core::clone::Clone<core::option::Option<@T>>}::clone]
    Visibility: public -/
@[rust_fun
  "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T) :=
  fun o => match o with
  | none => Std.Result.ok none
  | some x => do
    let y ← cloneCloneInst.clone x
    Std.Result.ok (some y)

/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq]:
    Source: '/rustc/library/core/src/option.rs', lines 2441:4-2441:38
    Name pattern: [core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq]
    Visibility: public -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool :=
  fun x y => match x, y with
  | none, none => Std.Result.ok true
  | some x, some y => cmpPartialEqInst.eq x y
  | _, _ => Std.Result.ok false

/-- [core::option::{impl core::cmp::PartialOrd<core::option::Option<T>> for core::option::Option<T>}::partial_cmp]:
    Source: '/rustc/library/core/src/option.rs', lines 2462:4-2462:64
    Name pattern: [core::option::{core::cmp::PartialOrd<core::option::Option<@T>, core::option::Option<@T>>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::option::{core::cmp::PartialOrd<core::option::Option<@T>, core::option::Option<@T>>}::partial_cmp"]
def core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
  {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd T T) :
  Option T → Option T → Result (Option Ordering) :=
  fun x y => match x, y with
  | none, none => Std.Result.ok (some .eq)
  | none, some _ => Std.Result.ok (some .lt)
  | some _, none => Std.Result.ok (some .gt)
  | some x, some y => cmpPartialOrdInst.partial_cmp x y

/-- [core::option::{impl core::cmp::Ord for core::option::Option<T>}::cmp]:
    Source: '/rustc/library/core/src/option.rs', lines 2476:4-2476:48
    Name pattern: [core::option::{core::cmp::Ord<core::option::Option<@T>>}::cmp]
    Visibility: public -/
@[rust_fun "core::option::{core::cmp::Ord<core::option::Option<@T>>}::cmp"]
def core.option.Option.Insts.CoreCmpOrd.cmp
  {T : Type _} (cmpOrdInst : core.cmp.Ord T) :
  Option T → Option T → Result Ordering :=
  fun x y => match x, y with
  | none, none => Std.Result.ok .eq
  | none, some _ => Std.Result.ok .lt
  | some _, none => Std.Result.ok .gt
  | some x, some y => cmpOrdInst.cmp x y

/-- [core::result::{core::result::Result<T, E>}::is_ok_and]:
    Source: '/rustc/library/core/src/result.rs', lines 620:4-624:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_ok_and]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_ok_and"]
def core.result.Result.is_ok_and
  {T : Type _} {E : Type _} {F : Type _} (opsfunctionFnOnceFTupleTBoolInst :
  core.ops.function.FnOnce F T Bool) :
  core.result.Result T E → F → Result Bool :=
  fun r f => match r with
  | .Ok x => opsfunctionFnOnceFTupleTBoolInst.call_once f x
  | .Err _ => Std.Result.ok false

@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err_and"]
def core.result.Result.is_err_and {T : Type _} {E : Type _} {F : Type _} (test : core.ops.function.FnOnce F E Bool)
    (r : core.result.Result T E) (f : F) : Result Bool :=
  match r with
  | .Ok _ => Std.Result.ok false
  | .Err e => test.call_once f e

/-- [core::result::{core::result::Result<T, E>}::is_err]:
    Source: '/rustc/library/core/src/result.rs', lines 647:4-647:38
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_err]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
def core.result.Result.is_err
  {T : Type _} {E : Type _} : core.result.Result T E → Result Bool :=
  fun r => Std.Result.ok (match r with | .Err _ => true | .Ok _ => false)

/-- [core::result::{core::result::Result<T, E>}::Std.Result.ok]:
    Source: '/rustc/library/core/src/result.rs', lines 709:4-712:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::Std.Result.ok]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::Std.Result.ok"]
def core.result.Result.ok
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T) :=
  fun r => Std.Result.ok (match r with | .Ok x => some x | .Err _ => none)

/-- [core::result::{core::result::Result<T, E>}::as_ref]:
    Source: '/rustc/library/core/src/result.rs', lines 769:4-769:48
    Name pattern: [core::result::{core::result::Result<@T, @E>}::as_ref]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::as_ref"]
def core.result.Result.as_ref
  {T : Type _} {E : Type _} :
  core.result.Result T E → Result (core.result.Result T E) :=
  fun r => Std.Result.ok r

/-- [core::result::{core::result::Result<T, E>}::map]:
    Source: '/rustc/library/core/src/result.rs', lines 832:4-834:53
    Name pattern: [core::result::{core::result::Result<@T, @E>}::map]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::map"]
def core.result.Result.map
  {T : Type _} {E : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTUInst : core.ops.function.FnOnce F T U) :
  core.result.Result T E → F → Result (core.result.Result U E) :=
  fun r f => match r with
  | .Err e => Std.Result.ok (.Err e)
  | .Ok x => do
    let y ← opsfunctionFnOnceFTupleTUInst.call_once f x
    Std.Result.ok (.Ok y)

/-- [core::result::{core::result::Result<T, E>}::unwrap_or_default]:
    Source: '/rustc/library/core/src/result.rs', lines 1264:4-1267:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::unwrap_or_default]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
def core.result.Result.unwrap_or_default
  {T : Type _} {E : Type _} (defaultDefaultInst : core.default.Default T) :
  core.result.Result T E → Result T :=
  fun r => match r with
  | .Ok x => Std.Result.ok x
  | .Err _ => defaultDefaultInst.default

/-- [core::slice::{[T]}::first]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 157:4-157:43
    Name pattern: [core::slice::{[@T]}::first]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} : Slice T → Result (Option T) :=
  fun s => Std.Result.ok s.val.head?

/-- [core::slice::{[T]}::last]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 283:4-283:42
    Name pattern: [core::slice::{[@T]}::last]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::last"]
def core.slice.Slice.last {T : Type _} : Slice T → Result (Option T) :=
  fun s => Std.Result.ok s.val.getLast?

/-- [core::str::{str}::len]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 155:4-155:36
    Name pattern: [core::str::{str}::len]
    Visibility: public -/
@[rust_fun "core::str::{str}::len"]
def core.str.Str.len : Str → Result Std.Usize :=
  fun s => Std.Result.ok s.len

/-- [core::str::{str}::is_empty]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 175:4-175:40
    Name pattern: [core::str::{str}::is_empty]
    Visibility: public -/
@[rust_fun "core::str::{str}::is_empty"]
def core.str.Str.is_empty : Str → Result Bool :=
  fun s => Std.Result.ok s.val.isEmpty

/-- [core::str::{str}::as_bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 514:4-514:41
    Name pattern: [core::str::{str}::as_bytes]
    Visibility: public -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes : Str → Result (Slice Std.U8) :=
  fun s => Std.Result.ok s

/-- [core::str::{str}::bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 1159:4-1159:36
    Name pattern: [core::str::{str}::bytes]
    Visibility: public -/
@[rust_fun "core::str::{str}::bytes"]
def core.str.Str.bytes : Str → Result core.str.iter.Bytes :=
  fun s => Std.Result.ok ⟨⟨s, 0⟩⟩

/-- [core::str::{str}::parse]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 2781:4-2781:56
    Name pattern: [core::str::{str}::parse]
    Visibility: public -/
@[rust_fun "core::str::{str}::parse"]
def core.str.Str.parse
  {F : Type _} {Clause0_Err : Type _} (traitsFromStrInst :
  core.str.traits.FromStr F Clause0_Err) :
  Str → Result (core.result.Result F Clause0_Err) :=
  traitsFromStrInst.from_str

/-- [core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 29:4-29:37
    Name pattern: [core::str::traits::{core::cmp::PartialEq<str, str>}::eq]
    Visibility: public -/
@[rust_fun "core::str::traits::{core::cmp::PartialEq<str, str>}::eq"]
def Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool :=
  fun x y => Std.Result.ok (decide (x = y))

/-- [core::str::traits::{impl core::ops::index::Index<I, Clause0_Output> for str}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 62:4-62:43
    Name pattern: [core::str::traits::{core::ops::index::Index<str, @I, @Clause0_Output>}::index]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::ops::index::Index<str, @I, @Clause0_Output>}::index"]
def Str.Insts.CoreOpsIndexIndex.index
  {I : Type _} {Clause0_Output : Type _}
  (sliceindexSliceIndexIStrClause0_OutputInst : core.slice.index.SliceIndex I
  Str Clause0_Output) :
  Str → I → Result Clause0_Output :=
  fun s i => sliceindexSliceIndexIStrClause0_OutputInst.index i s

/-- [alloc::boxed::{impl core::cmp::PartialEq<alloc::boxed::Box<T>> for alloc::boxed::Box<T>}::ne]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2185:4-2185:38
    Name pattern: [alloc::boxed::{core::cmp::PartialEq<Box<@T>, Box<@T>>}::ne]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::cmp::PartialEq<Box<@T>, Box<@T>>}::ne"]
def Box.Insts.CoreCmpPartialEqBox.ne
  {T : Type _} (_ : Type _) (corecmpPartialEqInst : core.cmp.PartialEq T T) :
  T → T → Result Bool :=
  corecmpPartialEqInst.ne

/-- [alloc::boxed::{impl core::borrow::Borrow<T> for alloc::boxed::Box<T>}::borrow]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2415:4-2415:26
    Name pattern: [alloc::boxed::{core::borrow::Borrow<Box<@T>, @T>}::borrow]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::borrow::Borrow<Box<@T>, @T>}::borrow"]
def Box.Insts.CoreBorrowBorrow.borrow
  {T : Type _} (_ : Type _) : T → Result T :=
  fun x => Std.Result.ok x

/-- [alloc::borrow::{impl core::ops::deref::Deref<B> for alloc::borrow::Cow<'_0, B, Clause0_Owned>}::deref]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 349:4-349:25
    Name pattern: [alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref"]
def alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
  {B : Type _} {Clause0_Owned : Type _} (ToOwnedInst : alloc.borrow.ToOwned B
  Clause0_Owned) :
  alloc.borrow.Cow B Clause0_Owned → Result B :=
  fun c => match c with
  | .Borrowed x => Std.Result.ok x
  | .Owned x => ToOwnedInst.coreborrowBorrowInst.borrow x

/-- [alloc::borrow::{impl core::cmp::PartialEq<alloc::borrow::Cow<'b, C, Clause2_Owned>> for alloc::borrow::Cow<'a, B, Clause1_Owned>}::eq]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 391:4-391:44
    Name pattern: [alloc::borrow::{core::cmp::PartialEq<alloc::borrow::Cow<'a, @B, @Clause1_Owned>, alloc::borrow::Cow<'b, @C, @Clause2_Owned>>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::cmp::PartialEq<alloc::borrow::Cow<'a, @B, @Clause1_Owned>, alloc::borrow::Cow<'b, @C, @Clause2_Owned>>}::eq"]
def alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq
  {B : Type _} {C : Type _} {Clause1_Owned : Type _} {Clause2_Owned : Type _}
  (corecmpPartialEqInst : core.cmp.PartialEq B C) (ToOwnedInst :
  alloc.borrow.ToOwned B Clause1_Owned) (ToOwnedInst1 : alloc.borrow.ToOwned C
  Clause2_Owned) :
  alloc.borrow.Cow B Clause1_Owned → alloc.borrow.Cow C Clause2_Owned → Result
    Bool :=
  fun x y => do
  let x ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst x
  let y ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst1 y
  corecmpPartialEqInst.eq x y

/-- [alloc::sync::{impl core::convert::From<&'_0 str> for alloc::sync::Arc<str>}::from]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4133:4-4133:32
    Name pattern: [alloc::sync::{core::convert::From<alloc::sync::Arc<str>, &'0 str>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::sync::{core::convert::From<alloc::sync::Arc<str>, &'0 str>}::from"]
def alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from
  : Str → Result (alloc.sync.Arc Str) :=
  fun x => Std.Result.ok x

/-- [alloc::sync::{impl core::convert::AsRef<T> for alloc::sync::Arc<T>}::{impl core::ops::function::FnOnce<(&'_0 alloc::sync::Arc<T>,), &'_0 T> for for<'_0_1> alloc::sync::{impl core::convert::AsRef<T> for alloc::sync::Arc<T>}::as_ref<'_0_1, T, A>}::call_once]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4383:4-4383:26
    Name pattern: [alloc::sync::{core::convert::AsRef<alloc::sync::Arc<@T>, @T>}::{core::ops::function::FnOnce<@, (&'0 alloc::sync::Arc<@T>), &'0 @T>}::call_once]
    Visibility: public -/
@[rust_fun
  "alloc::sync::{core::convert::AsRef<alloc::sync::Arc<@T>, @T>}::{core::ops::function::FnOnce<@, (&'0 alloc::sync::Arc<@T>), &'0 @T>}::call_once"]
def
  alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once
  {T : Type _} (_ : Type _) : Unit → alloc.sync.Arc T → Result T :=
  fun _ x => Std.Result.ok x

/-- [alloc::sync::{alloc::sync::Arc<T>}::make_mut]: `Arc T` is `T`, so the mutable reference is the
value itself and writing it back replaces the shared value.
    Source: '/rustc/library/alloc/src/sync.rs', lines 2646:4-2646:46
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::make_mut]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::make_mut"]
def alloc.sync.Arc.make_mut
  {T : Type _} {A : Type _} (_ :
  core.clone.CloneToUninit T) (_ :
  core.alloc.AllocatorClone A) :
  alloc.sync.Arc T → Result (T × (T → alloc.sync.Arc T)) :=
  fun x => Std.Result.ok (x, fun y => y)

/-- [alloc::sync::{impl core::fmt::Display for alloc::sync::Arc<T>}::fmt]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 3884:4-3884:60
    Name pattern: [alloc::sync::{core::fmt::Display<alloc::sync::Arc<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::sync::{core::fmt::Display<alloc::sync::Arc<@T>>}::fmt"]
def alloc.sync.Arc.Insts.CoreFmtDisplay.fmt
  {T : Type _} (_ : Type _) (corefmtDisplayInst : core.fmt.Display T) :
  alloc.sync.Arc T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter) :=
  corefmtDisplayInst.fmt

/-- [alloc::sync::{impl core::fmt::Debug for alloc::sync::Arc<T>}::fmt]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 3891:4-3891:60
    Name pattern: [alloc::sync::{core::fmt::Debug<alloc::sync::Arc<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::sync::{core::fmt::Debug<alloc::sync::Arc<@T>>}::fmt"]
def alloc.sync.Arc.Insts.CoreFmtDebug.fmt
  {T : Type _} (_ : Type _) (corefmtDebugInst : core.fmt.Debug T) :
  alloc.sync.Arc T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter) :=
  corefmtDebugInst.fmt

/-- [core::fmt::{impl core::fmt::Display for &'_0 T}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2872:12-2872:58; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 2882:0-2882:83
    Name pattern: [core::fmt::{core::fmt::Display<&'0 @T>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Display<&'0 @T>}::fmt"]
def Shared0T.Insts.CoreFmtDisplay.fmt
  {T : Type _} (DisplayInst : core.fmt.Display T) :
  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter) :=
  DisplayInst.fmt

/-- [alloc::sync::{impl core::hash::Hash for alloc::sync::Arc<T>}::hash]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4033:4-4033:44
    Name pattern: [alloc::sync::{core::hash::Hash<alloc::sync::Arc<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::sync::{core::hash::Hash<alloc::sync::Arc<@T>>}::hash"]
def alloc.sync.Arc.Insts.CoreHashHash.hash
  {T : Type _} (_ : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  alloc.sync.Arc T → H → Result H :=
  corehashHashInst.hash corehashHasherInst

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool :=
  fun x y => do
  let equal0 ← cmpPartialEqInst.eq x.1 y.1
  if equal0 then cmpPartialEqInst1.eq x.2 y.2
  else Std.Result.ok false

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne"]
def Pair.Insts.CoreCmpPartialEqPair.ne
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool :=
  fun x y => do
  let different0 ← cmpPartialEqInst.ne x.1 y.1
  if different0 then Std.Result.ok true
  else cmpPartialEqInst1.ne x.2 y.2

/-- [core::tuple::{impl core::cmp::PartialEq<(V, U, T)> for (V, U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::eq]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::eq"]
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq
  V V) (cmpPartialEqInst1 : core.cmp.PartialEq U U) (cmpPartialEqInst2 :
  core.cmp.PartialEq T T) :
  (V × U × T) → (V × U × T) → Result Bool :=
  fun x y => do
  let equal0 ← cmpPartialEqInst.eq x.1 y.1
  if equal0 then do
    let equal1 ← cmpPartialEqInst1.eq x.2.1 y.2.1
    if equal1 then cmpPartialEqInst2.eq x.2.2 y.2.2
    else Std.Result.ok false
  else Std.Result.ok false

/-- [core::tuple::{impl core::cmp::PartialEq<(V, U, T)> for (V, U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::ne]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::ne"]
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne
  {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq
  V V) (cmpPartialEqInst1 : core.cmp.PartialEq U U) (cmpPartialEqInst2 :
  core.cmp.PartialEq T T) :
  (V × U × T) → (V × U × T) → Result Bool :=
  fun x y => do
  let different0 ← cmpPartialEqInst.ne x.1 y.1
  if different0 then Std.Result.ok true
  else do
    let different1 ← cmpPartialEqInst1.ne x.2.1 y.2.1
    if different1 then Std.Result.ok true
    else cmpPartialEqInst2.ne x.2.2 y.2.2

/-- [core::tuple::{impl core::cmp::PartialEq<(W, V, U, T)> for (W, V, U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::eq]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::eq"]
def TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst :
  core.cmp.PartialEq W W) (cmpPartialEqInst1 : core.cmp.PartialEq V V)
  (cmpPartialEqInst2 : core.cmp.PartialEq U U) (cmpPartialEqInst3 :
  core.cmp.PartialEq T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool :=
  fun x y => do
  let equal0 ← cmpPartialEqInst.eq x.1 y.1
  if equal0 then do
    let equal1 ← cmpPartialEqInst1.eq x.2.1 y.2.1
    if equal1 then do
      let equal2 ← cmpPartialEqInst2.eq x.2.2.1 y.2.2.1
      if equal2 then cmpPartialEqInst3.eq x.2.2.2 y.2.2.2
      else Std.Result.ok false
    else Std.Result.ok false
  else Std.Result.ok false

/-- [core::tuple::{impl core::cmp::PartialEq<(W, V, U, T)> for (W, V, U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ne]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ne"]
def TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.ne
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst :
  core.cmp.PartialEq W W) (cmpPartialEqInst1 : core.cmp.PartialEq V V)
  (cmpPartialEqInst2 : core.cmp.PartialEq U U) (cmpPartialEqInst3 :
  core.cmp.PartialEq T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool :=
  fun x y => do
  let different0 ← cmpPartialEqInst.ne x.1 y.1
  if different0 then Std.Result.ok true
  else do
    let different1 ← cmpPartialEqInst1.ne x.2.1 y.2.1
    if different1 then Std.Result.ok true
    else do
      let different2 ← cmpPartialEqInst2.ne x.2.2.1 y.2.2.1
      if different2 then Std.Result.ok true
      else cmpPartialEqInst3.ne x.2.2.2 y.2.2.2

/-- [core::tuple::{impl core::cmp::PartialEq<(X, W, V, U, T)> for (X, W, V, U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::eq]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::eq"]
def TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.eq
  {X : Type _} {W : Type _} {V : Type _} {U : Type _} {T : Type _}
  (cmpPartialEqInst : core.cmp.PartialEq X X) (cmpPartialEqInst1 :
  core.cmp.PartialEq W W) (cmpPartialEqInst2 : core.cmp.PartialEq V V)
  (cmpPartialEqInst3 : core.cmp.PartialEq U U) (cmpPartialEqInst4 :
  core.cmp.PartialEq T T) :
  (X × W × V × U × T) → (X × W × V × U × T) → Result Bool :=
  fun x y => do
  let equal0 ← cmpPartialEqInst.eq x.1 y.1
  if equal0 then do
    let equal1 ← cmpPartialEqInst1.eq x.2.1 y.2.1
    if equal1 then do
      let equal2 ← cmpPartialEqInst2.eq x.2.2.1 y.2.2.1
      if equal2 then do
        let equal3 ← cmpPartialEqInst3.eq x.2.2.2.1 y.2.2.2.1
        if equal3 then cmpPartialEqInst4.eq x.2.2.2.2 y.2.2.2.2
        else Std.Result.ok false
      else Std.Result.ok false
    else Std.Result.ok false
  else Std.Result.ok false

/-- [core::tuple::{impl core::cmp::PartialEq<(X, W, V, U, T)> for (X, W, V, U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::ne]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::ne"]
def TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne
  {X : Type _} {W : Type _} {V : Type _} {U : Type _} {T : Type _}
  (cmpPartialEqInst : core.cmp.PartialEq X X) (cmpPartialEqInst1 :
  core.cmp.PartialEq W W) (cmpPartialEqInst2 : core.cmp.PartialEq V V)
  (cmpPartialEqInst3 : core.cmp.PartialEq U U) (cmpPartialEqInst4 :
  core.cmp.PartialEq T T) :
  (X × W × V × U × T) → (X × W × V × U × T) → Result Bool :=
  fun x y => do
  let different0 ← cmpPartialEqInst.ne x.1 y.1
  if different0 then Std.Result.ok true
  else do
    let different1 ← cmpPartialEqInst1.ne x.2.1 y.2.1
    if different1 then Std.Result.ok true
    else do
      let different2 ← cmpPartialEqInst2.ne x.2.2.1 y.2.2.1
      if different2 then Std.Result.ok true
      else do
        let different3 ← cmpPartialEqInst3.ne x.2.2.2.1 y.2.2.2.1
        if different3 then Std.Result.ok true
        else cmpPartialEqInst4.ne x.2.2.2.2 y.2.2.2.2

/-- [core::tuple::{impl core::default::Default for (U, T)}::default]:
    Source: '/rustc/library/core/src/tuple.rs', lines 126:16-126:41; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::default::Default<(@U, @T)>}::default]
    Visibility: public -/
@[rust_fun "core::tuple::{core::default::Default<(@U, @T)>}::default"]
def Pair.Insts.CoreDefaultDefault.default
  {U : Type _} {T : Type _} (defaultDefaultInst : core.default.Default U)
  (defaultDefaultInst1 : core.default.Default T) :
  Result (U × T) :=
  do
  let x0 ← defaultDefaultInst.default
  let x1 ← defaultDefaultInst1.default
  Std.Result.ok (x0, x1)

/-- [core::tuple::{impl core::default::Default for (V, U, T)}::default]:
    Source: '/rustc/library/core/src/tuple.rs', lines 126:16-126:41; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::default::Default<(@V, @U, @T)>}::default]
    Visibility: public -/
@[rust_fun "core::tuple::{core::default::Default<(@V, @U, @T)>}::default"]
def TupleVUT.Insts.CoreDefaultDefault.default
  {V : Type _} {U : Type _} {T : Type _} (defaultDefaultInst :
  core.default.Default V) (defaultDefaultInst1 : core.default.Default U)
  (defaultDefaultInst2 : core.default.Default T) :
  Result (V × U × T) :=
  do
  let x0 ← defaultDefaultInst.default
  let x1 ← defaultDefaultInst1.default
  let x2 ← defaultDefaultInst2.default
  Std.Result.ok (x0, x1, x2)

/-- [alloc::vec::{alloc::vec::Vec<T>}::truncate]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1816:4-1816:42
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::truncate]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::truncate"]
def alloc.vec.Vec.truncate
  {T : Type _} (_ : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T) :=
  fun v n => Std.Result.ok (.from (v.val.take n.val) (by have := v.property; simp))

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_slice]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1856:4-1856:40
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::as_slice]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_slice"]
def alloc.vec.Vec.as_slice
  {T : Type _} (_ : Type _) : alloc.vec.Vec T → Result (Slice T) :=
  fun v => Std.Result.ok v.slice

@[rust_fun "alloc::slice::{core::borrow::Borrow<alloc::vec::Vec<@T>, [@T]>}::borrow"]
def alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow
    {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T) :=
  alloc.vec.Vec.as_slice A

/-- Keep the first element in each run. Rust compares the next element with the last one retained. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::dedup"]
def alloc.vec.Vec.dedup {T : Type _} (_ : Type _) (cmp : core.cmp.PartialEq T T)
    (v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  let step (kept : List T) (x : T) : Result (List T) :=
    match kept with
    | [] => ok [x]
    | y :: _ => do
      let same ← cmp.eq x y
      if same then ok kept else ok (x :: kept)
  v.val.foldlM step [] >>= fun rev =>
  if h : rev.length ≤ Usize.max then
    ok (.from rev.reverse (by simpa using h))
  else fail .panic

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_mut_slice]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1892:4-1892:52
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::as_mut_slice]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_mut_slice"]
def alloc.vec.Vec.as_mut_slice
  {T : Type _} (_ : Type _) :
  alloc.vec.Vec T → Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  fun v => Std.Result.ok (v.slice, fun s => ⟨s⟩)

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2901:4-2901:38
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::pop]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop
  {T : Type _} (_ : Type _) :
  alloc.vec.Vec T → Result ((Option T) × (alloc.vec.Vec T)) :=
  fun v => Std.Result.ok (v.val.getLast?, .from (v.val.take (v.val.length - 1)) (by have := v.property; simp; omega))

/-- [alloc::vec::{alloc::vec::Vec<T>}::append]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2979:4-2979:46
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::append]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::append"]
def alloc.vec.Vec.append
  {T : Type _} (_ : Type _) :
  alloc.vec.Vec T → alloc.vec.Vec T → Result ((alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) :=
  fun v w =>
  if h : v.val.length + w.val.length ≤ Usize.max then
    Std.Result.ok (.from (v.val ++ w.val) (by simpa using h), .new T)
  else fail .panic

/-- [alloc::vec::{alloc::vec::Vec<T>}::clear]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3103:4-3103:27
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::clear]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]
def alloc.vec.Vec.clear
  {T : Type _} (_ : Type _) : alloc.vec.Vec T → Result (alloc.vec.Vec T) :=
  fun _ => Std.Result.ok (.new T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::is_empty]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3160:4-3160:40
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::is_empty]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::is_empty"]
def alloc.vec.Vec.is_empty
  {T : Type _} (_ : Type _) : alloc.vec.Vec T → Result Bool :=
  fun v => Std.Result.ok v.val.isEmpty

/-- [alloc::vec::{alloc::vec::Vec<T>}::split_off]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3193:4-3195:17
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::split_off]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::split_off"]
def alloc.vec.Vec.split_off
  {T : Type _} {A : Type _} (_ : core.clone.Clone A) :
  alloc.vec.Vec T → Std.Usize → Result ((alloc.vec.Vec T) × (alloc.vec.Vec T)) :=
  fun v n =>
  if n.val ≤ v.val.length then
    Std.Result.ok (.from (v.val.drop n.val) (by have := v.property; simp; omega),
      .from (v.val.take n.val) (by have := v.property; simp))
  else fail .panic

/-- [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4417:4-4417:26
    Name pattern: [alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default
  (T : Type _) : Result (alloc.vec.Vec T) :=
  Std.Result.ok (.new T)

/-- [alloc::vec::partial_eq::{impl core::cmp::PartialEq<&'_0 [U]> for alloc::vec::Vec<T>}::ne]:
    Source: '/rustc/library/alloc/src/vec/partial_eq.rs', lines 17:12-17:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/vec/partial_eq.rs', lines 23:0-23:171
    Name pattern: [alloc::vec::partial_eq::{core::cmp::PartialEq<alloc::vec::Vec<@T>, &'0 [@U]>}::ne]
    Visibility: public -/
@[rust_fun
  "alloc::vec::partial_eq::{core::cmp::PartialEq<alloc::vec::Vec<@T>, &'0 [@U]>}::ne"]
def alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne
  {T : Type _} {U : Type _} (_ : Type _) (corecmpPartialEqInst :
  core.cmp.PartialEq T U) :
  alloc.vec.Vec T → Slice U → Result Bool :=
  fun v s => do
  let equal ← StdModel.sliceEq corecmpPartialEqInst v.slice s
  Std.Result.ok (!equal)

/-- [alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4088:4-4088:40
    Name pattern: [alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  {T : Type _} (_ : Type _) : alloc.vec.Vec T → Result (core.slice.iter.Iter T) :=
  fun v => core.slice.Slice.iter v.slice

/-- [alloc::vec::{impl core::iter::traits::collect::IntoIterator::<&_ mut _, &_ mut _, core::slice::iter::IterMut<_, _>><'a, 'a, 'a, T, T> for alloc::vec::Vec<T>}::into_iter]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4098:4-4098:40
    Name pattern: [alloc::vec::{core::iter::traits::collect::IntoIterator<&'a mut alloc::vec::Vec<@T>, &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a mut alloc::vec::Vec<@T>, &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"]
def MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  {T : Type _} (_ : Type _) :
  alloc.vec.Vec T → Result ((core.slice.iter.IterMut T) ×
    (core.slice.iter.IterMut T → alloc.vec.Vec T)) :=
  fun v => do
  let (it, back) ← core.slice.Slice.iter_mut v.slice
  Std.Result.ok (it, fun it => ⟨back it⟩)

/-- [core::iter::traits::iterator::Iterator::sum]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 3689:4-3692:35
    Name pattern: [core::iter::traits::iterator::Iterator::sum]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::sum"]
def core.iter.traits.iterator.Iterator.sum.default
  {Self : Type _} {S : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item) (accumSumInst :
  core.iter.traits.accum.Sum S Clause0_Item) :
  Self → Result S :=
  accumSumInst.sum IteratorInst

/-- [core::iter::traits::iterator::Iterator::position]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 3146:4-3149:37
    Name pattern: [core::iter::traits::iterator::Iterator::position]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::position"]
def core.iter.traits.iterator.Iterator.position.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) :
  Self → P → Result ((Option Std.Usize) × Self) :=
  StdModel.position IteratorInst opsfunctionFnMutPTupleClause0_ItemBoolInst

/-- [core::iter::traits::iterator::Iterator::find]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2971:4-2974:38
    Name pattern: [core::iter::traits::iterator::Iterator::find]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::find"]
def core.iter.traits.iterator.Iterator.find.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause0_Item Bool) :
  Self → P → Result ((Option Clause0_Item) × Self) :=
  StdModel.find IteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst

/-- [core::iter::traits::iterator::Iterator::any]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2897:4-2900:37
    Name pattern: [core::iter::traits::iterator::Iterator::any]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::any"]
def core.iter.traits.iterator.Iterator.any.default
  {Self : Type _} {F : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  Self → F → Result (Bool × Self) :=
  StdModel.any IteratorInst opsfunctionFnMutFTupleClause0_ItemBoolInst

/-- [core::iter::traits::iterator::Iterator::all]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2840:4-2843:64
    Name pattern: [core::iter::traits::iterator::Iterator::all]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::all"]
def core.iter.traits.iterator.Iterator.all.default
  {Self : Type _} {F : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  Self → F → Result (Bool × Self) :=
  StdModel.all IteratorInst opsfunctionFnMutFTupleClause0_ItemBoolInst

/-- [core::iter::traits::iterator::Iterator::filter]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 966:4-969:38
    Name pattern: [core::iter::traits::iterator::Iterator::filter]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::filter"]
def core.iter.traits.iterator.Iterator.filter.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (_ :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (_ : core.ops.function.FnMut P
  Clause0_Item Bool) :
  Self → P → Result (core.iter.adapters.filter.Filter Self P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [core::iter::traits::iterator::Iterator::map]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 845:4-848:34
    Name pattern: [core::iter::traits::iterator::Iterator::map]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::map"]
def core.iter.traits.iterator.Iterator.map.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (_ : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (_ : core.ops.function.FnMut F
  Clause0_Item B) :
  Self → F → Result (core.iter.adapters.map.Map Self F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [core::iter::traits::iterator::Iterator::chain]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 524:4-527:51
    Name pattern: [core::iter::traits::iterator::Iterator::chain]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::chain"]
def core.iter.traits.iterator.Iterator.chain.default
  {Self : Type _} {U : Type _} {Clause0_Item : Type _} {Clause1_IntoIter :
  Type _} (_ : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (collectIntoIteratorInst : core.iter.traits.collect.IntoIterator U
  Clause0_Item Clause1_IntoIter) :
  Self → U → Result (core.iter.adapters.chain.Chain Self Clause1_IntoIter) :=
  fun self other => do
  let other ← collectIntoIteratorInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::next]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 245:4-245:44
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next]
    Visibility: public -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} :
  core.array.iter.IntoIter T N → Result ((Option T) × (core.array.iter.IntoIter
    T N)) :=
  (StdModel.arrayIterator T N).next

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::chain]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::chain] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::chain"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.chain
  {T : Type _} {U : Type _} {Clause0_IntoIter : Type _} {N : Std.Usize}
  (itertraitscollectIntoIteratorInst : core.iter.traits.collect.IntoIterator U
  T Clause0_IntoIter) :
  core.array.iter.IntoIter T N → U → Result (core.iter.adapters.chain.Chain
    (core.array.iter.IntoIter T N) Clause0_IntoIter) :=
  fun self other => do
  let other ← itertraitscollectIntoIteratorInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::map]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::map] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::map"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.map
  {T : Type _} {B : Type _} {F : Type _} {N : Std.Usize}
  (_ : core.ops.function.FnMut F T B) :
  core.array.iter.IntoIter T N → F → Result (core.iter.adapters.map.Map
    (core.array.iter.IntoIter T N) F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::filter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::filter] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::filter"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.filter
  {T : Type _} {P : Type _} {N : Std.Usize}
  (_ : core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result (core.iter.adapters.filter.Filter
    (core.array.iter.IntoIter T N) P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::all]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::all] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::all"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
  {T : Type _} {F : Type _} {N : Std.Usize} (opsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.array.iter.IntoIter T N → F → Result (Bool × (core.array.iter.IntoIter T
    N)) :=
  StdModel.all (StdModel.arrayIterator T N) opsfunctionFnMutFTupleTBoolInst

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::any]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::any] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::any"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.any
  {T : Type _} {F : Type _} {N : Std.Usize} (opsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.array.iter.IntoIter T N → F → Result (Bool × (core.array.iter.IntoIter T
    N)) :=
  StdModel.any (StdModel.arrayIterator T N) opsfunctionFnMutFTupleTBoolInst

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::find]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::find] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::find"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.find
  {T : Type _} {P : Type _} {N : Std.Usize}
  (opsfunctionFnMutPTupleShared0TBoolInst : core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result ((Option T) ×
    (core.array.iter.IntoIter T N)) :=
  StdModel.find (StdModel.arrayIterator T N) opsfunctionFnMutPTupleShared0TBoolInst

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::position]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::position] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::position"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.position
  {T : Type _} {P : Type _} {N : Std.Usize} (opsfunctionFnMutPTupleTBoolInst :
  core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result ((Option Std.Usize) ×
    (core.array.iter.IntoIter T N)) :=
  StdModel.position (StdModel.arrayIterator T N) opsfunctionFnMutPTupleTBoolInst

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::sum]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::sum] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::sum"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum
  {T : Type _} {S : Type _} {N : Std.Usize} (itertraitsaccumSumInst :
  core.iter.traits.accum.Sum S T) :
  core.array.iter.IntoIter T N → Result S :=
  itertraitsaccumSumInst.sum (StdModel.arrayIterator T N)

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::all]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 304:12-307:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T)) :=
  StdModel.all (core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutFTupleSharedATBoolInst

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 338:12-341:46; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::find]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::find"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
  {T : Type _} {P : Type _} (opsfunctionFnMutPTupleSharedASharedATBoolInst :
  core.ops.function.FnMut P T Bool) :
  core.slice.iter.Iter T → P → Result ((Option T) × (core.slice.iter.Iter T)) :=
  StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutPTupleSharedASharedATBoolInst

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 321:12-324:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T)) :=
  StdModel.any (core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutFTupleSharedATBoolInst

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::position]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 372:12-374:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::position]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::position"]
def
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  {T : Type _} {P : Type _} (opsfunctionFnMutPTupleSharedATBoolInst :
  core.ops.function.FnMut P T Bool) :
  core.slice.iter.Iter T → P → Result ((Option Std.Usize) ×
    (core.slice.iter.Iter T)) :=
  StdModel.position (core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutPTupleSharedATBoolInst

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 165:4-167:38
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::find]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::find"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.find
  {A : Type _} {B : Type _} {P : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result ((Option Clause0_Item) ×
    (core.iter.adapters.chain.Chain A B)) :=
  StdModel.find (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::next]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 81:4-81:41
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
  {A : Type _} {B : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result ((Option Clause0_Item) ×
    (core.iter.adapters.chain.Chain A B)) :=
  (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1).next

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::chain] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::chain"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.chain'
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {U : Type _}
  {Clause0_IntoIter : Type _} (_ :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (_ : core.iter.traits.iterator.Iterator B
  Clause0_Item) (traitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.chain.Chain A B → U → Result
    (core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain A B)
    Clause0_IntoIter) :=
  fun self other => do
  let other ← traitscollectIntoIteratorInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::map] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::map"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.map
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {B1 : Type _} {F : Type _}
  (_ : core.iter.traits.iterator.Iterator A
  Clause0_Item) (_ :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (_ : core.ops.function.FnMut F
  Clause0_Item B1) :
  core.iter.adapters.chain.Chain A B → F → Result (core.iter.adapters.map.Map
    (core.iter.adapters.chain.Chain A B) F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::filter] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::filter"]
def
  core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.filter
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {P : Type _}
  (_ : core.iter.traits.iterator.Iterator A
  Clause0_Item) (_ :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (_ : core.ops.function.FnMut P
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result
    (core.iter.adapters.filter.Filter (core.iter.adapters.chain.Chain A B) P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::all] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::all"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.all
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → F → Result (Bool ×
    (core.iter.adapters.chain.Chain A B)) :=
  StdModel.all (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTupleClause0_ItemBoolInst

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::any] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::any"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.any
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → F → Result (Bool ×
    (core.iter.adapters.chain.Chain A B)) :=
  StdModel.any (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTupleClause0_ItemBoolInst

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::position] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::position"]
def
  core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.position
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result ((Option Std.Usize) ×
    (core.iter.adapters.chain.Chain A B)) :=
  StdModel.position (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTupleClause0_ItemBoolInst

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::sum] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::sum"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.sum
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item) (traitsaccumSumInst :
  core.iter.traits.accum.Sum S Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result S :=
  traitsaccumSumInst.sum (StdModel.chainIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::next]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 97:4-97:41
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::next]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::next"]
def
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
  {I : Type _} {P : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → Result ((Option Clause0_Item) ×
    (core.iter.adapters.filter.Filter I P)) :=
  (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst).next

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::chain] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::chain"]
def
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.chain
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {U : Type _}
  {Clause0_IntoIter : Type _} (_ :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut P
  Clause0_Item Bool) (traitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.filter.Filter I P → U → Result
    (core.iter.adapters.chain.Chain (core.iter.adapters.filter.Filter I P)
    Clause0_IntoIter) :=
  fun self other => do
  let other ← traitscollectIntoIteratorInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::map] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::map"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.map
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {B : Type _} {F : Type _}
  (_ : core.iter.traits.iterator.Iterator I
  Clause0_Item) (_ :
  core.ops.function.FnMut P Clause0_Item Bool)
  (_ : core.ops.function.FnMut F
  Clause0_Item B) :
  core.iter.adapters.filter.Filter I P → F → Result (core.iter.adapters.map.Map
    (core.iter.adapters.filter.Filter I P) F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::filter] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::filter"]
def
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.filter'
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (_ : core.iter.traits.iterator.Iterator I
  Clause0_Item) (_ :
  core.ops.function.FnMut P Clause0_Item Bool)
  (_ : core.ops.function.FnMut
  P1 Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result
    (core.iter.adapters.filter.Filter (core.iter.adapters.filter.Filter I P)
    P1) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::all] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::all"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.all
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → F → Result (Bool ×
    (core.iter.adapters.filter.Filter I P)) :=
  StdModel.all (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutFTupleClause0_ItemBoolInst

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::any] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::any"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.any
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → F → Result (Bool ×
    (core.iter.adapters.filter.Filter I P)) :=
  StdModel.any (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutFTupleClause0_ItemBoolInst

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::find] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::find"]
def
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.find
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 : core.ops.function.FnMut
  P1 Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result ((Option Clause0_Item) ×
    (core.iter.adapters.filter.Filter I P)) :=
  StdModel.find (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::position] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::position"]
def
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.position
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P1
  Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result ((Option Std.Usize) ×
    (core.iter.adapters.filter.Filter I P)) :=
  StdModel.position (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst) opsfunctionFnMutPTupleClause0_ItemBoolInst

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::sum] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::sum"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.sum
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) (traitsaccumSumInst :
  core.iter.traits.accum.Sum S Clause0_Item) :
  core.iter.adapters.filter.Filter I P → Result S :=
  traitsaccumSumInst.sum (StdModel.filterIterator traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::next]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 106:4-106:35
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) :
  core.iter.adapters.map.Map I F → Result ((Option B) ×
    (core.iter.adapters.map.Map I F)) :=
  (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst).next

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::chain] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::chain"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.chain
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {U : Type _}
  {Clause0_IntoIter : Type _} (_ :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut F
  Clause0_Item B) (traitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U B Clause0_IntoIter) :
  core.iter.adapters.map.Map I F → U → Result (core.iter.adapters.chain.Chain
    (core.iter.adapters.map.Map I F) Clause0_IntoIter) :=
  fun self other => do
  let other ← traitscollectIntoIteratorInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::map] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::map"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.map'
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {B1 : Type _}
  {F1 : Type _} (_ :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (_ : core.ops.function.FnMut F
  Clause0_Item B) (_ : core.ops.function.FnMut F1 B
  B1) :
  core.iter.adapters.map.Map I F → F1 → Result (core.iter.adapters.map.Map
    (core.iter.adapters.map.Map I F) F1) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::filter] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::filter"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.filter
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (_ : core.iter.traits.iterator.Iterator I
  Clause0_Item) (_ :
  core.ops.function.FnMut F Clause0_Item B)
  (_ : core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result (core.iter.adapters.filter.Filter
    (core.iter.adapters.map.Map I F) P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::all] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::all"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.all
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {F1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutFTupleBBoolInst :
  core.ops.function.FnMut F1 B Bool) :
  core.iter.adapters.map.Map I F → F1 → Result (Bool ×
    (core.iter.adapters.map.Map I F)) :=
  StdModel.all (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutFTupleBBoolInst

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::any] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::any"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.any
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {F1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutFTupleBBoolInst :
  core.ops.function.FnMut F1 B Bool) :
  core.iter.adapters.map.Map I F → F1 → Result (Bool ×
    (core.iter.adapters.map.Map I F)) :=
  StdModel.any (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutFTupleBBoolInst

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::find] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::find"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B)
  (opsfunctionFnMutPTupleShared0BBoolInst : core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result ((Option B) ×
    (core.iter.adapters.map.Map I F)) :=
  StdModel.find (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutPTupleShared0BBoolInst

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::position] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::position"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.position
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutPTupleBBoolInst :
  core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result ((Option Std.Usize) ×
    (core.iter.adapters.map.Map I F)) :=
  StdModel.position (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst) opsfunctionFnMutPTupleBBoolInst

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::sum] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::sum"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.sum
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (traitsaccumSumInst :
  core.iter.traits.accum.Sum S B) :
  core.iter.adapters.map.Map I F → Result S :=
  traitsaccumSumInst.sum (StdModel.mapIterator traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst)

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::chain] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::chain"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.chain
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {U
  : Type _} {Clause0_IntoIter : Type _} (_ :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (_ : core.iter.traits.iterator.Iterator B
  Clause1_Item) (traitscollectIntoIteratorUPairClause0_IntoIterInst :
  core.iter.traits.collect.IntoIterator U (Clause0_Item × Clause1_Item)
  Clause0_IntoIter) :
  core.iter.adapters.zip.Zip A B → U → Result (core.iter.adapters.chain.Chain
    (core.iter.adapters.zip.Zip A B) Clause0_IntoIter) :=
  fun self other => do
  let other ← traitscollectIntoIteratorUPairClause0_IntoIterInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::map] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::map"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.map
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {B1
  : Type _} {F : Type _} (_ :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (_ : core.iter.traits.iterator.Iterator B
  Clause1_Item) (_ : core.ops.function.FnMut F
  (Clause0_Item × Clause1_Item) B1) :
  core.iter.adapters.zip.Zip A B → F → Result (core.iter.adapters.map.Map
    (core.iter.adapters.zip.Zip A B) F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::filter] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::filter"]
def
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.filter
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P
  : Type _} (_ : core.iter.traits.iterator.Iterator A
  Clause0_Item) (_ :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (_ : core.ops.function.FnMut P
  (Clause0_Item × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result (core.iter.adapters.filter.Filter
    (core.iter.adapters.zip.Zip A B) P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::all] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::all"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.all
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {F
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutFTuplePairBoolInst : core.ops.function.FnMut F (Clause0_Item
  × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → F → Result (Bool ×
    (core.iter.adapters.zip.Zip A B)) :=
  StdModel.all (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTuplePairBoolInst

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::any] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::any"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.any
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {F
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutFTuplePairBoolInst : core.ops.function.FnMut F (Clause0_Item
  × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → F → Result (Bool ×
    (core.iter.adapters.zip.Zip A B)) :=
  StdModel.any (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutFTuplePairBoolInst

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::find] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::find"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.find
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutPTupleShared0PairBoolInst : core.ops.function.FnMut P
  (Clause0_Item × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result ((Option (Clause0_Item ×
    Clause1_Item)) × (core.iter.adapters.zip.Zip A B)) :=
  StdModel.find (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTupleShared0PairBoolInst

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::position] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::position"]
def
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.position
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutPTuplePairBoolInst : core.ops.function.FnMut P (Clause0_Item
  × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result ((Option Std.Usize) ×
    (core.iter.adapters.zip.Zip A B)) :=
  StdModel.position (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1) opsfunctionFnMutPTuplePairBoolInst

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::sum] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::sum"]
def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.sum
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {S
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item) (traitsaccumSumSPairInst :
  core.iter.traits.accum.Sum S (Clause0_Item × Clause1_Item)) :
  core.iter.adapters.zip.Zip A B → Result S :=
  traitsaccumSumSPairInst.sum (StdModel.zipIterator traitsiteratorIteratorInst traitsiteratorIteratorInst1)

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::next]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 157:4-157:35
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::next]
    Visibility: public -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::next"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {A : Type _} :
  alloc.vec.drain.Drain T A → Result ((Option T) × (alloc.vec.drain.Drain T A)) :=
  (StdModel.drainIterator T A).next

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::chain]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::chain] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::chain"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.chain
  {T : Type _} {A : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U T Clause0_IntoIter) :
  alloc.vec.drain.Drain T A → U → Result (core.iter.adapters.chain.Chain
    (alloc.vec.drain.Drain T A) Clause0_IntoIter) :=
  fun self other => do
  let other ← coreitertraitscollectIntoIteratorInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::map]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::map] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::map"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.map
  {T : Type _} {A : Type _} {B : Type _} {F : Type _}
  (_ : core.ops.function.FnMut F T B) :
  alloc.vec.drain.Drain T A → F → Result (core.iter.adapters.map.Map
    (alloc.vec.drain.Drain T A) F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::filter]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::filter] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::filter"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.filter
  {T : Type _} {A : Type _} {P : Type _}
  (_ : core.ops.function.FnMut P T
  Bool) :
  alloc.vec.drain.Drain T A → P → Result (core.iter.adapters.filter.Filter
    (alloc.vec.drain.Drain T A) P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::all]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::all] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::all"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.all
  {T : Type _} {A : Type _} {F : Type _} (coreopsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  alloc.vec.drain.Drain T A → F → Result (Bool × (alloc.vec.drain.Drain T A)) :=
  StdModel.all (StdModel.drainIterator T A) coreopsfunctionFnMutFTupleTBoolInst

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::any]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::any] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::any"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.any
  {T : Type _} {A : Type _} {F : Type _} (coreopsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  alloc.vec.drain.Drain T A → F → Result (Bool × (alloc.vec.drain.Drain T A)) :=
  StdModel.any (StdModel.drainIterator T A) coreopsfunctionFnMutFTupleTBoolInst

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::find]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::find] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::find"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.find
  {T : Type _} {A : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleShared0TBoolInst : core.ops.function.FnMut P T
  Bool) :
  alloc.vec.drain.Drain T A → P → Result ((Option T) × (alloc.vec.drain.Drain T
    A)) :=
  StdModel.find (StdModel.drainIterator T A) coreopsfunctionFnMutPTupleShared0TBoolInst

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::position]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::position] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::position"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.position
  {T : Type _} {A : Type _} {P : Type _} (coreopsfunctionFnMutPTupleTBoolInst :
  core.ops.function.FnMut P T Bool) :
  alloc.vec.drain.Drain T A → P → Result ((Option Std.Usize) ×
    (alloc.vec.drain.Drain T A)) :=
  StdModel.position (StdModel.drainIterator T A) coreopsfunctionFnMutPTupleTBoolInst

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::sum]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::sum] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::sum"]
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.sum
  {T : Type _} {A : Type _} {S : Type _} (coreitertraitsaccumSumInst :
  core.iter.traits.accum.Sum S T) :
  alloc.vec.drain.Drain T A → Result S :=
  coreitertraitsaccumSumInst.sum (StdModel.drainIterator T A)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::chain]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.chain
  {U : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorUValueClause0_IntoIterInst :
  core.iter.traits.collect.IntoIterator U json.Value Clause0_IntoIter) :
  json.Elements → U → Result (core.iter.adapters.chain.Chain json.Elements
    Clause0_IntoIter) :=
  fun self other => do
  let other ← coreitertraitscollectIntoIteratorUValueClause0_IntoIterInst.into_iter other
  Std.Result.ok ⟨some self, other⟩

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::map]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.map
  {B : Type _} {F : Type _} (_ :
  core.ops.function.FnMut F json.Value B) :
  json.Elements → F → Result (core.iter.adapters.map.Map json.Elements F) :=
  fun self f => Std.Result.ok ⟨self, f⟩

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::filter]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.filter
  {P : Type _} (_ :
  core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result (core.iter.adapters.filter.Filter json.Elements P) :=
  fun self predicate => Std.Result.ok ⟨self, predicate⟩

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::all]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.all
  {F : Type _} (coreopsfunctionFnMutFTupleValueBoolInst :
  core.ops.function.FnMut F json.Value Bool) :
  json.Elements → F → Result (Bool × json.Elements) :=
  StdModel.all StdModel.jsonIterator coreopsfunctionFnMutFTupleValueBoolInst

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::any]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.any
  {F : Type _} (coreopsfunctionFnMutFTupleValueBoolInst :
  core.ops.function.FnMut F json.Value Bool) :
  json.Elements → F → Result (Bool × json.Elements) :=
  StdModel.any StdModel.jsonIterator coreopsfunctionFnMutFTupleValueBoolInst

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::find]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.find
  {P : Type _} (coreopsfunctionFnMutPTupleSharedAValueBoolInst :
  core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result ((Option json.Value) × json.Elements) :=
  StdModel.find StdModel.jsonIterator coreopsfunctionFnMutPTupleSharedAValueBoolInst

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::position]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.position
  {P : Type _} (coreopsfunctionFnMutPTupleValueBoolInst :
  core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result ((Option Std.Usize) × json.Elements) :=
  StdModel.position StdModel.jsonIterator coreopsfunctionFnMutPTupleValueBoolInst

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::sum]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
def json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.sum
  {S : Type _} (coreitertraitsaccumSumSValueInst : core.iter.traits.accum.Sum S
  json.Value) :
  json.Elements → Result S :=
  coreitertraitsaccumSumSValueInst.sum StdModel.jsonIterator

/-- [core::array::iter::{impl core::iter::traits::collect::IntoIterator<T, core::array::iter::IntoIter<T, N>> for [T; N]}::into_iter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 59:4-59:40
    Name pattern: [core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} :
  Array T N → Result (core.array.iter.IntoIter T N) :=
  fun a => Std.Result.ok ⟨a.val⟩

/-- [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<usize> for usize}::sum]:
    Source: '/rustc/library/core/src/iter/traits/accum.rs', lines 51:12-51:59; this code is generated from a macro invocation at: '/rustc/library/core/src/iter/traits/accum.rs', lines 206:0-206:76
    Name pattern: [core::iter::traits::accum::{core::iter::traits::accum::Sum<usize, usize>}::sum]
    Visibility: public -/
@[rust_fun
  "core::iter::traits::accum::{core::iter::traits::accum::Sum<usize, usize>}::sum"]
def Usize.Insts.CoreIterTraitsAccumSumUsize.sum
  {I : Type _} (iteratorIteratorIUsizeInst : core.iter.traits.iterator.Iterator
  I Std.Usize) :
  I → Result Std.Usize :=
  fun it => StdModel.sumLoop iteratorIteratorIUsizeInst it 0#usize

/-- [core::str::iter::{impl core::iter::traits::iterator::Iterator<u8> for core::str::iter::Bytes<'_0>}::all]:
    Source: '/rustc/library/core/src/str/iter.rs', lines 316:4-318:37
    Name pattern: [core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::all]
    Visibility: public -/
@[rust_fun
  "core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::all"]
def core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all
  {F : Type _} (opsfunctionFnMutFTupleU8BoolInst : core.ops.function.FnMut F
  Std.U8 Bool) :
  core.str.iter.Bytes → F → Result (Bool × core.str.iter.Bytes) :=
  fun self p => do
  let (b, iter) ← StdModel.all (core.iter.traits.iterator.IteratorSliceIter U8) opsfunctionFnMutFTupleU8BoolInst self.source p
  Std.Result.ok (b, ⟨iter⟩)

/-- [core::slice::{[T]}::starts_with]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 2632:4-2634:21
    Name pattern: [core::slice::{[@T]}::starts_with]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::starts_with"]
def core.slice.Slice.starts_with
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Slice T → Slice T → Result Bool :=
  fun s pre =>
  if pre.val.length ≤ s.val.length then
    List.allM (fun (x, y) => cmpPartialEqInst.eq x y) (s.val.zip pre.val)
  else Std.Result.ok false

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for &'_0 [T]}::ne]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 90:4-90:40
    Name pattern: [core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::ne]
    Visibility: public -/
@[rust_fun
  "core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::ne"]
def Shared0Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => do
  let equal ← StdModel.sliceEq cmpPartialEqInst s (.from a.val (by have := a.property; scalar_tac))
  Std.Result.ok (!equal)

/-- [alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4107:4-4107:60
    Name pattern: [alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, @T>}::extend]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, @T>}::extend"]
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  {T : Type _} (_ : Type _) {I : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I T Clause0_IntoIter) :
  alloc.vec.Vec T → I → Result (alloc.vec.Vec T) :=
  fun v input => do
  let it ← coreitertraitscollectIntoIteratorInst.into_iter input
  StdModel.extendLoop coreitertraitscollectIntoIteratorInst.iteratorInst it v

/-- [alloc::vec::{impl core::iter::traits::collect::Extend<&'a T> for alloc::vec::Vec<T>}::extend]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4343:4-4343:64
    Name pattern: [alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, &'a @T>}::extend]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, &'a @T>}::extend"]
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
  {T : Type _} (_ : Type _) {I : Type _} {Clause1_IntoIter : Type _}
  (_ : core.marker.Copy T)
  (coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst :
  core.iter.traits.collect.IntoIterator I T Clause1_IntoIter) :
  alloc.vec.Vec T → I → Result (alloc.vec.Vec T) :=
  fun v input => do
  let it ← coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst.into_iter input
  StdModel.extendLoop coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst.iteratorInst it v

/-- [alloc::boxed::iter::{impl core::iter::traits::collect::FromIterator<T> for alloc::boxed::Box<[T]>}::from_iter]:
    Source: '/rustc/library/alloc/src/boxed/iter.rs', lines 144:4-144:60
    Name pattern: [alloc::boxed::iter::{core::iter::traits::collect::FromIterator<Box<[@T]>, @T>}::from_iter]
    Visibility: public -/
@[rust_fun
  "alloc::boxed::iter::{core::iter::traits::collect::FromIterator<Box<[@T]>, @T>}::from_iter"]
def BoxSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter
  {T : Type _} {I : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I T Clause0_IntoIter) :
  I → Result (Slice T) :=
  fun input => do
  let it ← coreitertraitscollectIntoIteratorInst.into_iter input
  let v ← StdModel.extendLoop coreitertraitscollectIntoIteratorInst.iteratorInst it (.new T)
  Std.Result.ok v.slice

/-- [core::convert::num::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for u32}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 383:12-383:64; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 479:0-479:49
    Name pattern: [core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from"]
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  :
  Std.U64 → Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U32

/-- [core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 341:12-341:68; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 571:4-571:52
    Name pattern: [core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  :
  Std.U64 → Result (core.result.Result Std.Usize
    core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize

/-- [core::char::convert::{impl core::convert::From<u8> for char}::from]:
    Source: '/rustc/library/core/src/char/convert.rs', lines 229:4-229:26
    Name pattern: [core::char::convert::{core::convert::From<char, u8>}::from]
    Visibility: public -/
@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
def Char.Insts.CoreConvertFromU8.from : Std.U8 → Result Char :=
  fun b => Std.Result.ok (Char.ofNat b.val)

/-- [core::char::methods::{char}::from_u32]:
    Source: '/rustc/library/core/src/char/methods.rs', lines 202:4-202:49
    Name pattern: [core::char::methods::{char}::from_u32]
    Visibility: public -/
@[rust_fun "core::char::methods::{char}::from_u32"]
def core.char.methods.Char.from_u32 : Std.U32 → Result (Option Char) :=
  fun n => Std.Result.ok (if n.val < 0x110000 ∧ (n.val < 0xD800 ∨ 0xDFFF < n.val) then some (Char.ofNat n.val) else none)

/-- [core::num::{u8}::is_ascii_digit]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 964:4-964:46
    Name pattern: [core::num::{u8}::is_ascii_digit]
    Visibility: public -/
@[rust_fun "core::num::{u8}::is_ascii_digit"]
def core.num.U8.is_ascii_digit : Std.U8 → Result Bool :=
  fun n => Std.Result.ok (decide (48 ≤ n.val ∧ n.val ≤ 57))

/-- [core::num::{u8}::{impl core::ops::function::FnMut<(&'_0 u8,), bool> for for<'_0_1> core::num::{u8}::is_ascii_digit<'_0_1>}::call_mut]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 964:4-964:46
    Name pattern: [core::num::{u8}::{core::ops::function::FnMut<@, (&'0 u8), bool>}::call_mut]
    Visibility: public -/
@[rust_fun
  "core::num::{u8}::{core::ops::function::FnMut<@, (&'0 u8), bool>}::call_mut"]
def
  core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  : Unit → Std.U8 → Result (Bool × Unit) :=
  fun u n => Std.Result.ok (decide (48 ≤ n.val ∧ n.val ≤ 57), u)

/-- [core::num::{u8}::{impl core::ops::function::FnOnce<(&'_0 u8,), bool> for for<'_0_1> core::num::{u8}::is_ascii_digit<'_0_1>}::call_once]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 964:4-964:46
    Name pattern: [core::num::{u8}::{core::ops::function::FnOnce<@, (&'0 u8), bool>}::call_once]
    Visibility: public -/
@[rust_fun
  "core::num::{u8}::{core::ops::function::FnOnce<@, (&'0 u8), bool>}::call_once"]
def
  core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once
  : Unit → Std.U8 → Result Bool :=
  fun _ n => Std.Result.ok (decide (48 ≤ n.val ∧ n.val ≤ 57))

/-- [core::str::converts::from_utf8]:
    Source: '/rustc/library/core/src/str/converts.rs', lines 89:0-89:59
    Name pattern: [core::str::converts::from_utf8]
    Visibility: public -/
@[rust_fun "core::str::converts::from_utf8"]
def core.str.converts.from_utf8
  : Slice Std.U8 → Result (core.result.Result Str core.str.error.Utf8Error) :=
  fun s => Std.Result.ok (match StdModel.utf8Error s.val 0 with | none => .Ok s | some e => .Err e)

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u64}::from_str]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1632:12-1632:68; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1869:0-1869:57
    Name pattern: [core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str]
    Visibility: public -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str"]
def U64.Insts.CoreStrTraitsFromStrParseIntError.from_str
  : Str → Result (core.result.Result Std.U64 core.num.error.ParseIntError) :=
  fun s => match StdModel.parseUnsigned 10 U64.max s with
  | .Err e => Std.Result.ok (.Err e)
  | .Ok n =>
    if h : n ≤ U64.max then Std.Result.ok (.Ok (U64.ofNatCore n (by scalar_tac))) else fail .panic

/-- Unsigned ceiling division uses the remainder to round the quotient up. -/
@[rust_fun "core::num::{u64}::div_ceil"]
def core.num.U64.div_ceil (x y : Std.U64) : Result Std.U64 := do
  let quotient ← x / y
  let remainder ← x % y
  if remainder = 0#u64 then ok quotient else quotient + 1#u64

/-- [core::num::{u32}::from_str_radix]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1683:12-1683:96; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1869:0-1869:57
    Name pattern: [core::num::{u32}::from_str_radix]
    Visibility: public -/
@[rust_fun "core::num::{u32}::from_str_radix"]
def core.num.U32.from_str_radix
  :
  Str → Std.U32 → Result (core.result.Result Std.U32
    core.num.error.ParseIntError) :=
  fun s radix =>
  if 2 ≤ radix.val ∧ radix.val ≤ 36 then
    match StdModel.parseUnsigned radix.val U32.max s with
    | .Err e => Std.Result.ok (.Err e)
    | .Ok n =>
      if h : n ≤ U32.max then Std.Result.ok (.Ok (U32.ofNatCore n (by scalar_tac))) else fail .panic
  else fail .panic

/-- [alloc::str::{impl core::borrow::Borrow<str> for alloc::string::String}::borrow]:
    Source: '/rustc/library/alloc/src/str.rs', lines 233:4-233:28
    Name pattern: [alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow]
    Visibility: public -/
@[rust_fun
  "alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow"]
def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  : String → Result Str :=
  StdModel.strOfString

/-- [alloc::str::{impl alloc::borrow::ToOwned<alloc::string::String> for str}::to_owned]:
    Source: '/rustc/library/alloc/src/str.rs', lines 252:4-252:32
    Name pattern: [alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned]
    Visibility: public -/
@[rust_fun
  "alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned"]
def Str.Insts.AllocBorrowToOwnedString.to_owned : Str → Result String :=
  StdModel.stringOfStr

/-- [alloc::string::{impl core::cmp::PartialEq<alloc::string::String> for alloc::string::String}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 350:9-350:18
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq
  : String → String → Result Bool :=
  fun a b => Std.Result.ok (a == b)

/-- [alloc::string::{alloc::string::String}::with_capacity]:
    Source: '/rustc/library/alloc/src/string.rs', lines 493:4-493:51
    Name pattern: [alloc::string::{alloc::string::String}::with_capacity]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::with_capacity"]
def alloc.string.String.with_capacity : Std.Usize → Result String :=
  fun n => if n.val ≤ Isize.max.toNat then Std.Result.ok "" else fail .panic

/-- [alloc::string::{alloc::string::String}::as_str]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1073:4-1073:38
    Name pattern: [alloc::string::{alloc::string::String}::as_str]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::as_str"]
def alloc.string.String.as_str : String → Result Str :=
  StdModel.strOfString

@[rust_fun "alloc::string::{alloc::string::String}::is_empty"]
def alloc.string.String.is_empty : String → Result Bool :=
  fun s => ok s.isEmpty

/-- [alloc::string::{alloc::string::String}::push_str]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1122:4-1122:44
    Name pattern: [alloc::string::{alloc::string::String}::push_str]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::push_str"]
def alloc.string.String.push_str : String → Str → Result String :=
  fun s bytes => do
  let suffix ← StdModel.stringOfStr bytes
  Std.Result.ok (s ++ suffix)

/-- [alloc::string::{alloc::string::String}::push]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1451:4-1451:36
    Name pattern: [alloc::string::{alloc::string::String}::push]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::push"]
def alloc.string.String.push : String → Char → Result String :=
  fun s c => Std.Result.ok (s.push c)

/-- [alloc::string::{impl core::clone::Clone for alloc::string::String}::clone]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2425:4-2425:27
    Name pattern: [alloc::string::{core::clone::Clone<alloc::string::String>}::clone]
    Visibility: public -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone : String → Result String :=
  fun s => Std.Result.ok s

/-- [alloc::string::{impl core::cmp::PartialEq<alloc::string::String> for &'_0 str}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2752:12-2752:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/string.rs', lines 2764:0-2764:25
    Name pattern: [alloc::string::{core::cmp::PartialEq<&'0 str, alloc::string::String>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<&'0 str, alloc::string::String>}::eq"]
def Shared0Str.Insts.CoreCmpPartialEqString.eq : Str → String → Result Bool :=
  fun bytes s => do
  let encoded ← StdModel.strOfString s
  Std.Result.ok (decide (bytes = encoded))

/-- [alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2896:4-2896:27
    Name pattern: [alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  : String → Result Str :=
  StdModel.strOfString

/-- [alloc::string::{impl core::convert::From<&'_0 str> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3185:4-3185:30
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from"]
def alloc.string.String.Insts.CoreConvertFromShared0Str.from
  : Str → Result String :=
  StdModel.stringOfStr

/-- [alloc::string::{impl core::convert::From<alloc::boxed::Box<str>> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3229:4-3229:34
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, Box<str>>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, Box<str>>}::from"]
def alloc.string.String.Insts.CoreConvertFromBoxStr.from
  : Str → Result String :=
  StdModel.stringOfStr

/-- [alloc::string::{impl core::convert::From<alloc::borrow::Cow<'a, str, alloc::string::String>> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3272:4-3272:38
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, alloc::borrow::Cow<'a, str, alloc::string::String>>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, alloc::borrow::Cow<'a, str, alloc::string::String>>}::from"]
def alloc.string.String.Insts.CoreConvertFromCowAStrString.from
  : alloc.borrow.Cow Str String → Result String :=
  fun c => match c with
  | .Owned s => Std.Result.ok s
  | .Borrowed bytes => StdModel.stringOfStr bytes

/-- [alloc::boxed::convert::{impl core::convert::From<alloc::borrow::Cow<'_0, str, alloc::string::String>> for alloc::boxed::Box<str>}::from]:
    Source: '/rustc/library/alloc/src/boxed/convert.rs', lines 191:4-191:42
    Name pattern: [alloc::boxed::convert::{core::convert::From<Box<str>, alloc::borrow::Cow<'0, str, alloc::string::String>>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::boxed::convert::{core::convert::From<Box<str>, alloc::borrow::Cow<'0, str, alloc::string::String>>}::from"]
def BoxStr.Insts.CoreConvertFromCow0StrString.from
  : alloc.borrow.Cow Str String → Result Str :=
  fun c => match c with
  | .Borrowed bytes => Std.Result.ok bytes
  | .Owned s => StdModel.strOfString s

/-- [alloc::string::{impl core::cmp::PartialEq<str> for alloc::borrow::Cow<'_0, str, alloc::string::String>}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2740:12-2740:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/string.rs', lines 2766:0-2766:30
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::eq"]
def alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq
  : alloc.borrow.Cow Str String → Str → Result Bool :=
  fun c bytes => do
  let encoded ← match c with | .Borrowed b => Std.Result.ok b | .Owned s => StdModel.strOfString s
  Std.Result.ok (decide (encoded = bytes))

/-- [alloc::string::{impl core::cmp::PartialEq<str> for alloc::borrow::Cow<'_0, str, alloc::string::String>}::ne]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2744:12-2744:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/string.rs', lines 2766:0-2766:30
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::ne]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::ne"]
def alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.ne
  : alloc.borrow.Cow Str String → Str → Result Bool :=
  fun c bytes => do
  let encoded ← match c with | .Borrowed b => Std.Result.ok b | .Owned s => StdModel.strOfString s
  Std.Result.ok (decide (encoded ≠ bytes))

/-- Invoke the closure with each index in ascending order, passing on its state. -/
@[rust_fun "core::array::from_fn"]
def core.array.from_fn {T : Type _} {F : Type _} (N : Std.Usize)
    (fn : core.ops.function.FnMut F Std.Usize T) (f : F) : Result (Array T N) := do
  let indices := List.ofFn fun i : Fin N.val => Usize.ofNatCore i.val (Nat.lt_trans i.isLt N.hBounds)
  let result ← StdModel.mapList fn indices f
  Std.Result.ok (Array.from result.val (by rw [result.property, List.length_ofFn]))

/-- [core::array::{[T; N]}::map]:
    Source: '/rustc/library/core/src/array/mod.rs', lines 609:4-613:28
    Name pattern: [core::array::{[@T; @N]}::map]
    Visibility: public -/
@[rust_fun "core::array::{[@T; @N]}::map"]
def core.array.Array.map
  {T : Type _} {F : Type _} {U : Type _} {N : Std.Usize}
  (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U) :
  Array T N → F → Result (Array U N) :=
  fun a f => do
  let result ← StdModel.mapList opsfunctionFnMutFTupleTUInst a.val f
  Std.Result.ok (Array.from result.val (by rw [result.property]; exact a.property))

/-- [alloc::vec::{alloc::vec::Vec<T>}::drain]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3056:4-3058:30
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::drain]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::drain"]
def alloc.vec.Vec.drain
  {T : Type _} (A : Type _) {R : Type _} (coreopsrangeRangeBoundsRUsizeInst :
  core.ops.range.RangeBounds R Std.Usize) :
  alloc.vec.Vec T → R → Result ((alloc.vec.drain.Drain T A) × (alloc.vec.Vec
    T)) :=
  fun v r => do
  let start ← coreopsrangeRangeBoundsRUsizeInst.start_bound r
  let start ← match start with
    | .Included n => Std.Result.ok n
    | .Excluded n => n + 1#usize
    | .Unbounded => Std.Result.ok 0#usize
  let stop ← coreopsrangeRangeBoundsRUsizeInst.end_bound r
  let stop ← match stop with
    | .Included n => n + 1#usize
    | .Excluded n => Std.Result.ok n
    | .Unbounded => Std.Result.ok (alloc.vec.Vec.len v)
  if h : start.val ≤ stop.val ∧ stop.val ≤ v.val.length then
    Std.Result.ok (⟨(v.val.take stop.val).drop start.val⟩,
      .from (v.val.take start.val ++ v.val.drop stop.val) (by
        have := v.property
        simp only [List.length_append, List.length_take, List.length_drop]
        omega))
  else fail .panic

@[rust_fun "core::num::{u64}::checked_shl"]
def core.num.U64.checked_shl (x : Std.U64) (n : Std.U32) : Result (Option Std.U64) :=
  ok (if n.val < 64 then some (U64.wrapping_shl x n) else none)

/-- [core::num::{u64}::trailing_zeros]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 177:8-177:48; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1324:4-1348:5
    Name pattern: [core::num::{u64}::trailing_zeros]
    Visibility: public -/
@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros : Std.U64 → Result Std.U32 :=
  fun n =>
  let count := StdModel.trailingZeros U64.numBits n.val
  if h : count < 2^32 then Std.Result.ok (U32.ofNatCore count h) else fail .panic

/-- [core::num::{usize}::trailing_zeros]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 177:8-177:48; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1454:4-1478:5
    Name pattern: [core::num::{usize}::trailing_zeros]
    Visibility: public -/
@[rust_fun "core::num::{usize}::trailing_zeros"]
def core.num.Usize.trailing_zeros : Std.Usize → Result Std.U32 :=
  fun n =>
  let count := StdModel.trailingZeros Usize.numBits n.val
  if h : count < 2^32 then Std.Result.ok (U32.ofNatCore count h) else fail .panic

/-- [core::num::{u64}::count_ones]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 84:8-84:44; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1324:4-1348:5
    Name pattern: [core::num::{u64}::count_ones]
    Visibility: public -/
@[rust_fun "core::num::{u64}::count_ones"]
def core.num.U64.count_ones : Std.U64 → Result Std.U32 :=
  fun n =>
  let count := StdModel.countOnes 64 n.val
  if h : count < 2^32 then Std.Result.ok (U32.ofNatCore count h) else fail .panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 190:4-190:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  : core.ops.range.Range Std.Usize → Str → Result (Option Str) :=
  fun r s => StdModel.strGet r s

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 247:4-247:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  : core.ops.range.Range Std.Usize → Str → Result Str :=
  fun r s => do
  let result ← StdModel.strGet r s
  match result with
  | none => fail .panic
  | some value => Std.Result.ok value

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 251:4-251:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  : core.ops.range.Range Std.Usize → Str → Result (Str × (Str → Str)) :=
  fun r s => StdModel.strIndexMut r s

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 194:4-194:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  :
  core.ops.range.Range Std.Usize → Str → Result ((Option Str) × (Option Str →
    Str)) :=
  fun r s => StdModel.strGetMut r s

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 492:4-492:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  : core.ops.range.RangeFrom Std.Usize → Str → Result (Option Str) :=
  fun r s => StdModel.strGet {start := r.start, «end» := s.len} s

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 524:4-524:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  : core.ops.range.RangeFrom Std.Usize → Str → Result Str :=
  fun r s => do
  let result ← StdModel.strGet {start := r.start, «end» := s.len} s
  match result with
  | none => fail .panic
  | some value => Std.Result.ok value

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 532:4-532:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut"]
def
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  : core.ops.range.RangeFrom Std.Usize → Str → Result (Str × (Str → Str)) :=
  fun r s => StdModel.strIndexMut {start := r.start, «end» := s.len} s

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 502:4-502:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut"]
def
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  :
  core.ops.range.RangeFrom Std.Usize → Str → Result ((Option Str) × (Option Str
    → Str)) :=
  fun r s => StdModel.strGetMut {start := r.start, «end» := s.len} s

/-- [alloc::boxed::convert::{impl core::convert::From<&'_0 [T]> for alloc::boxed::Box<[T]>}::from]:
    Source: '/rustc/library/alloc/src/boxed/convert.rs', lines 76:4-76:36
    Name pattern: [alloc::boxed::convert::{core::convert::From<Box<[@T]>, &'0 [@T]>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::boxed::convert::{core::convert::From<Box<[@T]>, &'0 [@T]>}::from"]
def BoxSlice.Insts.CoreConvertFromShared0Slice.from
  {T : Type _} (corecloneCloneInst : core.clone.Clone T) :
  Slice T → Result (Slice T) :=
  fun s => do
  let result ← StdModel.cloneList corecloneCloneInst s.val
  Std.Result.ok (.from result.val (by rw [result.property]; exact s.property))

/-- [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}::gt]:
    Source: '/rustc/library/core/src/tuple.rs', lines 85:16-85:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::gt]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::gt"]
def Pair.Insts.CoreCmpPartialOrdPair.gt
  {U : Type _} {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd U U)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) :
  (U × T) → (U × T) → Result Bool :=
  fun a b => do
  let first ← cmpPartialOrdInst.partial_cmp a.1 b.1
  match first with
  | some .eq => cmpPartialOrdInst1.gt a.2 b.2
  | some .gt => Std.Result.ok true
  | _ => Std.Result.ok false

/-- Shared optional borrowing preserves the optional value. -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type _} (value : Option T) : Result (Option T) :=
  ok value

/-- Dropping an optional mutable borrow preserves its original value. A returned
`some` commits the replacement only when an original borrow existed. -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_mut"]
def core.option.Option.as_mut {T : Type _} (value : Option T) :
    Result (Option T × (Option T → Option T)) :=
  match value with
  | none => ok (none, fun _ => none)
  | some x => ok (some x, fun replacement => some (replacement.getD x))

/-- Unwrapping an optional mutable borrow panics on `none` and commits a
replacement through the original `some` on success. -/
@[rust_fun "core::option::{core::option::Option<@T>}::unwrap"]
def core.option.Option.unwrapMut0T0 {T : Type _} (value : Option T) :
    Result (T × (T → Option T)) :=
  match value with
  | none => fail .panic
  | some x => ok (x, some)

/-- The expectation message changes only the panic diagnostic. -/
@[rust_fun "core::option::{core::option::Option<@T>}::expect"]
def core.option.Option.expect0Mut1T0 {T : Type _} (value : Option T) (_ : Str) :
    Result (T × (T → Option T)) :=
  core.option.Option.unwrapMut0T0 value

/-- The default optional value is absent. -/
@[rust_fun "core::option::{core::default::Default<core::option::Option<@T>>}::default"]
def core.option.Option.Insts.CoreDefaultDefault.default (T : Type _) : Result (Option T) :=
  ok none

/-- The least power of two at least the argument, or `none` when that power
cannot be represented by `usize`. Zero and one both give one. -/
@[rust_fun "core::num::{usize}::checked_next_power_of_two"]
def core.num.Usize.checked_next_power_of_two (value : Std.Usize) : Result (Option Std.Usize) :=
  let power := value.val.nextPowerOfTwo
  if h : power < 2 ^ UScalarTy.Usize.numBits then ok (some (Usize.ofNatCore power h))
  else ok none

/-- Calling the checked-power function as a `FnOnce` has the same semantics as
calling the method directly; the function item carries no closure state. -/
@[rust_fun "core::num::{usize}::{core::ops::function::FnOnce<@, (usize), core::option::Option<usize>>}::call_once"]
def core.num.Usize.checked_next_power_of_two.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once
    (_ : Unit) (value : Std.Usize) : Result (Option Std.Usize) :=
  core.num.Usize.checked_next_power_of_two value

@[step] theorem core.option.Option.as_ref_spec {T : Type} (value : Option T) :
    core.option.Option.as_ref value ⦃ out => out = value ⦄ := by
  simp [core.option.Option.as_ref, Aeneas.Std.WP.spec_ok]

@[step] theorem core.option.Option.as_mut_drop_spec {T : Type} (value : Option T) :
    core.option.Option.as_mut value ⦃ out back => out = value ∧ back none = value ⦄ := by
  cases value <;> simp [core.option.Option.as_mut, Aeneas.Std.WP.spec_ok]

/-- Comparing shared references delegates to the referenced values' ordering. -/
@[rust_fun "core::cmp::impls::{core::cmp::Ord<&'0 @A>}::cmp"]
def Shared0A.Insts.CoreCmpOrd.cmp {A : Type _} (ord : core.cmp.Ord A) :
    A → A → Result Ordering := ord.cmp

namespace StdModel

/-- Reduce the remaining items using the supplied `Ord::min` method. -/
def minLoop {I T : Type _} (it : core.iter.traits.iterator.Iterator I T)
    (ord : core.cmp.Ord T) (self : I) (best : T) : Result T := do
  let (item, self) ← it.next self
  match item with
  | none => ok best
  | some item =>
    let best ← ord.min best item
    minLoop it ord self best
partial_fixpoint

end StdModel

/-- Iterator minimum consumes every yielded value and returns the first minimum,
or `none` if the first iterator call returns `none`. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::min"]
def core.iter.traits.iterator.Iterator.min.default {I T : Type _}
    (it : core.iter.traits.iterator.Iterator I T) (ord : core.cmp.Ord T)
    (self : I) : Result (Option T) := do
  let (item, self) ← it.next self
  match item with
  | none => ok none
  | some item =>
    let result ← StdModel.minLoop it ord self item
    ok (some result)

/-- String/str equality compares their UTF-8 byte sequences. -/
@[rust_fun "alloc::string::{core::cmp::PartialEq<alloc::string::String, str>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqStr.eq (s : String) (bytes : Str) :
    Result Bool := do
  let encoded ← StdModel.strOfString s
  ok (decide (encoded = bytes))

/-- String/str inequality negates byte-sequence equality. -/
@[rust_fun "alloc::string::{core::cmp::PartialEq<alloc::string::String, str>}::ne"]
def alloc.string.String.Insts.CoreCmpPartialEqStr.ne (s : String) (bytes : Str) :
    Result Bool := do
  let equal ← alloc.string.String.Insts.CoreCmpPartialEqStr.eq s bytes
  ok (!equal)

/-- Replacing an optional value returns the original value and installs the new one. -/
@[rust_fun "core::option::{core::option::Option<@T>}::replace"]
def core.option.Option.replace {T : Type _} (self : Option T) (value : T) :
    Result (Option T × Option T) := ok (self, some value)

def alloc.string.String.as_bytes (s : String) : Result (Slice Std.U8) :=
  StdModel.strOfString s

def core.num.Usize.div_ceil (x y : Std.Usize) : Result Std.Usize := do
  let quotient ← x / y
  let remainder ← x % y
  if remainder = 0#usize then ok quotient else quotient + 1#usize

def Shared0U128.Insts.CoreOpsBitShrI32U128.shr (x : Std.U128) (shift : Std.I32) :
    Result Std.U128 := ok (Std.UScalar.wrapping_shr_IScalar x shift)

def alloc.vec.Vec.new.Insts.CoreOpsFunctionFnOnceTupleVec.call_once (T : Type _) (_ _ : Unit) :
    Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)

def Pair.Insts.CoreCmpPartialOrdPair.le {U T : Type _} (first : core.cmp.PartialOrd U U)
    (last : core.cmp.PartialOrd T T) (x y : U × T) : Result Bool := do
  let order ← first.partial_cmp x.1 y.1
  match order with
  | some .eq => last.le x.2 y.2
  | some .lt => ok true
  | _ => ok false

def core.io.seek.Seek.stream_position.default {Self : Type _} (inst : core.io.seek.Seek Self)
    (self : Self) : Result ((core.result.Result Std.U64 core.io.error.Error) × Self) :=
  inst.seek' self (.Current 0#i64)
