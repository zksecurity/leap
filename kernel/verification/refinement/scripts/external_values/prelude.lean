import Kernel.FunsExternal
import LeapRefinement.Models.Host
open Aeneas Aeneas.Std Result Kernel

#guard System.Platform.numBits == 64

private def returns (r : Result α) (test : α → Bool) : Bool :=
  match r.match with | .ok x => test x | _ => false

private def panics (r : Result α) : Bool :=
  match r.match with | .vis (.fail .panic) _ => true | _ => false

private def spanBounds : core.ops.range.RangeBounds (Usize × Usize) Usize :=
  ⟨fun (a, _) => ok (.Included a), fun (_, b) => ok (.Excluded b)⟩

private def smallArray : smallvec.Array (Array U32 4#usize) U32 := ⟨ok 4#usize⟩

private def lessThan (n : U32) : core.ops.function.FnMut Unit U32 Bool where
  call_mut := fun u x => ok (decide (x.val < n.val), u)
  FnOnceInst := ⟨fun _ x => ok (decide (x.val < n.val))⟩

private def fallibleOrd (first second : U32) : core.cmp.Ord U32 :=
  { core.cmp.OrdU32 with cmp := fun a b =>
      if a == first then fail .assertionFailure
      else if a == second then fail .panic
      else core.cmp.OrdU32.cmp a b }

private def emptyMap32 : std.collections.hash.map.HashMap U32 U32 Unit Unit :=
  ⟨KernelModel.FiniteMap.empty, by simp [KernelModel.FiniteMap.empty]⟩

private def cloneUnit : core.clone.Clone Unit where
  clone := fun _ => ok ()
  clone_from := fun _ _ => ok ()

private def tens : core.ops.function.FnMut Unit U32 U32 where
  call_mut := fun u n => ok (U32.ofNatCore (n.val / 10) (by scalar_tac), u)
  FnOnceInst := ⟨fun _ n => ok (U32.ofNatCore (n.val / 10) (by scalar_tac))⟩

private def descending : core.ops.function.FnMut Unit (U32 × U32) Ordering where
  call_mut := fun u (a, b) => ok (compare b.val a.val, u)
  FnOnceInst := ⟨fun _ (a, b) => ok (compare b.val a.val)⟩

private def vecOne := alloc.vec.Vec.from [5#u32] (by scalar_tac)

private def fixtureMap32 : std.collections.hash.map.HashMap U32 U32 Unit Unit :=
  ⟨⟨[(2#u32,4#u32),(7#u32,14#u32),(11#u32,22#u32)], by decide⟩, by scalar_tac⟩

private def narrow : num_traits.cast.ToPrimitive U64 where
  to_u64 := fun n => ok (some n)
  to_i64 := fun _ => ok none
  to_u32 := fun _ => ok none

private def probingOrd : core.cmp.Ord U32 :=
  { core.cmp.OrdU32 with
    cmp := fun _ _ => fail .panic
    min := core.cmp.Ord.min_body (fun item best => ok (decide (item.val < best.val))) }

private def overrideMin : core.cmp.Ord U32 :=
  { core.cmp.OrdU32 with
    min := fun best item =>
      if best.val = 3 ∧ item.val = 5 then fail .panic
      else ok (if item.val < best.val then item else best) }

private def sharedCallback : core.ops.function.Fn Nat Nat Nat where
  call bias x := if x = 0 then fail .panic else ok (bias + x)
  FnMutInst := {
    call_mut := fun _ _ => fail .assertionFailure
    FnOnceInst := ⟨fun _ _ => fail .assertionFailure⟩ }

example {A F T : Type} (f : core.ops.function.Fn F A T) (c : F) (x : A) :
    Shared0F.Insts.CoreOpsFunctionFn.call f c x = f.call c x := rfl

example {A F T : Type} (f : core.ops.function.Fn F A T) (c : F) (x : A) :
    Shared0F.Insts.CoreOpsFunctionFnOnce.call_once f c x = f.call c x := rfl

example {A F T : Type} (f : core.ops.function.Fn F A T) (c : F) (x : A) :
    Shared0F.Insts.CoreOpsFunctionFnMut.call_mut f c x = (do
      let y ← f.call c x
      ok (y, c)) := rfl

example (a b : num_bigint.biguint.BigUint) : a = b ↔ a.val = b.val :=
  ⟨fun h => congrArg _ h, num_bigint.biguint.BigUint.ext⟩

/-- A Rust closure as a one-shot callback. -/
private def callOnce (f : α → Result β) : core.ops.function.FnOnce Unit α β := ⟨fun _ x => f x⟩

/-- A callback that panics when called: a model that calls it where Rust does not, or does not call it where
Rust does, disagrees with the Rust reply. -/
private def refused : core.ops.function.FnOnce Unit α β := ⟨fun _ _ => fail .panic⟩

/-- A source replaying a script of `next` results, `none` included: a source that is not fused. -/
private def scripted : core.iter.traits.iterator.Iterator (List (Option U32)) U32 :=
  { next := fun s => match s with | [] => ok (none, []) | x :: r => ok (x, r) }

/-- The script as its own `IntoIterator`. -/
private def scriptInto : core.iter.traits.collect.IntoIterator (List (Option U32)) U32 (List (Option U32)) :=
  { iteratorInst := scripted, into_iter := fun s => ok s }

/-- An `IntoIterator` whose `into_iter` panics: fixes when `chain` converts its argument. -/
private def scriptIntoRefused : core.iter.traits.collect.IntoIterator (List (Option U32)) U32 (List (Option U32)) :=
  { iteratorInst := scripted, into_iter := fun _ => fail .panic }

/-- `k` calls of `next`, their results and the final state. -/
private def pull {I T : Type} (next : I → Result (Option T × I)) : Nat → I → Result (List (Option T) × I)
  | 0, s => ok ([], s)
  | k + 1, s => do
    let (x, s) ← next s
    let (xs, s) ← pull next k s
    ok (x :: xs, s)

/-- `x < n`, recording each operand in the callback's state; panics on the operand `bad`. -/
private def tracedLess (n bad : U32) : core.ops.function.FnMut (List U32) U32 Bool where
  call_mut := fun seen x => if x == bad then fail .panic else ok (decide (x.val < n.val), seen ++ [x])
  FnOnceInst := ⟨fun _ x => if x == bad then fail .panic else ok (decide (x.val < n.val))⟩

/-- `x + 100`, recording each operand in the callback's state; panics on the operand `bad`. -/
private def tracedShift (bad : U32) : core.ops.function.FnMut (List U32) U32 U32 where
  call_mut := fun seen x => if x == bad then fail .panic else do let y ← x + 100#u32; ok (y, seen ++ [x])
  FnOnceInst := ⟨fun _ x => if x == bad then fail .panic else x + 100#u32⟩

/-- `Borrow<K, K>` for a key borrowed as itself, as `HashMap::get(&k)` dispatches it. -/
private def borrowSelf {K : Type} : core.borrow.Borrow K K := ⟨fun k => ok k⟩

/-- The Rust key `Tagged(id, tag)` whose `PartialEq` (both `eq` and `ne`) and `Hash` read `id` only. -/
private def eqById : core.cmp.Eq (U32 × U32) where
  partialEqInst := { eq := fun a b => ok (a.1 == b.1), ne := fun a b => ok (a.1 != b.1) }

/-- The Rust hasher `Rec`: `write` appends its bytes as one record, `finish` is the number of records. -/
private def recHasher : core.hash.Hasher (List (List U8)) where
  finish := fun s => if h : s.length < 2 ^ UScalarTy.U64.numBits then ok (U64.ofNatCore s.length h) else fail .integerOverflow
  write := fun s bytes => ok (s ++ [bytes.val])

/-- The Rust `Hash` of `TagA(x: u8)`: one write of `[x]`. -/
private def tagA : core.hash.Hash U8 := ⟨fun h x s => h.write s (Slice.from [x] (by scalar_tac))⟩

/-- The Rust `Hash` of `TagB(x: u8)`: one write of `[x, 170]`. -/
private def tagB : core.hash.Hash U8 := ⟨fun h x s => h.write s (Slice.from [x, 170#u8] (by scalar_tac))⟩

/-- An arithmetic overflow: the extraction's encoding of Rust's overflow-check panic. -/
private def overflows (r : Result α) : Bool :=
  match r.match with | .vis (.fail .integerOverflow) _ => true | _ => false

/-- `u32`'s `Default`: zero. -/
private def defaultU32 : core.default.Default U32 := ⟨ok 0#u32⟩

/-- The Rust element `Probe(x: u32)`, whose `eq` and `ne` compare `x` and panic when either side is `bad`. -/
private def eqFailingAt (bad : U32) : core.cmp.PartialEq U32 U32 where
  eq := fun a b => if a == bad || b == bad then fail .panic else ok (a == b)
  ne := fun a b => if a == bad || b == bad then fail .panic else ok (a != b)

/-- The Rust element `Probe(x)`'s `PartialOrd`: `partial_cmp` compares `x` and panics when either side is
`bad`; `lt`, `le`, `gt` and `ge` are the trait defaults over it, as in Rust. -/
private def ordFailingAt (bad : U32) : core.cmp.PartialOrd U32 U32 where
  partialEqInst := eqFailingAt bad
  partial_cmp := fun a b =>
    if a == bad || b == bad then fail .panic
    else ok (some (if a.val < b.val then .lt else if a.val = b.val then .eq else .gt))

/-- `x as usize + 1`, recording each operand in the callback's state; panics on the operand `bad`. -/
private def tracedWiden (bad : U32) : core.ops.function.FnMut (List U32) U32 Usize where
  call_mut := fun seen x =>
    if x == bad then fail .panic
    else if h : x.val + 1 < 2 ^ UScalarTy.Usize.numBits then ok (Usize.ofNatCore (x.val + 1) h, seen ++ [x])
    else fail .integerOverflow
  FnOnceInst := ⟨fun _ x =>
    if x == bad then fail .panic
    else if h : x.val + 1 < 2 ^ UScalarTy.Usize.numBits then ok (Usize.ofNatCore (x.val + 1) h)
    else fail .integerOverflow⟩

/-- A `usize` source replaying a script of `next` results, `none` included (not fused). -/
private def scriptedU : core.iter.traits.iterator.Iterator (List (Option Usize)) Usize :=
  { next := fun s => match s with | [] => ok (none, []) | x :: r => ok (x, r) }

/-- `x < n` over `usize`, recording each operand; panics on the operand `bad`. -/
private def tracedLessU (n bad : Usize) : core.ops.function.FnMut (List Usize) Usize Bool where
  call_mut := fun seen x => if x == bad then fail .panic else ok (decide (x.val < n.val), seen ++ [x])
  FnOnceInst := ⟨fun _ x => if x == bad then fail .panic else ok (decide (x.val < n.val))⟩

/-- `a + b < n` on pairs, recording each operand; panics when the first component is `bad`. -/
private def pairLess (n bad : U32) : core.ops.function.FnMut (List (U32 × U32)) (U32 × U32) Bool where
  call_mut := fun seen p => if p.1 == bad then fail .panic else ok (decide (p.1.val + p.2.val < n.val), seen ++ [p])
  FnOnceInst := ⟨fun _ p => if p.1 == bad then fail .panic else ok (decide (p.1.val + p.2.val < n.val))⟩

/-- A callback that ignores its value and answers by its own call count `i`: `(i == k) != negate`, panicking at
call `bad`. -/
private def callHit (k bad : Usize) (negate : Bool) : core.ops.function.FnMut Usize json.Value Bool where
  call_mut := fun i _ => if i == bad then fail .panic else do
    let j ← i + 1#usize
    ok ((i == k) != negate, j)
  FnOnceInst := ⟨fun i _ => if i == bad then fail .panic else ok ((i == k) != negate)⟩

/-- The items an iterator yields, in order, within `fuel` steps. -/
private def collectN {I T : Type} (it : core.iter.traits.iterator.Iterator I T) : Nat → I → List T → Result (List T)
  | 0, _, _ => fail .panic
  | fuel + 1, s, acc => do
    let (x, s) ← it.next s
    match x with
    | none => ok acc.reverse
    | some x => collectN it fuel s (x :: acc)

/-- The probe-local `Collected`: `Sum<(u32, u32)>` collecting the items in order with a `for` loop. -/
private def collectedSum : core.iter.traits.accum.Sum (List (U32 × U32)) (U32 × U32) where
  sum := fun it s => collectN it 64 s []

/-- The probe-local `Counted`: `Sum<json::Value>` counting the items with a `for` loop. -/
private def countN {I T : Type} (it : core.iter.traits.iterator.Iterator I T) : Nat → I → Usize → Result Usize
  | 0, _, _ => fail .panic
  | fuel + 1, s, n => do
    let (x, s) ← it.next s
    match x with
    | none => ok n
    | some _ => do let n ← n + 1#usize; countN it fuel s n

private def countedSum : core.iter.traits.accum.Sum Usize json.Value where
  sum := fun it s => countN it 64 s 0#usize

/-- The Rust source `ScriptPairs`: a non-fused script of pairs, as its own iterator and `IntoIterator`. -/
private def scriptedPairs : core.iter.traits.iterator.Iterator (List (Option (U32 × U32))) (U32 × U32) :=
  { next := fun s => match s with | [] => ok (none, []) | x :: r => ok (x, r) }

private def scriptPairsInto :
    core.iter.traits.collect.IntoIterator (List (Option (U32 × U32))) (U32 × U32) (List (Option (U32 × U32))) :=
  { iteratorInst := scriptedPairs, into_iter := fun s => ok s }

/-- `a + b`, recording each operand pair; panics when the first component is `bad`. -/
private def pairAdd (bad : U32) : core.ops.function.FnMut (List (U32 × U32)) (U32 × U32) U32 where
  call_mut := fun seen p => if p.1 == bad then fail .panic else do let y ← p.1 + p.2; ok (y, seen ++ [p])
  FnOnceInst := ⟨fun _ p => if p.1 == bad then fail .panic else p.1 + p.2⟩

/-- The Rust source `Pair2(a, b)`'s `AsRef<u32>`: the second component. -/
private def secondAsRef : core.convert.AsRef (U32 × U32) U32 := ⟨fun p => ok p.2⟩

/-- The Rust source `Len`'s `FromStr`: the string's byte length, an error for the string `x`. -/
private def lenFromStr : core.str.traits.FromStr Usize Unit :=
  ⟨fun s => if s.val == [120#u8] then ok (.Err ()) else ok (.Ok (Usize.ofNatCore s.val.length (by have := s.property; scalar_tac)))⟩

/-- A callback that ignores its value and returns its own call count, panicking at call `bad`. -/
private def callCount (bad : Usize) : core.ops.function.FnMut Usize json.Value Usize where
  call_mut := fun i _ => if i == bad then fail .panic else do let j ← i + 1#usize; ok (i, j)
  FnOnceInst := ⟨fun i _ => if i == bad then fail .panic else ok i⟩

/-- `json::Elements` as its own `IntoIterator` (the blanket impl for iterators). -/
private def elementsInto : core.iter.traits.collect.IntoIterator json.Elements json.Value json.Elements :=
  { iteratorInst := StdModel.jsonIterator, into_iter := fun e => ok e }

/-- `[usize; 4]`'s `smallvec::Array`: inline capacity 4. -/
private def smallArrayU : smallvec.Array (Array Usize 4#usize) Usize := ⟨ok 4#usize⟩

/-- `str`'s `ToOwned<Owned = String>`, from the linked `String: Borrow<str>` and `str::to_owned` models. -/
private def strToOwned : alloc.borrow.ToOwned Str String :=
  { coreborrowBorrowInst := ⟨alloc.string.String.Insts.CoreBorrowBorrowStr.borrow⟩,
    to_owned := Str.Insts.AllocBorrowToOwnedString.to_owned }

/-- An index out of bounds: the extraction's encoding of Rust's bounds-check panic. -/
private def boundsPanic (r : Result α) : Bool :=
  match r.match with | .vis (.fail .arrayOutOfBounds) _ => true | _ => false

-- Small finite-map fixtures use these bounds when checking capacity.
private theorem usize_four : 4 ≤ Usize.max := by scalar_tac
private theorem usize_three : 3 ≤ Usize.max := by scalar_tac
private theorem usize_two_lt : 2 < Usize.max := by scalar_tac
private theorem usize_three_lt : 3 < Usize.max := by scalar_tac
attribute [local simp] usize_four usize_three usize_two_lt usize_three_lt borrowSelf eqById List.lookup
