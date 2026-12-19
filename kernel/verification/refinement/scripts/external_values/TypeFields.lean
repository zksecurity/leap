import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# Fields of the linked state types, through the operations that observe them

A field of a model state type has no Rust counterpart to compare. Each statement below relates a field to a directly
compared operation that observes it, under the statement's premises. An observer relation says what the operation
reads; it does not make one observation identify the field (`finish` does not distinguish every `writes` transcript,
and `get` at one key does not identify a whole owner base):

* The `remaining` sequence of an owning iterator (`Drain`, array and `SmallVec` `IntoIter`, `HashMap` `Iter`,
  `HashSet` `IntoIter`) is exactly what successive `next` calls yield. For the two hash iterators the initial
  sequence is an unspecified permutation of the entries (the order contract rows).
* `HashMap.contents` and its `FiniteMap.entries` are read by `len` (their number) and `get` (`FiniteMap.lookup` of the entries at every key,
  under `EqSpec` and identity borrow); their order is the order contract. `HashSet.map` is read by `len` (the map's
  `len`) and `contains` (presence in the map's entries, under `EqSpec` and identity borrow).
* `OccupiedEntry.value` is what `get` and `or_insert` return; `VacantEntry.value` is the pending insertion that
  `or_insert` writes and `HashMap.entry`'s commit reads.
* `FxHasher.writes` is the transcript `write` appends to, read only by `finish`.
* `BigUint.val` is what `eq` compares, and it determines the value (`BigUint.ext`).
* After the owner base's index reader succeeds, `get` reads its slots, owner count and words.
-/

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Models

namespace TypeFields

theorem drain_remaining {T A : Type} (xs : List T) :
    alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next (⟨xs⟩ : alloc.vec.drain.Drain T A) =
      ok (xs.head?, ⟨xs.tail⟩) := by
  cases xs <;> rfl

theorem array_remaining {T : Type} {N : Usize} (xs : List T) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (⟨xs⟩ : core.array.iter.IntoIter T N) =
      ok (xs.head?, ⟨xs.tail⟩) := by
  cases xs <;> rfl

theorem smallvec_remaining {A T : Type} (inst : smallvec.Array A T) (xs : List T) :
    smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next inst (⟨xs⟩ : smallvec.IntoIter A T) =
      ok (xs.head?, ⟨xs.tail⟩) := by
  cases xs <;> rfl

theorem map_iter_remaining {K V : Type} (xs : List (K × V)) :
    std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        (⟨xs⟩ : std.collections.hash.map.Iter K V) =
      ok (xs.head?, ⟨xs.tail⟩) := by
  cases xs <;> rfl

theorem set_into_iter_remaining {K A : Type} (xs : List K) :
    std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        (⟨xs⟩ : std.collections.hash.set.IntoIter K A) =
      ok (xs.head?, ⟨xs.tail⟩) := by
  cases xs <;> rfl

theorem map_len_entries {K V S A : Type} (m : std.collections.hash.map.HashMap K V S A) :
    ∃ n : Usize, std.collections.hash.map.HashMap.len m = ok n ∧ n.val = m.contents.entries.length :=
  ⟨_, rfl, by simp⟩

theorem map_get_contents {K V S A H : Type}
    (eqK : core.cmp.Eq K) (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (hEq : EqSpec eqK) (m : std.collections.hash.map.HashMap K V S A) (k : K) :
    std.collections.hash.map.HashMap.get eqK hashK build ⟨fun x => ok x⟩ hashK eqK m k =
      ok (m.contents.lookup k) :=
  hashMap_get_spec eqK hashK build hEq m k

theorem set_map_observers {T S A H : Type}
    (eqT : core.cmp.Eq T) (hashT : core.hash.Hash T) (build : core.hash.BuildHasher S H) (hEq : EqSpec eqT)
    (s : std.collections.hash.set.HashSet T S A) (x : T) :
    std.collections.hash.set.HashSet.len s = std.collections.hash.map.HashMap.len s.map ∧
      std.collections.hash.set.HashSet.contains eqT hashT build ⟨fun a => ok a⟩ hashT eqT s x =
        ok (s.map.contents.lookup x).isSome :=
  ⟨rfl, hashSet_contains_spec eqT hashT build hEq s x⟩

theorem occupied_value {K V A : Type} (e : std.collections.hash.map.OccupiedEntry K V A) (d : V) :
    std.collections.hash.map.OccupiedEntry.get e = ok e.value ∧
      (∃ back, std.collections.hash.map.Entry.or_insert (.Occupied e) d = ok (e.value, back)) :=
  ⟨rfl, _, rfl⟩

theorem vacant_value {K V A : Type} (e : std.collections.hash.map.VacantEntry K V A) (d v : V) :
    ∃ back, std.collections.hash.map.Entry.or_insert (.Vacant e) d = ok (d, back) ∧
      back v = .Vacant { e with value := some v } :=
  ⟨_, rfl, rfl⟩

theorem fx_writes (h : rustc_hash.FxHasher) (s : Slice U8) :
    rustc_hash.FxHasher.Insts.CoreHashHasher.write h s = ok ⟨h.writes ++ [s.val]⟩ ∧
      rustc_hash.FxHasher.Insts.CoreHashHasher.finish h = ok (fxFinish h.writes) :=
  ⟨rfl, rfl⟩

theorem biguint_val (a b : num_bigint.biguint.BigUint) :
    num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq a b = ok (decide (a.val = b.val)) ∧
      (a.val = b.val → a = b) :=
  ⟨rfl, num_bigint.biguint.BigUint.ext⟩


theorem cancel_token_flag (t : limits.CancelToken) :
    limits.CancelToken.poll t =
      (do let b ← core.sync.atomic.AtomicBoolAlign1U8.load t.flag core.sync.atomic.Ordering.Relaxed
          ok (b, t)) := rfl

end TypeFields
