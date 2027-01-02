import Layered.Check.EnvTransaction
import LeapRefinement.Fixpoint

/-! # String lookups after removing an interned name -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Layered.Check Leap.Refinement.Fixpoint

/-- Lookup in `storage.Map (Arc Str) U32` (used for `views.ordinals_by_name`,
`views.native_indices`, `env.name_map`). -/
noncomputable def lookupStrU32 (m : storage.Map (alloc.sync.Arc Str) U32) (key : Str) :
    Result (Option U32) :=
  storage.Map.get
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord m key

namespace EnterViewProof

private noncomputable def getBaseLoopBlanket (m : storage.Map (alloc.sync.Arc Str) U32) (q : Str)
    (fm : alloc.sync.Arc (storage.FlatMap (alloc.sync.Arc Str) U32)) (slots1 : Slice U64)
    (hash : U32) (entries : storage.Base ((alloc.sync.Arc Str) × U32)) (slots : storage.packed.HashSlots)
    (s rem : Usize) :=
  storage.Map.get_base_loop
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    (core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    m q fm slots1 hash s rem entries slots

private noncomputable def getBaseLoopBorrow (m : storage.Map (alloc.sync.Arc Str) U32) (q : Str)
    (fm : alloc.sync.Arc (storage.FlatMap (alloc.sync.Arc Str) U32)) (slots1 : Slice U64)
    (hash : U32) (entries : storage.Base ((alloc.sync.Arc Str) × U32)) (slots : storage.packed.HashSlots)
    (s rem : Usize) :=
  storage.Map.get_base_loop
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    Str.Insts.CoreCmpEq (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
    m q fm slots1 hash s rem entries slots

private theorem get_base_loop_arcStr_ok_mp (m : storage.Map (alloc.sync.Arc Str) U32) (q : Str)
    (fm : alloc.sync.Arc (storage.FlatMap (alloc.sync.Arc Str) U32)) (slots1 : Slice U64)
    (hash : U32) (entries : storage.Base ((alloc.sync.Arc Str) × U32)) (slots : storage.packed.HashSlots) :
    ∀ s rem res,
      storage.Map.get_base_loop
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        Str.Insts.CoreCmpEq (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        m q fm slots1 hash s rem entries slots = Result.ok res →
      getBaseLoopBlanket m q fm slots1 hash entries slots s rem = Result.ok res := by
  partial_induct storage.Map.get_base_loop
  intro loop ih s rem res h
  unfold getBaseLoopBlanket
  rw [storage.Map.get_base_loop]
  dsimp only at h ⊢
  split at h <;> rename_i hlt
  · simp only [hlt, ↓reduceIte]
    obtain ⟨tag, h1, h⟩ := bind_eq_ok h
    rw [h1, bind_ok]
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    simp only [core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow',
      alloc.sync.Arc.borrow,
      core.cmp.impls.PartialEqShared.eq, alloc.sync.Arc.Insts.CoreCmpEq,
      core.cmp.PartialEqArc, alloc.sync.Arc.eq] at hs1 ⊢
    rw [hs1, bind_ok]
    cases s1 with
    | inl o => exact h
    | inr t =>
      rcases t with ⟨m1, t1, a, s2, i, i1, i2, b1, hs⟩
      -- Note: hs1 forces m1 = m, t1 = q, a = fm, s2 = slots1, i = hash, b1 = entries, hs = slots
      split at hs1
      · cases Result.ok_injective hs1
      · simp only [lift, bind_ok] at hs1
        obtain ⟨s2', _, hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inr o => cases Result.ok_injective hs1
        | inl _ =>
          cases Result.ok_injective hs1
          exact ih _ _ _ h
  · simp only [hlt, ↓reduceIte]; exact h

private theorem get_base_loop_arcStr_ok_mpr (m : storage.Map (alloc.sync.Arc Str) U32) (q : Str)
    (fm : alloc.sync.Arc (storage.FlatMap (alloc.sync.Arc Str) U32)) (slots1 : Slice U64)
    (hash : U32) (entries : storage.Base ((alloc.sync.Arc Str) × U32)) (slots : storage.packed.HashSlots) :
    ∀ s rem res,
      storage.Map.get_base_loop
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        m q fm slots1 hash s rem entries slots = Result.ok res →
      getBaseLoopBorrow m q fm slots1 hash entries slots s rem = Result.ok res := by
  partial_induct storage.Map.get_base_loop
  intro loop ih s rem res h
  unfold getBaseLoopBorrow
  rw [storage.Map.get_base_loop]
  dsimp only at h ⊢
  split at h <;> rename_i hlt
  · simp only [hlt, ↓reduceIte]
    obtain ⟨tag, h1, h⟩ := bind_eq_ok h
    rw [h1, bind_ok]
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    simp only [core.borrow.BorrowArc, core.borrow.Borrow.Blanket.borrow',
      alloc.sync.Arc.borrow,
      core.cmp.impls.PartialEqShared.eq, Str.Insts.CoreCmpEq,
      alloc.sync.Arc.eq] at hs1 ⊢
    rw [hs1, bind_ok]
    cases s1 with
    | inl o => exact h
    | inr t =>
      rcases t with ⟨m1, t1, a, s2, i, i1, i2, b1, hs⟩
      split at hs1
      · cases Result.ok_injective hs1
      · simp only [lift, bind_ok] at hs1
        obtain ⟨s2', _, hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inr o => cases Result.ok_injective hs1
        | inl _ =>
          cases Result.ok_injective hs1
          exact ih _ _ _ h
  · simp only [hlt, ↓reduceIte]; exact h

theorem lookupStrU32_ok_iff_blanket (m : storage.Map (alloc.sync.Arc Str) U32) (q : Str) (o : Option U32) :
    lookupStrU32 m q = Result.ok o ↔
      storage.Map.get
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
        (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord m q = Result.ok o := by
  unfold lookupStrU32 storage.Map.get
  rw [hashmap_get (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (B := core.borrow.BorrowArc Str) (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str]
  rw [hashmap_get (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (B := core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) (f := id) (fun _ => rfl)
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash) lawfulEq_arcStr]
  simp only [bind_ok]
  cases hfind : List.find? (fun p => decide (id p.1 = q)) m.«local».contents.entries with
  | some _ => exact Iff.rfl
  | none =>
    simp only [Option.map_none, core.option.Option.is_none]
    cases hf : m.flat with
    | none => simp [Option.isNone]
    | some val =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [hashset_contains (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (B := core.borrow.BorrowArc Str) (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str]
      rw [hashset_contains (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (B := core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) (f := id) (fun _ => rfl)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash) lawfulEq_arcStr]
      simp only [bind_ok]
      by_cases hrem : (List.find? (fun p => decide (id p.1 = q)) m.removed.map.contents.entries).isSome = true
      · simp only [hrem, ↓reduceIte]
      · simp only [hrem]
        unfold storage.Map.get_base
        simp only [hf, core.option.Option.as_ref, lift, alloc.sync.Arc.deref, bind_ok]
        cases hlk : val.lookup with
        | MappedHash slots =>
          simp only [
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash,
            lift, alloc.sync.Arc.deref, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h
            obtain ⟨slots1, h1, h⟩ := bind_eq_ok h
            obtain ⟨hash, h2, h⟩ := bind_eq_ok h
            obtain ⟨s0, h3, h⟩ := bind_eq_ok h
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            rw [h1, bind_ok, h2, bind_ok, h3, bind_ok]
            have hs1' := get_base_loop_arcStr_ok_mp _ _ _ _ _ _ _ _ _ _ hs1
            unfold getBaseLoopBlanket at hs1'
            rw [hs1', bind_ok]; exact h
          · intro h
            obtain ⟨slots1, h1, h⟩ := bind_eq_ok h
            obtain ⟨hash, h2, h⟩ := bind_eq_ok h
            obtain ⟨s0, h3, h⟩ := bind_eq_ok h
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            rw [h1, bind_ok, h2, bind_ok, h3, bind_ok]
            have hs1' := get_base_loop_arcStr_ok_mpr _ _ _ _ _ _ _ _ _ _ hs1
            unfold getBaseLoopBorrow at hs1'
            rw [hs1', bind_ok]; exact h
        | MappedDense index =>
          simp only [
            storage.StableHash.dense_id.default,
            Bool.false_eq_true, ↓reduceIte]
          apply Iff.of_eq
          congr 1
          congr 1
          funext _
          simp only [bind_ok]

theorem map_get_remove_arcStr_ok {m m' : storage.Map (alloc.sync.Arc Str) U32}
    {k : alloc.sync.Arc Str} {b : Bool}
    (h : storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m k = Result.ok (b, m'))
    (q : Str) (o : Option U32) :
    lookupStrU32 m' q = Result.ok o ↔
      (if q = k then Result.ok none else lookupStrU32 m q) = Result.ok o := by
  rw [lookupStrU32_ok_iff_blanket m' q o]
  rw [map_get_remove
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
    (P := PairArcStrU32.Insts.Leap_kernelStoragePageRecord) lawfulKey_arcStr h q]
  by_cases hqk : q = k
  · simp [hqk]
  · simp only [hqk, ↓reduceIte]
    exact (lookupStrU32_ok_iff_blanket m q o).symm

end EnterViewProof

end Layered.Stateful
