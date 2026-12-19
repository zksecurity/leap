import Layered.Check.ModuleScope
import Layered.Check.StorageBase
import LeapRefinement.Models.Host

/-! # Exact union of the parent closure words -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val vec_push_val spec_exists)

namespace Layered.Check

def ClosureHas (closure : Slice U64) (word : Nat) (mask : U64) : Prop :=
  ∃ bits, closure.val[word]? = some bits ∧ bits.bv &&& mask.bv ≠ 0

private theorem closureHas_at_word {closure : Slice U64} {word : Nat} {value mask : U64}
    (h : closure.val[word]? = some value) :
    ClosureHas closure word mask ↔ value.bv &&& mask.bv ≠ 0 := by
  constructor
  · rintro ⟨bits, atWord, bit⟩
    rw [h] at atWord
    cases Option.some.inj atWord
    exact bit
  · exact fun bit => ⟨value, h, bit⟩

private def ownerRemainder (owner : U32) : U32 :=
  U32.ofNat (owner.val % 64) (Nat.le_trans (by omega : owner.val % 64 ≤ 63) (by decide))

/-- The mask that the kernel uses for one module ordinal. -/
def ownerBit (owner : U32) : U64 := U64.wrapping_shl 1#u64 (ownerRemainder owner)

theorem includes_iff_closureHas {views : parse.views.ModuleViews} {cur owner : U32}
    {closure : alloc.vec.Vec U64}
    (stored : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
      (UScalar.cast .Usize cur) = Result.ok closure) :
    parse.views.ModuleViews.includes views cur owner = Result.ok true ↔
      ClosureHas closure.deref (owner.val / 64) (ownerBit owner) := by
  unfold parse.views.ModuleViews.includes
  simp only [lift, bind_ok, stored]
  obtain ⟨word, hWord, wordVal⟩ :=
    UScalar.div_spec (UScalar.cast .Usize owner) (y := 64#usize) (by scalar_tac)
  have castVal : (UScalar.cast .Usize owner).val = owner.val := by scalar_tac
  have wordAt : word.val = owner.val / 64 := by
    have sixtyFour : (64#usize).val = 64 := rfl
    simpa only [castVal, sixtyFour] using wordVal
  rw [hWord, bind_ok, ← wordAt]
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
  simp only [bind_ok]
  cases hCell : closure.deref.val[word.val]? with
  | none => simp [hCell, ClosureHas, core.option.Option.is_some_and]
  | some bits =>
    obtain ⟨rem, hRem, remVal⟩ := spec_exists (UScalar.rem_spec owner (y := 64#u32) (by decide))
    have bitAt : rem = ownerRemainder owner := by
      apply UScalar.eq_of_val_eq
      exact remVal
    simp only [core.option.Option.is_some_and,
      parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once,
      hRem, bind_ok, lift, Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand]
    rw [closureHas_at_word hCell, bitAt]
    change Result.ok ((bits &&& ownerBit owner) != 0#u64) = Result.ok true ↔
      bits.bv &&& (ownerBit owner).bv ≠ 0
    simp only [Result.ok.injEq, bne_iff_ne]
    change _ ↔ (bits &&& ownerBit owner).bv ≠ (0#u64).bv
    exact not_congr ⟨congrArg UScalar.bv, fun same =>
      UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩

private theorem ownerBit_bv (owner : U32) :
    (ownerBit owner).bv = (1 : BitVec 64) <<< (owner.val % 64) := by
  rw [ownerBit, U64.wrapping_shl_bv_eq]
  change (1 : BitVec 64) <<< ((owner.val % 64) % 64) = _
  rw [Nat.mod_mod]

private theorem singleBit_read {i k : Nat} (hi : i < 64) :
    ((1 : BitVec 64) <<< k).getLsbD i = decide (i = k) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases same : i = k
  · simp [same]
  · by_cases low : i < k
    · simp [low, same]
    · have positive : i - k ≠ 0 := by omega
      simp [positive, same]

private theorem singleBit_overlap {a b : Nat} (bound : a < 64) :
    (((1 : BitVec 64) <<< a) &&& ((1 : BitVec 64) <<< b)) ≠ 0 ↔ a = b := by
  constructor
  · intro nonzero
    by_contra distinct
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, singleBit_read hi, singleBit_read hi]
    by_cases same : i = a
    · subst i
      simp [distinct]
    · simp [same]
  · rintro rfl zero
    have atBit := congrArg (fun x : BitVec 64 => x.getLsbD a) zero
    rw [BitVec.getLsbD_and, singleBit_read bound] at atBit
    simp at atBit

private theorem updateClosureHas {before after : Slice U64} {i : Usize} {prev incoming mask : U64}
    (read : Slice.index_usize before i = Result.ok prev)
    (update : Slice.update before i (prev ||| incoming) = Result.ok after) (word : Nat) :
    ClosureHas after word mask ↔
      ClosureHas before word mask ∨ (word = i.val ∧ incoming.bv &&& mask.bv ≠ 0) := by
  obtain ⟨bound, hPrev⟩ := slice_index_val read
  have beforeCell : before.val[i.val]? = some prev := by
    rw [List.getElem?_eq_getElem bound, hPrev]
  have updated : after.val = before.val.set i.val (prev ||| incoming) := by
    unfold Slice.update at update
    rw [beforeCell] at update
    cases Result.ok_injective update
    simp only [Slice.from_val]
  by_cases same : word = i.val
  · subst same
    have afterCell : after.val[i.val]? = some (prev ||| incoming) := by
      rw [updated, List.getElem?_set_self bound]
    rw [closureHas_at_word afterCell, closureHas_at_word beforeCell]
    simp only [true_and]
    change (prev.bv ||| incoming.bv) &&& mask.bv ≠ 0 ↔
      prev.bv &&& mask.bv ≠ 0 ∨ incoming.bv &&& mask.bv ≠ 0
    rw [BitVec.and_or_distrib_right]
    exact (not_congr BitVec.or_eq_zero_iff).trans not_and_or
  · simp [ClosureHas, updated, List.getElem?_set_ne (Ne.symm same), same]

private theorem union_closure_loop_has (imported : Slice U64) (word : Nat) (mask : U64) :
    ∀ (closure after : Slice U64) (i : Usize),
      parse.views.union_closure_loop imported closure i = Result.ok after →
      (ClosureHas after word mask ↔ ClosureHas closure word mask ∨
        (i.val ≤ word ∧ ClosureHas imported word mask)) := by
  partial_induct parse.views.union_closure_loop
  intro loop ih closure after i h
  dsimp only at h
  by_cases more : i < Slice.len imported
  · simp only [more, ↓reduceIte] at h
    obtain ⟨incoming, hIncoming, h⟩ := bind_eq_ok h
    obtain ⟨prev, hPrev, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨next, hNext, h⟩ := bind_eq_ok h
    obtain ⟨bound, hWord⟩ := slice_index_val hIncoming
    have succ := usize_wrapping_succ_val i bound (by scalar_tac)
    rw [ih next after _ h, updateClosureHas hPrev hNext, succ]
    by_cases same : word = i.val
    · subst same
      have importedCell : imported.val[i.val]? = some incoming := by
        rw [List.getElem?_eq_getElem bound, hWord]
      simp [ClosureHas, importedCell]
    · have threshold : i.val + 1 ≤ word ↔ i.val ≤ word := by omega
      simp [same, threshold]
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    have done : imported.val.length ≤ i.val := by
      change ¬ i.val < (Slice.len imported).val at more
      simpa only [Slice.len_val] using Nat.le_of_not_gt more
    have absent : i.val ≤ word → ¬ ClosureHas imported word mask := by
      intro taken
      rw [ClosureHas, List.getElem?_eq_none (done.trans taken)]
      simp
    tauto

/-- A bit occurs in the resulting closure exactly when it occurs in either input closure. -/
theorem union_closure_has {closure imported after : Slice U64}
    (h : parse.views.union_closure closure imported = Result.ok after) (word : Nat) (mask : U64) :
    ClosureHas after word mask ↔ ClosureHas closure word mask ∨ ClosureHas imported word mask := by
  simpa using union_closure_loop_has imported word mask closure after 0#usize h

/-- A successful parent loop visits the imports in order and unions exactly their stored closures. -/
theorem add_module_loop_parents (imports : Slice U32) (views : parse.views.ModuleViews) (moduleIndex : U32) :
    ∀ (closure closure' : alloc.vec.Vec U64) (parents parents' : alloc.vec.Vec U32)
      (i : Usize) (views' : parse.views.ModuleViews),
      parse.views.ModuleViews.add_module_loop imports views moduleIndex closure parents i =
        Result.ok (.inr (views', closure', parents')) →
      ∃ remaining : List (U32 × alloc.vec.Vec U64),
        views' = views ∧
        List.Forall₂ (fun key (ord, bits) =>
          moduleMapGet views.modules key = Result.ok (some ord) ∧
          storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
            (UScalar.cast .Usize ord) = Result.ok bits) (imports.val.drop i.val) remaining ∧
        parents'.val = parents.val ++ remaining.map Prod.fst ∧
        ∀ word mask, ClosureHas closure'.deref word mask ↔
          ClosureHas closure.deref word mask ∨ ∃ p ∈ remaining, ClosureHas p.2.deref word mask := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih closure closure' parents parents' i views' h
  dsimp only at h
  by_cases more : i < Slice.len imports
  · simp only [more, ↓reduceIte] at h
    obtain ⟨parent, hParent, h⟩ := bind_eq_ok h
    obtain ⟨ordinal, hOrdinal, h⟩ := bind_eq_ok h
    cases ordinal with
    | none =>
      iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some ord =>
      obtain ⟨parents₁, hPush, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨bits, hBits, h⟩ := bind_eq_ok h
      obtain ⟨merged, hUnion, h⟩ := bind_eq_ok h
      obtain ⟨remaining, rfl, hLookup, hParents, hClosure⟩ :=
        ih _ closure' parents₁ parents' _ views' h
      obtain ⟨bound, hKey⟩ := slice_index_val hParent
      have succ := usize_wrapping_succ_val i bound (by scalar_tac)
      refine ⟨(ord, bits) :: remaining, rfl, ?_, ?_, ?_⟩
      · rw [succ] at hLookup
        rw [List.drop_eq_getElem_cons bound, ← hKey]
        exact .cons ⟨hOrdinal, hBits⟩ hLookup
      · rw [hParents, vec_push_val hPush, List.append_assoc]
        rfl
      · intro word mask
        rw [hClosure word mask]
        have hMerge := union_closure_has hUnion word mask
        simp only [ClosureHas, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hMerge ⊢
        rw [hMerge]
        constructor
        · rintro ((hc | hb) | ⟨p, hp, hc⟩)
          · exact .inl hc
          · exact .inr ⟨(ord, bits), List.mem_cons_self, hb⟩
          · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hc⟩
        · rintro (hc | ⟨p, hp, hc⟩)
          · exact .inl (.inl hc)
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inl (.inr hc)
            · exact .inr ⟨p, hp, hc⟩
  · simp only [more, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using Sum.inr.inj (Result.ok_injective h)
    have done : imports.val.length ≤ i.val := by
      change ¬ i.val < (Slice.len imports).val at more
      simpa only [Slice.len_val] using Nat.le_of_not_gt more
    refine ⟨[], rfl, ?_, by simp, by simp⟩
    rw [List.drop_eq_nil_of_le done]
    exact .nil

structure ModuleRegistration (before after : parse.views.ModuleViews) (moduleIndex : U32)
    (moduleName : Str) (imports : Slice U32) (ordinal : U32) where
  parents : alloc.vec.Vec U32
  closure : alloc.vec.Vec U64
  nativeIdentity : Option (alloc.sync.Arc Str)
  storedName : alloc.sync.Arc Str
  ordinalAtEnd : ordinal.val = before.closures.len.val
  indexFresh : moduleMapGet before.modules moduleIndex = Result.ok none
  parentClosures : List (U32 × alloc.vec.Vec U64)
  orderedImports : List.Forall₂ (fun key (ord, bits) =>
    moduleMapGet before.modules key = Result.ok (some ord) ∧
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord before.closures
        (UScalar.cast .Usize ord) = Result.ok bits) imports.val parentClosures
  orderedParents : parents.val = parentClosures.map Prod.fst
  nativeLookup : moduleMapGet before.native_modules moduleIndex = Result.ok nativeIdentity
  ownedName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from moduleName = Result.ok storedName
  moduleIndexInsert : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord
    before.modules moduleIndex ordinal =
      Result.ok after.modules
  nameInsert : storage.Map.insert
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
    PairArcStrU32.Insts.Leap_kernelStoragePageRecord before.ordinals_by_name storedName ordinal = Result.ok after.ordinals_by_name
  closureAppend : storage.Base.push before.closures closure = Result.ok after.closures
  identityAppend : storage.Base.push before.identities nativeIdentity = Result.ok after.identities
  nameAppend : storage.Base.push before.names storedName = Result.ok after.names
  parentAppend : storage.Base.push before.parents parents = Result.ok after.parents
  closureBits : ∀ word mask, ClosureHas closure.deref word mask ↔
    (word = ordinal.val / 64 ∧
      (((BitVec.ofNat _ 1) <<< (ordinal.val % 64)) &&& mask.bv ≠ 0)) ∨
    ∃ p ∈ parentClosures, ClosureHas p.2.deref word mask

private theorem seed_closure_bits {closure : alloc.vec.Vec U64} {size index : Usize}
    {old : U64} {write : U64 → alloc.vec.Vec U64} (bit : U64)
    (made : alloc.vec.from_elem core.clone.CloneU64 0#u64 size = Result.ok closure)
    (selected : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) closure index =
      Result.ok (old, write)) :
    ∀ word mask, ClosureHas (write (old ||| bit)).deref word mask ↔
      word = index.val ∧ bit.bv &&& mask.bv ≠ 0 := by
  have filled := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 size rfl
  rw [made, WP.spec_ok] at filled
  rw [alloc.vec.Vec.index_mut_slice_index] at selected
  unfold alloc.vec.Vec.index_mut_usize at selected
  obtain ⟨prior, hPrior, hSelected⟩ := bind_eq_ok selected
  obtain ⟨hOld, hWrite⟩ := Prod.mk.inj (Result.ok_injective hSelected)
  obtain ⟨bound, hZero⟩ := Leap.Refinement.Models.vec_index_val hPrior
  have zero : prior = 0#u64 := by
    have oldAt : closure.val[index.val]? = some prior := by
      rw [List.getElem?_eq_getElem bound, hZero]
    rw [filled.1, List.getElem?_replicate] at oldAt
    split at oldAt
    · exact (Option.some.inj oldAt).symm
    · cases oldAt
  have hOr : (0#u64 ||| bit) = bit := by
    apply UScalar.eq_of_val_eq
    exact congrArg BitVec.toNat BitVec.zero_or
  have written : (write (old ||| bit)).val = (List.replicate size.val 0#u64).set index.val bit := by
    rw [← hWrite, alloc.vec.Vec.set_val_eq, filled.1, ← hOld, zero, hOr]
  intro word mask
  unfold ClosureHas
  simp only [alloc.vec.Vec.deref, Slice.from_val, written]
  by_cases same : word = index.val
  · subst same
    have hSize : index.val < (List.replicate size.val 0#u64).length := by
      rw [← filled.1]
      exact bound
    rw [List.getElem?_set_self hSize]
    simp
  · rw [List.getElem?_set_ne (Ne.symm same), List.getElem?_replicate]
    split <;> simp [same]

theorem add_module_registration {before after : parse.views.ModuleViews} {moduleIndex : U32}
    {moduleName : Str} {imports : Slice U32} {ordinal : U32}
    (h : parse.views.ModuleViews.add_module before moduleIndex moduleName imports = Result.ok (.Ok ordinal, after)) :
    Nonempty (ModuleRegistration before after moduleIndex moduleName imports ordinal) := by
  unfold parse.views.ModuleViews.add_module at h
  obtain ⟨usedIndex, hUsedIndex, h⟩ := bind_eq_ok h
  cases usedIndex with
  | true =>
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | false =>
    have indexFresh : moduleMapGet before.modules moduleIndex = Result.ok none := by
      unfold storage.Map.contains_key at hUsedIndex
      obtain ⟨entry, found, result⟩ := bind_eq_ok hUsedIndex
      cases entry with
      | none => exact found
      | some _ => cases Result.ok_injective result
    obtain ⟨usedName, _, h⟩ := bind_eq_ok h
    cases usedName with
    | true =>
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | false =>
      obtain ⟨len, hLen, h⟩ := bind_eq_ok h
      obtain ⟨indexResult, hIndex, h⟩ := bind_eq_ok h
      obtain ⟨ordResult, hOrd, h⟩ := bind_eq_ok h
      cases ordResult with
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      | Ok ord =>
        have ordAtEnd : ord.val = before.closures.len.val := by
          unfold storage.Base.impl.len at hLen
          rw [← Result.ok_injective hLen] at hIndex
          obtain ⟨r, hr, bounds⟩ := spec_exists
            (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec before.closures.len)
          rw [hr] at hIndex
          rw [← Result.ok_injective hIndex] at hOrd
          by_cases fits : before.closures.len.val ≤ U32.max
          · obtain ⟨v, rfl, hv⟩ := bounds.1 fits
            unfold core.result.Result.map_err at hOrd
            cases Result.ok_injective hOrd
            exact hv
          · rw [bounds.2 (by omega)] at hOrd
            unfold core.result.Result.map_err at hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            cases Result.ok_injective hOrd
        simp only [lift, bind_ok] at h
        obtain ⟨words, hWords, h⟩ := bind_eq_ok h
        obtain ⟨initial, hInitial, h⟩ := bind_eq_ok h
        obtain ⟨bit, hBit, h⟩ := bind_eq_ok h
        obtain ⟨word, hWord, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, put⟩, hPut, h⟩ := bind_eq_ok h
        obtain ⟨result, hLoop, h⟩ := bind_eq_ok h
        cases result with
        | inl _ => cases Result.ok_injective h
        | inr data =>
          obtain ⟨view, closure, parents⟩ := data
          obtain ⟨parentClosures, hView, hLookup, hParents, hClosure⟩ :=
            add_module_loop_parents imports before moduleIndex _ closure _ parents 0#usize view hLoop
          dsimp only at h
          rw [hView] at h
          obtain ⟨_, hAppendClosure, h⟩ := bind_eq_ok h
          obtain ⟨nativeIdentity, hNative, h⟩ := bind_eq_ok h
          obtain ⟨cloned, hCloned, h⟩ := bind_eq_ok h
          obtain ⟨_, hAppendIdentity, h⟩ := bind_eq_ok h
          obtain ⟨_, hInsertIndex, h⟩ := bind_eq_ok h
          obtain ⟨storedName, hOwnedName, h⟩ := bind_eq_ok h
          simp only [alloc.sync.Arc.clone] at h
          obtain ⟨_, hInsertName, h⟩ := bind_eq_ok h
          obtain ⟨_, hAppendName, h⟩ := bind_eq_ok h
          obtain ⟨_, hAppendParents, h⟩ := bind_eq_ok h
          obtain ⟨hOrdinal, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          cases core.result.Result.Ok.inj hOrdinal
          have clonedEq : cloned = nativeIdentity := by
            cases nativeIdentity <;>
              simpa [core.option.OptionShared0T.cloned, core.clone.CloneArc, alloc.sync.Arc.clone]
                using hCloned.symm
          subst cloned
          have wordAt : word.val = ordinal.val / 64 := by
            obtain ⟨value, hValue, valueAt⟩ := UScalar.div_spec (UScalar.cast .Usize ordinal)
              (y := 64#usize) (by decide)
            cases Result.ok_injective (hValue.symm.trans hWord)
            have castAt : (UScalar.cast .Usize ordinal).val = ordinal.val := by scalar_tac
            have sizeAt : (64#usize).val = 64 := rfl
            rwa [castAt, sizeAt] at valueAt
          have bitAt : bit.val = ordinal.val % 64 := by
            have spec := UScalar.rem_spec ordinal (y := 64#u32) (by decide)
            rw [hBit, WP.spec_ok] at spec
            exact spec
          have shift : (U64.wrapping_shl 1#u64 bit).bv =
              (BitVec.ofNat _ 1) <<< (ordinal.val % 64) := by
            rw [U64.wrapping_shl_bv_eq, bitAt, Nat.mod_mod]
            rfl
          refine ⟨⟨parents, closure, nativeIdentity, storedName, ordAtEnd, indexFresh, parentClosures, ?_, ?_,
            hNative, hOwnedName, hInsertIndex, hInsertName, hAppendClosure, hAppendIdentity,
            hAppendName, hAppendParents, ?_⟩⟩
          · simpa using hLookup
          · simpa [alloc.vec.Vec.with_capacity] using hParents
          · intro i mask
            rw [hClosure i mask, seed_closure_bits _ hInitial hPut, wordAt, shift]

/-- The newly registered module includes itself and exactly the union of the
closures of its recorded parents. -/
theorem ModuleRegistration.includes_iff {before after : parse.views.ModuleViews}
    {moduleIndex ordinal owner : U32} {moduleName : Str} {imports : Slice U32}
    (registration : ModuleRegistration before after moduleIndex moduleName imports ordinal)
    (wellFormed : BaseLenWF before.closures) :
    parse.views.ModuleViews.includes after ordinal owner = Result.ok true ↔
      ordinal = owner ∨ ∃ p ∈ registration.parentClosures,
        ClosureHas p.2.deref (owner.val / 64) (ownerBit owner) := by
  have atOrdinal : UScalar.cast .Usize ordinal = before.closures.len := by
    apply UScalar.eq_of_val_eq
    have castVal : (UScalar.cast .Usize ordinal).val = ordinal.val := by scalar_tac
    exact castVal.trans registration.ordinalAtEnd
  have stored := (base_push_extends_and_index (r := alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord)
    wellFormed registration.closureAppend).2
  rw [← atOrdinal] at stored
  rw [includes_iff_closureHas stored, registration.closureBits]
  refine or_congr ?_ Iff.rfl
  rw [ownerBit_bv]
  change owner.val / 64 = ordinal.val / 64 ∧
    (((1 : BitVec 64) <<< (ordinal.val % 64)) &&& ((1 : BitVec 64) <<< (owner.val % 64))) ≠ 0 ↔
    ordinal = owner
  have overlap := singleBit_overlap (a := ordinal.val % 64) (b := owner.val % 64) (Nat.mod_lt _ (by decide))
  constructor
  · rintro ⟨words, bits⟩
    have offset := overlap.mp bits
    apply UScalar.eq_of_val_eq
    omega
  · rintro rfl
    exact ⟨rfl, overlap.mpr rfl⟩

private theorem parent_closure_at {before : parse.views.ModuleViews}
    {keys : List U32} {records : List (U32 × alloc.vec.Vec U64)}
    (ordered : List.Forall₂ (fun key (ord, bits) =>
      moduleMapGet before.modules key = Result.ok (some ord) ∧
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord before.closures
        (UScalar.cast .Usize ord) = Result.ok bits) keys records) :
    ∀ record ∈ records, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord before.closures
      (UScalar.cast .Usize record.1) = Result.ok record.2 := by
  induction ordered with
  | nil => simp
  | cons chosen _ ih =>
    intro record occurs
    rcases List.mem_cons.mp occurs with rfl | later
    · exact chosen.2
    · exact ih record later

/-- The immediate-parent version uses the ordered ordinals actually stored by registration. -/
theorem ModuleRegistration.includes_parents {before after : parse.views.ModuleViews}
    {moduleIndex ordinal owner : U32} {moduleName : Str} {imports : Slice U32}
    (registration : ModuleRegistration before after moduleIndex moduleName imports ordinal)
    (wellFormed : BaseLenWF before.closures) :
    parse.views.ModuleViews.includes after ordinal owner = Result.ok true ↔
      ordinal = owner ∨ ∃ parent ∈ registration.parents.val,
        parse.views.ModuleViews.includes before parent owner = Result.ok true := by
  rw [registration.includes_iff wellFormed, registration.orderedParents]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, included⟩
    exact ⟨p.1, List.mem_map_of_mem hp,
      (includes_iff_closureHas (parent_closure_at registration.orderedImports p hp)).mpr included⟩
  · rintro ⟨parent, hParent, included⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hParent
    exact ⟨p, hp, (includes_iff_closureHas (parent_closure_at registration.orderedImports p hp)).mp included⟩

private theorem includes_lookup {views : parse.views.ModuleViews} {cur owner : U32}
    (included : parse.views.ModuleViews.includes views cur owner = Result.ok true) :
    ∃ bits, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
      (UScalar.cast .Usize cur) = Result.ok bits := by
  unfold parse.views.ModuleViews.includes at included
  simp only [lift, bind_ok] at included
  obtain ⟨bits, read, _⟩ := bind_eq_ok included
  exact ⟨bits, read⟩

/-- Each registered ordinal has its closure word vector. Successful inclusion is reflexive
on registered ordinals, links only to the same ordinal or to an earlier one, and is transitive. -/
structure ClosureOrder (views : parse.views.ModuleViews) : Prop where
  length : BaseLenWF views.closures
  stored : ∀ cur : U32, cur.val < views.closures.len.val →
    ∃ bits, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
      (UScalar.cast .Usize cur) = Result.ok bits
  refl : ∀ cur : U32, cur.val < views.closures.len.val →
    parse.views.ModuleViews.includes views cur cur = Result.ok true
  earlier : ∀ {cur owner}, parse.views.ModuleViews.includes views cur owner = Result.ok true →
    owner.val ≤ cur.val
  transitive : ∀ {cur dep owner}, parse.views.ModuleViews.includes views cur dep = Result.ok true →
    parse.views.ModuleViews.includes views dep owner = Result.ok true →
    parse.views.ModuleViews.includes views cur owner = Result.ok true

theorem ClosureOrder.empty {views : parse.views.ModuleViews}
    (wf : BaseLenWF views.closures) (empty : views.closures.len.val = 0) : ClosureOrder views := by
  have absent (cur owner : U32) (h : parse.views.ModuleViews.includes views cur owner = Result.ok true) :
      False := by
    obtain ⟨_, stored⟩ := includes_lookup h
    have bound := base_index_lt wf stored
    rw [empty] at bound
    exact Nat.not_lt_zero _ bound
  exact ⟨wf, fun _ h => by omega, fun _ h => by omega, fun h => (absent _ _ h).elim, fun h _ => (absent _ _ h).elim⟩

/-- Registration extends the ordered dependency relation with the new module's
actual parent closure union. -/
theorem ModuleRegistration.closureOrder {before after : parse.views.ModuleViews}
    {moduleIndex ordinal : U32} {moduleName : Str} {imports : Slice U32}
    (register : ModuleRegistration before after moduleIndex moduleName imports ordinal)
    (prior : ClosureOrder before) : ClosureOrder after := by
  obtain ⟨growth, newStored⟩ := base_push_extends_and_index prior.length register.closureAppend
  have newLength := base_push_len_succ register.closureAppend
  have newAtEnd := register.ordinalAtEnd
  have oldIncludes (cur owner : U32) (bound : cur.val < before.closures.len.val) :
      parse.views.ModuleViews.includes after cur owner = Result.ok true ↔
      parse.views.ModuleViews.includes before cur owner = Result.ok true := by
    obtain ⟨_, stored⟩ := prior.stored cur bound
    rw [includes_iff_closureHas (growth.index stored), includes_iff_closureHas stored]
  have atBound {cur owner : U32}
      (included : parse.views.ModuleViews.includes after cur owner = Result.ok true) :
      cur.val < after.closures.len.val := by
    obtain ⟨_, stored⟩ := includes_lookup included
    have cast : (UScalar.cast .Usize cur).val = cur.val := by scalar_tac
    simpa only [cast] using base_index_lt growth.2.1 stored
  have parentBound (p : U32) (member : p ∈ register.parents.val) :
      p.val < before.closures.len.val := by
    rw [register.orderedParents] at member
    obtain ⟨record, hRecord, rfl⟩ := List.mem_map.mp member
    have cast : (UScalar.cast .Usize record.1).val = record.1.val := by scalar_tac
    simpa only [cast] using
      base_index_lt prior.length (parent_closure_at register.orderedImports record hRecord)
  have below {cur owner : U32}
      (included : parse.views.ModuleViews.includes after cur owner = Result.ok true) :
      owner.val ≤ cur.val := by
    by_cases atNew : cur = ordinal
    · subst cur
      rcases (register.includes_parents prior.length).mp included with rfl | ⟨p, hp, inc⟩
      · exact Nat.le_refl _
      · have := prior.earlier inc
        have := parentBound p hp
        omega
    · have hBound := atBound included
      have hDiff : cur.val ≠ ordinal.val := fun same => atNew (UScalar.eq_of_val_eq same)
      exact prior.earlier ((oldIncludes cur owner (by omega)).mp included)
  refine ⟨growth.2.1, ?_, ?_, below, ?_⟩
  · intro cur bound
    by_cases atNew : cur = ordinal
    · subst cur
      have cast : UScalar.cast .Usize ordinal = before.closures.len := by
        apply UScalar.eq_of_val_eq
        have v : (UScalar.cast .Usize ordinal).val = ordinal.val := by scalar_tac
        exact v.trans newAtEnd
      exact ⟨register.closure, cast ▸ newStored⟩
    · have hDiff : cur.val ≠ ordinal.val := fun same => atNew (UScalar.eq_of_val_eq same)
      obtain ⟨bits, old⟩ := prior.stored cur (by omega)
      exact ⟨bits, growth.index old⟩
  · intro cur bound
    by_cases atNew : cur = ordinal
    · subst cur
      exact (register.includes_parents prior.length).mpr (.inl rfl)
    · have hDiff : cur.val ≠ ordinal.val := fun same => atNew (UScalar.eq_of_val_eq same)
      exact (oldIncludes cur cur (by omega)).mpr (prior.refl cur (by omega))
  · intro cur dep owner curDep depOwner
    by_cases atNew : cur = ordinal
    · subst cur
      rw [register.includes_parents prior.length] at curDep ⊢
      rcases curDep with rfl | ⟨parent, hParent, hDep⟩
      · exact (register.includes_parents prior.length).mp depOwner
      · have hLead := prior.earlier hDep
        have hBound := parentBound parent hParent
        have hOld := (oldIncludes dep owner (by omega)).mp depOwner
        exact .inr ⟨parent, hParent, prior.transitive hDep hOld⟩
    · have hBound := atBound curDep
      have hDiff : cur.val ≠ ordinal.val := fun same => atNew (UScalar.eq_of_val_eq same)
      have curBound : cur.val < before.closures.len.val := by omega
      have depBound := Nat.lt_of_le_of_lt (below curDep) curBound
      exact (oldIncludes cur owner curBound).mpr (prior.transitive
        ((oldIncludes cur dep curBound).mp curDep) ((oldIncludes dep owner depBound).mp depOwner))

theorem ClosureOrder.of_closures_eq {prior after : parse.views.ModuleViews}
    (order : ClosureOrder prior) (same : after.closures = prior.closures) : ClosureOrder after := by
  have included (a b : U32) :
      parse.views.ModuleViews.includes after a b = parse.views.ModuleViews.includes prior a b := by
    unfold parse.views.ModuleViews.includes
    rw [same]
  refine ⟨same.symm ▸ order.length, ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact order.stored
  · intro cur bound
    rw [included]
    exact order.refl cur (same ▸ bound)
  · intro cur owner link
    rw [included] at link
    exact order.earlier link
  · intro cur dep owner first rest
    rw [included]
    rw [included] at first rest
    exact order.transitive first rest

/-- Each entered module has a distinct ordinal within the allocated closure prefix. -/
def ModuleOrdinals (views : parse.views.ModuleViews) : Prop :=
  (∀ key ordinal, moduleMapGet views.modules key = Result.ok (some ordinal) → ordinal.val < views.closures.len.val) ∧
  (∀ {i j ordinal}, moduleMapGet views.modules i = Result.ok (some ordinal) →
    moduleMapGet views.modules j = Result.ok (some ordinal) → i = j)

theorem ModuleOrdinals.congr {before after : parse.views.ModuleViews}
    (prior : ModuleOrdinals before) (length : after.closures.len = before.closures.len)
    (lookups : ∀ key, moduleMapGet after.modules key = moduleMapGet before.modules key) :
    ModuleOrdinals after := by
  refine ⟨fun key ordinal found => ?_, fun {_ _ _} first second => ?_⟩
  · rw [length]
    exact prior.1 key ordinal (by simpa only [lookups] using found)
  · exact prior.2 (by simpa only [lookups] using first) (by simpa only [lookups] using second)

/-- The newly allocated ordinal is beyond every prior entry. -/
theorem ModuleRegistration.ordinals {before after : parse.views.ModuleViews}
    {key ordinal : U32} {text : Str} {imports : Slice U32}
    (registration : ModuleRegistration before after key text imports ordinal)
    (prior : ModuleOrdinals before) : ModuleOrdinals after := by
  have found (k : U32) : moduleMapGet after.modules k =
      if k = key then Result.ok (some ordinal) else moduleMapGet before.modules k :=
    map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 registration.moduleIndexInsert k
  have length := base_push_len_succ registration.closureAppend
  have atEnd := registration.ordinalAtEnd
  refine ⟨?_, ?_⟩
  · intro k o lookup
    rw [found] at lookup
    split at lookup
    · have h := Option.some.inj (Result.ok_injective lookup)
      subst o
      omega
    · have h := prior.1 k o lookup
      omega
  · intro i j o left right
    rw [found] at left right
    split at left <;> split at right
    · rename_i hi hj
      exact hi.trans hj.symm
    · have eq := Option.some.inj (Result.ok_injective left)
      have h := prior.1 j o right
      rw [← eq, atEnd] at h
      omega
    · have eq := Option.some.inj (Result.ok_injective right)
      have h := prior.1 i o left
      rw [← eq, atEnd] at h
      omega
    · exact prior.2 left right

end Layered.Check
