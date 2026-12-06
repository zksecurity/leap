import Kernel.Funs
import LeapRefinement.Fixpoint

/-!
# Open-Addressing Neutral-Value Index (`NeuIndex`)

Companion to `Layered/Nbe/EnvIndex.lean` for pin `9f5a5d8b4d`'s `nbe.env_index.NeuIndex`
(`src/nbe/env_index.rs:110-202`), proving probe, grow, match_capacity, insert_at, default,
and clear specifications. Route-independent, zero `ConLeche` dependency.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-- An occupied slot decodes to the neutral value handle stored in its low bits. -/
def NeuIndexHas (index : nbe.env_index.NeuIndex) (handle : nbe.V) : Prop :=
  ∃ word ∈ index.slots.val, word ≠ 0#u32 ∧ word &&& index.id_mask = handle

private theorem neu_indexed_word {slots : alloc.vec.Vec U32} {position word}
    (called : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) slots position = ok word) :
    slots.val[position.val]? = some word := by
  rw [alloc.vec.Vec.index_slice_index] at called
  unfold alloc.vec.Vec.index_usize at called
  split at called
  · simp at called
  · cases Result.ok_injective called
    assumption

/-- The result of a neutral-index probe is justified by the slot and the executed comparison. -/
def NeuProbeResult {T : Type} (predicate : core.ops.function.Fn T nbe.V Bool)
    (index : nbe.env_index.NeuIndex) (candidate : T) : table.Probe nbe.V → Prop
  | .Found handle => NeuIndexHas index handle ∧ predicate.call candidate handle = ok true
  | .Vacant slot => index.slots.val[slot.val]? = some 0#u32

theorem neu_index_probe_loop_spec {T : Type} (predicate : core.ops.function.Fn T nbe.V Bool) :
    ∀ index hash candidate mask tag position probe after,
      nbe.env_index.NeuIndex.probe_loop predicate index hash candidate mask tag position = ok (probe, after) →
      after = index ∧ NeuProbeResult predicate index candidate probe := by
  partial_induct nbe.env_index.NeuIndex.probe_loop
  intro rec ih index hash candidate mask tag position probe after called
  dsimp only at called
  obtain ⟨word, indexed, called⟩ := bind_eq_ok called
  obtain ⟨s, hs, called⟩ := bind_eq_ok called
  by_cases vacant : word = 0#u32
  · simp only [vacant, ↓reduceIte] at hs
    cases Result.ok_injective hs
    cases Result.ok_injective called
    exact ⟨rfl, by simpa only [NeuProbeResult, vacant] using neu_indexed_word indexed⟩
  · simp only [vacant, ↓reduceIte, lift, bind_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    by_cases tagged : word &&& ~~~index.id_mask = tag
    · simp only [tagged, ↓reduceIte] at hs1
      obtain ⟨agrees, compared, hs1⟩ := bind_eq_ok hs1
      cases agrees with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        exact ih _ _ _ _ _ _ _ _ called
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective called
        exact ⟨rfl, ⟨word, List.mem_of_getElem? (neu_indexed_word indexed), vacant, rfl⟩, compared⟩
    · simp only [tagged, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact ih _ _ _ _ _ _ _ _ called

/-- Structural invariant on `NeuIndex`: power-of-two-minus-one handle mask, empty slots when
`len = 0`, and at least 24 handle bits once allocated. -/
structure NeuIndexReady (index : nbe.env_index.NeuIndex) : Prop where
  width : ∃ bits, index.id_mask.val = 2 ^ bits - 1
  empty : index.len = 0#usize → ∀ word ∈ index.slots.val, word = 0#u32
  minimum : index.slots.val ≠ [] → 16777215 ≤ index.id_mask.val

private theorem neu_write_member {slots : alloc.vec.Vec U32} {position old back value word}
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) slots position =
      ok (old, back)) (member : word ∈ (back value).val) :
    word = value ∨ word ∈ slots.val := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at write
  obtain ⟨_, _, write⟩ := bind_eq_ok write
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective write)
  rw [alloc.vec.Vec.set_val_eq] at member
  exact (List.mem_or_eq_of_mem_set member).symm

/-- Growing copies occupied words from either the old iterator or the new vector. -/
private theorem neu_index_grow_loop_spec {T : Type} (hashOf : core.ops.function.Fn T nbe.V U32)
    (candidate : T) (mask : Usize) :
    ∀ iter (index : nbe.env_index.NeuIndex) after,
      nbe.env_index.NeuIndex.grow_loop0 hashOf iter index candidate mask = ok after →
      after.len = index.len ∧ after.id_mask = index.id_mask ∧
        ∀ word ∈ after.slots.val, word ≠ 0#u32 → word ∈ iter.val ∨ word ∈ index.slots.val := by
  partial_induct nbe.env_index.NeuIndex.grow_loop0
  intro rec ih iter index after called
  dsimp only at called
  obtain ⟨⟨item, next⟩, advanced, called⟩ := bind_eq_ok called
  unfold alloc.vec.into_iter.IteratorIntoIter.next at advanced
  split at advanced
  · cases Result.ok_injective advanced
    change ok index = ok after at called
    cases Result.ok_injective called
    exact ⟨rfl, rfl, fun _ member _ => .inr member⟩
  · rename_i first rest remaining
    cases Result.ok_injective advanced
    let tail : alloc.vec.into_iter.IntoIter U32 := alloc.vec.Vec.from rest (by
      have length := iter.property
      rw [remaining] at length
      simpa only [List.length_cons] using Nat.le_of_succ_le length)
    change (if first != 0#u32 then
      do
        let handle ← lift (first &&& index.id_mask)
        let hash ← hashOf.call candidate handle
        let hashAsIndex ← lift (UScalar.cast .Usize hash)
        let position ← lift (hashAsIndex &&& mask)
        let slot ← nbe.env_index.NeuIndex.grow_loop0_loop0 index mask position
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) index.slots slot
        rec tail { index with slots := back first }
      else rec tail index) = ok after at called
    by_cases vacant : first = 0#u32
    · simp only [bne_iff_ne, ite_eq_right (not_not_intro vacant)] at called
      obtain ⟨length, bits, slots⟩ := ih _ _ _ called
      refine ⟨length, bits, fun word member occupied => ?_⟩
      rcases slots word member occupied with copied | retained
      · exact .inl (by rw [remaining]; exact List.mem_cons_of_mem _ (by simpa only [tail, alloc.vec.Vec.from_val] using copied))
      · exact .inr retained
    · simp only [bne_iff_ne, ite_eq_left vacant, lift, bind_ok] at called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      obtain ⟨⟨_, back⟩, write, called⟩ := bind_eq_ok called
      obtain ⟨length, bits, slots⟩ := ih _ _ _ called
      refine ⟨length, bits, fun word member occupied => ?_⟩
      rcases slots word member occupied with copied | retained
      · exact .inl (by rw [remaining]; exact List.mem_cons_of_mem _ (by simpa only [tail, alloc.vec.Vec.from_val] using copied))
      · rcases neu_write_member write retained with same | old
        · exact .inl (by rw [remaining, same]; exact List.mem_cons_self)
        · exact .inr old

private theorem neu_and_low_bits {value mask : U32}
    (width : ∃ bits, mask.val = 2 ^ bits - 1) (bound : value.val ≤ mask.val) :
    value &&& mask = value := by
  obtain ⟨bits, bitsEq⟩ := width
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, bitsEq]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by have := Nat.two_pow_pos bits; omega)

private theorem neu_initial_mask : ∃ bits, (16777215#u32 : U32).val = 2 ^ bits - 1 :=
  ⟨24, rfl⟩

private theorem neu_or_of_low_bits {lower upper : U32}
    (width : ∃ bits, upper.val = 2 ^ bits - 1) (bound : lower.val ≤ upper.val) :
    upper ||| lower = upper := by
  have low : (lower.bv : BitVec 32) &&& upper.bv = lower.bv :=
    congrArg UScalar.bv (neu_and_low_bits width bound)
  apply UScalar.eq_of_val_eq
  change ((upper.bv : BitVec 32) ||| lower.bv).toNat = upper.bv.toNat
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have fits := BitVec.eq_of_getElem_eq_iff.mp low i hi
  simp only [BitVec.getElem_and] at fits
  simp only [BitVec.getElem_or]
  revert fits
  cases lower.bv[i] <;> cases upper.bv[i] <;> decide

private theorem neu_grow_mask_width {mask : U32} (width : ∃ bits, mask.val = 2 ^ bits - 1) :
    ∃ bits, (mask ||| 16777215#u32).val = 2 ^ bits - 1 := by
  by_cases keeps : (16777215#u32 : U32).val ≤ mask.val
  · rw [neu_or_of_low_bits width keeps]
    exact width
  · have initial := neu_or_of_low_bits neu_initial_mask (Nat.le_of_not_ge keeps)
    have commutes : mask ||| 16777215#u32 = 16777215#u32 ||| mask := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_or, Nat.or_comm]
    rw [commutes, initial]
    exact neu_initial_mask

/-- Rehashing adds no neutral handles and leaves the occupied count unchanged. -/
theorem neu_index_grow_spec {T : Type} (hashOf : core.ops.function.Fn T nbe.V U32)
    {index candidate after} (ready : NeuIndexReady index)
    (called : nbe.env_index.NeuIndex.grow hashOf index candidate = ok after) :
    NeuIndexReady after ∧ ∀ handle, NeuIndexHas after handle → NeuIndexHas index handle := by
  unfold nbe.env_index.NeuIndex.grow at called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  simp only [lift, bind_ok, core.mem.replace, alloc.vec.IntoIteratorVec.into_iter] at called
  obtain ⟨slots, allocated, called⟩ := bind_eq_ok called
  iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
  obtain ⟨_, iterating, called⟩ := bind_eq_ok called
  cases Result.ok_injective iterating
  obtain ⟨length, bits, members⟩ := neu_index_grow_loop_spec hashOf candidate _ _ _ _ called
  have filled {size} (call : alloc.vec.from_elem core.clone.CloneU32 0#u32 size = ok slots) :
      slots.val = List.replicate size.val 0#u32 := by
    have empty := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 size rfl
    rw [call, WP.spec_ok] at empty
    exact empty.1
  have empty := filled allocated
  have copied : ∀ word ∈ after.slots.val, word ≠ 0#u32 → word ∈ index.slots.val := by
    intro word member occupied
    rcases members word member occupied with original | blank
    · exact original
    · exact (occupied (List.mem_replicate.mp (empty ▸ blank)).2).elim
  have retained : ∀ word ∈ index.slots.val, word ≠ 0#u32 → after.id_mask = index.id_mask := by
    intro word member occupied
    exact bits.trans (neu_or_of_low_bits ready.width (ready.minimum (by intro empty; simp [empty] at member)))
  refine ⟨⟨bits.symm ▸ neu_grow_mask_width ready.width, ?_, ?_⟩, ?_⟩
  · intro zero word member
    by_contra occupied
    exact occupied (ready.empty (length.symm.trans zero) word (copied word member occupied))
  · intro _
    rw [bits, UScalar.val_or]
    exact Nat.right_le_or
  · rintro handle ⟨word, member, occupied, decoded⟩
    have member := copied word member occupied
    exact ⟨word, member, occupied, (retained word member occupied) ▸ decoded⟩

/-- Matching a working neutral index's capacity rehashes only the saved handles. -/
theorem neu_index_match_capacity_spec {T : Type} (hashOf : core.ops.function.Fn T nbe.V U32)
    (working : nbe.env_index.NeuIndex) (capture : T) : ∀ before after,
    nbe.env_index.NeuIndex.match_capacity hashOf before working capture = ok after →
    NeuIndexReady before →
    NeuIndexReady after ∧ ∀ handle, NeuIndexHas after handle → NeuIndexHas before handle := by
  simp only [nbe.env_index.NeuIndex.match_capacity]
  partial_induct nbe.env_index.NeuIndex.match_capacity_loop
  intro loop ih before after called ready
  dsimp only at called
  split at called
  · obtain ⟨grown, grew, called⟩ := bind_eq_ok called
    obtain ⟨grownReady, old⟩ := neu_index_grow_spec _ ready grew
    obtain ⟨afterReady, retained⟩ := ih grown after called grownReady
    exact ⟨afterReady, fun handle found => old handle (retained handle found)⟩
  · cases Result.ok_injective called
    exact ⟨ready, fun _ found => found⟩

/-- A probe makes the optional rehash before it runs the slot scan. -/
theorem neu_index_probe_call {T U : Type}
    (predicate : core.ops.function.Fn T nbe.V Bool)
    (hashOf : core.ops.function.Fn U nbe.V U32)
    {index hash candidate hashSource probe after}
    (called : nbe.env_index.NeuIndex.probe predicate hashOf index hash candidate hashSource =
      ok (probe, after)) :
    (if index.len >= index.limit then nbe.env_index.NeuIndex.grow hashOf index hashSource else ok index) =
      ok after ∧ NeuProbeResult predicate after candidate probe := by
  unfold nbe.env_index.NeuIndex.probe at called
  obtain ⟨grown, prepared, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  simp only [lift, bind_ok] at called
  obtain ⟨rfl, hit⟩ := neu_index_probe_loop_spec predicate _ _ _ _ _ _ _ _ called
  exact ⟨prepared, hit⟩

/-- A probe retains the comparison on a hit and observes a zero word on a miss. -/
theorem neu_index_probe_spec {T U : Type}
    (predicate : core.ops.function.Fn T nbe.V Bool)
    (hashOf : core.ops.function.Fn U nbe.V U32)
    {index hash candidate hashSource probe after} (ready : NeuIndexReady index)
    (called : nbe.env_index.NeuIndex.probe predicate hashOf index hash candidate hashSource =
      ok (probe, after)) :
    NeuIndexReady after ∧ (∀ handle, NeuIndexHas after handle → NeuIndexHas index handle) ∧
      NeuProbeResult predicate after candidate probe := by
  obtain ⟨prepared, hit⟩ := neu_index_probe_call predicate hashOf called
  split at prepared
  · obtain ⟨ready, retained⟩ := neu_index_grow_spec hashOf ready prepared
    exact ⟨ready, retained, hit⟩
  · cases Result.ok_injective prepared
    exact ⟨ready, fun _ hit => hit, hit⟩

private def NeuSlotsWidened (before after : List U32) (start : Nat) (keep : U32) : Prop :=
  ∀ j, after[j]? = before[j]?.map (fun word => if start ≤ j then word &&& keep else word)

private theorem neu_widen_loop_spec (keep : U32) :
    ∀ iter back after, nbe.env_index.NeuIndex.widen_loop iter back keep = ok after →
      ∃ updated, after = back updated ∧ NeuSlotsWidened iter.slice.val updated.slice.val iter.i keep := by
  partial_induct nbe.env_index.NeuIndex.widen_loop
  intro rec ih iter back after called
  dsimp only at called
  unfold core.slice.iter.IteratorIterMut.next at called
  split at called
  · rename_i inBounds
    simp only [bind_ok, lift] at called
    obtain ⟨updated, returned, slots⟩ := ih _ _ _ called
    simp only at returned slots
    refine ⟨{ updated with slice := updated.slice.setAtNat iter.i (iter.slice[iter.i] &&& keep) },
      returned, ?_⟩
    intro j
    have same := slots j
    simp only [Slice.setAtNat, Slice.from_val]
    by_cases index : j = iter.i
    · subst j
      have before : iter.slice.val[iter.i]? = some iter.slice[iter.i] :=
        List.getElem?_eq_getElem inBounds
      have after : iter.i < updated.slice.val.length := by
        have atIndex := slots iter.i
        rw [before] at atIndex
        simp only [Option.map_some, ite_eq_right (Nat.not_succ_le_self _)] at atIndex
        exact (List.getElem?_eq_some_iff.mp atIndex).1
      rw [List.getElem?_set_self after, before]
      simp only [Option.map_some, ite_eq_left (Nat.le_refl _)]
    · rw [List.getElem?_set_ne (Ne.symm index), same]
      have sameSide : iter.i + 1 ≤ j ↔ iter.i ≤ j := by omega
      simp only [sameSide]
  · rename_i atEnd
    simp only [bind_ok] at called
    cases Result.ok_injective called
    refine ⟨iter, rfl, ?_⟩
    intro j
    by_cases taken : iter.i ≤ j
    · have absent : iter.slice.val[j]? = none := List.getElem?_eq_none (by
        change ¬iter.i < iter.slice.val.length at atEnd
        omega)
      simp only [absent, Option.map_none]
    · cases iter.slice.val[j]? <;> simp [taken]

private theorem neu_widen_mask {id mask : U32} (nonzero : id ≠ 0#u32)
    (called : (core.num.U32.MAX >>> core.num.U32.leading_zeros id) = ok mask) :
    (∃ bits, mask.val = 2 ^ bits - 1) ∧ id.val ≤ mask.val := by
  have idNonzero : id.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
  have logBound : Nat.log 2 id.val < 32 := Nat.log_lt_of_lt_pow idNonzero id.bv.isLt
  have zeros : (core.num.U32.leading_zeros id).val = 32 - Nat.log 2 id.val - 1 := by
    unfold core.num.U32.leading_zeros Aeneas.Std.BitVec.leadingZeros
    have different : id.bv ≠ 0#32 := fun zero =>
      idNonzero (congrArg BitVec.toNat zero)
    change (BitVec.ofNat 32 (if id.bv = 0#32 then 32 else 32 - Nat.log 2 id.val - 1)).toNat = _
    rw [ite_eq_right different, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  change UScalar.shiftRight core.num.U32.MAX (core.num.U32.leading_zeros id).val = ok mask at called
  unfold UScalar.shiftRight at called
  split at called
  · cases Result.ok_injective called
    let bits := Nat.log 2 id.val + 1
    have atBit :
        ∀ j, (core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val).getLsbD j =
          (2 ^ bits - 1).testBit j := by
      intro j
      change ((BitVec.allOnes 32) >>> (core.num.U32.leading_zeros id).val).getLsbD j = _
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, Nat.testBit_two_pow_sub_one, zeros]
      congr 1
      apply propext
      change 32 - Nat.log 2 id.val - 1 + j < 32 ↔ j < Nat.log 2 id.val + 1
      omega
    have maskValue : (core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val).toNat =
        2 ^ bits - 1 := Nat.eq_of_testBit_eq atBit
    have covers := Nat.lt_pow_succ_log_self (by decide : 1 < 2) id.val
    refine ⟨⟨bits, maskValue⟩, ?_⟩
    change id.val ≤ (core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val).toNat
    rw [maskValue]
    exact Nat.le_sub_one_of_lt covers
  · simp at called

private theorem neu_widened_decode {word before after : U32}
    (width : ∃ bits, after.val = 2 ^ bits - 1) (bound : before.val ≤ after.val) :
    (word &&& ~~~(after ^^^ before)) &&& after = word &&& before := by
  have low : (before.bv : BitVec 32) &&& after.bv = before.bv :=
    congrArg UScalar.bv (neu_and_low_bits width bound)
  apply UScalar.eq_of_val_eq
  change (((word.bv : BitVec 32) &&& ~~~(after.bv ^^^ before.bv)) &&& after.bv).toNat =
    (word.bv &&& before.bv).toNat
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have fits := BitVec.eq_of_getElem_eq_iff.mp low i hi
  simp only [BitVec.getElem_and] at fits
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
  revert fits
  cases before.bv[i] <;> cases after.bv[i] <;> cases word.bv[i] <;> decide

private theorem neu_widen_spec {index after id}
    (_width : ∃ bits, index.id_mask.val = 2 ^ bits - 1)
    (larger : index.id_mask.val < id.val)
    (called : nbe.env_index.NeuIndex.widen index id = ok after) :
    after.len = index.len ∧ (∃ bits, after.id_mask.val = 2 ^ bits - 1) ∧
      id.val ≤ after.id_mask.val ∧ ∀ handle, NeuIndexHas after handle → NeuIndexHas index handle := by
  unfold nbe.env_index.NeuIndex.widen at called
  simp only [lift, bind_ok] at called
  obtain ⟨mask, shifted, called⟩ := bind_eq_ok called
  obtain ⟨⟨iter, rebuild⟩, prepared, called⟩ := bind_eq_ok called
  obtain ⟨output, widened, called⟩ := bind_eq_ok called
  have prepared' : iter.slice.val = index.slots.val ∧ iter.i = 0 ∧
      (∀ updated, (rebuild updated).val = updated.slice.val) := by
    simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      core.slice.Slice.iter_mut, bind_ok] at prepared
    cases Result.ok_injective prepared
    exact ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨updated, returned, slots⟩ := neu_widen_loop_spec _ _ _ _ widened
  rw [returned] at called
  cases Result.ok_injective called
  have nonzero : id ≠ 0#u32 := by intro zero; subst id; exact Nat.not_lt_zero _ larger
  obtain ⟨wide, fit⟩ := neu_widen_mask nonzero shifted
  refine ⟨rfl, wide, fit, ?_⟩
  rintro handle ⟨word, member, occupied, decoded⟩
  obtain ⟨j, indexed⟩ := List.getElem?_of_mem member
  change (rebuild updated).val[j]? = some word at indexed
  rw [prepared'.2.2, slots j, prepared'.1, prepared'.2.1] at indexed
  simp only [Nat.zero_le, ↓reduceIte] at indexed
  obtain ⟨source, previous, same⟩ := Option.map_eq_some_iff.mp indexed
  subst word
  refine ⟨source, List.mem_of_getElem? previous, ?_, ?_⟩
  · intro empty
    subst source
    apply occupied
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    change 0 &&& _ = 0
    exact Nat.zero_and _
  · exact (neu_widened_decode wide (Nat.le_trans (Nat.le_of_lt larger) fit)).symm.trans decoded

private theorem neu_inserted_spec {index after : nbe.env_index.NeuIndex}
    {position hash id old back count}
    (width : ∃ bits, index.id_mask.val = 2 ^ bits - 1)
    (minimum : 16777215 ≤ index.id_mask.val)
    (fits : id.val ≤ index.id_mask.val)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) index.slots position =
      ok (old, back))
    (length : index.len + 1#usize = ok count)
    (returned : { index with slots := back (id ||| (hash &&& ~~~index.id_mask)), len := count } = after) :
    NeuIndexReady after ∧ ∀ handle, NeuIndexHas after handle → NeuIndexHas index handle ∨ handle = id := by
  subst after
  refine ⟨⟨width, ?_, fun _ => minimum⟩, ?_⟩
  · intro zero
    have lengthSpec := UScalar.add_equiv index.len 1#usize
    rw [length] at lengthSpec
    have value := lengthSpec.2.1
    change count.val = index.len.val + 1 at value
    change count = 0#usize at zero
    rw [zero] at value
    change 0 = index.len.val + 1 at value
    omega
  · rintro handle ⟨word, member, occupied, decoded⟩
    rcases neu_write_member write member with rfl | previous
    · have low : (id.bv : BitVec 32) &&& index.id_mask.bv = id.bv :=
        congrArg UScalar.bv (neu_and_low_bits width fits)
      have separated : (id ||| (hash &&& ~~~index.id_mask)) &&& index.id_mask = id := by
        apply UScalar.eq_of_val_eq
        change ((((id.bv : BitVec 32) ||| (hash.bv &&& ~~~index.id_mask.bv)) &&&
          index.id_mask.bv).toNat) = id.bv.toNat
        congr 1
        apply BitVec.eq_of_getElem_eq
        intro i hi
        have bit := BitVec.eq_of_getElem_eq_iff.mp low i hi
        simp only [BitVec.getElem_and] at bit
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
        revert bit
        cases id.bv[i] <;> cases index.id_mask.bv[i] <;> cases hash.bv[i] <;> decide
      exact .inr (decoded.symm.trans separated)
    · exact .inl ⟨word, previous, occupied, decoded⟩

/-- A slot write retains existing handle membership or supplies the newly inserted handle. -/
theorem neu_index_insert_spec {index after position hash id}
    (ready : NeuIndexReady index) (vacant : index.slots.val[position.val]? = some 0#u32)
    (called : nbe.env_index.NeuIndex.insert_at index position hash id = ok after) :
    NeuIndexReady after ∧ ∀ handle, NeuIndexHas after handle → NeuIndexHas index handle ∨ handle = id := by
  have nonempty : index.slots.val ≠ [] := by intro empty; simp [empty] at vacant
  have minimum := ready.minimum nonempty
  unfold nbe.env_index.NeuIndex.insert_at at called
  split at called
  · rename_i larger
    simp only [lift, bind_ok] at called
    obtain ⟨wide, widened, called⟩ := bind_eq_ok called
    obtain ⟨⟨_, _⟩, write, called⟩ := bind_eq_ok called
    obtain ⟨_, length, called⟩ := bind_eq_ok called
    have large : index.id_mask.val < id.val := larger
    obtain ⟨_, width, fits, retained⟩ := neu_widen_spec ready.width large widened
    have minWide := Nat.le_trans (Nat.le_trans minimum (Nat.le_of_lt large)) fits
    obtain ⟨consistent, entries⟩ := neu_inserted_spec width minWide fits write length (Result.ok_injective called)
    exact ⟨consistent, fun handle hit => (entries handle hit).imp (retained handle) (fun same => same)⟩
  · rename_i within
    simp only [lift, bind_ok] at called
    obtain ⟨⟨_, _⟩, write, called⟩ := bind_eq_ok called
    obtain ⟨_, length, called⟩ := bind_eq_ok called
    exact neu_inserted_spec ready.width minimum (Nat.le_of_not_gt within) write length
      (Result.ok_injective called)

theorem neu_index_default_empty {index}
    (called : nbe.env_index.NeuIndex.Insts.CoreDefaultDefault.default = ok index) :
    NeuIndexReady index ∧ ∀ handle, ¬ NeuIndexHas index handle := by
  unfold nbe.env_index.NeuIndex.Insts.CoreDefaultDefault.default at called
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at called
  cases Result.ok_injective called
  exact ⟨⟨⟨0, rfl⟩, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩,
    by simp [NeuIndexHas, alloc.vec.Vec.new]⟩

theorem neu_index_clear_empty {index after} (ready : NeuIndexReady index)
    (called : nbe.env_index.NeuIndex.clear index = ok after) :
    NeuIndexReady after ∧ ∀ handle, ¬ NeuIndexHas after handle := by
  unfold nbe.env_index.NeuIndex.clear at called
  split at called
  · simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at called
    obtain ⟨slots, filled, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    have blank := core.slice.Slice.fill.spec core.clone.CloneU32 index.slots.slice 0#u32 (by exact (WP.spec_ok _).mpr rfl)
    rw [filled, WP.spec_ok] at blank
    have empty : ∀ word ∈ slots.val, word = 0#u32 := fun _ member =>
      (List.mem_replicate.mp (blank.2 ▸ member)).2
    exact ⟨⟨neu_initial_mask, fun _ => empty, fun _ => by change 16777215 ≤ 16777215; exact Nat.le_refl _⟩,
      fun _ ⟨w, member, occupied, _⟩ => occupied (empty w member)⟩
  · rename_i positive
    cases Result.ok_injective called
    have zero : index.len = 0#usize := by scalar_tac
    exact ⟨ready, fun _ ⟨word, member, occupied, _⟩ => occupied (ready.empty zero word member)⟩

end Layered.Nbe
