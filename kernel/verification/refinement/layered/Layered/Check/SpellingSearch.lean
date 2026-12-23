import Layered.Check.EnvInvariant
import LeapRefinement.Fixpoint
import LeapRefinement.Terms.NodeEq

/-! # Lookup in the kernel's fixed spelling table -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

private theorem searchTotal {T : Type _} {cmp : T → T → Result Ordering}
    (total : ∀ a b, ∃ ord, cmp a b = Result.ok ord) (xs : List T) (target : T)
    (base size : Nat) (bound : base + size ≤ xs.length) :
    ∃ r, StdModel.binarySearchAux cmp xs target base size bound = Result.ok r ∧
      (∀ i, r = .Ok i → i < xs.length) ∧ (∀ i, r = .Err i → i ≤ xs.length) := by
  rw [StdModel.binarySearchAux]
  split
  · refine ⟨_, rfl, ?_, ?_⟩ <;> intro i h <;> cases h
    omega
  split
  · dsimp only
    obtain ⟨ord, hOrd⟩ := total _ target
    rw [hOrd, bind_ok]
    exact searchTotal total xs target _ _ _
  · obtain ⟨ord, hOrd⟩ := total _ target
    rw [hOrd, bind_ok]
    cases ord <;> refine ⟨_, rfl, ?_, ?_⟩ <;> intro i h <;> cases h <;> omega
termination_by size
decreasing_by omega

private theorem searchHit {T : Type _} {cmp : T → T → Result Ordering}
    (identifies : ∀ a b, cmp a b = Result.ok .eq → a = b) (xs : List T) (target : T)
    (base size : Nat) (bound : base + size ≤ xs.length) (idx : Nat)
    (h : StdModel.binarySearchAux cmp xs target base size bound = Result.ok (.Ok idx)) :
    xs[idx]? = some target := by
  rw [StdModel.binarySearchAux] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · dsimp only at h
    obtain ⟨ord, _, rest⟩ := bind_eq_ok h
    exact searchHit identifies xs target _ _ _ idx rest
  · obtain ⟨ord, eq, rest⟩ := bind_eq_ok h
    cases ord <;> cases Result.ok_injective rest
    rw [List.getElem?_eq_getElem (by omega), identifies _ _ eq]
termination_by size
decreasing_by omega

/-- The search for the spelling at position `k` of the sorted table of 31 spellings finds it. -/
private abbrev SpellingSearchAt (k : Nat) (hk : k < 31) : Prop :=
  StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp
    synthetic.SPELLINGS.val (synthetic.SPELLINGS.val[k]'(by simpa [synthetic.SPELLINGS.property] using hk))
    0 31 (by simp [synthetic.SPELLINGS.property]) = Result.ok (.Ok k)

/-- Evaluates `SpellingSearchAt` at a literal position: six halving steps of the search. -/
local macro "spelling_search_eval" : tactic => `(tactic| (
  unfold SpellingSearchAt synthetic.SPELLINGS
  simp (disch := (rw [U32.max_eq]; decide +kernel)) only [Array.make_val, toStr_eq, toStrOfLe,
    Leap.Refinement.Terms.byteArray_toList_eq_data_toList, ← String.utf8Encode_toList]
  iterate 6
    rw [StdModel.binarySearchAux]
    simp (config := { decide := true }) only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceDIte, Shared0A.Insts.CoreCmpOrd.cmp, Str.Insts.CoreCmpOrd.cmp, bind_ok]
  rfl))

private theorem spelling_search_at_0 : SpellingSearchAt 0 (by decide) := by spelling_search_eval
private theorem spelling_search_at_1 : SpellingSearchAt 1 (by decide) := by spelling_search_eval
private theorem spelling_search_at_2 : SpellingSearchAt 2 (by decide) := by spelling_search_eval
private theorem spelling_search_at_3 : SpellingSearchAt 3 (by decide) := by spelling_search_eval
private theorem spelling_search_at_4 : SpellingSearchAt 4 (by decide) := by spelling_search_eval
private theorem spelling_search_at_5 : SpellingSearchAt 5 (by decide) := by spelling_search_eval
private theorem spelling_search_at_6 : SpellingSearchAt 6 (by decide) := by spelling_search_eval
private theorem spelling_search_at_7 : SpellingSearchAt 7 (by decide) := by spelling_search_eval
private theorem spelling_search_at_8 : SpellingSearchAt 8 (by decide) := by spelling_search_eval
private theorem spelling_search_at_9 : SpellingSearchAt 9 (by decide) := by spelling_search_eval
private theorem spelling_search_at_10 : SpellingSearchAt 10 (by decide) := by spelling_search_eval
private theorem spelling_search_at_11 : SpellingSearchAt 11 (by decide) := by spelling_search_eval
private theorem spelling_search_at_12 : SpellingSearchAt 12 (by decide) := by spelling_search_eval
private theorem spelling_search_at_13 : SpellingSearchAt 13 (by decide) := by spelling_search_eval
private theorem spelling_search_at_14 : SpellingSearchAt 14 (by decide) := by spelling_search_eval
private theorem spelling_search_at_15 : SpellingSearchAt 15 (by decide) := by spelling_search_eval
private theorem spelling_search_at_16 : SpellingSearchAt 16 (by decide) := by spelling_search_eval
private theorem spelling_search_at_17 : SpellingSearchAt 17 (by decide) := by spelling_search_eval
private theorem spelling_search_at_18 : SpellingSearchAt 18 (by decide) := by spelling_search_eval
private theorem spelling_search_at_19 : SpellingSearchAt 19 (by decide) := by spelling_search_eval
private theorem spelling_search_at_20 : SpellingSearchAt 20 (by decide) := by spelling_search_eval
private theorem spelling_search_at_21 : SpellingSearchAt 21 (by decide) := by spelling_search_eval
private theorem spelling_search_at_22 : SpellingSearchAt 22 (by decide) := by spelling_search_eval
private theorem spelling_search_at_23 : SpellingSearchAt 23 (by decide) := by spelling_search_eval
private theorem spelling_search_at_24 : SpellingSearchAt 24 (by decide) := by spelling_search_eval
private theorem spelling_search_at_25 : SpellingSearchAt 25 (by decide) := by spelling_search_eval
private theorem spelling_search_at_26 : SpellingSearchAt 26 (by decide) := by spelling_search_eval
private theorem spelling_search_at_27 : SpellingSearchAt 27 (by decide) := by spelling_search_eval
private theorem spelling_search_at_28 : SpellingSearchAt 28 (by decide) := by spelling_search_eval
private theorem spelling_search_at_29 : SpellingSearchAt 29 (by decide) := by spelling_search_eval
private theorem spelling_search_at_30 : SpellingSearchAt 30 (by decide) := by spelling_search_eval

-- the search is evaluated over the whole sorted table of 31 spellings
theorem spelling_search_indexed (i : Fin 31) :
    StdModel.binarySearchAux (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp
      synthetic.SPELLINGS.val (synthetic.SPELLINGS.val[i.val]'(by simp [synthetic.SPELLINGS.property]))
      0 31 (by simp [synthetic.SPELLINGS.property]) = Result.ok (.Ok i.val) := by
  fin_cases i
  exacts [spelling_search_at_0, spelling_search_at_1, spelling_search_at_2, spelling_search_at_3, spelling_search_at_4, spelling_search_at_5, spelling_search_at_6, spelling_search_at_7, spelling_search_at_8, spelling_search_at_9, spelling_search_at_10, spelling_search_at_11, spelling_search_at_12, spelling_search_at_13, spelling_search_at_14, spelling_search_at_15, spelling_search_at_16, spelling_search_at_17, spelling_search_at_18, spelling_search_at_19, spelling_search_at_20, spelling_search_at_21, spelling_search_at_22, spelling_search_at_23, spelling_search_at_24, spelling_search_at_25, spelling_search_at_26, spelling_search_at_27, spelling_search_at_28, spelling_search_at_29, spelling_search_at_30]

private theorem cmpByteList_eq : ∀ xs ys : List U8, StdModel.cmpByteList xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [StdModel.cmpByteList] at h
  | _ :: _, [], h => by simp [StdModel.cmpByteList] at h
  | a :: xs, b :: ys, h => by
    unfold StdModel.cmpByteList at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hab : a = b := UScalar.eq_of_val_eq (by omega)
        rw [hab, cmpByteList_eq xs ys h]

theorem synthetic_position_total_framing (text : Str) :
    ∃ o, synthetic.position text = Result.ok o ∧ ∀ idx, o = some idx → idx.val < spellingSlotCount.val := by
  unfold synthetic.position
  simp only [lift, bind_ok]
  unfold core.slice.Slice.binary_search
  have hStrTot : ∀ a b : Str, ∃ ord, (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok ord :=
    fun a b => ⟨StdModel.cmpByteList a.val b.val, rfl⟩
  have hLen : (Array.to_slice synthetic.SPELLINGS).val.length = spellingSlotCount.val := by
    simp [Array.to_slice]
  obtain ⟨r0, hr0, hOk, hErr⟩ := searchTotal hStrTot
    (Array.to_slice synthetic.SPELLINGS).val text 0 (Array.to_slice synthetic.SPELLINGS).val.length (by simp)
  rw [hr0, bind_ok]
  have hMax : spellingSlotCount.val < 2 ^ UScalarTy.Usize.numBits := spellingSlotCount.hBounds
  cases r0 with
  | Ok k =>
    have hlt : k < spellingSlotCount.val := hLen ▸ hOk k rfl
    have hltB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans hlt hMax
    refine ⟨some (UScalar.ofNatCore k hltB), ?_, fun _ h => by cases Option.some.inj h; exact hlt⟩
    dsimp only
    rw [dite_eq_left hltB, bind_ok]
    rfl
  | Err k =>
    have hle : k ≤ spellingSlotCount.val := hLen ▸ hErr k rfl
    have hltB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_of_le_of_lt hle hMax
    refine ⟨none, ?_, fun _ h => by cases h⟩
    dsimp only
    rw [dite_eq_left hltB, bind_ok]
    rfl

theorem synthetic_position_some_framing {text : Str} {idx : Usize}
    (h : synthetic.position text = Result.ok (some idx)) :
    synthetic.SPELLINGS.val[idx.val]? = some text := by
  unfold synthetic.position at h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold core.result.Result.ok at h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok idx0 =>
    cases Option.some.inj (Result.ok_injective h)
    unfold core.slice.Slice.binary_search at hr
    obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      dsimp only at hr
      split at hr
      · cases Result.ok_injective hr
      · simp at hr
    | Ok k =>
      dsimp only at hr
      split at hr
      · rename_i hklt
        cases core.result.Result.Ok.inj (Result.ok_injective hr)
        have hStrCmp : ∀ a b : Str,
            (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok .eq → a = b := by
          intro a b hab
          unfold Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd.cmp at hab
          exact (Slice.eq_iff a b).mpr (cmpByteList_eq a.val b.val (Result.ok_injective hab))
        have h0 := searchHit hStrCmp _ text _ _ _ k hr0
        simpa [Array.to_slice, UScalar.ofNatCore] using h0
      · simp at hr

end Layered.Check
