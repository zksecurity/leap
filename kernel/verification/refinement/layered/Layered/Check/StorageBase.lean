import LeapRefinement.Models.Host

/-! # Length and append equations for base storage -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Check

/-- Well-formed length invariant on `storage.Base T`: `len` equals `values.len` (when `flat = none`)
or `sealed_len + tail.len` with empty `values` (when `flat = some f`). -/
def BaseLenWF {T : Type} (b : storage.Base T) : Prop :=
  match b.flat with
  | none => b.len.val = b.values.val.length
  | some f => b.values.val = [] ∧ b.len.val = f.sealed_len.val + f.tail.val.length

/-- Append-only extension relation on `storage.Base T`: `b` extends `b₀` by pushing elements,
so `storage.Base.truncate b b₀.len` restores `b₀` verbatim. -/
def BaseExtends {T : Type} (b₀ b : storage.Base T) : Prop :=
  BaseLenWF b₀ ∧ BaseLenWF b ∧ b₀.len.val ≤ b.len.val ∧
  match b₀.flat, b.flat with
  | none, none => b₀.values.val <+: b.values.val
  | some f₀, some f =>
    f.sealed_len = f₀.sealed_len ∧ f.prefix_len = f₀.prefix_len ∧
    f.pages = f₀.pages ∧ f.chunks = f₀.chunks ∧ f₀.tail.val <+: f.tail.val
  | _, _ => False

theorem BaseLenWF.default {T : Type} {b : storage.Base T}
    (h : storage.Base.Insts.CoreDefaultDefault.default T = Result.ok b) : BaseLenWF b := by
  unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at h
  cases Result.ok_injective h
  rfl

theorem BaseExtends.refl {T : Type} {b : storage.Base T} (hwf : BaseLenWF b) : BaseExtends b b := by
  refine ⟨hwf, hwf, Nat.le_refl _, ?_⟩
  cases b.flat with
  | none => exact List.prefix_refl _
  | some _ => exact ⟨rfl, rfl, rfl, rfl, List.prefix_refl _⟩

theorem BaseExtends.trans {T : Type} {a b c : storage.Base T}
    (h1 : BaseExtends a b) (h2 : BaseExtends b c) : BaseExtends a c := by
  obtain ⟨ha, hb, hle1, hm1⟩ := h1
  obtain ⟨_, hc, hle2, hm2⟩ := h2
  refine ⟨ha, hc, Nat.le_trans hle1 hle2, ?_⟩
  cases hfa : a.flat <;> cases hfb : b.flat <;> cases hfc : c.flat <;>
    simp only [hfa, hfb, hfc] at hm1 hm2 ⊢
  · exact hm1.trans hm2
  · exact ⟨hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.1.trans hm1.2.2.1,
      hm2.2.2.2.1.trans hm1.2.2.2.1, hm1.2.2.2.2.trans hm2.2.2.2.2⟩

theorem base_push_extends_and_index {T : Type} {r : storage.PageRecord T} {b b' : storage.Base T} {x : T}
    (hwf : BaseLenWF b) (hpush : storage.Base.push b x = Result.ok b') :
    BaseExtends b b' ∧
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index r b' b.len = Result.ok x := by
  unfold storage.Base.push at hpush
  simp only [lift, bind_ok] at hpush
  obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
  cases hf : b.flat with
  | none =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Val := vec_push_val hv1
    have hlenVal : len1.val = b.len.val + 1 := uscalar_checked_add_expect_val hlen1
    have hwf0 : b.len.val = b.values.val.length := by simpa [BaseLenWF, hf] using hwf
    have hwf' : BaseLenWF { values := v1, len := len1, flat := none } := by
      simp [BaseLenWF, hlenVal, hv1Val, hwf0]
    refine ⟨⟨hwf, hwf', by dsimp only; omega, by simp [hf, hv1Val]⟩, ?_⟩
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index storage.Base.get
      core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    dsimp only [alloc.vec.Vec.deref]
    have hget : v1.val[b.len.val]? = some x := by rw [hv1Val, hwf0]; simp
    simp [hget, core.option.Option.expect]
  | some fl =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Val := vec_push_val hv1
    have hlenVal : len1.val = b.len.val + 1 := uscalar_checked_add_expect_val hlen1
    have hwf0 : b.values.val = [] ∧ b.len.val = fl.sealed_len.val + fl.tail.val.length := by
      simpa [BaseLenWF, hf] using hwf
    have hwf' : BaseLenWF { b with len := len1, flat := some { fl with tail := v1 } } := by
      simp [BaseLenWF, hwf0.1, hlenVal, hv1Val, hwf0.2, Nat.add_assoc]
    refine ⟨⟨hwf, hwf', by dsimp only; omega, by simp [hf, hv1Val]⟩, ?_⟩
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index storage.Base.get
    have hNilGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
        (alloc.vec.Vec.deref b.values) b.len = Result.ok none := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
      dsimp only [alloc.vec.Vec.deref]
      simp [hwf0.1]
    dsimp only
    rw [hNilGet]
    simp only [bind_ok, core.option.Option.is_none, Option.isNone,
      Bool.false_eq_true, ↓reduceIte]
    unfold storage.Base.get_packed core.option.Option.as_ref
    dsimp only
    have hge : b.len ≥ fl.sealed_len := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok]
    simp only [lift, bind_ok]
    have hidxVal : (b.len.wrapping_sub fl.sealed_len).val = b.len.val - fl.sealed_len.val :=
      uscalar_wrapping_sub_val b.len fl.sealed_len hge
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    dsimp only [alloc.vec.Vec.deref]
    have hget : v1.val[(b.len.wrapping_sub fl.sealed_len).val]? = some x := by
      rw [hidxVal, hwf0.2, Nat.add_sub_cancel_left, hv1Val]; simp
    simp only [bind_ok, Slice.getElem?_Usize_eq, Slice.from_val, hget, core.option.Option.expect, ofOption]

private theorem vecGet {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) v.deref i =
      Result.ok v.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    alloc.vec.Vec.deref
  simp

private theorem prefix_get_at {T : Type} {old new : List T} (extendsList : old <+: new)
    {i : Nat} (within : i < old.length) : new[i]? = old[i]? := by
  obtain ⟨suffix, rfl⟩ := extendsList
  exact List.getElem?_append_left within

/-- Appending to the owned vector or packed tail preserves reads in the old logical prefix. -/
theorem BaseExtends.get_prefix {T : Type} {r : storage.PageRecord T} {before after : storage.Base T}
    (growth : BaseExtends before after) {i : Usize} (within : i.val < before.len.val) :
    storage.Base.get r after i = storage.Base.get r before i := by
  obtain ⟨beforeWF, afterWF, _, extension⟩ := growth
  unfold storage.Base.get
  simp only [vecGet, bind_ok]
  cases hb : before.flat <;> cases ha : after.flat <;> simp only [hb, ha] at extension
  · have length : before.len.val = before.values.val.length := by simpa only [BaseLenWF, hb] using beforeWF
    rw [prefix_get_at extension (show i.val < before.values.val.length by rwa [← length])]
    simp [core.option.Option.is_none]
  · rename_i old new
    obtain ⟨sealed, prefixLen, pages, chunks, tail⟩ := extension
    have oldLayout : before.values.val = [] ∧ before.len.val = old.sealed_len.val + old.tail.val.length := by
      simpa only [BaseLenWF, hb] using beforeWF
    have newNil := (show after.values.val = [] ∧ _ by simpa only [BaseLenWF, ha] using afterWF).1
    simp only [oldLayout.1, newNil, List.getElem?_nil, core.option.Option.is_none, Option.isNone,
      Bool.false_eq_true, ↓reduceIte]
    unfold storage.Base.get_packed
    simp only [ha, hb, core.option.Option.as_ref, bind_ok, sealed, prefixLen, pages, chunks]
    split
    · rename_i inTail
      simp only [lift, bind_ok, vecGet]
      have offset : (i.wrapping_sub old.sealed_len).val = i.val - old.sealed_len.val :=
        uscalar_wrapping_sub_val i old.sealed_len inTail
      change old.sealed_len.val ≤ i.val at inTail
      exact congrArg Result.ok (prefix_get_at tail (by rw [offset]; omega))
    · rfl

private theorem prefix_get_some {T : Type} {xs ys : List T} {i : Nat} {x : T}
    (hPrefix : xs <+: ys) (selected : xs[i]? = some x) : ys[i]? = some x :=
  (prefix_get_at hPrefix (List.getElem?_eq_some_iff.mp selected).1).trans selected

/-- Extending an owned vector or packed tail keeps every existing successful lookup. -/
theorem BaseExtends.get_some {T : Type} {r : storage.PageRecord T} {before after : storage.Base T}
    (growth : BaseExtends before after) {i : Usize} {x : T}
    (found : storage.Base.get r before i = Result.ok (some x)) :
    storage.Base.get r after i = Result.ok (some x) := by
  obtain ⟨beforeWF, afterWF, _, extension⟩ := growth
  unfold storage.Base.get at found ⊢
  simp only [vecGet, bind_ok] at found ⊢
  cases hb : before.flat <;> cases ha : after.flat <;>
    simp only [hb, ha] at extension
  · cases prior : before.values.val[i.val]? with
    | none => simp [prior, hb, core.option.Option.is_none] at found
    | some priorValue =>
      rw [prior] at found
      rw [prefix_get_some extension prior]
      exact found
  · rename_i base base'
    obtain ⟨hSealed, hPrefix, hPages, hChunks, tail⟩ := extension
    have emptyBefore := (show before.values.val = [] ∧ _ by simpa [BaseLenWF, hb] using beforeWF).1
    have emptyAfter := (show after.values.val = [] ∧ _ by simpa [BaseLenWF, ha] using afterWF).1
    simp only [emptyBefore, emptyAfter, List.getElem?_nil, hb, core.option.Option.is_none,
      Option.isNone, Bool.false_eq_true, ↓reduceIte] at found ⊢
    unfold storage.Base.get_packed at found ⊢
    simp only [hb, ha, core.option.Option.as_ref, bind_ok, hSealed, hPrefix, hPages, hChunks] at found ⊢
    split at found
    · rename_i inTail
      simp only [inTail, ↓reduceIte, lift, bind_ok, vecGet]
      simp only [lift, bind_ok, vecGet] at found
      rw [prefix_get_some tail (Result.ok_injective found)]
    · rename_i inPrefix
      simpa only [inPrefix, ↓reduceIte] using found

theorem BaseExtends.index {T : Type} {r : storage.PageRecord T} {before after : storage.Base T}
    (growth : BaseExtends before after) {i : Usize} {x : T}
    (found : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index r before i = Result.ok x) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index r after i = Result.ok x := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index at found ⊢
  obtain ⟨entry, get, found⟩ := bind_eq_ok found
  cases entry with
  | none => simp [core.option.Option.expect, ofOption] at found
  | some entry => rw [growth.get_some get, bind_ok, found]

theorem base_push_len_succ {T : Type} {before after : storage.Base T} {x : T}
    (pushed : storage.Base.push before x = Result.ok after) :
    after.len.val = before.len.val + 1 := by
  unfold storage.Base.push at pushed
  simp only [lift, bind_ok] at pushed
  obtain ⟨size, added, pushed⟩ := bind_eq_ok pushed
  split at pushed <;>
    obtain ⟨_, _, pushed⟩ := bind_eq_ok pushed <;>
    cases Result.ok_injective pushed <;>
    exact uscalar_checked_add_expect_val added

theorem base_index_lt {T : Type} {r : storage.PageRecord T} {b : storage.Base T} {i : Usize} {x : T}
    (wf : BaseLenWF b) (found : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index r b i = Result.ok x) :
    i.val < b.len.val := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index at found
  obtain ⟨entry, get, found⟩ := bind_eq_ok found
  cases entry with
  | none => simp [core.option.Option.expect, ofOption] at found
  | some entry =>
    unfold storage.Base.get at get
    simp only [vecGet, bind_ok] at get
    cases flat : b.flat with
    | none =>
      have len : b.len.val = b.values.val.length := by simpa [BaseLenWF, flat] using wf
      cases h : b.values.val[i.val]? with
      | none => simp [flat, h, core.option.Option.is_none] at get
      | some v => exact len ▸ (List.getElem?_eq_some_iff.mp h).1
    | some tail =>
      obtain ⟨empty, len⟩ : b.values.val = [] ∧
          b.len.val = tail.sealed_len.val + tail.tail.val.length := by
        simpa [BaseLenWF, flat] using wf
      simp only [empty, List.getElem?_nil, flat, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ↓reduceIte] at get
      unfold storage.Base.get_packed at get
      simp only [flat, core.option.Option.as_ref, bind_ok] at get
      split at get
      · rename_i hTail
        simp only [lift, bind_ok, vecGet] at get
        have offset := uscalar_wrapping_sub_val i tail.sealed_len hTail
        have bound := (List.getElem?_eq_some_iff.mp (Result.ok_injective get)).1
        change (i.wrapping_sub tail.sealed_len).val = i.val - tail.sealed_len.val at offset
        rw [offset] at bound
        have ge : tail.sealed_len.val ≤ i.val := by scalar_tac
        omega
      · rename_i hPrefix
        have lt : i.val < tail.sealed_len.val := by scalar_tac
        omega

theorem base_truncate_restore {T : Type} {b₀ b b' : storage.Base T}
    (hext : BaseExtends b₀ b)
    (htr : storage.Base.truncate b b₀.len = Result.ok b') :
    b' = b₀ := by
  obtain ⟨hwf0, hwf, hle, hm⟩ := hext
  unfold storage.Base.truncate at htr
  cases hf0 : b₀.flat <;> cases hf : b.flat <;> simp only [hf0, hf] at hm htr
  · cases hm with | intro suf hsuf =>
    obtain ⟨v1, hv1, htr⟩ := bind_eq_ok htr
    simp only [lift, bind_ok] at htr
    cases Result.ok_injective htr
    have hwf0' : b₀.len.val = b₀.values.val.length := by simpa [BaseLenWF, hf0] using hwf0
    have hvEq : v1 = b₀.values := by
      unfold alloc.vec.Vec.truncate at hv1
      cases Result.ok_injective hv1
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.from_val]
      rw [← hsuf, hwf0', List.take_left]
    have hmin : core.cmp.impls.OrdUsize.min b.len b₀.len = b₀.len := by
      unfold core.cmp.impls.OrdUsize.min
      apply UScalar.eq_of_val_eq
      by_cases hlt : b₀.len < b.len
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have : b₀.len.val ≥ b.len.val := by scalar_tac
        omega
    cases b₀; simp only at hf0 hvEq hmin ⊢; subst hf0; simp [hvEq, hmin]
  · rename_i f₀ f
    obtain ⟨hs, hp, hpg, hch, ⟨suf, hsuf⟩⟩ := hm
    have hwf0' : b₀.values.val = [] ∧ b₀.len.val = f₀.sealed_len.val + f₀.tail.val.length := by
      simpa [BaseLenWF, hf0] using hwf0
    have hwf' : b.values.val = [] ∧ b.len.val = f.sealed_len.val + f.tail.val.length := by
      simpa [BaseLenWF, hf] using hwf
    simp only [lift, bind_ok] at htr
    obtain ⟨i, hi, htr⟩ := bind_eq_ok htr
    obtain ⟨v1, hv1, htr⟩ := bind_eq_ok htr
    cases Result.ok_injective htr
    have hiVal : i.val = f₀.tail.val.length := by
      have hsp := Usize.checked_sub_bv_spec b₀.len f.sealed_len
      cases hcs : Usize.checked_sub b₀.len f.sealed_len with
      | none => rw [hcs] at hsp; rw [hs] at hsp; omega
      | some z =>
        rw [hcs] at hsp hi
        unfold core.option.Option.expect ofOption at hi
        cases Result.ok_injective hi
        rw [hs] at hsp; omega
    have hvEq : v1 = f₀.tail := by
      unfold alloc.vec.Vec.truncate at hv1
      cases Result.ok_injective hv1
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.from_val]
      rw [← hsuf, hiVal, List.take_left]
    have hmin : core.cmp.impls.OrdUsize.min b.len b₀.len = b₀.len := by
      unfold core.cmp.impls.OrdUsize.min
      apply UScalar.eq_of_val_eq
      by_cases hlt : b₀.len < b.len
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have : b₀.len.val ≥ b.len.val := by scalar_tac
        omega
    have hvalEq : b.values = b₀.values := by
      apply alloc.vec.Vec.ext; rw [hwf'.1, hwf0'.1]
    have hfEq : ({ f with tail := v1 } : storage.Flat T) = f₀ := by
      cases f; cases f₀; simp only at hs hp hpg hch hvEq ⊢; subst hs hp hpg hch hvEq; rfl
    cases b₀; simp only at hf0 hvalEq hmin hfEq ⊢; subst hf0; rw [hvalEq, hmin, hfEq]

end Layered.Check
