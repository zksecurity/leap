import LeapRefinement.Models.Host

/-!
# Paged dependency marks

An unallocated page denotes default cells. Reading and replacing a covered
cell uses its page and offset, and increasing coverage leaves all page contents
unchanged.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models

namespace Layered.Check

private theorem page_size_val : node_memo.PAGE.val = 4096 := by simp [node_memo.PAGE]

/-- Read a flag from its page, with `false` for an unwritten cell. -/
def memoFlag (memo : node_memo.NodeMemo Bool) (index : Nat) : Bool :=
  (((memo.pages.val[index / 4096]?).join).bind fun page => page.val[index % 4096]?).getD false

/-- Every cell outside the logical length reads the default. -/
def MemoTailClear (memo : node_memo.NodeMemo Bool) : Prop :=
  ∀ j : Nat, memo.len.val ≤ j → memoFlag memo j = false

theorem memo_cover_flag {memo covered : node_memo.NodeMemo Bool} {size : Usize}
    (h : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo size = Result.ok covered) :
    ∀ index, memoFlag covered index = memoFlag memo index := by
  unfold node_memo.NodeMemo.cover at h
  split at h <;> (cases Result.ok_injective h; exact fun _ => rfl)

theorem memo_cover_len {memo covered : node_memo.NodeMemo Bool} {size : Usize}
    (h : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo size = Result.ok covered) :
    memo.len.val ≤ covered.len.val := by
  unfold node_memo.NodeMemo.cover at h
  split at h
  · rename_i hlt
    cases Result.ok_injective h
    exact Nat.le_of_lt hlt
  · cases Result.ok_injective h
    exact Nat.le_refl _

theorem memo_cover_tail {memo covered : node_memo.NodeMemo Bool} {size : Usize}
    (h : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo size = Result.ok covered)
    (htail : MemoTailClear memo) : MemoTailClear covered :=
  fun _ hj => (memo_cover_flag h _).trans (htail _ ((memo_cover_len h).trans hj))

private theorem memo_div {index page : Usize} (h : index / node_memo.PAGE = Result.ok page) :
    page.val = index.val / 4096 := by
  obtain ⟨q, hq, hv⟩ := UScalar.div_spec index (y := node_memo.PAGE) (by rw [page_size_val]; decide)
  have : q = page := Result.ok_injective (hq.symm.trans h)
  simpa only [this, page_size_val] using hv

private theorem memo_rem {index offset : Usize} (h : index % node_memo.PAGE = Result.ok offset) :
    offset.val = index.val % 4096 := by
  have hs := UScalar.rem_spec index (y := node_memo.PAGE) (by rw [page_size_val]; decide)
  rw [h, WP.spec_ok, page_size_val] at hs
  exact hs

private theorem vec_read {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  obtain ⟨hi, rfl⟩ := vec_index_val h
  exact List.getElem?_eq_getElem hi

private theorem vec_write {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨old, read, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hi, rfl⟩ := vec_index_val read
  exact ⟨List.getElem?_eq_getElem hi, alloc.vec.Vec.set_val_eq v i⟩

theorem memo_get_flag {memo : node_memo.NodeMemo Bool} {index : Usize} {flag : Bool}
    (h : node_memo.NodeMemo.get core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index = Result.ok flag) :
    flag = memoFlag memo index.val := by
  unfold node_memo.NodeMemo.get at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pageId, divided, h⟩ := bind_eq_ok h
  rw [slice_get_usize_spec, bind_ok] at h
  simp only [alloc.vec.Vec.deref, Slice.from_val] at h
  have hpage := memo_div divided
  unfold memoFlag
  rw [← hpage]
  cases hp : memo.pages.val[pageId.val]? with
  | none =>
    rw [hp] at h
    exact (Result.ok_injective h).symm
  | some page =>
    rw [hp] at h
    cases page with
    | none => exact (Result.ok_injective h).symm
    | some page =>
      obtain ⟨offset, hr, h⟩ := bind_eq_ok h
      change flag = (page.val[index.val % 4096]?).getD false
      rw [← memo_rem hr, vec_read h]
      rfl

/-- Extending the page directory with empty slots preserves its lookup. -/
theorem memo_extend_pages {α : Type} (page : Usize) :
    ∀ (memo extended : node_memo.NodeMemo α),
      node_memo.NodeMemo.replace_loop memo page = Result.ok extended →
      extended.len = memo.len ∧
        ∀ j : Nat, (extended.pages.val[j]?).join = (memo.pages.val[j]?).join := by
  partial_induct node_memo.NodeMemo.replace_loop
  intro loop ih memo extended h
  dsimp only at h
  split at h
  · obtain ⟨pages, pushed, h⟩ := bind_eq_ok h
    obtain ⟨hlen, hread⟩ := ih _ _ h
    refine ⟨hlen, fun j => (hread j).trans ?_⟩
    change (pages.val[j]?).join = (memo.pages.val[j]?).join
    rw [vec_push_val pushed]
    by_cases hj : j < memo.pages.val.length
    · rw [List.getElem?_append_left hj]
    · have hge := Nat.le_of_not_gt hj
      rw [List.getElem?_append_right hge, List.getElem?_eq_none hge]
      cases j - memo.pages.val.length <;> rfl
  · cases Result.ok_injective h
    exact ⟨rfl, fun _ => rfl⟩

/-- Replacing a covered flag returns its old reading and changes only that cell. -/
theorem memo_replace_flag {memo updated : node_memo.NodeMemo Bool}
    {index : Usize} {value old : Bool}
    (h : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index value =
      Result.ok (old, updated)) :
    old = memoFlag memo index.val ∧ updated.len = memo.len ∧
      ∀ j : Nat, memoFlag updated j = if j = index.val then value else memoFlag memo j := by
  unfold node_memo.NodeMemo.replace at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pageId, hdiv, h⟩ := bind_eq_ok h
  obtain ⟨extended, hext, h⟩ := bind_eq_ok h
  obtain ⟨hlen, hread⟩ := memo_extend_pages pageId memo extended hext
  obtain ⟨before, hbefore, h⟩ := bind_eq_ok h
  obtain ⟨pages, hfilled, h⟩ := bind_eq_ok h
  obtain ⟨⟨page, writePage⟩, hwritePage, h⟩ := bind_eq_ok h
  cases page with
  | none => simp at h
  | some page =>
    obtain ⟨offset, hrem, h⟩ := bind_eq_ok h
    obtain ⟨⟨prior, writeCell⟩, hwriteCell, h⟩ := bind_eq_ok h
    obtain ⟨priorRead, setCell⟩ := vec_write hwriteCell
    obtain ⟨pageRead, setPage⟩ := vec_write hwritePage
    have beforeRead := vec_read hbefore
    have pageEq := memo_div hdiv
    have offsetEq := memo_rem hrem
    have prep :
        (∀ p : Nat, p ≠ pageId.val →
          (pages.val[p]?).join = (memo.pages.val[p]?).join) ∧
        (∀ k : Nat, (page.val[k]?).getD false =
          (((memo.pages.val[pageId.val]?).join).bind fun p => p.val[k]?).getD false) := by
      cases before with
      | some original =>
        simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at hfilled
        cases Result.ok_injective hfilled
        have same : page = original := by rw [pageRead] at beforeRead; simpa using beforeRead
        subst page
        refine ⟨fun p _ => hread p, fun k => ?_⟩
        rw [← hread _, beforeRead]
        rfl
      | none =>
        simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at hfilled
        obtain ⟨d, hd, hfilled⟩ := bind_eq_ok hfilled
        obtain ⟨blank, hblank, hfilled⟩ := bind_eq_ok hfilled
        obtain ⟨⟨_, back⟩, hback, hfilled⟩ := bind_eq_ok hfilled
        obtain ⟨_, setBlank⟩ := vec_write hback
        cases Result.ok_injective hfilled
        have hknown := (List.getElem?_eq_some_iff.mp beforeRead).1
        rw [setBlank, List.getElem?_set_self hknown] at pageRead
        have same : blank = page := by simpa using pageRead
        subst blank
        have zeroes := alloc.vec.from_elem_spec core.marker.CopyBool.cloneInst d node_memo.PAGE (by rfl)
        rw [hblank, WP.spec_ok] at zeroes
        have hd' : d = false := (Result.ok_injective hd).symm
        refine ⟨fun p hp => ?_, fun k => ?_⟩
        · rw [setBlank, List.getElem?_set_ne (Ne.symm hp), hread]
        · rw [zeroes.1, hd', ← hread _, beforeRead]
          simp
    simp only [core.mem.replace] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_, hlen, fun j => ?_⟩
    · have hprev := prep.2 offset.val
      rw [priorRead] at hprev
      simpa only [Option.getD_some, memoFlag, ← pageEq, ← offsetEq] using hprev
    · unfold memoFlag
      simp only [setPage]
      by_cases hp : j / 4096 = pageId.val
      · rw [hp, List.getElem?_set_self (List.getElem?_eq_some_iff.mp pageRead).1]
        change ((writeCell value).val[j % 4096]?).getD false = _
        rw [setCell]
        by_cases hc : j % 4096 = offset.val
        · have hj : j = index.val := by
            have hjd := Nat.div_add_mod j 4096
            have hid := Nat.div_add_mod index.val 4096
            rw [pageEq] at hp
            rw [offsetEq] at hc
            omega
          rw [hc, List.getElem?_set_self (List.getElem?_eq_some_iff.mp priorRead).1, ite_eq_left hj]
          rfl
        · have hj : j ≠ index.val := fun he => hc (he ▸ offsetEq.symm)
          rw [List.getElem?_set_ne (Ne.symm hc), ite_eq_right hj, prep.2]
      · have hj : j ≠ index.val := fun he => hp (he ▸ pageEq.symm)
        rw [List.getElem?_set_ne (Ne.symm hp), prep.1 _ hp, ite_eq_right hj]

theorem memo_replace_in_range {memo updated : node_memo.NodeMemo Bool}
    {index : Usize} {value old : Bool}
    (h : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index value =
      Result.ok (old, updated)) :
    index.val < memo.len.val := by
  unfold node_memo.NodeMemo.replace at h
  obtain ⟨_, guard, _⟩ := bind_eq_ok h
  by_contra hn
  simp [massert, hn] at guard

theorem memo_replace_tail {memo updated : node_memo.NodeMemo Bool}
    {index : Usize} {value old : Bool}
    (h : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index value =
      Result.ok (old, updated)) (htail : MemoTailClear memo) : MemoTailClear updated := by
  obtain ⟨_, hlen, hflag⟩ := memo_replace_flag h
  intro j hj
  rw [hlen] at hj
  have hidx := memo_replace_in_range h
  rw [hflag, ite_eq_right (by omega)]
  exact htail j hj

private theorem set_opt_none {α : Type} : ∀ (l : List α) (i : Nat), l.set_opt i none = l
  | [], _ => rfl
  | hd :: tl, i => by
    unfold List.set_opt
    split
    · rfl
    · rw [set_opt_none tl]

private theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => rfl
  | hd :: tl, i, x => by
    unfold List.set_opt
    split
    · rename_i hi
      subst hi
      rfl
    · rename_i hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel, set_opt_some tl, List.set_cons_succ]

private theorem truncate_loop_cells :
    ∀ (page : alloc.vec.Vec Bool) (k : Usize) (page' : alloc.vec.Vec Bool),
      node_memo.NodeMemo.truncate_loop Bool.Insts.CoreDefaultDefault page k = Result.ok page' →
      ∀ idx, page'.val[idx]? = if k.val ≤ idx ∧ idx < 4096 then (page.val[idx]?).map (fun _ => false)
        else page.val[idx]? := by
  partial_induct node_memo.NodeMemo.truncate_loop
  intro loop ih page k page' h idx
  dsimp only at h
  split at h
  · rename_i hk
    have hkv : k.val < 4096 := by
      have : k.val < node_memo.PAGE.val := by scalar_tac
      rwa [page_size_val] at this
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    have htf : t = false := by
      simp only [core.default.DefaultBool.default] at ht
      exact (Result.ok_injective ht).symm
    subst htf
    obtain ⟨⟨x, back⟩, hix, h⟩ := bind_eq_ok h
    obtain ⟨hx, hback⟩ := vec_write hix
    obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
    have hk1v : k1.val = k.val + 1 := by
      simp only [lift] at hk1
      rw [← Result.ok_injective hk1]
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by simp; scalar_tac)
    rw [ih _ _ _ h idx, hback, hk1v, List.getElem?_set]
    have hlt : k.val < page.val.length := (List.getElem?_eq_some_iff.mp hx).1
    by_cases hidx : k.val = idx
    · subst hidx
      simp [hlt, hkv]
    · simp only [hidx, ite_false]
      by_cases hc : k.val + 1 ≤ idx ∧ idx < 4096
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · rename_i hk
    cases Result.ok_injective h
    have hkv : 4096 ≤ k.val := by
      have : node_memo.PAGE.val ≤ k.val := by scalar_tac
      rwa [page_size_val] at this
    rw [ite_eq_right (by omega)]

private theorem memoFlag_pages {m : node_memo.NodeMemo Bool} {l : List (Option (alloc.vec.Vec Bool))}
    (hl : m.pages.val = l) (j : Nat) :
    memoFlag m j = (((l[j / 4096]?).join).bind fun page => page.val[j % 4096]?).getD false := by
  unfold memoFlag
  rw [hl]

/-- `NodeMemo::truncate` to a shorter length keeps the cells below it and clears the rest; to a length at or
above the memo's it is the identity. -/
theorem memo_truncate_flag {memo memo' : node_memo.NodeMemo Bool} {len : Usize}
    (h : node_memo.NodeMemo.truncate core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo len = Result.ok memo') :
    (memo.len.val ≤ len.val → memo' = memo) ∧
      (len.val < memo.len.val → ∀ j, memoFlag memo' j = if j < len.val then memoFlag memo j else false) := by
  unfold node_memo.NodeMemo.truncate at h
  split at h
  · rename_i hge
    cases Result.ok_injective h
    exact ⟨fun _ => rfl, fun hlt => absurd hlt (by scalar_tac)⟩
  rename_i hlt0
  have hlt : len.val < memo.len.val := by scalar_tac
  refine ⟨fun hle => absurd hlt (by omega), fun _ j => ?_⟩
  obtain ⟨at_, hat, h⟩ := bind_eq_ok h
  have hatv := memo_div hat
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hiv := memo_rem hi
  obtain ⟨keep, hkeep, h⟩ := bind_eq_ok h
  have hkeepv : keep.val = if i.val = 0 then at_.val else at_.val + 1 := by
    split at hkeep
    · rename_i hi0
      cases Result.ok_injective hkeep
      rw [ite_eq_left (by rw [hi0]; rfl)]
    · rename_i hi0
      cases Result.ok_injective hkeep
      rw [ite_eq_right (fun h0 => hi0 (UScalar.eq_of_val_eq (by rw [h0]; rfl)))]
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by simp; scalar_tac)
  clear hkeep
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  simp only [alloc.vec.Vec.truncate] at hv
  have hvv : v.val = memo.pages.val.take keep.val := by
    rw [← Result.ok_injective hv, alloc.vec.Vec.from_val]
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hi1v := memo_rem hi1
  set P := memo.pages.val with hP
  have hq := Nat.div_add_mod j 4096
  have hql := Nat.div_add_mod len.val 4096
  have hr := Nat.mod_lt j (show 0 < 4096 by decide)
  have hrl := Nat.mod_lt len.val (show 0 < 4096 by decide)
  rw [memoFlag_pages (rfl : memo.pages.val = P)]
  by_cases hi0' : i.val = 0
  · rw [ite_eq_left hi0'] at hkeepv
    rw [hkeepv] at hvv
    have hi1z : (i1 != 0#usize) = false := by
      have : i1 = 0#usize := UScalar.eq_of_val_eq (by rw [hi1v, ← hiv, hi0']; rfl)
      rw [this]; rfl
    rw [hi1z] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    rw [memoFlag_pages hvv]
    by_cases hj : j < len.val
    · rw [ite_eq_left hj, List.getElem?_take_of_lt (by rw [hatv]; omega)]
    · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; omega)]
      rfl
  · have hiv0 : i.val ≠ 0 := hi0'
    rw [ite_eq_right hi0'] at hkeepv
    rw [hkeepv] at hvv
    have hi1nz : (i1 != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h0
      apply hiv0
      rw [hiv, ← hi1v, h0]; rfl
    rw [hi1nz, ite_eq_left rfl] at h
    obtain ⟨⟨sl, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.vec.Vec.deref_mut] at hdm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
    obtain ⟨⟨o, gback⟩, hgm, h⟩ := bind_eq_ok h
    simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut] at hgm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgm)
    have hsl : v.slice.val = P.take (at_.val + 1) := hvv
    have hget : v.slice[at_]? = P[at_.val]? := by
      simp only [Slice.getElem?_Usize_eq, hsl]
      exact List.getElem?_take_of_lt (by omega)
    have hpages : ∀ (x : Option (Option (alloc.vec.Vec Bool))),
        ({ slice := v.slice.set_opt at_ x } : alloc.vec.Vec (Option (alloc.vec.Vec Bool))).val =
          (P.take (at_.val + 1)).set_opt at_.val x := by
      intro x
      change (v.slice.set_opt at_ x).val = _
      rw [Slice.set_opt_val_eq, hsl]
    have hbelow : ∀ q, q ≠ at_.val → ((P.take (at_.val + 1)).set_opt at_.val (some none))[q]? = (P.take (at_.val + 1))[q]? := by
      intro q hq
      rw [set_opt_some, List.getElem?_set_ne (Ne.symm hq)]
    rw [hget] at h
    cases hpa : P[at_.val]? with
    | none =>
      rw [hpa] at h
      simp only at h
      cases Result.ok_injective h
      rw [memoFlag_pages ((hpages none).trans (set_opt_none _ _))]
      by_cases hj : j < len.val
      · rw [ite_eq_left hj, List.getElem?_take_of_lt (by rw [hatv]; omega)]
      · rw [ite_eq_right hj]
        by_cases hqa : j / 4096 = at_.val
        · rw [hqa, List.getElem?_take_of_lt (by omega), hpa]
          rfl
        · rw [List.getElem?_eq_none (by simp; rw [hatv] at hqa ⊢; omega)]
          rfl
    | some o1 =>
      rw [hpa] at h
      cases o1 with
      | none =>
        simp only at h
        cases Result.ok_injective h
        rw [memoFlag_pages (hpages _)]
        by_cases hqa : j / 4096 = at_.val
        · have hlen_at : at_.val < P.length := (List.getElem?_eq_some_iff.mp hpa).1
          rw [hqa, set_opt_some, List.getElem?_set_self (by simp; omega)]
          split_ifs <;> (try rw [hpa])
          rfl
        · rw [set_opt_some, List.getElem?_set_ne (Ne.symm hqa)]
          by_cases hj : j < len.val
          · rw [ite_eq_left hj, List.getElem?_take_of_lt (by rw [hatv]; rw [hatv] at hqa; omega)]
          · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; rw [hatv] at hqa ⊢; omega)]
            rfl
      | some page =>
        simp only at h
        obtain ⟨k, hk, h⟩ := bind_eq_ok h
        have hkv := memo_rem hk
        obtain ⟨page1, hpage1, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rw [memoFlag_pages (hpages _)]
        have hcells := truncate_loop_cells page k page1 hpage1
        by_cases hqa : j / 4096 = at_.val
        · have hlen_at : at_.val < P.length := (List.getElem?_eq_some_iff.mp hpa).1
          rw [hqa, set_opt_some, List.getElem?_set_self (by simp; omega)]
          simp only [Option.join_some, Option.bind_some]
          rw [hcells (j % 4096)]
          by_cases hj : j < len.val
          · rw [ite_eq_right (by rw [hkv]; rw [hatv] at hqa; omega), ite_eq_left hj, hpa]
            rfl
          · rw [ite_eq_left ⟨by rw [hkv]; rw [hatv] at hqa; omega, hr⟩, ite_eq_right hj]
            cases page.val[j % 4096]? <;> rfl
        · rw [set_opt_some, List.getElem?_set_ne (Ne.symm hqa)]
          by_cases hj : j < len.val
          · rw [ite_eq_left hj, List.getElem?_take_of_lt (by rw [hatv]; rw [hatv] at hqa; omega)]
          · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; rw [hatv] at hqa ⊢; omega)]
            rfl

/-- `NodeMemo::truncate` leaves the shorter of the two lengths. Unfold `truncate`; both branches set the length
directly. -/
theorem memo_truncate_len {memo memo' : node_memo.NodeMemo Bool} {len : Usize}
    (h : node_memo.NodeMemo.truncate core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo len = Result.ok memo') :
    memo'.len.val = min memo.len.val len.val := by
  unfold node_memo.NodeMemo.truncate at h
  split at h
  · rename_i hge
    cases Result.ok_injective h
    rw [Nat.min_eq_left (by scalar_tac : memo.len.val ≤ len.val)]
  · rename_i hlt0
    have hlt : len.val < memo.len.val := by scalar_tac
    obtain ⟨at_, -, h⟩ := bind_eq_ok h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨keep, -, h⟩ := bind_eq_ok h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨sl, back⟩, hdm, h⟩ := bind_eq_ok h
      simp only [lift, alloc.vec.Vec.deref_mut] at hdm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
      obtain ⟨⟨o, gback⟩, hgm, h⟩ := bind_eq_ok h
      cases o with
      | none =>
        simp only at h
        cases Result.ok_injective h
        rw [Nat.min_eq_right (le_of_lt hlt)]
      | some o1 =>
        cases o1 with
        | none =>
          simp only at h
          cases Result.ok_injective h
          rw [Nat.min_eq_right (le_of_lt hlt)]
        | some page =>
          obtain ⟨k, -, h⟩ := bind_eq_ok h
          obtain ⟨page1, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          rw [Nat.min_eq_right (le_of_lt hlt)]
    · cases Result.ok_injective h
      rw [Nat.min_eq_right (le_of_lt hlt)]


end Layered.Check
