module

public import SessionTheory.Nested.Positions

/-!
# Recursive targets in a family of nested copies
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {reg : List (Entry Hd Pl)}
    {us : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)}

/-- Read a sibling by its sort in the complete segment, even when another
sibling triggered allocation of the group. -/
theorem Siblings.segment {ci : Container Hd Pl} {es pre post : List (Entry Hd Pl)}
    (hs : Siblings ls ci ds es) (he : reg = pre ++ es ++ post)
    (s : Fin ci.siblingOccs.length) :
    ∃ i : Fin reg.length, i.val = pre.length + s.val ∧
      reg[i].key = ⟨ci.siblingOccs[s], s.val, ls, ds⟩ := by
  obtain ⟨ho, _, hl, h⟩ := hs
  have lt : s.val < es.length := by rw [hl, ← ho]; exact s.isLt
  have hlt : pre.length + s.val < (pre ++ es).length := by simp [lt]
  subst reg
  refine ⟨⟨_, by rw [List.length_append]; exact Nat.lt_add_right _ hlt⟩, rfl, ?_⟩
  change ((pre ++ es ++ post)[pre.length + s.val]'(by rw [List.length_append]; omega)).key = _
  simp only [List.getElem_append_left hlt, List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left]
  exact (h (s.cast ho)).1

/-- The selected sibling is at the group's own offset. The full parameters
participate even when two groups have the same erased parameter vector. -/
theorem Valid.sibling_position (v : Valid cat reg)
    {ci : Container Hd Pl} {es pre post : List (Entry Hd Pl)}
    (hs : Siblings ls ci ds es) (he : reg = pre ++ es ++ post)
    (s : Fin ci.siblingOccs.length) {i : Fin reg.length}
    (hi : reg[i].key = ⟨ci.siblingOccs[s], s.val, ls, ds⟩) :
    i.val = pre.length + s.val := by
  obtain ⟨j, hj, hk⟩ := hs.segment he s
  exact (v.position (hi := i.isLt) (hj := j.isLt) (hi.trans hk.symm)).trans hj

private theorem mapM_finish {α β γ : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (g : β → γ) (h : xs.mapM f = some ys) :
    xs.mapM (fun x => (f x).map g) = some (ys.map g) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    simp [hy, ih hys]

/-- The two lists consumed by the semantic recursive-field check, in its
copy-then-instantiate order. -/
theorem Key.specialize_project {t out : Key Hd Pl}
    (h : t.specialize us ls ds = some out) :
    out.erase.containerOcc = t.erase.containerOcc ∧
    out.erase.containerSort = t.erase.containerSort ∧
    (∃ levels, t.erase.rawLevels.mapM (fun u => (univCopy us ls u).map Prod.fst) = some levels ∧
      out.erase.rawLevels = levels) ∧
    (∃ params, t.erase.abstractedParams.mapM (fun q =>
      (DExpr.copyLevels us ls q).map (DExpr.instTerms (ds.map Tree.erase) 0)) = some params ∧
      out.erase.abstractedParams = params) := by
  obtain ⟨levels, params, hl, hp, ho⟩ := Key.specialize_erase h
  rw [ho]
  exact ⟨rfl, rfl, ⟨_, hl, rfl⟩, ⟨_, mapM_finish _ hp, rfl⟩⟩

variable {p n : Nat}

/-- The installing target is a sort in the original block. Read a private
template by that ordinal before specializing it to the current group. -/
def targetKey (occ : Fin p → Pl) (template : Fin n → Key Hd Pl)
    (names : List Lean.Name) (levels : List RawUniv) (params : List (Tree Hd)) :
    Fin p ⊕ Fin n → Option (Key Hd Pl)
  | .inl s => some ⟨occ s, s.val, levels, params⟩
  | .inr a => (template a).specialize names levels params

/-- Combine the contiguous sibling segment with the family image of the
installing templates. Different templates may specialize to the same entry. -/
theorem Siblings.family {ci : Container Hd Pl} {es pre post : List (Entry Hd Pl)}
    (hs : Siblings ls ci ds es) (he : reg = pre ++ es ++ post)
    {template : Fin n → Key Hd Pl} {famAux : Fin n → Fin reg.length}
    (ha : ∀ a, (template a).specialize us ls ds = some reg[famAux a].key) :
    ∃ fam : Fin ci.siblingOccs.length ⊕ Fin n → Fin reg.length,
      (∀ s, (fam (.inl s)).val = pre.length + s.val) ∧
      (∀ a, fam (.inr a) = famAux a) ∧
      ∀ t, targetKey (fun s => ci.siblingOccs[s]) template us ls ds t = some reg[fam t].key := by
  choose sib hp hk using hs.segment he
  refine ⟨Sum.elim sib famAux, hp, fun _ => rfl, ?_⟩
  rintro (s | a)
  · exact congrArg some (hk s).symm
  · exact ha a

/-- The actual field and the family map select the same ordinal. Equality of
the source data is required before erasure. -/
theorem Valid.target_position (v : Valid cat reg)
    {occ : Fin p → Pl} {template : Fin n → Key Hd Pl}
    {fam : Fin p ⊕ Fin n → Fin reg.length}
    (hf : ∀ t, targetKey occ template us ls ds t = some reg[fam t].key)
    {src dst : Fin reg.length}
    (hl : reg[src].key.levels = ls) (hp : reg[src].key.params = ds)
    {t : Fin p ⊕ Fin n}
    (ht : targetKey occ template us reg[src].key.levels reg[src].key.params t =
      some reg[dst].key) : dst = fam t := by
  rw [hl, hp] at ht
  exact Fin.ext (v.position (hi := dst.isLt) (hj := (fam t).isLt)
    (Option.some.inj (ht.symm.trans (hf t))))

end Leap.SessionTheory.Nested
