module

public import SessionTheory.Nested.Agreement

/-!
# Positions in the final discovery registry
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type} {cat : Catalogue Hd Pl} {reg : List (Entry Hd Pl)}

/-- Append preserves the full entry and its interpretation at the same ordinal. -/
theorem Extends.lookup {σ τ : State Hd Pl} (h : Extends σ τ)
    (i : Nat) (hi : i < σ.1.length) :
    ∃ hj : i < τ.1.length, τ.1[i] = σ.1[i] ∧
      (eraseState τ).1[i]'(by simpa [eraseState] using hj) = σ.1[i].erase := by
  obtain ⟨added, he, _⟩ := h
  refine ⟨by rw [he, List.length_append]; omega, ?_⟩
  simp only [eraseState, List.getElem_map, he, List.getElem_append_left hi, and_self]

private theorem atOffset {pre es post : List (Entry Hd Pl)} (hs : reg = pre ++ es ++ post)
    {j : Nat} (hj : j < es.length) :
    ∃ h : pre.length + j < reg.length, reg[pre.length + j] = es[j] := by
  subst reg
  have lt : pre.length + j < (pre ++ es).length := by simp [hj]
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_left lt, List.getElem_append_right (by omega)]
  simp

/-- At each ordinal the entire sibling group projects to the specialization
specified by the source catalogue, with the original within-group index. -/
theorem Valid.origin (v : Valid cat reg) (i : Fin reg.length) :
    ∃ hd ci ls ds es pre post, cat hd = some ci ∧ Siblings ls ci ds es ∧
      reg = pre ++ es ++ post ∧ i.val = pre.length + reg[i].key.sort ∧
      SiblingsAt ls ci.erase (ds.map Tree.erase) (es.map Entry.erase) := by
  obtain ⟨hd, ci, ls, ds, es, pre, post, hc, hs, hm, he⟩ :=
    v.2 reg[i] (List.getElem_mem i.isLt)
  obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hm
  obtain ⟨hlt, ho⟩ := atOffset he hj
  have hpos : i.val = pre.length + j :=
    v.position (hi := i.isLt) (hj := hlt) (congrArg Entry.key (hj'.symm.trans ho.symm))
  obtain ⟨_, _, hk⟩ := hs.keyAt hj
  refine ⟨hd, ci, ls, ds, es, pre, post, hc, hs, he, ?_, hs.erase⟩
  rw [← hj', hk]
  exact hpos

/-- Two nonempty groups for one ordered sibling vector and the same full inputs
start at the same ordinal. Compare the first siblings, even when a later one triggered allocation. -/
theorem Valid.group_start (v : Valid cat reg)
    {ci ci' : Container Hd Pl} {ls : List RawUniv} {ds : List (Tree Hd)}
    {xs ys a b c d : List (Entry Hd Pl)}
    (hx : Siblings ls ci ds xs) (hy : Siblings ls ci' ds ys)
    (hocc : ci.siblingOccs = ci'.siblingOccs) (hne : 0 < xs.length)
    (ex : reg = a ++ xs ++ b) (ey : reg = c ++ ys ++ d) : a.length = c.length := by
  have hs : 0 < ys.length := by
    obtain ⟨ox, _, lx, _⟩ := hx
    obtain ⟨oy, _, ly, _⟩ := hy
    rw [ly, ← oy, ← hocc, ox, ← lx]
    exact hne
  obtain ⟨ox, ho, hk⟩ := hx.keyAt hne
  obtain ⟨oy, ho', hk'⟩ := hy.keyAt hs
  rw [hocc] at ho
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨hi, ha⟩ := atOffset ex hne
  obtain ⟨hj, hc⟩ := atOffset ey hs
  simp only [Nat.add_zero] at ha hc
  exact v.position (hi := hi) (hj := hj) (by rw [ha, hc, hk, hk'])

/-- Both consumers specialize the same template, but neither the template-to-member
map nor erasure has to be injective. -/
theorem Valid.specialized_position (v : Valid cat reg)
    {us : List Lean.Name} {ls : List RawUniv} {ds : List (Tree Hd)} {template : Key Hd Pl}
    {i j : Fin reg.length}
    (hi : template.specialize us ls ds = some reg[i].key)
    (hj : template.specialize us ls ds = some reg[j].key) : i = j :=
  Fin.ext (v.position (hi := i.isLt) (hj := j.isLt) (Option.some.inj (hi.symm.trans hj)))

/-- Starting with the primary seeds, discovery determines one ordered registry.
The projected queue has the same output positions, including all auxiliary copies. -/
theorem Queue.discovery {primary : List Hd} {privAt : Nat → Hd} {np : Nat} {lsB : List RawUniv}
    {seeds outs} (h : Queue cat primary privAt np lsB List.nil seeds outs reg)
    (coh : Coherent cat) (lit : LiteralKind → Hd → Prop) :
    Valid cat reg ∧
    List.Forall₂ (fun xs ys => xs.length = ys.length) (seeds ++ reg.map Entry.bodies) outs ∧
    PositiveQueue (eraseCatalogue cat) primary privAt lit np lsB List.nil
      (seeds.map (List.map Tree.erase)) (outs.map (List.map Tree.erase)) (reg.map Entry.erase) ∧
    ∀ outs' reg', Queue cat primary privAt np lsB List.nil seeds outs' reg' →
      outs = outs' ∧ reg = reg' := by
  obtain ⟨added, he, ha⟩ := h.align
  simp only [List.nil_append] at he
  refine ⟨h.valid coh .nil, he.symm ▸ ha, h.project lit coh, fun _ _ h' => ?_⟩
  exact h.agree h' coh .nil (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

end Leap.SessionTheory.Nested
