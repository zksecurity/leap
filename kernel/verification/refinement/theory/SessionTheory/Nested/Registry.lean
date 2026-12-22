module

public import SessionTheory.Nested.Keys

/-!
# Contiguous groups of annotated siblings
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd Pl : Type}

abbrev Catalogue (Hd Pl : Type) := Hd → Option (Container Hd Pl)

def Coherent (cat : Catalogue Hd Pl) : Prop :=
  (∀ hd ci, cat hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ) ∧
  ∀ hd ci hd' ci', cat hd = some ci → cat hd' = some ci' →
    ∀ (j : Nat) o, ci.siblingOccs[j]? = some o → ci'.siblingOccs[j]? = some o →
      ci.siblingOccs = ci'.siblingOccs

/-- Every member belongs to a complete, contiguous group in the original append order. -/
def Valid (cat : Catalogue Hd Pl) (reg : List (Entry Hd Pl)) : Prop :=
  (reg.map Entry.key).Nodup ∧
  ∀ e ∈ reg, ∃ hd ci ls ds es before after,
    cat hd = some ci ∧ Siblings ls ci ds es ∧ e ∈ es ∧ reg = before ++ es ++ after

variable {cat : Catalogue Hd Pl} {reg es : List (Entry Hd Pl)}
    {ls : List RawUniv} {ds : List (Tree Hd)} {ci : Container Hd Pl}

theorem Valid.nil : Valid cat List.nil := ⟨List.nodup_nil, by simp⟩

theorem Valid.position (v : Valid cat reg) {i j : Nat} {hi : i < reg.length} {hj : j < reg.length}
    (eq : reg[i].key = reg[j].key) : i = j := by
  have h := List.nodup_iff_injective_getElem.mp v.1
  have e := @h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
    (by simpa only [List.getElem_map] using eq)
  exact congrArg Fin.val e

theorem Siblings.keyAt (h : Siblings ls ci ds es) {j : Nat} (hj : j < es.length) :
    ∃ o, ci.siblingOccs[j]? = some o ∧ es[j].key = ⟨o, j, ls, ds⟩ := by
  obtain ⟨_, _, he, each⟩ := h
  exact ⟨_, List.getElem?_eq_getElem (by omega), (each ⟨j, by omega⟩).1⟩

theorem Siblings.nodup (h : Siblings ls ci ds es) : (es.map Entry.key).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  simp only [List.getElem_map] at heq
  obtain ⟨_, _, hi⟩ := h.keyAt (j := i.val) (by simpa using i.isLt)
  obtain ⟨_, _, hj⟩ := h.keyAt (j := j.val) (by simpa using j.isLt)
  rw [hi, hj] at heq
  exact Fin.ext (congrArg Key.sort heq)

/-- If one new sibling coincided with any old sibling, the old group would already
contain the requested key at the triggering sort. -/
theorem Valid.disjoint (v : Valid cat reg) (coh : Coherent cat)
    {hd : Hd} (hc : cat hd = some ci) (hs : Siblings ls ci ds es)
    (miss : ∀ e ∈ reg, e.key ≠ ⟨ci.occ, ci.sortIdx, ls, ds⟩)
    {e f : Entry Hd Pl} (he : e ∈ reg) (hf : f ∈ es) : e.key ≠ f.key := by
  intro eq
  obtain ⟨h, c, us, ps, old, pre, post, hcat, hold, hm, hreg⟩ := v.2 e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  obtain ⟨o, ho, hk⟩ := hold.keyAt hi
  obtain ⟨o', ho', hk'⟩ := hs.keyAt hj
  rw [hk, hk'] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Key.mk.inj eq
  have hv := coh.2 h c hd ci hcat hc i o ho ho'
  have hocc := coh.1 hd ci hc
  rw [← hv] at hocc
  have hlt : ci.sortIdx < old.length := by
    obtain ⟨hlen, _, heq, _⟩ := hold
    rw [heq, ← hlen]
    exact (List.getElem?_eq_some_iff.mp hocc).choose
  obtain ⟨x, hx, hkey⟩ := hold.keyAt hlt
  have hx' := Option.some.inj (hx.symm.trans hocc)
  apply miss old[ci.sortIdx] _ (by rw [hkey, hx'])
  rw [hreg]
  exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))

theorem Valid.append (v : Valid cat reg) (coh : Coherent cat)
    {hd : Hd} (hc : cat hd = some ci) (hs : Siblings ls ci ds es)
    (miss : ∀ e ∈ reg, e.key ≠ ⟨ci.occ, ci.sortIdx, ls, ds⟩) :
    Valid cat (reg ++ es) := by
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨v.1, hs.nodup, ?_⟩
    intro k hk l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
    exact v.disjoint coh hc hs miss he hf
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h, c, us, ps, old, pre, post, hcat, hold, hm, hreg⟩ := v.2 e he
      exact ⟨h, c, us, ps, old, pre, post ++ es, hcat, hold, hm, by rw [hreg, List.append_assoc]⟩
    · exact ⟨hd, ci, ls, ds, es, reg, List.nil, hc, hs, he, by simp⟩

end Leap.SessionTheory.Nested
