module

public import Model.Inductive.NestedCatalogue
public import SessionTheory.Nested.RenameKeys

/-!
# Filtering and renaming an annotated catalogue

Filtering acts on keys, so it retains every occurrence of a kept name in
order. Injectivity prevents another name from shadowing the first match.
-/

@[expose] public section

namespace Model.Nested.CatalogueRows
open Leap.SessionTheory (SessionHead)
open Leap.SessionTheory.Nested

def prune (ν : Renaming) (keep : Name → Bool) (cs : CatalogueRows) : CatalogueRows :=
  (cs.filter fun r => keep r.1).map fun (n, c) =>
    (ν.f n, c.rename (SessionHead.rename ν) ν.f)

/-- At the image of any name, filtering either drops all matches or preserves the first. -/
theorem lookup_prune (ν : Renaming) (keep : Name → Bool) (cs : CatalogueRows) (n : Name) :
    lookup (prune ν keep cs) (.name (ν.f n)) =
      if keep n then (lookup cs (.name n)).map (Container.rename (SessionHead.rename ν) ν.f)
      else none := by
  induction cs with
  | nil => simp [lookup, prune]
  | cons hd tl ih =>
    obtain ⟨m, c⟩ := hd
    by_cases he : m = n
    · subst m
      cases hk : keep n with
      | false => simpa [prune, hk] using ih
      | true => simp [lookup, prune, hk]
    · have ne := beq_false_of_ne he
      have renamed := beq_false_of_ne (show ν.f m ≠ ν.f n from fun h => he (ν.inj h))
      cases hk : keep m <;>
        simp only [lookup, prune, List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.find?_cons, renamed, ne] at ih ⊢ <;> exact ih

/-- Only hits need to be retained. A miss remains a miss even for an unkept name. -/
theorem lookup_retained (ν : Renaming) (keep : Name → Bool) (cs : CatalogueRows)
    (x : SessionHead) (retain : ∀ n c, (n, c) ∈ cs → x = .name n → keep n = true) :
    lookup (prune ν keep cs) (SessionHead.rename ν x) =
      (lookup cs x).map (Container.rename (SessionHead.rename ν) ν.f) := by
  cases x with
  | priv => rfl
  | name n =>
    rw [SessionHead.rename, lookup_prune]
    cases h : lookup cs (.name n) with
    | none => simp
    | some c =>
      obtain ⟨m, eq, mem⟩ := lookup_mem h
      cases eq
      rw [ite_eq_left (retain n c mem rfl)]

private theorem source (ν : Renaming) (keep : Name → Bool) (cs : CatalogueRows)
    {x : SessionHead} {c : Container SessionHead Name} (h : lookup (prune ν keep cs) x = some c) :
    ∃ y a, lookup cs y = some a ∧ c = a.rename (SessionHead.rename ν) ν.f := by
  obtain ⟨n, rfl, mem⟩ := lookup_mem h
  obtain ⟨⟨m, b⟩, hm, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have kept : keep m = true := (List.mem_filter.mp hm).2
  rw [lookup_prune, ite_eq_left kept] at h
  obtain ⟨a, ha, hc⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, a, ha, hc.symm⟩

/-- Transport the two sibling laws using the source of each successful lookup. -/
theorem coherent_prune (ν : Renaming) (keep : Name → Bool) {cs : CatalogueRows}
    (coh : Coherent (lookup cs)) : Coherent (lookup (prune ν keep cs)) := by
  constructor
  · intro x c hc
    obtain ⟨_, a, ha, rfl⟩ := source ν keep cs hc
    simp [Container.rename, List.getElem?_map, coh.1 _ _ ha]
  · intro x c y d hc hd j o h1 h2
    obtain ⟨_, a, ha, rfl⟩ := source ν keep cs hc
    obtain ⟨_, b, hb, rfl⟩ := source ν keep cs hd
    simp only [Container.rename, List.getElem?_map, Option.map_eq_some_iff] at h1 h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨v, hv, he⟩ := h2
    have := ν.inj he
    subst v
    exact congrArg (List.map ν.f) (coh.2 _ _ _ _ ha hb j u hu hv)

end Model.Nested.CatalogueRows
