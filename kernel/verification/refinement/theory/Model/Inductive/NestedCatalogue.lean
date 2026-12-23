module

public import Model.Inductive.Layout
public import SessionTheory.Nested.Registry

/-!
# Coherence of the annotated container catalogue

The former at each sibling name records its entire ordered group. The projected
catalogue and uniqueness of logical row names therefore determine the sibling
vector, independently of the annotations on the constructor trees.
-/

@[expose] public section

namespace Model.Nested
open Leap.SessionTheory (ContainerAt DExpr SessionHead)
open Leap.SessionTheory.Nested

abbrev CatalogueRows := List (Name × Container SessionHead Name)

namespace CatalogueRows

def lookup (cs : CatalogueRows) : Catalogue SessionHead Name
  | .name n => (cs.find? (·.1 == n)).map Prod.snd
  | .priv _ => none

def project (cs : CatalogueRows) : List (Name × ContainerAt SessionHead Name) :=
  cs.map fun (n, c) => (n, c.erase)

variable {cs : CatalogueRows} {rows : List Row} {primary : List Name}
    {seeds : List (List (DExpr SessionHead))} {x : SessionHead} {c : Container SessionHead Name}

theorem lookup_mem (h : lookup cs x = some c) :
    ∃ n, x = .name n ∧ (n, c) ∈ cs := by
  cases x with
  | priv => contradiction
  | name n =>
    obtain ⟨⟨m, a⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have hit := List.find?_some found
    have eq : m = n := eq_of_beq hit
    exact ⟨m, congrArg SessionHead.name eq.symm, List.mem_of_find?_eq_some found⟩

private theorem sibling_row (cat : ContainerCatalogueT rows primary (project cs) seeds)
    (h : lookup cs x = some c) {j : Nat} {o : Name} (atSlot : c.siblingOccs[j]? = some o) :
    ∃ r ∈ rows, r.name = o ∧ ∃ ni ctors rec nested res idx imp isK hasProj hasEta large,
      r.kind = .former c.nparams ni ctors rec nested c.siblingOccs res idx imp isK hasProj hasEta large := by
  obtain ⟨n, _, mem⟩ := lookup_mem h
  obtain ⟨_, len, _, _, _, _, _, sibs⟩ := cat.2.2.1 (n, c.erase) (List.mem_map.mpr ⟨(n, c), mem, rfl⟩)
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
  obtain ⟨_, _, r, hr, name, _, _, _, ni, ctors, rec, nested, res, idx, imp, isK, hasProj, hasEta, large, kind, _⟩ :=
    sibs ⟨j, lt.trans_eq len⟩
  exact ⟨r, hr, name, ni, ctors, rec, nested, res, idx, imp, isK, hasProj, hasEta, large, kind⟩

theorem coherent (cat : ContainerCatalogueT rows primary (project cs) seeds)
    (unique : (rows.map Row.name).Nodup) : Coherent (lookup cs) := by
  constructor
  · intro x c h
    obtain ⟨n, _, mem⟩ := lookup_mem h
    obtain ⟨occ, _, _, _, _, self, _⟩ := cat.2.2.1 (n, c.erase) (List.mem_map.mpr ⟨(n, c), mem, rfl⟩)
    exact self.trans (congrArg some occ.symm)
  · intro x c y d hx hy j o hc hd
    obtain ⟨r, hr, nr, _, _, _, _, _, _, _, _, _, _, _, kr⟩ := sibling_row cat hx hc
    obtain ⟨s, hs, ns, _, _, _, _, _, _, _, _, _, _, _, ks⟩ := sibling_row cat hy hd
    have eq : r = s := List.inj_on_of_nodup_map unique hr hs (nr.trans ns.symm)
    subst s
    exact (Kind.former.inj (kr.symm.trans ks)).2.2.2.2.2.1

end CatalogueRows
end Model.Nested
