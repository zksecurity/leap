module

public import SessionTheory.Nested.Targets
public import Model.Inductive.ZeroIh

/-!
# Recursive fields of a specialized nested family
-/

@[expose] public section

namespace Model.Nested
open Metalean Leap.EndStatement
open Leap.SessionTheory (DExpr SessionHead)
open Leap.SessionTheory.Nested

variable {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}

abbrev Copies := List (Leap.SessionTheory.Nested.Entry SessionHead Name)

/-- The template is read at the installing ordinal, including after a change
of the signature's presentation. -/
def templateAt {reg : Registry} {ts : Copies} (he : ts.map Leap.SessionTheory.Nested.Entry.erase = reg)
    (a : Fin reg.length) : Key SessionHead Name :=
  ts[a.val]'(by simpa [← he] using a.isLt) |>.key

theorem templateAt_erase {reg : Registry} {ts : Copies}
    (he : ts.map Leap.SessionTheory.Nested.Entry.erase = reg) (a : Fin reg.length) :
    (templateAt he a).erase = reg[a].key := by
  subst reg
  change _ = (ts.map Leap.SessionTheory.Nested.Entry.erase)[a.val].key
  rw [List.getElem_map]
  rfl

/-- Cast through the installing signature in the direction of the original
source. In particular a private ordinal is never reconstructed from its image. -/
def installSort {J : IndSig} {η : Head P.ζ (.inductive J)} (i : InstalledBlock P η) :
    J.SortIdx → Fin i.b.types.length ⊕ Fin i.syn.registry.length
  | .inl s => .inl (s.cast (congrArg IndSig.nsorts i.sig_eq.symm))
  | .inr a => .inr (a.cast (congrArg IndSig.nnested i.sig_eq.symm))

theorem installSort_transport {J K : IndSig} {η : Head P.ζ (.inductive J)}
    {θ : Head P.ζ (.inductive K)} (i : InstalledBlock P η)
    (hJ : J = K) (hη : HEq η θ) {s : J.SortIdx} {t : K.SortIdx} (ht : HEq s t) :
    installSort (i.transport hJ hη) t = installSort i s := by
  subst K
  cases hη
  cases ht
  cases s <;> rfl

/-- Project the full field equation into the semantic check, including both
lists of copied arguments. The installing registry is pinned in order. -/
theorem field_project (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields)
    (i : InstalledBlock P (bev.entry a).η) {ts : Copies}
    (he : ts.map Leap.SessionTheory.Nested.Entry.erase = i.syn.registry)
    {src dst : Key SessionHead Name} (ha : src.erase = syn.registry[a].key)
    (h : targetKey (primNamesFn i.b) (templateAt he) i.syn.universes src.levels src.params
      (installSort i (((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget r)) =
        some dst) :
    auxRecTargetKeyMatch P b syn bev a c r i dst.erase := by
  unfold auxRecTargetKeyMatch
  rw [← ha]
  cases ht : ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget r with
  | inl s =>
    rw [ht] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | inr a' =>
    rw [ht] at h
    let τ := a'.cast (congrArg IndSig.nnested i.sig_eq.symm)
    have h' : (templateAt he τ).specialize i.syn.universes src.levels src.params = some dst := h
    have result := Key.specialize_project h'
    rw [templateAt_erase] at result
    exact result

/-- Transport the native recursive target through the matched head. The
family and the field both read the same annotated source at that position. -/
theorem field_position {ι : IndSig} {I : Inductive P.ζ ι} {st st' : NestedState P.E I}
    (hs : StateEqNoRec P.E I st st') (i : InstalledBlock P st'.head)
    (c : Fin (st.sig.nctors st.sort)) (r : Fin (st.sig.ctors st.sort c).nrecFields)
    {cat : Catalogue SessionHead Name} {reg ts : Copies} (v : Valid cat reg)
    (he : ts.map Leap.SessionTheory.Nested.Entry.erase = i.syn.registry)
    {levels : List RawUniv} {params : List (Tree SessionHead)}
    {fam : Fin i.b.types.length ⊕ Fin i.syn.registry.length → Fin reg.length}
    (hf : ∀ t, targetKey (primNamesFn i.b) (templateAt he) i.syn.universes levels params t =
      some reg[fam t].key)
    {src dst : Fin reg.length} (hl : reg[src].key.levels = levels)
    (hp : reg[src].key.params = params)
    (ht : targetKey (primNamesFn i.b) (templateAt he) i.syn.universes
      reg[src].key.levels reg[src].key.params
      (installSort (i.transport hs.sig_eq.symm hs.head_heq.symm)
        ((st.sig.ctors st.sort c).recursiveTarget r)) = some reg[dst].key) :
    dst = fam (installSort i ((st'.sig.ctors st'.sort (c.cast hs.nctors_eq)).recursiveTarget
      (r.cast (hs.nrecFields_eq c)))) := by
  rw [installSort_transport i hs.sig_eq.symm hs.head_heq.symm
    (StateEqNoRec.recursiveTarget_heq hs c r).symm] at ht
  exact v.target_position hf hl hp ht

end Model.Nested
