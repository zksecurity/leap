import Layered.Nbe.Sound.MetaleanHelpers

/-! Interpretation of the first public field of a canonical literal structure. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement Layered.Nbe
open Metalean.Checker.Value (GenericProjOK)

namespace Layered.Check

/-- The order on the public fields is the constructor decoration's order.
The projection uses the level of the corresponding installed field. -/
theorem literalProjectionLevel {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {n ctor : U32} {d dc : DeclInfo} {fields : Nat}
    {occ : Occurrence} {ι : IndSig} {η : Head L.ζ (.inductive ι)}
    {so : Fin ι.nsorts} {c : Fin (ι.nctors so)}
    {hi : IsEmpty (Fin (ι.nindices so))} {dec : IndBlockDecor L.E η}
    (agree : WorldAgreesC W g K L) (row : W.decl n = some d)
    (shape : W.SchemaStructure n d fields ctor dc)
    (res : L.B.resolve n = some occ) (coord : L.B.coord occ = some (.ind η so))
    (unique : ∀ c', c' = c) (ls : Fin ι.nlevels → Level 0)
    (lt : 0 < ι.allCtorArity (.inl so) c) :
    ∃ u : Level 0, GenericProjOK L.E η (Head.here.map L.pre.sigs) so c hi ls u
      (splitFields ((dec.ctorPerm (.inl so) c).toMeta ⟨0, lt⟩)) := by
  obtain ⟨⟨ctors, all, out, idx, imp, isK, large, kind, _⟩, _⟩ := shape
  obtain ⟨_, _, _, _, co, _, _, _, _, _, former, _⟩ := agree.declSound _ _ _ row res
  obtain ⟨_, _, _, _, eq, _, _, _, _, _, _, _, levels, _, eta, _⟩ :=
    former _ _ _ _ _ _ _ _ _ _ _ _ _ kind
  rw [eq] at co
  cases Option.some.inj (coord.symm.trans co)
  obtain ⟨_, pred, _, _, nested, recursive⟩ := eta rfl
  have structureOK : (L.E.get η).block.IsStructure so c := {
    ctor_unique := unique
    no_nested := nested
    no_indices := hi
    no_recursive := fun s k => ⟨fun j => by have zero := recursive s k; have := j.isLt; omega⟩
    projectable := fun f ν => by
      have bound : (((L.E.get η).block.ctors so c).ordinary f).level.eval ν ≤
          (L.E.get η).block.level.eval ν := (levels pred).1 so c f ν
      simp only [Level.eval_imax, Nat.imax]
      split
      · omega
      · exact Nat.le_max_left _ _ }
  cases splitFields ((dec.ctorPerm (.inl so) c).toMeta ⟨0, lt⟩) with
  | inl f =>
    exact ⟨_, GenericProjOK.of_allRecAllowed L.hE L.punitBlock unique f
      (fun j _ => structureOK.recAllowed_field ls j)⟩
  | inr r =>
    exact False.elim ((structureOK.no_recursive so c).false r)

end Layered.Check
