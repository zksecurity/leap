module

public import Model.Pred

/-!
# Transport of installed block decorations

Role monotonicity transports present decorations. The row invariant also identifies the
unique undecorated position, so extension cannot fill a previously empty slot.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
  {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
  {ρ₀ : Roles E₀ pre₀} {ρ₁ : Roles E₁ pre₁} {ext : E₀.as ⟶ E₁.as}
  {ι : IndSig} {η : Head ζ₀ (.inductive ι)}

theorem RolesBound.indDecor_none_iff (h : RolesBound E₀ pre₀ ρ₀ _ η) :
    ρ₀.indDecor η = none ↔
      η.position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₀.sigs).position := by
  simp only [RolesBound] at h
  split at h
  · exact iff_of_true h ‹_›
  · obtain ⟨⟨d, hd⟩, _⟩ := h
    rw [hd]
    exact iff_of_false (by simp) ‹_›

/-- An old head keeps its entire decoration option across a prefix of denoting rows. -/
theorem Roles.Extends.indDecor_eq {rs₀ rs₁ : List Row} (he : Roles.Extends ρ₀ ρ₁ ext)
    (h₀ : RowsDenote E₀ ρ₀ rs₀) (h₁ : RowsDenote E₁ ρ₁ rs₁)
    (η : Head ζ₀ (.inductive ι)) :
    ρ₁.indDecor (η.map ext.sigs) = (ρ₀.indDecor η).map (IndBlockDecor.map ext) := by
  cases hd : ρ₀.indDecor η with
  | some d => exact he.indDecor_mono η d hd
  | none =>
    apply (h₁.bound _ _).indDecor_none_iff.mpr
    have h := (h₀.bound _ η).indDecor_none_iff.mp hd
    simpa only [Head.position_map] using h

/-- A decoration found at a retained head comes from that same head before extension. -/
theorem Roles.Extends.indDecor_origin {rs₀ rs₁ : List Row} (he : Roles.Extends ρ₀ ρ₁ ext)
    (h₀ : RowsDenote E₀ ρ₀ rs₀) (h₁ : RowsDenote E₁ ρ₁ rs₁)
    {d : IndBlockDecor E₁ (η.map ext.sigs)} (hd : ρ₁.indDecor (η.map ext.sigs) = some d) :
    ∃ d₀, ρ₀.indDecor η = some d₀ ∧ d₀.map ext = d := by
  rw [he.indDecor_eq h₀ h₁ η] at hd
  exact Option.map_eq_some_iff.mp hd

end Model
