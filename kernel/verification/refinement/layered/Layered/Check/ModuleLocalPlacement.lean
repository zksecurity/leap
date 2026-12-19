import Layered.Check.ModuleCommit

/-! # Local declaration placement at the returned receiver -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire

namespace Layered.Check.ModuleCodec

theorem installedByKey_member {rows : List env.Decl} {prior : U32 → Option env.Decl}
    (distinct : (rows.map (·.name)).Nodup) {row : env.Decl} (member : row ∈ rows) :
    installedByKey rows prior row.name = some row := by
  induction rows with
  | nil => simp at member
  | cons head rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [installedByKey]
    · have diff : head.name ≠ row.name := by
        intro same
        have named : row.name ∈ rest.map (·.name) := List.mem_map_of_mem inRest
        rw [← same] at named
        exact fresh named
      have different : (head.name == row.name) = false :=
        Bool.eq_false_iff.mpr (fun same => diff (beq_iff_eq.mp same))
      simpa only [installedByKey, List.find?_cons, different] using ih tail inRest

end Layered.Check.ModuleCodec
