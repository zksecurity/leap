import Lean

open Lean Elab Tactic

namespace Leap.OpenInNestedTactic

/-- A tactic of Lean code that has the elaborator run another. -/
elab "nested " t:tacticSeq : tactic => evalTactic t

namespace Inner
theorem one : 1 = 1 := rfl
end Inner

theorem alone : 1 = 1 := by
  nested open Inner in exact one

-- What the tactics before it assigned stays.
theorem after_others (p q : Prop) (hp : p) (hq : q) : p ∧ (q ∧ 1 = 1) := by
  nested
    refine ⟨?first, ?rest⟩
    case first => exact hp
    refine ⟨?_, open Inner in ?last⟩
    · exact hq
    open Inner in exact one

theorem with_goals_assigned_later (p : Nat → Prop) (h : p 3) : ∃ n, p n := by
  nested
    refine ⟨?n, ?_⟩
    rotate_left
    open Inner in exact h

theorem in_calc (a b c : Nat) (h : a = b) (k : b = c) : a = c := by
  nested
    calc a = b := by nested (open Inner in exact h)
      _ = c := by open Inner in exact k

theorem after_a_failure (p : Prop) (h : p) : p := by
  nested first | (open Inner in exact one) | (open Inner in exact h)

/--
error: Type mismatch
  h
has type
  q
but is expected to have type
  p
-/
#guard_msgs in
theorem with_an_error (p q : Prop) (h : q) : p ∧ q := by
  nested
    constructor
    · open Inner in exact h
    · open Inner in exact h

theorem in_a_term : 1 = 1 := by
  nested exact (open Inner in one)

theorem in_a_discharger (f : Nat → Nat) (h : ∀ n, n = n → f n = 0) : f 1 = 0 := by
  nested simp (discharger := open Inner in exact one) [h]

end Leap.OpenInNestedTactic
