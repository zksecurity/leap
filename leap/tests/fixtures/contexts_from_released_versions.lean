module
public import Mathlib.Tactic.Use

namespace Leap.ContextsFromReleasedVersions

-- `use` returns to a metavariable context built from one that nothing in Lean refers to any more. The last goal keeps
-- its type only if leap still has the version of that context (#1600).
theorem last_goal_keeps_its_type {α : Type} [Subsingleton α] (p : Nat → Prop) (h : p 1) (f : Nat → α → α) (a b : α) :
    ∃ n, p n ∧ f n a = b := by
  use 1, h, Subsingleton.elim _ _

theorem after_intro {α : Type} [Mul α] [One α] [Subsingleton α] (p : α → Prop) (h : p 1) (b : α) :
    ∀ a, ∃ c, p c ∧ c * a = b := by
  intro
  use 1, h, Subsingleton.elim _ _

end Leap.ContextsFromReleasedVersions
