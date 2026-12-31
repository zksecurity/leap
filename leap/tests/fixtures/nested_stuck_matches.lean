/-! A match whose discriminant is another stuck match, while the instances of its literals are still to be found (#1655): the work grows with the depth, and not twofold with each level. -/

theorem term (n : Nat) (p : Nat → Prop) (h : ∀ x, p x) : p (n - 17 - 19) :=
  h (n - 10 - 1 - 3 - 3 - 10 - 1 - 3 - 3 - 2)

theorem tactic (n : Nat) (p : Nat → Prop) (h : ∀ x, p x) : p (n - 17 - 19) := by
  exact h (n - 1 - 2 - 3 - 4 - 1 - 2 - 3 - 4 - 1 - 2 - 3 - 10)
