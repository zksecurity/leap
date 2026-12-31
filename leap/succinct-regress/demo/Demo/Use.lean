import Demo.Even

theorem use_double (n : Nat) : Demo.double (n + 1) % 2 = 0 := Demo.double_even (n + 1)

/-- Excluded middle, so that an axiom shows up. -/
theorem em_used (p : Prop) : p ∨ ¬p := Classical.em p
