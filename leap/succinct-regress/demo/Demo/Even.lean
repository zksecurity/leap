/-! Doubling. -/

namespace Demo

def double (n : Nat) : Nat := n + n

theorem double_aux (n : Nat) : double n = 2 * n := by
  unfold double
  simp [Nat.two_mul]

private theorem helper (n : Nat) : double n % 2 = 0 := by
  rw [double_aux]
  exact Nat.mul_mod_right 2 n

/-- A double is even. -/
theorem double_even (n : Nat) : double n % 2 = 0 := helper n

theorem parity_loop : ∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1
  | 0 => Or.inl rfl
  | n + 1 => by
    have := parity_loop n
    cases this with
    | inl h => simp [Nat.add_mod, h]
    | inr h => simp [Nat.add_mod, h]

end Demo
