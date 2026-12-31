module

public import Demo.Notation

/-! Proofs in the forms that a source can have them. -/

public section

namespace Forms

local notation "twice " n => n + n

theorem by_equations : ∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1
  | 0 => Or.inl rfl
  | n + 1 => by
    have := by_equations n
    cases this with
    | inl h => simp [Nat.add_mod, h]
    | inr h => simp [Nat.add_mod, h]
termination_by n => n

theorem with_where (n : Nat) : (twice n) % 2 = 0 := aux n
where
  aux : ∀ n : Nat, (n + n) % 2 = 0 := fun n => Nat.two_mul n ▸ Nat.mul_mod_right 2 n

lemma by_lemma (n : Nat) : (twice n) = let two := 2; two * n := (Nat.two_mul n).symm

mutual
theorem in_mutual (n : Nat) : n + 0 = n := by simp
theorem also_in_mutual (n : Nat) : 0 + n = n := by simp
end

two_theorems one_fact other_fact

-- One proof for two theorems: neither can be replaced alone.
twins twin_a twin_b : True := trivial

theorem A.B : True := trivial
theorem «A.B» : False → False := id

@[simp] theorem é_and_α (s : List Char) : s ++ [] = s := by simp -- «ünïcödé» before the next one

variable (m : Nat) in
theorem with_variable : m ≤ m + 1 := Nat.le_succ m

private theorem hidden : (twice 2) = 4 := rfl

end Forms
