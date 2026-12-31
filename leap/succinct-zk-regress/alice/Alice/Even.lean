/-! Alice's theorems. Nobody else gets to see the lemma. -/

namespace Alice

def double (n : Nat) : Nat := n + n

theorem hidden_lemma (n : Nat) : double n = 2 * n := (Nat.two_mul n).symm

theorem even (n : Nat) : double n % 2 = 0 := by
  rw [hidden_lemma]
  exact Nat.mul_mod_right 2 n

theorem decided (p : Prop) : p ∨ ¬p := Classical.em p

end Alice
