import VLean
/-! A claim that proves theorems from the statements of others. It is of `succinct-assume-regress.sh`. -/

namespace Given

theorem fact (n : Nat) : n + 0 = n := rfl
theorem sum : 2 + 2 = 4 := rfl
theorem same.{u} {α : Sort u} (x : α) : x = x := rfl

theorem uses (n : Nat) (h : n = 1) : (n, 1 + 0) = (n, 1) ∧ (Nat, n + 0) = (Nat, 1) ∧ 2 + 2 = 4 := by
  vlean_verify "given.vclaim" using fact, sum

theorem uses_universe.{u} (α : Type u) : (α, 1 + 0) = (α, 1) := by
  vlean_verify "given.vclaim" using fact

#print axioms uses

theorem other_order (n : Nat) (h : n = 1) : (n, 1 + 0) = (n, 1) ∧ (Nat, n + 0) = (Nat, 1) ∧ 2 + 2 = 4 := by
  vlean_verify "given.vclaim" using sum, fact

theorem without (n : Nat) (h : n = 1) : (n, 1 + 0) = (n, 1) ∧ (Nat, n + 0) = (Nat, 1) ∧ 2 + 2 = 4 := by
  vlean_verify "given.vclaim"

theorem no_theorem (α : Type) : (α, 1 + 0) = (α, 1) := by
  vlean_verify "given.vclaim" using Nat.succ

theorem every_universe (α : Type) : (α, 1 + 0) = (α, 1) := by
  vlean_verify "given.vclaim" using same

axiom own : ∀ n : Nat, n + 0 = n

theorem from_an_axiom.{u} (α : Type u) : (α, 1 + 0) = (α, 1) := by
  vlean_verify "given.vclaim" using own

#print axioms from_an_axiom

end Given
