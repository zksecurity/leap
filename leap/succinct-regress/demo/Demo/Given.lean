import Demo.Priv1
/-! A theorem to assume, and what uses it. -/

namespace Given

theorem fact (n : Nat) : n + 0 = n := rfl
theorem sum : 2 + 2 = 4 := rfl

/-- What uses it at two universes. -/
theorem paired.{u} {α : Type u} (x : α) (n : Nat) : (x, n + 0) = (x, n) := congrArg (Prod.mk x) (fact n)

theorem uses (n : Nat) (h : n = 1) : (n, 1 + 0) = (n, 1) ∧ (Nat, n + 0) = (Nat, 1) ∧ 2 + 2 = 4 :=
  ⟨paired n 1, (paired Nat n).trans (congrArg (Prod.mk Nat) h), sum⟩

theorem uses_universe.{u} (α : Type u) : (α, 1 + 0) = (α, 1) := paired α 1

theorem uses_neither : 1 = 1 := rfl

def three : { n : Nat // n + 0 = n } := ⟨3, fact 3⟩
theorem by_definition : ∃ n : Nat, n = 3 := ⟨three.1, rfl⟩
theorem about_definition : three.1 = 3 := rfl

theorem same.{u} {α : Sort u} (x : α) : x = x := rfl
theorem uses_same : 1 = 1 := same 1

end Given
