import Alice.Even
/-! What Bob builds on Alice's theorems: a diamond. -/

namespace Bob

theorem first (n : Nat) : Alice.double (n + 1) % 2 = 0 := Alice.even (n + 1)

theorem second (n : Nat) : Alice.double n % 2 = 0 ∨ ¬Alice.double n % 2 = 0 := Alice.decided _

/-- From Alice's claim, and from one that builds on it. -/
theorem direct (n : Nat) : Alice.double n % 2 = 0 ∧ Alice.double (n + 1) % 2 = 0 := ⟨Alice.even n, first n⟩

theorem plain (p : Prop) : p → p := id

theorem both (n : Nat) : Alice.double (n + 1) % 2 = 0 ∧ (Alice.double n % 2 = 0 ∨ ¬Alice.double n % 2 = 0) ∧ (True → True) :=
  ⟨first n, second n, plain True⟩

theorem given (n : Nat) : Alice.double (n + 3) % 2 = 0 := Alice.even (n + 3)

end Bob
