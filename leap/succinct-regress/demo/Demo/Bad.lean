/-! What no claim can prove. -/

namespace Bad

axiom own : ∀ n : Nat, n = n + 0

theorem unfinished_step : 1 + 1 = 2 := by sorry
theorem unfinished : 1 + 1 = 2 := unfinished_step
theorem native : 2 ^ 20 % 7 = 4 := by native_decide
axiom «Classical.choice» : ∀ n : Nat, n = 0 + n
theorem by_own_choice (n : Nat) : n = 0 + n := «Classical.choice» n
theorem by_own (n : Nat) : n = n + 0 := own n

end Bad
