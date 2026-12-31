module
public import Sample.Mod
namespace Sample.ModUser
/-! Statements over imported definitions whose bodies this file cannot see. -/
public theorem about_closed (n : Nat) : Mod.closed n ≥ 1 := Mod.closed_pos n
public theorem about_opened (n : Nat) : Mod.opened n = n * n + 2 := Mod.opened_eq n
public theorem about_both (n : Nat) : Mod.closed n + Mod.usesHidden n ≥ 41 := by
  have := Mod.closed_pos n; rw [Mod.usesHidden_eq]; omega
end Sample.ModUser
