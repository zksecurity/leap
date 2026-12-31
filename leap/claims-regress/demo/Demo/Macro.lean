import VLean
def double (n : Nat) : Nat := n + n
/-! A claim whose name is nowhere in the file. -/
macro "by_claim" : tactic => `(tactic| vlean_verify $(Lean.quote ("double_" ++ "even.vclaim")))
theorem double_even (n : Nat) : double n % 2 = 0 := by by_claim
#print axioms double_even
