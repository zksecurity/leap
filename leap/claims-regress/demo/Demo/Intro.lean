import VLean
def double (n : Nat) : Nat := n + n
theorem double_even : ∀ n, double n % 2 = 0 := by
  intro m
  vlean_verify "double_even.vclaim"
