import VLean
def double (n : Nat) : Nat := n + n

theorem double_even (n : Nat) : double n % 2 = 0 := by
  vlean_verify "double_even.vclaim"
#print axioms double_even
