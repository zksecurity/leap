import VLean
def double (n : Nat) : Nat := n + n

/-- Doubling gives an even number. -/
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"

#print axioms double_even
#check double_even
#print double_even
example : double 4 % 2 = 0 := double_even 4
