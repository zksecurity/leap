import VLean
def double (n : Nat) : Nat := n + n
section
variable (n : Nat) (unused : Nat)
succinct theorem double_even : double n % 2 = 0 from "double_even.vclaim"
end
