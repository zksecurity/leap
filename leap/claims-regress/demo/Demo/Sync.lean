import VLean
def double (n : Nat) : Nat := n + n
set_option Elab.async false
section
variable (n : Nat)
succinct theorem double_even : double n % 2 = 0 from "double_even.vclaim"
end
