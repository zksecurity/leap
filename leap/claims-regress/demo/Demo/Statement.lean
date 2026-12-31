import VLean
def double (n : Nat) : Nat := n + n
succinct theorem double_even (n : Nat) : 2 ∣ double n from "double_even.vclaim"
