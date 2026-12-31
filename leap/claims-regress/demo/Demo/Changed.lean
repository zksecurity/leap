import VLean
/-! The same name over another definition, then with another statement. -/
def double (n : Nat) : Nat := 2 * n
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"
