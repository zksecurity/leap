import VLean
def double (n : Nat) : Nat := n + n
/-! A claim proves its statement under any name, and says in the hover which one it was made for. -/
namespace Moved
succinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"
end Moved
theorem evenness (n : Nat) : double n % 2 = 0 := by
  vlean_verify "double_even.vclaim"
#print axioms Moved.double_even
#print axioms evenness
