module
public import Chain.B2
import VLean
/-! The claim calls this theorem `double_even`. -/
namespace Moved
public succinct theorem even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"
end Moved
public theorem use_moved (n : Nat) : double n % 2 = 0 := Moved.even n
