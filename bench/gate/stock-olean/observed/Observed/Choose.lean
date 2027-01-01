/-! A matcher whose last alternative both others overlap, noted in the order the match compiler meets them, which isn't ascending. -/

namespace Observed

def choose (x y : Bool) : Nat :=
  match x, y with
  | true, true => 1
  | false, true => 2
  | _, _ => 3

end Observed
