module

public import Observed.Extension

/-! Two binders hidden from the user, with one name. -/

namespace Observed

@[expose] public def first : Nat → Nat → Nat := hidden_binders 1 1

end Observed
