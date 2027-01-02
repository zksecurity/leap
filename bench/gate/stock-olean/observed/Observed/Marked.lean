module

public import Observed.Extension

/-! A definition with a mark on its value. Lean's file has the mark, and leap's own doesn't. -/

namespace Observed

@[expose] public def tagged : Nat := marked

end Observed
