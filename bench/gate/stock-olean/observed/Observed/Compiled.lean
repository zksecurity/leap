module

public import Observed.Extension

/-! Definitions whose compiled code has names of its own, `wide._boxed` and `broad._boxed`. Lean lists them in the order in which they were
compiled, which the declarations don't show. -/

namespace Observed

public def wide (x : UInt64) : UInt64 := x + 1
public def broad (x : UInt64) : UInt64 := x + 2

private def helper (x : Nat) : Nat := x + 1

end Observed
