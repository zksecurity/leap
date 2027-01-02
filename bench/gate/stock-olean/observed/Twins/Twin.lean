module

/-! A function with the name that the compiler gives to a helper of `Observed.wide`, and one whose name has a dot in it. -/

public def Observed.wide._boxed (x : Nat) : Nat := x

public def «P.f» (x : UInt64) : UInt64 := x + 1
