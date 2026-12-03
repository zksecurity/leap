import Mix.A

/-! Taken over the leap-built `Mix.A`: its compiled code calls `scale`, `bump._boxed` (`bumpFns`, a closure of `bump`)
and its own specialisation of `applyTwice`; the gate checks the first two with `IrUses.lean`. -/

def useScale (n : Nat) : Nat := scale 3 n + scale n 2

def bumpAll (xs : List UInt8) : List UInt8 := xs.map bump

def incTwice (n : Nat) : Nat := applyTwice (· + 1) n

def bumpFns : List (UInt8 → UInt8) := [bump, id]
