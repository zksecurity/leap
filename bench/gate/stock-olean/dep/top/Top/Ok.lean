import Base

/-! Taken over the leap-built `Base` of the dependency set: its compiled code calls `scaleB`. -/

def useScaleB (n : Nat) : Nat := scaleB 2 n + 1

/-- The literal that `Base`'s build put into its macro: no call, and no auxiliary definition. -/
def depth : Nat := baseDepth
