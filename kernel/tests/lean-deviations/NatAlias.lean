/- At LEAN_NAT_MAX_SIZE below 8, stock Lean attempts numeral reduction of Nat.succ Nat.zero before unfolding oneAlias and refuses t. Leap unfolds oneAlias and compares the two terms structurally, so the numeral limit does not apply. -/
def oneAlias : Nat := Nat.succ Nat.zero
axiom P : Nat → Prop
axiom p : P oneAlias
theorem t : P (Nat.succ Nat.zero) := p
