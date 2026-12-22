/- At the default 128 MiB LEAN_NAT_MAX_SIZE, stock Lean and leanchecker refuse t because the Nat.pow estimate is 8 * 16777217 bytes. Leap unfolds big and compares the two terms structurally, so only the 8-byte literals 2 and 16777217 need to fit. -/
def big : Nat := 2 ^ 16777217
axiom P : Nat → Prop
axiom p : P big
theorem t : P (2 ^ 16777217) := p
