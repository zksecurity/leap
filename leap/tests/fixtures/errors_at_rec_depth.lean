def loopNat : Nat → Nat
  | 0 => 0
  | n + 1 => loopNat n + 1

set_option maxRecDepth 40

example : loopNat 100 = 101 := by decide +kernel
example : ¬loopNat 100 = 100 := by decide +kernel
example : ∀ n < 1, loopNat (n + 100) = 101 := by decide +kernel
example : loopNat 100 = 101 := by decide
example (_h : loopNat 100 = 101) : True := by first | contradiction | trivial
example (_h : loopNat 100 = 101) : True := by first | injection _h | trivial
example (_h : loopNat 100 = 101) : False := by contradiction
example : loopNat 100 = 101 := by constructor
