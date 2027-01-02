import Aeneas
set_option linter.unusedVariables false

theorem t1 : 1 = 1 := pending% auto 1
theorem t2 : 1 = 1 := pending% (auto 1 (by rfl))
def t3 : Auto := pending% { n := 1 }
open Nat in
theorem t4 : 1 = 1 ∧ True := pending% ⟨by rfl, by trivial⟩
theorem t5 : ∃ n, n = 1 := pending% ⟨_, by exact rfl⟩
def t6 : Nat → Int := pending% fun n => n

theorem s1 : 1 = 1 := solved% auto 1 by (rfl : 1 = 1)
theorem s2 : 1 = 1 := solved% (auto 1 (by fail "it ran")) by (rfl : 1 = 1)
theorem s3 : 1 = 1 := solved% (by fail "it ran") by (rfl : 1 = 1)

theorem a1 : 1 = 1 := again% auto 1
theorem a2 : 1 = 1 := again% (by rfl)
theorem a3 (h : False) : 1 = 2 ∧ 2 = 3 := again% ⟨by contradiction, by exact h.elim⟩
theorem a4 : 1 = 2 := again% (by rfl)

example : IO Unit := holes% use { n := _ }
example : IO Unit := holes% (do let some y := some 1 | pure (); use { n := _ } : IO Unit)
example : IO Unit := holes% (do let y ← pure 1; use { n := _ } : IO Unit)
example : List (IO Unit) := holes% ([1].map fun x => use { n := _ })

theorem w1 : 1 = 1 := twice% (by rfl)
theorem w2 : 1 = 1 ∧ 2 = 2 := twice% ⟨by rfl, by rfl⟩
theorem w3 : 1 = 1 := back% (by rfl)
def i1 : Nat := instead% (by exact 1) by exact 2
def i2 : Nat × Nat := instead% (by exact 1, 5) by exact 2
theorem p1 : 1 = 1 := apart% (by rfl)
theorem l1 : 1 = 1 := leave% (by fail "it ran") by (rfl : 1 = 1)
theorem l2 : 1 = 1 ∧ 2 = 2 := ⟨leave% (by fail "it ran") by (rfl : 1 = 1), by rfl⟩
theorem l3 : 1 = 1 ∧ 2 = 2 := ⟨pass% (by rfl), pass% (by rfl)⟩
def l4 : Nat := pass% (instead% (by exact 1) by exact 2)
