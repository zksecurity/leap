module
public import Lean
import all Lean.ExtraModUses
public meta import Aeneas
open Lean Elab Term

def x : Nat := (1 : Nat)
def y : Nat := by exact 1
example : x = 1 ∧ y = 1 := by decide

-- A macro that declined isn't a use of its module.
run_meta do
  if (extraModUses.getEntries (← getEnv)).any (·.module == `Aeneas) then throwError "a declined macro counts as used"
