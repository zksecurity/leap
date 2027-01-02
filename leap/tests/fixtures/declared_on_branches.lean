import Lean
open Lean Elab Command

/-- Declares `name` once for each of `values`, each time in the environment before the first, and ends in the `i`-th of the environments. -/
def declare (name : Name) (values : List Nat) (i : Nat) : CommandElabM Unit := do
  let before ← getEnv
  let mut envs := #[]
  for v in values do
    setEnv before
    elabCommand (← `(def $(mkIdent name) : Nat := $(quote v)))
    elabCommand (← `(theorem $(mkIdent (name ++ `eq)) : $(mkIdent name) = $(quote v) := rfl))
    envs := envs.push (← getEnv)
  setEnv (envs[i]?.getD before)

run_cmd declare `a [1, 2, 3] 0
example : a = 1 := rfl
example : a = 1 := a.eq
run_cmd declare `b [1, 2, 3] 1
example : b = 2 := b.eq
run_cmd declare `c [1, 2, 3, 4] 2
example : c = 3 := c.eq
run_cmd declare `d [1, 2, 3, 4] 1
example : d = 2 := d.eq
run_cmd declare `e [1, 2, 3] 2
example : e = 3 := e.eq

run_cmd do
  let before ← getEnv
  for v in [1, 2, 3] do
    elabCommand (← `(def $(mkIdent `f) : Nat := $(quote v)))
    setEnv before
def f := 4
example : f = 4 := rfl
