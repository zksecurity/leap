import Lean

open Lean Elab Command Term

/-! A name with macro scopes whose code ran only through a function that the compiler made from it is declared again.
Alone in its file: any name declared again before it would have the same effect. -/

#guard_msgs (drop info) in
run_cmd do
  let s ← get
  let n := mkIdent (← MonadQuotation.addMacroScope `pack)
  elabCommand (← `(@[noinline] def $n (x : Nat) (_m : Nat) := x + 21))
  elabCommand (← `(#eval $n 1 4))
  set s
  elabCommand (← `(@[noinline] def $n (x : Nat) (_m : Nat) := x + 51))
  elabCommand (← `(def $(mkIdent `packed) := $n 2 3))
elab "qqcurrent" : term => return mkNatLit packed
/--
info: 53
-/
#guard_msgs in
#eval qqcurrent
