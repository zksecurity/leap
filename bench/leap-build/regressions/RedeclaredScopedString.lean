import Lean

open Lean Elab Command Term

/-! A name with macro scopes that was inlined where it ran is declared again: the closed string its code shared is the
new one. Alone in its file: any name declared again before it would have the same effect. -/

#guard_msgs (drop info) in
run_cmd do
  let s ← get
  let n := mkIdent (← MonadQuotation.addMacroScope `pack)
  elabCommand (← `(@[inline] def $n (x : Nat) := ("old string", x)))
  elabCommand (← `(#eval $n 1))
  set s
  elabCommand (← `(@[inline] def $n (x : Nat) := ("new string", x)))
elab "qqcurrent" : command => logInfo (toString ("new string", 9))
/--
info: (new string, 9)
-/
#guard_msgs in
qqcurrent
