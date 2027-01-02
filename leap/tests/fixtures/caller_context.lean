import Aeneas
open Lean Elab Command

run_cmd outcome false (← `(True.intro))
run_cmd outcome true (← `(True.intro))
run_cmd outcome true (← `(by exact True.intro))
run_cmd outcome false (← `(by cancel; exact True.intro))
run_cmd outcome false (← `(And.left (And.intro cancel True.intro)))
run_cmd outcome false (← `(And.left (And.intro (by cancel) True.intro)))
run_cmd outcome false (← `(by first | (cancel; exact True.intro) | exact True.intro))
run_cmd outcome false (← `(by has_token; exact True.intro))
nested example : True := by exact True.intro
nested example : True := by cancel; exact True.intro
nested example : True := by has_token; exact True.intro
nested theorem a1 : True := by cancel; exact True.intro
nested def a2 : Nat := by cancel; exact 1
nested instance a3 : Inhabited Nat := by cancel; exact ⟨1⟩
nested theorem a4 : True := cancel
nested example : True := And.left (And.intro cancel True.intro)
nested #check (by cancel; exact True.intro : True)
run_cmd outcome false (← `(True.intro))

record_on True.intro
record_on (by recording; exact True.intro)
record_off (by recording; exact True.intro)
record_off recording
record_off (show True from by recording; exact recording)
record_on recording

run_meta do
  let n := mkNatLit 0
  logInfo m!"isDefEq: {← interrupts (discard <| Meta.isDefEq n (mkNatLit 1))}"
  logInfo m!"inferType: {← interrupts (discard <| Meta.inferType n)}"
  logInfo m!"whnf: {← interrupts (discard <| Meta.whnf (mkApp (.lam `x (mkConst ``Nat) (.bvar 0) .default) n))}"
  logInfo m!"synthInstance: {← interrupts (discard <| Meta.synthInstance (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)))}"
  logInfo m!"afterwards: {← Meta.isDefEq n n}"
