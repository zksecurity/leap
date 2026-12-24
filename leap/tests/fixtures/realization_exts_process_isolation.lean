import Lean
open Lean Elab

/-! Independent `Lean.Elab.process` runs sharing a base `importModules` environment must not leak
post-realization extension snapshots (such as `Lean.Compiler.inlineAttrs` on a match splitter)
across runs under `Elab.async := true`. -/

def realizationProcessInput : String := "
set_option trace.split.failure true
inductive Color | r | g | b
def f0 (c : Color) : Nat := match c with | .r => 1 | .g => 2 | .b => 3
theorem dummy : True := by trivial
theorem t0 (c : Color) : f0 c ≥ 1 := by unfold f0; split <;> decide
"

/--
info: run1 err=false
run2 err=false
-/
#guard_msgs in
#eval show IO Unit from do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let opts := internal.cmdlineSnapshots.set {} true
  let opts := Elab.async.set opts true
  let (_, msgs1) ← Lean.Elab.process realizationProcessInput env opts
  IO.println s!"run1 err={msgs1.hasErrors}"
  for m in msgs1.toArray do IO.println (← m.toString)
  let (_, msgs2) ← Lean.Elab.process realizationProcessInput env opts
  IO.println s!"run2 err={msgs2.hasErrors}"
  for m in msgs2.toArray do IO.println (← m.toString)
