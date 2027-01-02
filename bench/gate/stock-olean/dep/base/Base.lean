import Lean

/-! A dependency package the gate builds with leap alone; `top`'s modules are converted over it. -/

@[noinline] def scaleB (k n : Nat) : Nat := k * n + 1

/-- Polymorphic and recursive: compiled as `lenB._redArg`. -/
def lenB {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => lenB xs + 1

open Lean Elab Command in
/-- Defines `baseDepth`, which its users expand to the recursion limit that this module was built with: nothing but their own code tells it. -/
elab "define_depth" : command => do
  let depth := quote (maxRecDepth.get (← getOptions))
  elabCommand (← `(macro "baseDepth" : term => `($depth)))

define_depth

/-- Specialises `List.mapM.loop` at `some` (`List.mapM.loop._at_.wrapAllB.spec_0`), which an importer that specialises it the same way calls. -/
def wrapAllB (xs : List Nat) : Option (List Nat) := xs.mapM some
