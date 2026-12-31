module
public import Lean
public meta import Lean
open Lean Elab Term

/-! Macros that decline a term when they are asked first, and expand it when they are asked again. -/

@[macro Lean.Parser.Term.typeAscription] public meta def ascriptionOnce : Macro := fun _ => do
  if (← getCurrMacroScope) == 6 then `(8) else Macro.throwUnsupported
@[macro Lean.Parser.Term.byTactic] public meta def byOnce : Macro := fun _ => do
  if (← getCurrMacroScope) == 5 then `(9) else Macro.throwUnsupported
