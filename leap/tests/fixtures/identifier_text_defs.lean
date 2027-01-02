import Lean
open Lean Elab Command

/-- The terms of the `keep` commands, as their elaborator got them. -/
initialize seen : IO.Ref (Array Syntax) ← IO.mkRef #[]

syntax (name := keepCmd) "keep " term : command
@[command_elab keepCmd] def elabKeep : CommandElab := fun stx => seen.modify (·.push stx[1])

/-- Elaborates commands that quotations made. Their elaborator gets the identifiers as they were made, with their text. -/
elab "make" : command => do
  seen.set #[]
  let ids := #[mkIdent `a.b, mkIdentFrom (← getRef) `c, mkIdent (.num `d 3), mkIdent .anonymous]
  let x ← `(e)
  let all : Array Term := ids.map (⟨·.raw⟩) |>.push x
  for id in all do elabCommand (← `(keep $id))
  for id in all, got in ← seen.get do
    logInfo m!"{repr got} {got == id.raw}"
  let t ← `($(mkIdent `f) → $(mkIdent `g))
  seen.set #[]
  elabCommand (← `(keep $t))
  elabCommand (mkNullNode #[← `(section), ← `(keep $t), ← `(end)])
  for got in ← seen.get do logInfo m!"{(got.find? (· == (mkIdent `g).raw)).isSome}"
