import Lean

open Lean Elab Command Meta

-- Focusing on a conjunct drops sibling goals from the projection. The focused
-- goal still needs the assignment of its type and of the existential witness.
#eval (addLinter { name := `checkFocusedGoals, run := fun stx => do
  unless stx.isOfKind ``Lean.Parser.Command.declaration do return
  let mut found := false
  for tree in ← getInfoTrees do
    let nodes := tree.deepestNodes fun ci i _ => if let .ofTacticInfo ti := i then some (ci, ti) else none
    for (ci, ti) in nodes do
      for goal in ti.goalsBefore do
        let some d := ti.mctxBefore.findDecl? goal | throwError "missing goal"
        let target : Expr ← { ci with mctx := ti.mctxBefore }.runMetaM d.lctx do
          instantiateMVars d.type
        if target.isMVar then
          throwErrorAt ti.stx "missing goal assignment"
        if target.isAppOf ``Eq then found := true
  unless found do throwError "missing equality goal" } : IO Unit)

theorem kept : ∃ n : Nat, n = 1 ∧ n = 1 ∧ n = 1 := by
  refine ⟨?_, ?_⟩
  · exact 1
  constructor
  · rfl
  constructor
  · rfl
  · rfl
