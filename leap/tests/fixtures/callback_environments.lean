module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Term.TermElabM
public meta import Lean.Meta.Closure

/-! A tactic that runs others in environments of its own: what the first adds and is discarded, the second does not see. -/

public section

namespace CallbackEnv

open Lean Meta Elab Tactic

elab "closeWithCallbackProof" : tactic => do
  let proof ← mkAuxTheorem (mkConst ``True) (mkConst ``True.intro) (cache := false)
  (← getMainGoal).assign proof
  replaceMainGoal []

elab "addDiscardedCallbackProof" : tactic =>
  addDecl (.thmDecl {
    name := `CallbackEnv.nestedAuxProof.discarded
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro })

elab "testNestedCallbackProofs" : tactic => do
  let discarded := `CallbackEnv.nestedAuxProof.discarded
  withoutModifyingEnv do
    evalTactic (← `(tactic| addDiscardedCallbackProof))
    unless (← getEnv).contains discarded do
      throwError "the first callback did not publish its declaration"
  evalTactic (← `(tactic| closeWithCallbackProof))
  if (← getEnv).contains discarded then
    throwError "the second callback brought back the discarded declaration"

theorem nestedAuxProof : True := by
  testNestedCallbackProofs

end CallbackEnv
end
