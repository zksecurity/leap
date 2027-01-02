import Aeneas
open Lean Meta Elab Tactic

example : True := by
  run_tac discard <| getFunInfo (mkConst ``Nat.add)
  trivial

example : True := by
  run_tac discard <| getFunInfo (mkConst ``Nat.mul)
  trivial

/-- Asks for a realization in the environment after import, and in that one's. -/
elab "after_import" : tactic => do
  let ask := getFunInfoNArgs (mkConst ``Nat.div) 1827
  let some env := (← getEnv).importEnv? | throwError "no environment after import"
  let some bare := env.importEnv? | throwError "no environment after import in it"
  let n ← withoutModifyingEnv do setEnv env; return (← ask).paramInfo.size
  let failed ← withoutModifyingEnv do
    setEnv bare
    try discard <| getFunInfoNArgs (mkConst ``Nat.div) 1828; return m!"none" catch e => return e.toMessageData
  logInfo m!"{n}; {bare.importEnv?.isSome}; {failed}"

theorem first : True := by
  after_import
  trivial

theorem second : True := by
  after_import
  trivial
