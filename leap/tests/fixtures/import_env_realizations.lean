import Aeneas
open Lean Meta Elab Tactic

example : True := by
  run_tac discard <| getFunInfo (mkConst ``Nat.add)
  trivial

example : True := by
  run_tac discard <| getFunInfo (mkConst ``Nat.mul)
  trivial
