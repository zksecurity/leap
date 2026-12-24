import Lean.Elab.Deriving.Basic

class FailDerive (α : Type) where
  tag : Nat

def failDeriveHandler (declNames : Array Lean.Name) : Lean.Elab.Command.CommandElabM Bool := do
  Lean.logInfo m!"FailDerive handler ran for {declNames}"
  throwError "FailDerive handler failed"

initialize Lean.Elab.registerDerivingHandler ``FailDerive failDeriveHandler
