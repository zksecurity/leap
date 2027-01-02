import Lean

/-!
Commands whose state lives as long as a cancellation token that only their snapshot task holds, or only their info tree: a
token that is dropped cancels like one that is set.
-/

open Lean Elab Command

initialize ownerExt : EnvExtension (Option IO.CancelToken) ← registerEnvExtension (pure none) (asyncMode := .local)

structure Held where
  token : IO.CancelToken
  deriving TypeName

def own (hold : IO.CancelToken → CommandElabM Unit) : CommandElabM Unit := do
  let owner ← IO.CancelToken.new
  let lifetime ← IO.CancelToken.new
  lifetime.onSet owner.set
  modifyEnv (ownerExt.setState · (some owner))
  hold lifetime

/-- Its snapshot task holds the token. -/
elab "own_by_task" : command =>
  own fun token => logSnapshotTask { stx? := none, cancelTk? := some token, task := .pure default }

/-- A task below its snapshot task holds the token. -/
elab "own_by_nested_task" : command =>
  own fun token => do
    let below : Language.SnapshotTask Language.SnapshotTree := { stx? := none, cancelTk? := some token, task := .pure default }
    logSnapshotTask { stx? := none, cancelTk? := none, task := .pure { (default : Language.SnapshotTree) with children := #[below] } }

/-- Its info tree holds the token. -/
elab "own_by_info" : command =>
  own fun token => modifyInfoState fun s =>
    { s with trees := s.trees.push (.node (.ofCustomInfo { stx := .missing, value := .mk { token := token : Held } }) {}) }

/-- Nothing holds the token. -/
elab "own_by_nothing" : command => own fun _ => pure ()

elab "owner_canceled" : command => do
  let some owner := ownerExt.getState (← getEnv) | throwError "no owner"
  logInfo m!"canceled: {← owner.isSet}"
