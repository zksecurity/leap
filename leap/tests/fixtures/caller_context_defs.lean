import Lean
open Lean Meta Elab Command Term Tactic

initialize token : IO.Ref (Option IO.CancelToken) ← IO.mkRef none

/-- Elaborates `t` under a cancel token, which is set before if `set`, and says how that ended. -/
def outcome (set : Bool) (t : Term) : CommandElabM Unit := do
  let tk ← IO.CancelToken.new
  token.set (some tk)
  if set then tk.set
  let run ← Command.wrapAsync (cancelTk? := some tk) fun (_ : Unit) => liftTermElabM do
    let e ← withSynthesize <| elabTermEnsuringType t (mkConst ``True)
    return s!"elaborated {← ppExpr (← instantiateMVars e)}"
  match ← (run ()).toBaseIO with
  | .ok s => logInfo m!"{t}: {s}"
  | .error ex => logInfo m!"{t}: interrupted {ex.isInterrupt}"

elab "cancel" : tactic => do (← token.get).forM (·.set)
elab "cancel" : term => do (← token.get).forM (·.set); return mkConst ``True.intro
/-- Succeeds if the Lean code that the elaborator calls gets the token. -/
elab "has_token" : tactic => do unless (← readThe Core.Context).cancelTk?.isSome do throwError "no token"

elab "nested " c:command : command => do
  let tk ← IO.CancelToken.new
  token.set (some tk)
  let run ← Command.wrapAsync (cancelTk? := some tk) fun (_ : Unit) => elabCommand c
  match ← (run ()).toBaseIO with
  | .ok () => logInfo "ended"
  | .error ex => logInfo m!"interrupted {ex.isInterrupt}"

elab "recording" : tactic => do logInfo m!"{(← getInfoState).enabled}"
elab "recording" : term => do logInfo m!"{(← getInfoState).enabled}"; return mkConst ``True.intro
/-- Elaborates `t` with the recording of info trees on or off. -/
def record (on : Bool) (t : Term) : CommandElabM Unit := liftTermElabM <| withEnableInfoTree on do
  discard <| withSynthesize <| elabTermEnsuringType t (mkConst ``True)
  logInfo m!"{(← getInfoState).enabled}, {(← getInfoState).trees.size != 0}"
elab "record_on " t:term : command => record true t
elab "record_off " t:term : command => record false t

/-- Whether `act` is interrupted under a cancel token of its own, which is set. -/
def interrupts (act : MetaM Unit) : MetaM Bool := do
  let tk ← IO.CancelToken.new
  tk.set
  fun mctx s cctx cs => EIO.catchExceptions (do act mctx s { cctx with cancelTk? := some tk } cs; pure false) fun ex => pure ex.isInterrupt
