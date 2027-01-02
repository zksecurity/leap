module
public meta import Lean.Elab.Command
public meta section

/-! Commands that keep an environment for a later command, which replays what was added there into its own (`Environment.replayConsts`). -/

open Lean Elab Command

structure Kept where
  before : Environment
  after : Environment
  added : Array (Name × ConstantInfo)
deriving Nonempty

initialize keptEnvironment : IO.Ref (Option Kept) ← IO.mkRef none

def keptSince (before : Environment) : CommandElabM Kept := do
  let after ← getEnv
  let (old, new) := (before.toKernelEnv, after.toKernelEnv)
  let added := new.constants.map₂.toList.filter (fun (n, _) => (old.find? n).isNone && !n.isInternal)
  return { before, after, added := added.toArray.qsort (fun a b => a.1.lt b.1) }

def replayInto (kept : Kept) (skipExisting : Bool) : CommandElabM Unit := do
  let env ← (← getEnv).replayConsts kept.before kept.after (skipExisting := skipExisting)
  let replayed := env.toKernelEnv
  for (n, info) in kept.added do
    match replayed.find? n with
    | none => logInfo m!"{n} is missing"
    | some i => unless i.type == info.type && i.value? == info.value? do logInfo m!"{n} is another constant"
  logInfo m!"{kept.added.size} constants"
  setEnv env

/-- Runs the commands, keeps their environment for `#replay` and goes back to the one before. -/
elab "#keep " cs:command* " end_keep" : command => do
  let before ← getEnv
  for c in cs do elabCommand c
  keptEnvironment.set (some (← keptSince before))
  setEnv before

/-- As `#keep`, in a task. -/
elab "#keep_async " cs:command* " end_keep" : command => do
  let result ← IO.Promise.new
  let act ← Command.wrapAsyncAsSnapshot (fun () => do
    let before ← getEnv
    for c in cs do elabCommand c
    result.resolve (← keptSince before)) none
  let t ← BaseIO.asTask (act ()) (prio := .dedicated)
  Command.logSnapshotTask { stx? := none, cancelTk? := none, task := t }
  keptEnvironment.set result.result?.get

elab "#replay" skip:(&" skip")? : command => do
  let some kept ← keptEnvironment.get | throwError "no environment"
  replayInto kept skip.isSome

/-- The state of an extension that says what its replay was given. -/
inductive Item where
  | empty
  | pair (s : String) (n : Nat)
  | replayed (old new into : Item)
deriving Repr, Inhabited

initialize itemExtension : EnvExtension Item ←
  registerEnvExtension (pure .empty) (asyncMode := .sync) (replay? := some fun old new _ into => .replayed old new into)

elab "#item " s:str n:num : command => modifyEnv (itemExtension.setState · (.pair s.getString n.getNat))
elab "#no_item" : command => modifyEnv (itemExtension.setState · .empty)
elab "#show_item" : command => do logInfo (repr (itemExtension.getState (← getEnv)))
