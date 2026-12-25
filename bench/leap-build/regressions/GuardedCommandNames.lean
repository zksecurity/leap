import Lean

open Lean Elab Command

/-! A command under `#guard_msgs in` is a top-level command of its own: its names are in a quotation context of its own,
whose macro scopes start afresh, and the command around it goes on in its own context. -/

/-- The quotation context, by its place among those with the same source, and the next macro scope. -/
elab "scope" : command => do
  let some (.str (.num _ idx) "_hygCtx") := (← read).quotContext? | throwError "no quotation context"
  let first := (hash "scope").toUInt32.toNat
  logInfo m!"{if idx < first + 10 && first ≤ idx then s!"scope #{idx - first}" else "another"}, {← withFreshMacroScope getCurrMacroScope}"

macro "auxiliary" : command => `(def aux := 1)

/-- The hygienic constants of the file, with the macro scopes of their names. -/
elab "auxiliaries" : command => do
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `aux)
  logInfo m!"{names.length} constants, {names.eraseDups.length} names, {names.map fun n => (extractMacroScopes n).scopes}"

/--
info: scope #0, 3
-/
#guard_msgs in
scope

/--
info: scope #1, 3
-/
#guard_msgs in
scope

#guard_msgs in
/-- info: scope #2, 3 -/
#guard_msgs in
scope

/--
info: another, 9
-/
#guard_msgs in
set_option pp.all true in
scope

-- Two commands of the same source: their constants do not clash.
#guard_msgs in
auxiliary
#guard_msgs in
auxiliary
auxiliary

/--
info: 3 constants, 3 names, [[3], [3], [3]]
-/
#guard_msgs in
auxiliaries

#guard_msgs in
theorem guarded (p : Nat × Nat) : p = p := by
  have := p
  rfl

/-! `withInitQuotContext` itself: the hint is a `UInt32`, the indices after it are not; the context is in the state's set,
and one that a restored state doesn't have is free again. -/

/-- The index of the current context, and whether the state's set has it. -/
def index : CommandElabM String := do
  let some ctx@(.str (.num _ idx) "_hygCtx") := (← read).quotContext? | return "none"
  return s!"{idx} {(← get).usedQuotCtxts.contains ctx}"

def indexFor (hint : Option UInt64) : CommandElabM String := do
  let out ← IO.mkRef ""
  withInitQuotContext hint do out.set (← index)
  out.get

/--
info: 4294967295 true, 4294967296 true, 0 true, 7 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 4294967295)}, {← indexFor (some 4294967295)}, {← indexFor (some 4294967296)}, {← indexFor (some 4294967303)}"

/--
info: 23 true, 23 true, 24 true, false
-/
#guard_msgs in
run_cmd do
  let saved ← get
  let first ← indexFor (some 23)
  set saved
  let again ← indexFor (some 23)
  logInfo m!"{first}, {again}, {← indexFor (some 23)}, {(← get).usedQuotCtxts.contains (mkPrivateName (← getEnv) `other)}"

-- Later commands have the contexts of earlier ones.
/--
info: 25 true, 4294967297 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 23)}, {← indexFor (some 4294967295)}"

/--
info: 42 true, 50 true
---
info: 40 true, 41 true, 43 true, 51 true
-/
#guard_msgs in
run_cmd withInitQuotContext (some 40) do
  let inner ← indexFor (some 40)
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 40)}, {← indexFor (some 50)}"))
  logInfo m!"{← index}, {inner}, {← indexFor (some 40)}, {← indexFor (some 50)}"

-- A state of its own (`liftCommandElabM`) knows of no context.
/--
info: 60 true; none; 60 true, 61 true; 61 true
-/
#guard_msgs in
run_cmd do
  let outer ← indexFor (some 60)
  let lifted ← liftCoreM <| liftCommandElabM do
    let start ← index
    let first ← indexFor (some 60)
    let second ← indexFor (some 60)
    return s!"{start}; {first}, {second}"
  logInfo m!"{outer}; {lifted}; {← indexFor (some 60)}"

/--
info: stop, true, 71 true
-/
#guard_msgs in
run_cmd do
  let outer ← getCurrMacroScope
  let failed ← try withInitQuotContext (some 70) (throwError "stop"); pure "" catch e => e.toMessageData.toString
  logInfo m!"{failed}, {outer == (← getCurrMacroScope)}, {← indexFor (some 70)}"

/--
info: 1, 3
---
info: 0
-/
#guard_msgs in
run_cmd do
  let next := (← get).nextMacroScope
  withInitQuotContext (some 80) do
    discard <| withFreshMacroScope getCurrMacroScope
    logInfo m!"{← getCurrMacroScope}, {(← get).nextMacroScope}"
  logInfo m!"{(← get).nextMacroScope - next}"

-- An elaborator that declines the syntax leaves nothing behind, and a restored state counts for later commands.
syntax (name := attempt) "test_attempt" : command
@[command_elab attempt] def attemptLast : CommandElab := fun _ => do logInfo m!"{← indexFor (some 90)}"
@[command_elab attempt] def attemptFirst : CommandElab := fun _ => do
  discard <| indexFor (some 90)
  throwUnsupportedSyntax

/--
info: 90 true
-/
#guard_msgs in
test_attempt

/--
info: 100 true
-/
#guard_msgs in
run_cmd do
  let saved ← get
  discard <| indexFor (some 100)
  set saved
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 100)}"))
  let saved ← get
  discard <| indexFor (some 110)
  discard <| indexFor (some 120)
  set saved
  discard <| indexFor (some 120)

/--
info: 101 true, 110 true, 121 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 100)}, {← indexFor (some 110)}, {← indexFor (some 120)}"

-- A state restored later has its contexts again, for nested and for later commands.
/--
info: 311 true
---
info: 312 true, 330 true
-/
#guard_msgs in
run_cmd do
  let initial ← get
  discard <| indexFor (some 310)
  let chosen ← get
  set initial
  discard <| indexFor (some 330)
  set chosen
  elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 310)}"))
  logInfo m!"{← indexFor (some 310)}, {← indexFor (some 330)}"

#guard_msgs in
run_cmd do
  let initial ← get
  discard <| indexFor (some 350)
  let chosen ← get
  set initial
  discard <| indexFor (some 370)
  set chosen

/--
info: 313 true, 331 true, 351 true, 370 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 310)}, {← indexFor (some 330)}, {← indexFor (some 350)}, {← indexFor (some 370)}"

-- Commands in a lifted state know only its contexts, and leave the outer command's alone.
/--
info: none, 410 true
---
info: 411 true
---
info: 412 true
---
info: 421 true, 413 true
---
info: 410 true, 411 true, 420 true
-/
#guard_msgs in
run_cmd do
  let outer ← indexFor (some 410)
  liftCoreM <| liftCommandElabM do
    elabCommand (← `(run_cmd logInfo m!"{← index}, {← indexFor (some 410)}"))
    elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 410)}"))
    logInfo m!"{← indexFor (some 410)}"
    withInitQuotContext (some 420) do
      elabCommand (← `(run_cmd logInfo m!"{← indexFor (some 420)}, {← indexFor (some 410)}"))
  logInfo m!"{outer}, {← indexFor (some 410)}, {← indexFor (some 420)}"

/--
info: 412 true, 421 true
-/
#guard_msgs in
run_cmd logInfo m!"{← indexFor (some 410)}, {← indexFor (some 420)}"

macro "lifted_auxiliary" : command => `(def auxLifted := 1)
elab "lift " c:command : command => liftCoreM <| liftCommandElabM <| elabCommand c

lift lifted_auxiliary

/--
info: [(1, [4])]
-/
#guard_msgs in
run_cmd do
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.eraseMacroScopes == `auxLifted)
  logInfo m!"{names.map fun n => ((n.toString.splitOn "_hygCtx").length, (extractMacroScopes n).scopes)}"
