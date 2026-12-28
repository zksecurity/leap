import Lean

/-! Saved `Environment` scope snapshot parity (#1316): an `Environment` saved before a top-level
`open`, inside `open ... in`, or modified on an unrelated extension keeps its own scoped extension
states (`parserExtension` tokens) when later scope operations run. -/

namespace SavedEnvTok
scoped notation "mySavedEnvTok" => Nat.zero
scoped notation "mySavedEnvTok2" => Nat.succ Nat.zero
end SavedEnvTok

-- 1. `#guard_msgs in open SavedEnvTok in ...`: a message with `MessageData.withContext` logged
--    inside `open ... in` is formatted by `#guard_msgs` after `in` pops, using the captured env.
/-- info: «mySavedEnvTok» -/
#guard_msgs in
open SavedEnvTok in
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let msg ← liftTermElabM <| addMessageContext m!"{mkIdent `mySavedEnvTok}"
  logInfo msg

-- 2. Nested `open ... in` and top-level `open` inside `section`/`end`: an `Environment` saved
--    before `open` (both raw and modified on an unrelated extension) and an `Environment` saved
--    inside `open ... in` each retain their own `parserExtension` token state after later scope ops.
/--
info: before=mySavedEnvTok|beforeMod=mySavedEnvTok|during=«mySavedEnvTok»|after=mySavedEnvTok|tokBefore=false|tokDuring=true|tokAfter=false|topBefore=mySavedEnvTok2|topLive=«mySavedEnvTok2»|topTokBefore=false|topTokLive=true
-/
#guard_msgs in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let fmtIn (e : Environment) (id : Name) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent id)).pretty
  let hasTok (e : Environment) (tok : String) :=
    (Parser.parserExtension.getState e).tokens.find? tok |>.isSome
  let envBefore ← getEnv
  let envBeforeMod ← withEnv envBefore do
    Lean.addDocStringCore `SavedEnvTok.dummy "doc"
    getEnv
  let duringRef ← IO.mkRef (none : Option Environment)
  elabCommand (← `(command| open SavedEnvTok in def _savedScopeHelper : Nat := 0))
  -- Also capture an environment while `SavedEnvTok` is open inside a section, then close it.
  elabCommand (← `(command| section))
  elabCommand (← `(command| open SavedEnvTok))
  duringRef.set (some (← getEnv))
  let topLive ← getEnv
  elabCommand (← `(command| end))
  let envAfter ← getEnv
  let some envDuring := ← duringRef.get | throwError "missing during env"
  IO.println <|
    s!"before={← fmtIn envBefore `mySavedEnvTok}|" ++
    s!"beforeMod={← fmtIn envBeforeMod `mySavedEnvTok}|" ++
    s!"during={← fmtIn envDuring `mySavedEnvTok}|" ++
    s!"after={← fmtIn envAfter `mySavedEnvTok}|" ++
    s!"tokBefore={hasTok envBefore "mySavedEnvTok"}|" ++
    s!"tokDuring={hasTok envDuring "mySavedEnvTok"}|" ++
    s!"tokAfter={hasTok envAfter "mySavedEnvTok"}|" ++
    s!"topBefore={← fmtIn envBefore `mySavedEnvTok2}|" ++
    s!"topLive={← fmtIn topLive `mySavedEnvTok2}|" ++
    s!"topTokBefore={hasTok envBefore "mySavedEnvTok2"}|" ++
    s!"topTokLive={hasTok topLive "mySavedEnvTok2"}"

-- 3. Multi-stop lazy catch-up: capture environments across multiple `open`s before ANY scoped
--    extension read occurs, then inspect all captured environments (exercises >1 stop in `scope_catch_up_to`).
namespace SavedStopA
scoped notation "stopTokA" => Nat.zero
end SavedStopA

namespace SavedStopB
scoped notation "stopTokB" => Nat.zero
end SavedStopB

namespace SavedStopC
scoped notation "stopTokC" => Nat.zero
end SavedStopC

/--
info: e0=(false,false,false)|eA=(true,false,false)|eAB=(true,true,false)|eABC=(true,true,true)|after=(false,false,false)
-/
#guard_msgs in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let hasTok (e : Environment) (tok : String) :=
    (Parser.parserExtension.getState e).tokens.find? tok |>.isSome
  let triple (e : Environment) :=
    s!"({hasTok e "stopTokA"},{hasTok e "stopTokB"},{hasTok e "stopTokC"})"
  let e0 ← getEnv
  elabCommand (← `(command| section))
  elabCommand (← `(command| open SavedStopA))
  let eA ← getEnv
  elabCommand (← `(command| open SavedStopB))
  let eAB ← getEnv
  elabCommand (← `(command| open SavedStopC))
  let eABC ← getEnv
  elabCommand (← `(command| end))
  let eAfter ← getEnv
  -- First read happens only here, after all scope ops have accumulated across 3 opens and an `end`.
  IO.println s!"e0={triple e0}|eA={triple eA}|eAB={triple eAB}|eABC={triple eABC}|after={triple eAfter}"

-- 4. Scoped entry added between capture and read: adding a `scoped notation` inside an open
--    namespace after `eBefore` was captured must not leak into `eBefore`, while `eWithEntry` sees it.
namespace SavedDynScope
end SavedDynScope

/--
info: before=false|withEntry=true|afterClose=false|reopened=true
-/
#guard_msgs in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let hasTok (e : Environment) (tok : String) :=
    (Parser.parserExtension.getState e).tokens.find? tok |>.isSome
  let ns := mkIdent `SavedDynScope
  elabCommand (← `(command| namespace $ns))
  let eBefore ← getEnv
  elabCommand (← `(command| scoped notation "dynSavedTok" => Nat.zero))
  let eWithEntry ← getEnv
  elabCommand (← `(command| end $ns))
  let eAfterClose ← getEnv
  elabCommand (← `(command| open SavedDynScope))
  let eReopened ← getEnv
  IO.println <|
    s!"before={hasTok eBefore "dynSavedTok"}|" ++
    s!"withEntry={hasTok eWithEntry "dynSavedTok"}|" ++
    s!"afterClose={hasTok eAfterClose "dynSavedTok"}|" ++
    s!"reopened={hasTok eReopened "dynSavedTok"}"
