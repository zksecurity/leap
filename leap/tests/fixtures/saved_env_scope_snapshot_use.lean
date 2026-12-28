import Aeneas

namespace SavedEnvTok
scoped notation "mySavedEnvTok" => Nat.zero
scoped notation "mySavedEnvTok2" => Nat.succ Nat.zero
end SavedEnvTok

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  SavedEnvScopeDefs.savedEnvBeforeRef.set (some env)
  SavedEnvScopeDefs.savedEnvModifiedRef.set (some (SavedEnvScopeDefs.unrelatedExt.modifyState env (· + 1)))

/--
info: before=mySavedEnvTok|beforeMod=mySavedEnvTok|live=«mySavedEnvTok»|tokBefore=false|tokLive=true
-/
#guard_msgs in
open SavedEnvTok in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let some saved := ← SavedEnvScopeDefs.savedEnvBeforeRef.get | throwError "missing saved env"
  let some savedMod := ← SavedEnvScopeDefs.savedEnvModifiedRef.get | throwError "missing saved mod env"
  let live ← getEnv
  SavedEnvScopeDefs.savedEnvDuringRef.set (some live)
  let fmtIn (e : Environment) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent `mySavedEnvTok)).pretty
  let hasTok (e : Environment) :=
    (Parser.parserExtension.getState e).tokens.find? "mySavedEnvTok" |>.isSome
  IO.println s!"before={← fmtIn saved}|beforeMod={← fmtIn savedMod}|live={← fmtIn live}|tokBefore={hasTok saved}|tokLive={hasTok live}"

/--
info: during=«mySavedEnvTok»|after=mySavedEnvTok|tokDuring=true|tokAfter=false
-/
#guard_msgs in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let some during := ← SavedEnvScopeDefs.savedEnvDuringRef.get | throwError "missing during env"
  let after ← getEnv
  let fmtIn (e : Environment) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent `mySavedEnvTok)).pretty
  let hasTok (e : Environment) :=
    (Parser.parserExtension.getState e).tokens.find? "mySavedEnvTok" |>.isSome
  IO.println s!"during={← fmtIn during}|after={← fmtIn after}|tokDuring={hasTok during}|tokAfter={hasTok after}"

section TopOpen
open SavedEnvTok

/--
info: before=mySavedEnvTok2|live=«mySavedEnvTok2»|tokBefore=false|tokLive=true
-/
#guard_msgs in
open Lean Meta PrettyPrinter Elab Command in
#eval show CommandElabM Unit from do
  let some saved := ← SavedEnvScopeDefs.savedEnvBeforeRef.get | throwError "missing saved env"
  let live ← getEnv
  let fmtIn (e : Environment) := withEnv e do
    liftTermElabM do
      pure (← ppTerm (mkIdent `mySavedEnvTok2)).pretty
  let hasTok (e : Environment) :=
    (Parser.parserExtension.getState e).tokens.find? "mySavedEnvTok2" |>.isSome
  IO.println s!"before={← fmtIn saved}|live={← fmtIn live}|tokBefore={hasTok saved}|tokLive={hasTok live}"
end TopOpen
