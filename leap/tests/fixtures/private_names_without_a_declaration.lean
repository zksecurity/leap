import Lean

open Lean Elab Command

/-! `resolvePrivateName` finds private names of which nothing in the module begins the same way. -/

namespace Leap.PrivateNames

private def thing : Nat := 7

def resolves (env : Environment) (n expected : Name) : CommandElabM Unit := do
  let found := ResolveName.resolveGlobalName env {} .anonymous [] n
  unless found == [(expected, [])] do throwError "{n} resolves to {repr found}"

-- A reserved name of another module's matcher, which is private in the module that asks for it.
run_cmd
  let env ← getEnv
  let n := `List.filter.match_1.splitter
  resolves env n (mkPrivateName env n)

#check List.filter.match_1.splitter
#check List.zipWith.match_1.splitter

-- A name that is private in another module is taken for one of this module.
run_cmd
  let env ← getEnv
  resolves env (mkPrivateNameCore `Elsewhere `Leap.PrivateNames.thing) (mkPrivateName env `Leap.PrivateNames.thing)

-- A predicate for reserved names that Lean code adds.
run_cmd
  let env ← getEnv
  let special := reservedNamePredicatesExt.setState (log := .unlogged) env #[fun _ n => n == mkPrivateNameCore env.mainModule `zzReserved]
  resolves special `zzReserved (mkPrivateName env `zzReserved)

-- A constant that is still being made.
run_cmd
  let env ← getEnv
  let n := `ZzAsync
  let p := mkPrivateName env n
  resolves (← env.addConstAsync p .axiom none (reportExts := false)).mainEnv n p

-- An environment with the name of another module.
run_cmd
  let p := mkPrivateNameCore `OtherModule `ZzOther
  liftCoreM <| addDecl <| .axiomDecl { name := p, levelParams := [], type := mkConst ``Nat, isUnsafe := false }
  resolves ((← getEnv).setMainModule `OtherModule) `ZzOther p

-- A helper of a theorem whose proof can still be running.
theorem ZzTheorem : ∀ n : Nat, n + 0 = n := by
  intro n
  have : n = n := by rfl
  simp

#check ZzTheorem
#check_failure ZzTheorem.missing

end Leap.PrivateNames
