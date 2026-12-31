module
public import Lean

open Lean Elab Command

/-! Private names that the proof of a theorem declares, asked for right after it, when the proof can still be running. -/

public theorem FreshPublic (n : Nat) : n = n :=
  match n with
  | 0 => rfl
  | k+1 => congrArg Nat.succ (Eq.refl k)

run_cmd
  let env ← getEnv
  let n := `FreshPublic.match_1_1
  let found := ResolveName.resolveGlobalName env {} .anonymous [] n
  unless found == [(mkPrivateName env n, [])] do throwError "{n} resolves to {repr found}"

#check FreshPublic.match_1_1

private theorem FreshPrivate (b : Bool) : b = b :=
  match b with
  | true => rfl
  | false => rfl

run_cmd
  let env ← getEnv
  let n := `FreshPrivate.match_1_1
  let found := ResolveName.resolveGlobalName env {} .anonymous [] n
  unless found == [(mkPrivateName env n, [])] do throwError "{n} resolves to {repr found}"

#check FreshPrivate.match_1_1

-- The elaborator asks first here, without Lean code before it.
public theorem FreshChecked (n : Nat) : n = n :=
  match n with
  | 0 => rfl
  | k+1 => congrArg Nat.succ (Eq.refl k)

#check FreshChecked.match_1_1
