import Lean
import LeanExport.Basic

open Lean

/- Stock recognizes literal operations by name even in an environment whose declarations
give those names different meanings. Build the examples through the kernel directly. -/

private def add (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 0 0 d none with
  | .ok e => return e
  | .error _ => throw <| IO.userError "stock kernel rejected a literal fixture"

private def definition (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

private def carrier (env : Environment) (name : Name) : IO Environment :=
  add env (.inductDecl [] 0 [{
    name, type := .sort (.succ .zero)
    ctors := [{ name := name ++ `mk, type := .forallE `data (.const `Nat []) (.const name []) .default }]
    isImpredicative := false, isK := false, hasProjections := true, hasEta := true, hasLargeElim := true
  }] false)

def main (args : List String) : IO Unit := do
  let nat := Expr.const `Nat []
  let env ← mkEmptyEnvironment
  let env ← add env (.inductDecl [] 0 [{
    name := `Nat, type := .sort (.succ .zero)
    ctors := [{ name := `Nat.zero, type := nat },
              { name := `Nat.succ, type := .forallE `n nat nat .default }]
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := true
  }] false)
  let (env, value, expected) ← match args with
    | ["fake-legacy-string"] => do
      let env ← carrier env `String
      pure (env, Expr.proj `String 0 (.lit (.strVal "a")), Literal.byteArrayVal ⟨#[97]⟩)
    | ["fake-size"] | ["fake-get"] => do
      let env ← carrier env `ByteArray
      let bytes := Expr.const `ByteArray []
      let bs := Expr.lit (.byteArrayVal ⟨#[1, 2]⟩)
      let body := Expr.lit (.natVal 999)
      let get := args == ["fake-get"]
      let op := if get then `ByteArray.getAsNat! else `ByteArray.size
      let ty := if get then Expr.forallE `i nat nat .default else nat
      let rhs := if get then Expr.lam `i nat body .default else body
      let env ← add env (definition op (.forallE `a bytes ty .default) (.lam `a bytes rhs .default))
      let call := Expr.app (.const op []) bs
      pure (env, if get then Expr.app call (.lit (.natVal 0)) else call, Literal.natVal (if get then 1 else 2))
    | _ => throw <| IO.userError "unknown literal fixture"
  unless (Kernel.whnf env {} value).toOption == some (.lit expected) do
    throw <| IO.userError "unexpected stock literal reduction"
  let env ← add env (definition `probe nat value)
  LeanExport.dumpEnv env (some [`probe])
