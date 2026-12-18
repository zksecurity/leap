module
public meta import Lean.Elab.Tactic.BuiltinTactic
import all Lean.ExtraModUses
public meta import Lean.Util.CollectAxioms
public section

/-! An asynchronous theorem whose proof never reaches `commitConst` (a type that is not a proposition; universe
parameters its signature lacks) keeps its committed signature: `#check` shows it, `findConstVal?` gives it, `find?`
gives `mkFallbackConstInfo`, and the kernel has no declaration, so `collectAxioms` finds none. -/

open Lean

theorem asyncAbandonedType : Nat := 7

#check asyncAbandonedType

run_meta do
  let env ← getEnv
  let some sig := env.findConstVal? ``asyncAbandonedType | logInfo "no signature"
  logInfo m!"signature {sig.levelParams} {sig.type}"
  let some (.thmInfo t) := env.find? ``asyncAbandonedType | logInfo "no theorem"
  logInfo m!"theorem {t.levelParams} {t.type} {t.value}"
  logInfo m!"axioms {← collectAxioms ``asyncAbandonedType}"

universe u

theorem asyncAbandonedLevels : True := (fun (_ : Type u) => True.intro) (ULift.{u} Unit)

#check asyncAbandonedLevels

theorem asyncAbandonedUse : asyncAbandonedType = asyncAbandonedType := rfl
