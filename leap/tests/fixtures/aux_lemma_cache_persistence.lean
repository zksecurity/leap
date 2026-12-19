import Lean.Elab.Command
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.AbstractNestedProofs

/-! Auxiliary lemma caching (`auxLemmasExt`) persists across command boundaries (scratch rewinds),
shares entries bidirectionally between native `mkAuxTheorem` and Lean's `Meta.mkAuxLemma` within
the same callback, and rolls back cleanly under `withoutModifyingEnv`. -/

open Lean Meta Elab Command

structure Witness (n : Nat) where
  val : Nat
  ok : n + 0 = n

def firstWitness (n : Nat) : Witness n :=
  { val := n, ok := by simp }

-- Intervening declarations allocate fresh expressions after `firstWitness`'s command reset.
def noiseA (x y : Nat) : Nat := x + y + x * y + 1
def noiseB (x y z : Nat) : Prop := x + y = z ∧ y + z = x

def secondWitness (n : Nat) : Witness n :=
  { val := n, ok := by simp }

-- Native `abstractNestedProofs` in `secondWitness` must reuse `firstWitness._proof_1`
-- (surviving the command reset between `firstWitness` and `secondWitness`).
#check @firstWitness._proof_1

run_cmd do
  let env ← getEnv
  unless env.contains `firstWitness._proof_1 do
    throwError "expected firstWitness._proof_1 to exist"
  if env.contains `secondWitness._proof_1 then
    throwError "expected secondWitness to reuse firstWitness._proof_1"

-- Bidirectional sharing within a single Lean callback + clean `withoutModifyingEnv` rollback.
run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let zero := mkNatLit 0
  let one := mkNatLit 1
  let two := mkNatLit 2
  let mkEqProp (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) nat a b
  let mkRefl (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) nat a

  -- 1. Native `mkAuxTheorem` -> Lean `mkAuxLemma` in the same callback.
  let ty1 := mkEqProp zero zero
  let pf1 := mkRefl zero
  let aux1 ← mkAuxTheorem ty1 pf1 (cache := true)
  let name1 := aux1.getAppFn.constName!
  let lean1 ← mkAuxLemma [] ty1 pf1 (cache := true)
  unless name1 == lean1 do
    throwError "expected mkAuxLemma to reuse native mkAuxTheorem {name1}, got {lean1}"

  -- 2. Lean `mkAuxLemma` -> Native `mkAuxTheorem` in the same callback.
  let ty2 := mkEqProp one one
  let pf2 := mkRefl one
  let lean2 ← mkAuxLemma [] ty2 pf2 (cache := true)
  let aux2 ← mkAuxTheorem ty2 pf2 (cache := true)
  let name2 := aux2.getAppFn.constName!
  unless name2 == lean2 do
    throwError "expected native mkAuxTheorem to reuse Lean mkAuxLemma {lean2}, got {name2}"

  -- 3. Native `mkAuxTheorem` inside `withoutModifyingEnv` must stay visible inside and roll back outside.
  let ty3 := mkEqProp two two
  let pf3 := mkRefl two
  let innerName ← withoutModifyingEnv do
    let aux3 ← mkAuxTheorem ty3 pf3 (cache := true)
    let name3 := aux3.getAppFn.constName!
    let lean3 ← mkAuxLemma [] ty3 pf3 (cache := true)
    unless name3 == lean3 do
      throwError "expected inner mkAuxLemma to reuse {name3}, got {lean3}"
    pure name3
  let envAfter ← getEnv
  if envAfter.contains innerName then
    throwError "expected {innerName} to be rolled back by withoutModifyingEnv"
  let key3 : AuxLemmaKey := { type := ty3, isPrivate := !envAfter.isExporting, defeq := false }
  if ((auxLemmasExt.getState envAfter).lemmas.find? key3).isSome then
    throwError "expected auxLemmasExt not to retain rolled-back {innerName}"
  let afterName ← mkAuxLemma [] ty3 pf3 (cache := true)
  unless envAfter.contains afterName || (← getEnv).contains afterName do
    throwError "expected fresh lemma {afterName} to be added after rollback"
  logInfo "aux_lemma_cache_persistence ok"
