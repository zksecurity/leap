import Lean.Elab.Command
import Lean.Elab.ElabRules
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.AbstractNestedProofs
import Lean.Meta.CongrTheorems

/-! Auxiliary lemma caching (`auxLemmasExt`) persists across command boundaries (scratch rewinds),
shares entries bidirectionally between native `mkAuxTheorem` and Lean's `Meta.mkAuxLemma` within
callbacks (including nested tactics inside forwarded `elabCommand`), rolls back cleanly under
`withoutModifyingEnv`, respects explicit `auxLemmasExt.setState` resets, and stays isolated across
both imported and local `Meta.realizeConst` calls. -/

open Lean Meta Elab Command Tactic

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

def mkEqNat (k : Nat) : Expr × Expr :=
  let nat := mkConst ``Nat
  let lit := mkNatLit k
  (mkApp3 (mkConst ``Eq [Level.one]) nat lit lit, mkApp2 (mkConst ``Eq.refl [Level.one]) nat lit)

-- Bidirectional sharing within a single Lean callback, `withoutModifyingEnv` rollback, and explicit reset.
def checkCallbackSharing (base : Nat) : MetaM Unit := do
  let (ty1, pf1) := mkEqNat base
  let aux1 ← mkAuxTheorem ty1 pf1 (cache := true)
  let name1 := aux1.getAppFn.constName!
  let lean1 ← mkAuxLemma [] ty1 pf1 (cache := true)
  unless name1 == lean1 do
    throwError "expected mkAuxLemma to reuse native mkAuxTheorem {name1}, got {lean1}"

  let (ty2, pf2) := mkEqNat (base + 1)
  let lean2 ← mkAuxLemma [] ty2 pf2 (cache := true)
  let aux2 ← mkAuxTheorem ty2 pf2 (cache := true)
  let name2 := aux2.getAppFn.constName!
  unless name2 == lean2 do
    throwError "expected native mkAuxTheorem to reuse Lean mkAuxLemma {lean2}, got {name2}"

  let (ty3, pf3) := mkEqNat (base + 2)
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
  unless (← getEnv).contains afterName do
    throwError "expected fresh lemma {afterName} to be added after rollback"

run_cmd liftTermElabM do
  checkCallbackSharing 10
  -- Explicit Lean cache reset must not resurrect earlier native `mkAuxTheorem` entries.
  let (tyReset, pfReset) := mkEqNat 20
  let first ← mkAuxTheorem tyReset pfReset (cache := true)
  let firstName := first.getAppFn.constName!
  modifyEnv fun env => auxLemmasExt.setState env {}
  let second ← mkAuxTheorem tyReset pfReset (cache := true)
  let secondName := second.getAppFn.constName!
  if firstName == secondName then
    throwError "expected explicit auxLemmasExt reset to allocate a fresh lemma, got {secondName}"

-- Nested tactic inside a forwarded `elabCommand` wrapper must bind `mkAuxTheorem` to the tactic's `Core.State`.
elab "wrap_cmd " cmd:command : command => elabCommand cmd

elab "check_nested_aux" : tactic => do
  checkCallbackSharing 30

wrap_cmd theorem nestedTacticAuxCheck : True := by
  check_nested_aux
  trivial

-- `Meta.realizeConst` isolation for both imported and local owners.
def localRealizeOwner (n : Nat) : Nat := n + 1

run_cmd liftTermElabM do
  -- Seed a Lean-only `mkAuxLemma` AFTER `localRealizeOwner` enabled realizations.
  let (tyOuter, pfOuter) := mkEqNat 40
  let outerName ← mkAuxLemma [] tyOuter pfOuter (cache := true)
  let (tyInnerImp, pfInnerImp) := mkEqNat 41
  let (tyInnerLoc, pfInnerLoc) := mkEqNat 42
  let (tyErr, pfErr) := mkEqNat 43

  -- 1. Imported owner (`Nat`): outer entry absent inside, inner `mkAuxTheorem` absent from `auxLemmasExt` outside.
  let innerImpNameRef ← IO.mkRef Name.anonymous
  realizeConst ``Nat `Nat.aux_realize_probe do
    let envIn ← getEnv
    let keyOuter : AuxLemmaKey := { type := tyOuter, isPrivate := !envIn.isExporting, defeq := false }
    if ((auxLemmasExt.getState envIn).lemmas.find? keyOuter).isSome then
      throwError "expected outer entry {outerName} to be absent inside imported realizeConst"
    let auxIn ← mkAuxTheorem tyInnerImp pfInnerImp (cache := true)
    innerImpNameRef.set auxIn.getAppFn.constName!
    addDecl <| .thmDecl {
      name := `Nat.aux_realize_probe
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let envOut ← getEnv
  let innerImpName ← innerImpNameRef.get
  unless envOut.contains innerImpName do
    throwError "expected realized aux declaration {innerImpName} to exist in env"
  let keyInnerImp : AuxLemmaKey := { type := tyInnerImp, isPrivate := !envOut.isExporting, defeq := false }
  if ((auxLemmasExt.getState envOut).lemmas.find? keyInnerImp).isSome then
    throwError "expected imported realizeConst entry {innerImpName} not to leak into outer auxLemmasExt"
  let keyOuterOut : AuxLemmaKey := { type := tyOuter, isPrivate := !envOut.isExporting, defeq := false }
  unless ((auxLemmasExt.getState envOut).lemmas.find? keyOuterOut).isSome do
    throwError "expected outer entry {outerName} to survive realizeConst"

  -- 2. Local owner: re-enabling a natively-enabled owner must keep its original context,
  --    so later Lean-only `mkAuxLemma` is absent inside and inner entry is absent outside.
  enableRealizationsForConst ``localRealizeOwner
  realizeConst ``localRealizeOwner `localRealizeOwner.aux_realize_probe do
    let envIn ← getEnv
    let keyOuter : AuxLemmaKey := { type := tyOuter, isPrivate := !envIn.isExporting, defeq := false }
    if ((auxLemmasExt.getState envIn).lemmas.find? keyOuter).isSome then
      throwError "expected later Lean-only entry {outerName} to be absent inside local realizeConst"
    let _ ← mkAuxTheorem tyInnerLoc pfInnerLoc (cache := true)
    addDecl <| .thmDecl {
      name := `localRealizeOwner.aux_realize_probe
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let envOut2 ← getEnv
  let keyInnerLoc : AuxLemmaKey := { type := tyInnerLoc, isPrivate := !envOut2.isExporting, defeq := false }
  if ((auxLemmasExt.getState envOut2).lemmas.find? keyInnerLoc).isSome then
    throwError "expected local realizeConst entry not to leak into outer auxLemmasExt"

  -- 3. Failing `realizeConst`: inner entry must not leak on error either.
  try
    realizeConst ``Nat `Nat.aux_realize_fail do
      let _ ← mkAuxTheorem tyErr pfErr (cache := true)
      throwError "intentional realizeConst failure"
  catch _ =>
    pure ()
  let envOut3 ← getEnv
  let keyErr : AuxLemmaKey := { type := tyErr, isPrivate := !envOut3.isExporting, defeq := false }
  if ((auxLemmasExt.getState envOut3).lemmas.find? keyErr).isSome then
    throwError "expected failed realizeConst entry not to leak into outer auxLemmasExt"

-- 4. Command-spanning realization snapshot (including through a forwarded `wrap_cmd` wrapper) must
--    retain lasting `Expr` handles (no K_DEAD trap), and `withoutModifyingEnv (enableRealizationsForConst ...)`
--    must neither pin an abandoned snapshot nor leave `realizeConst` enabled.
wrap_cmd run_cmd liftTermElabM do
  let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 50)
  let ty ← inferType pf
  let _ ← mkAuxLemma [] ty pf (cache := true)
  addDecl <| .defnDecl {
    name := `localSpanOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 50
    hints := .abbrev
    safety := .safe
  }
  enableRealizationsForConst `localSpanOwner

run_cmd liftTermElabM do
  let (ty50, pf50) := mkEqNat 50
  realizeConst `localSpanOwner `localSpanOwner.aux_span_probe do
    let envIn ← getEnv
    let key50 : AuxLemmaKey := { type := ty50, isPrivate := !envIn.isExporting, defeq := false }
    unless ((auxLemmasExt.getState envIn).lemmas.find? key50).isSome do
      throwError "expected pre-enable aux lemma to survive across commands in local realization snapshot"
    let reused ← mkAuxLemma [] ty50 pf50 (cache := true)
    unless envIn.contains reused do
      throwError "expected reused lemma {reused} to exist"
    addDecl <| .thmDecl {
      name := `localSpanOwner.aux_span_probe
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }

  -- `withoutModifyingEnv` around `enableRealizationsForConst` must not poison a subsequent fresh enable.
  addDecl <| .defnDecl {
    name := `localRollbackOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 51
    hints := .abbrev
    safety := .safe
  }
  withoutModifyingEnv do
    enableRealizationsForConst `localRollbackOwner
  let (ty51, pf51) := mkEqNat 51
  let seeded ← mkAuxLemma [] ty51 pf51 (cache := true)
  enableRealizationsForConst `localRollbackOwner
  realizeConst `localRollbackOwner `localRollbackOwner.aux_rollback_probe do
    let envIn ← getEnv
    let key51 : AuxLemmaKey := { type := ty51, isPrivate := !envIn.isExporting, defeq := false }
    unless ((auxLemmasExt.getState envIn).lemmas.find? key51).isSome do
      throwError "expected seeded {seeded} to be visible after abandoned withoutModifyingEnv enable"
    addDecl <| .thmDecl {
      name := `localRollbackOwner.aux_rollback_probe
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }

  -- Sibling imported realizations both requesting a third shared `Nat` realization must each advance
  -- their declaration generator (scoped `realization_local_consts`).
  let realizeShared : MetaM Unit :=
    realizeConst ``Nat `Nat.aux_shared_nested do
      addDecl <| .thmDecl {
        name := `Nat.aux_shared_nested
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
  let idx1Ref ← IO.mkRef 0
  let idx2Ref ← IO.mkRef 0
  realizeConst ``Nat `Nat.aux_sibling_1 do
    realizeShared
    idx1Ref.set (← getThe Core.State).auxDeclNGen.idx
    addDecl <| .thmDecl {
      name := `Nat.aux_sibling_1
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  realizeConst ``Nat `Nat.aux_sibling_2 do
    realizeShared
    idx2Ref.set (← getThe Core.State).auxDeclNGen.idx
    addDecl <| .thmDecl {
      name := `Nat.aux_sibling_2
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let i1 ← idx1Ref.get
  let i2 ← idx2Ref.get
  unless i1 == i2 do
    throwError "expected sibling imported realizations to advance decl ngen identically, got {i1} vs {i2}"

  -- Switching back to an earlier live Lean environment via `setEnv` must use that environment's
  -- `localRealizationCtxMap` aux-lemma snapshot, not a later branch's enable for the same owner.
  let (ty52, pf52) := mkEqNat 52
  let seeded52 ← mkAuxLemma [] ty52 pf52 (cache := true)
  addDecl <| .defnDecl {
    name := `localSwitchOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 52
    hints := .abbrev
    safety := .safe
  }
  let preEnv ← getEnv
  enableRealizationsForConst `localSwitchOwner
  let firstEnv ← getEnv
  setEnv preEnv
  modifyEnv fun env => auxLemmasExt.setState env {}
  enableRealizationsForConst `localSwitchOwner
  let secondEnv ← getEnv
  setEnv firstEnv
  realizeConst `localSwitchOwner `localSwitchOwner.aux_switch_first do
    let envIn ← getEnv
    let key52 : AuxLemmaKey := { type := ty52, isPrivate := !envIn.isExporting, defeq := false }
    unless ((auxLemmasExt.getState envIn).lemmas.find? key52).isSome do
      throwError "expected seeded {seeded52} to survive switching back to firstEnv"
    addDecl <| .thmDecl {
      name := `localSwitchOwner.aux_switch_first
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  setEnv secondEnv
  realizeConst `localSwitchOwner `localSwitchOwner.aux_switch_second do
    let envIn ← getEnv
    let key52 : AuxLemmaKey := { type := ty52, isPrivate := !envIn.isExporting, defeq := false }
    if ((auxLemmasExt.getState envIn).lemmas.find? key52).isSome then
      throwError "expected cleared auxLemmasExt in secondEnv not to contain {seeded52}"
    addDecl <| .thmDecl {
      name := `localSwitchOwner.aux_switch_second
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  -- Each distinct `enableRealizationsForConst` context keeps its own memo for the same realized
  -- theorem name `K` (including distinct bodies) and replays its own installation without re-running.
  let sameKeyRuns ← IO.mkRef (0 : Nat)
  let (tyFirst, pfFirst) := mkEqNat 101
  let (tySecond, pfSecond) := mkEqNat 102
  setEnv firstEnv
  realizeConst `localSwitchOwner `localSwitchOwner.aux_same_key do
    sameKeyRuns.modify (· + 1)
    addDecl <| .thmDecl {
      name := `localSwitchOwner.aux_same_key
      levelParams := []
      type := tyFirst
      value := pfFirst
    }
  let some ci1 := (← getEnv).find? `localSwitchOwner.aux_same_key
    | throwError "expected aux_same_key in firstEnv"
  unless ci1.type == tyFirst && (← sameKeyRuns.get) == 1 do
    throwError "expected firstEnv aux_same_key type {tyFirst} and 1 run"
  setEnv secondEnv
  realizeConst `localSwitchOwner `localSwitchOwner.aux_same_key do
    sameKeyRuns.modify (· + 1)
    addDecl <| .thmDecl {
      name := `localSwitchOwner.aux_same_key
      levelParams := []
      type := tySecond
      value := pfSecond
    }
  let some ci2 := (← getEnv).find? `localSwitchOwner.aux_same_key
    | throwError "expected aux_same_key in secondEnv"
  unless ci2.type == tySecond && (← sameKeyRuns.get) == 2 do
    throwError "expected secondEnv aux_same_key type {tySecond} and 2 runs"
  -- Switch back to the original `firstEnv` (before `aux_same_key`): must replay `firstEnv`'s memo
  -- without a third execution and install `tyFirst`, not `secondEnv`'s `tySecond`.
  setEnv firstEnv
  realizeConst `localSwitchOwner `localSwitchOwner.aux_same_key do
    sameKeyRuns.modify (· + 1)
    throwError "expected replay from firstEnv memo without running callback a third time"
  let some ci1Replay := (← getEnv).find? `localSwitchOwner.aux_same_key
    | throwError "expected replayed aux_same_key in firstEnv"
  unless ci1Replay.type == tyFirst && (← sameKeyRuns.get) == 2 do
    throwError "expected replayed firstEnv aux_same_key type {tyFirst} and 2 runs"
  -- Switch back to the original `secondEnv` (before `aux_same_key`): must replay `secondEnv`'s memo.
  setEnv secondEnv
  realizeConst `localSwitchOwner `localSwitchOwner.aux_same_key do
    sameKeyRuns.modify (· + 1)
    throwError "expected replay from secondEnv memo without running callback a third time"
  let some ci2Replay := (← getEnv).find? `localSwitchOwner.aux_same_key
    | throwError "expected replayed aux_same_key in secondEnv"
  unless ci2Replay.type == tySecond && (← sameKeyRuns.get) == 2 do
    throwError "expected replayed secondEnv aux_same_key type {tySecond} and 2 runs"

  -- Retain `firstEnv` across the command boundary so the next command must see `seeded52`
  -- and can replay only `firstEnv`'s `localSwitchOwner.aux_same_key` (`101 = 101`).
  setEnv firstEnv

  -- Also test retaining `firstEnv`'s replayed installation directly at command exit (after `secondEnv`
  -- installed a newer sibling `104 = 104`): the next command and export must see `103 = 103`.
  addDecl <| .defnDecl {
    name := `localSwitchKeepOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 58
    hints := .abbrev
    safety := .safe
  }
  let keepPre ← getEnv
  enableRealizationsForConst `localSwitchKeepOwner
  let keepFirst ← getEnv
  setEnv keepPre
  modifyEnv fun env => auxLemmasExt.setState env {}
  enableRealizationsForConst `localSwitchKeepOwner
  let keepSecond ← getEnv
  let (tyKeep1, pfKeep1) := mkEqNat 103
  let (tyKeep2, pfKeep2) := mkEqNat 104
  setEnv keepFirst
  realizeConst `localSwitchKeepOwner `localSwitchKeepOwner.aux_same_key do
    addDecl <| .thmDecl {
      name := `localSwitchKeepOwner.aux_same_key
      levelParams := []
      type := tyKeep1
      value := pfKeep1
    }
  setEnv keepSecond
  realizeConst `localSwitchKeepOwner `localSwitchKeepOwner.aux_same_key do
    addDecl <| .thmDecl {
      name := `localSwitchKeepOwner.aux_same_key
      levelParams := []
      type := tyKeep2
      value := pfKeep2
    }
  setEnv keepFirst
  realizeConst `localSwitchKeepOwner `localSwitchKeepOwner.aux_same_key do
    throwError "expected replay of keepFirst memo"
  let afterKeepReplay ← getEnv
  setEnv keepSecond
  setEnv afterKeepReplay

  -- Discarded `enableRealizationsForConst` inside `withoutModifyingEnv` (without re-enabling) must
  -- reject `realizeConst` (even for a key realized inside the discarded block!) and return false
  -- for `realizationEnvContains`, both in this command and in the next command.
  addDecl <| .defnDecl {
    name := `localDiscardedOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 54
    hints := .abbrev
    safety := .safe
  }
  withoutModifyingEnv do
    enableRealizationsForConst `localDiscardedOwner
    realizeConst `localDiscardedOwner `localDiscardedOwner.aux_discarded_replay do
      addDecl <| .thmDecl {
        name := `localDiscardedOwner.aux_discarded_replay
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
  -- Replay only `firstEnv`'s `localSwitchOwner.aux_same_key` in this new command; the next command
  -- must see `101 = 101` natively and export `101 = 101`.
  realizeConst `localSwitchOwner `localSwitchOwner.aux_same_key do
    throwError "expected cross-command replay of firstEnv aux_same_key memo"

  if (← getEnv).areRealizationsEnabledForConst `localDiscardedOwner then
    throwError "expected localDiscardedOwner realizations to be disabled in same command"
  if (← getEnv).realizationEnvContains `localDiscardedOwner ``Nat then
    throwError "expected realizationEnvContains to return false for discarded owner"
  let ranReplayRef ← IO.mkRef false
  let rejectedReplay ←
    try
      realizeConst `localDiscardedOwner `localDiscardedOwner.aux_discarded_replay do
        ranReplayRef.set true
      pure false
    catch _ =>
      pure true
  unless rejectedReplay && !(← ranReplayRef.get) && !(← getEnv).contains `localDiscardedOwner.aux_discarded_replay do
    throwError "expected retry of discarded-branch realization to fail and stay absent"
  let ranSameRef ← IO.mkRef false
  let rejectedSame ←
    try
      realizeConst `localDiscardedOwner `localDiscardedOwner.aux_discarded_same do
        ranSameRef.set true
      pure false
    catch _ =>
      pure true
  unless rejectedSame && !(← ranSameRef.get) do
    throwError "expected realizeConst on discarded owner to fail before callback in same command"

  -- Owner ordering after a discarded enable: discard `orderA`, enable `orderB`, then enable `orderA`
  -- for real -> `orderA` can realize `orderB`, while `orderB` cannot realize `orderA`.
  addDecl <| .defnDecl {
    name := `orderA
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 56
    hints := .abbrev
    safety := .safe
  }
  addDecl <| .defnDecl {
    name := `orderB
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 57
    hints := .abbrev
    safety := .safe
  }
  withoutModifyingEnv do
    enableRealizationsForConst `orderA
  enableRealizationsForConst `orderB
  enableRealizationsForConst `orderA
  realizeConst `orderA `orderA.aux_uses_b do
    realizeConst `orderB `orderB.aux_from_a do
      addDecl <| .thmDecl {
        name := `orderB.aux_from_a
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
    addDecl <| .thmDecl {
      name := `orderA.aux_uses_b
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  realizeConst `orderB `orderB.aux_checks_visibility do
    if (← getEnv).areRealizationsEnabledForConst `orderA then
      throwError "expected orderA to be disabled inside orderB realization"
    if (← getEnv).realizationEnvContains `orderA ``Nat then
      throwError "expected realizationEnvContains orderA Nat to be false inside orderB realization"
    addDecl <| .thmDecl {
      name := `orderB.aux_checks_visibility
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let orderBRejectedA ←
    try
      realizeConst `orderB `orderB.aux_tries_a do
        realizeConst `orderA `orderA.aux_from_b do
          addDecl <| .thmDecl {
            name := `orderA.aux_from_b
            levelParams := []
            type := mkConst ``True
            value := mkConst ``True.intro
          }
        addDecl <| .thmDecl {
          name := `orderB.aux_tries_a
          levelParams := []
          type := mkConst ``True
          value := mkConst ``True.intro
        }
      pure false
    catch _ =>
      pure true
  unless orderBRejectedA do
    throwError "expected orderB realization not to see later-enabled orderA"

elab "wrap_cmd_discard " cmd:command : command => withoutModifyingEnv (elabCommand cmd)

wrap_cmd_discard run_cmd liftTermElabM do
  addDecl <| .defnDecl {
    name := `localDiscardWrapOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 55
    hints := .abbrev
    safety := .safe
  }
  enableRealizationsForConst `localDiscardWrapOwner

run_cmd liftTermElabM do
  let (ty52, _) := mkEqNat 52
  realizeConst `localSwitchOwner `localSwitchOwner.aux_switch_next_cmd do
    let envIn ← getEnv
    let key52 : AuxLemmaKey := { type := ty52, isPrivate := !envIn.isExporting, defeq := false }
    unless ((auxLemmasExt.getState envIn).lemmas.find? key52).isSome do
      throwError "expected seeded aux lemma from retained firstEnv to survive into the next command"
    addDecl <| .thmDecl {
      name := `localSwitchOwner.aux_switch_next_cmd
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }

  -- Replay only `firstEnv`'s `localSwitchOwner.aux_same_key` in this new command; the next command
  -- must see `101 = 101` natively and export `101 = 101`.
  realizeConst `localSwitchOwner `localSwitchOwner.aux_same_key do
    throwError "expected cross-command replay of firstEnv aux_same_key memo"

  if (← getEnv).areRealizationsEnabledForConst `localDiscardedOwner then
    throwError "expected localDiscardedOwner realizations to remain disabled in next command"
  let ranNextRef ← IO.mkRef false
  let rejectedNext ←
    try
      realizeConst `localDiscardedOwner `localDiscardedOwner.aux_discarded_next do
        ranNextRef.set true
      pure false
    catch _ =>
      pure true
  unless rejectedNext && !(← ranNextRef.get) do
    throwError "expected realizeConst on discarded owner to fail before callback in next command"

  if (← getEnv).areRealizationsEnabledForConst `localDiscardWrapOwner then
    throwError "expected wrap_cmd_discard owner realizations to remain disabled in next command"
  let ranWrapRef ← IO.mkRef false
  let rejectedWrap ←
    try
      realizeConst `localDiscardWrapOwner `localDiscardWrapOwner.aux_discarded_wrap do
        ranWrapRef.set true
      pure false
    catch _ =>
      pure true
  unless rejectedWrap && !(← ranWrapRef.get) do
    throwError "expected realizeConst on wrap_cmd_discard owner to fail before callback"

  logInfo "aux_lemma_cache_persistence ok"

-- 5. Speculative native `enable_realizations` (matcher registration) rolled back by tactic backtracking
--    must clear `areRealizationsEnabledForConst`, and retrying after seeding `auxLemmasExt` must capture the cache.
def speculativeMatcherRollback (x y : Nat) : Nat := by
  first
  | let m : Nat := match x, y with | 0, 0 => 0 | _, _ => 1
    run_tac Lean.Elab.Tactic.withMainContext do
      let some decl := (← getLCtx).findFromUserName? `m | throwError "missing m"
      let some val := decl.value? | throwError "missing value of m"
      unless val.getAppFn.constName! == `speculativeMatcherRollback.match_1 do
        throwError "unexpected speculative matcher name {val.getAppFn.constName!}"
    fail
  | run_tac Lean.Elab.Tactic.withMainContext do
      let mName := `speculativeMatcherRollback.match_1
      if (← getEnv).contains mName then
        throwError "expected rolled-back matcher {mName} to be absent from env"
      if (← getEnv).areRealizationsEnabledForConst mName then
        throwError "expected rolled-back matcher {mName} not to keep realizations enabled"
      let (ty53, pf53) := mkEqNat 53
      let _ ← mkAuxLemma [] ty53 pf53 (cache := true)
    let m : Nat := match x, y with | 0, 0 => 0 | _, _ => 1
    run_tac Lean.Elab.Tactic.withMainContext do
      let (ty53, _) := mkEqNat 53
      let some decl := (← getLCtx).findFromUserName? `m | throwError "missing m"
      let some val := decl.value? | throwError "missing value of m"
      let owner := val.getAppFn.constName!
      let probeName := owner ++ `aux_retry_probe
      realizeConst owner probeName do
        let envIn ← getEnv
        let key53 : AuxLemmaKey := { type := ty53, isPrivate := !envIn.isExporting, defeq := false }
        unless ((auxLemmasExt.getState envIn).lemmas.find? key53).isSome do
          throwError "expected seeded aux lemma to be captured on retried native matcher enable"
        addDecl <| .thmDecl {
          name := probeName
          levelParams := []
          type := mkConst ``True
          value := mkConst ``True.intro
        }
    exact m

-- 6. Native lookup and export of earlier sibling installations retained directly or replayed in a later command.
example : 101 = 101 := localSwitchOwner.aux_same_key
example : 103 = 103 := localSwitchKeepOwner.aux_same_key

-- 7. Native owners in `Meta.realizeValue` must see enable-time constants and `auxLemmasExt`,
--    and `Meta.realizeConst` must install the owner's options and `optionFlags`.
def nativeEarly : Nat := 1
def nativeLater : Nat := 2

structure NativeRealizeKey where
  id : Nat
  deriving BEq, Hashable, TypeName

structure NativeRealizeVal where
  sawLater : Bool
  deriving TypeName

run_cmd liftTermElabM do
  let (ty60, pf60) := mkEqNat 60
  let _ ← mkAuxLemma [] ty60 pf60 (cache := true)
  modifyEnv fun e => Lean.setDefHeightOverride e ``nativeEarly 123456
  let res ← Meta.realizeValue ``nativeEarly ({ id := 98765 } : NativeRealizeKey) do
    let envIn ← getEnv
    let key60 : AuxLemmaKey := { type := ty60, isPrivate := !envIn.isExporting, defeq := false }
    if ((auxLemmasExt.getState envIn).lemmas.find? key60).isSome then
      throwError "expected later auxLemmasExt entry to be absent inside native realizeValue"
    if Lean.getMaxHeight envIn (mkConst ``nativeEarly) == 123456 then
      throwError "expected later defHeightOverrideExt entry to be absent inside native realizeValue"
    pure ({ sawLater := envIn.contains ``nativeLater } : NativeRealizeVal)
  if res.sawLater then
    throwError "expected nativeLater to be absent inside nativeEarly realizeValue"
  realizeConst ``nativeEarly `nativeEarly.aux_height_and_opt do
    let envIn ← getEnv
    if Lean.getMaxHeight envIn (mkConst ``nativeEarly) == 123456 then
      throwError "expected later defHeightOverrideExt entry to be absent inside native realizeConst"
    unless (← getOptions).getBool `debug.skipKernelTC false do
      throwError "expected realizeConst callback to observe debug.skipKernelTC = true"
    addDecl <| .thmDecl {
      name := `nativeEarly.aux_height_and_opt
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }

  addDecl <| .defnDecl {
    name := `localOptOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 61
    hints := .abbrev
    safety := .safe
  }
  withOptions (fun o => o.setBool `smartUnfolding false) do
    enableRealizationsForConst `localOptOwner
  withOptions (fun o => o.setBool `smartUnfolding true) do
    realizeConst `localOptOwner `localOptOwner.aux_opt_probe do
      let opts ← getOptions
      if opts.getBool `smartUnfolding true then
        throwError "expected realizeConst to install owner's smartUnfolding=false option"
      if (← readThe Core.Context).optionFlags.smartUnfolding then
        throwError "expected realizeConst to install owner's optionFlags"
      addDecl <| .thmDecl {
        name := `localOptOwner.aux_opt_probe
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }

-- 8. Distinct natively-enabled owners must keep separate memos for the same realized theorem name.
def nativeOwnerA : Nat := 11
def nativeOwnerB : Nat := 22

run_cmd liftTermElabM do
  let runsA ← IO.mkRef (0 : Nat)
  let runsB ← IO.mkRef (0 : Nat)
  let (tyA, pfA) := mkEqNat 111
  let (tyB, pfB) := mkEqNat 222
  let baseEnv ← getEnv
  realizeConst ``nativeOwnerA `sharedNativeKey do
    runsA.modify (· + 1)
    addDecl <| .thmDecl {
      name := `sharedNativeKey
      levelParams := []
      type := tyA
      value := pfA
    }
  let some ciA := (← getEnv).find? `sharedNativeKey | throwError "missing sharedNativeKey for A"
  unless ciA.type == tyA && (← runsA.get) == 1 do
    throwError "expected nativeOwnerA sharedNativeKey with tyA"
  setEnv baseEnv
  realizeConst ``nativeOwnerB `sharedNativeKey do
    runsB.modify (· + 1)
    addDecl <| .thmDecl {
      name := `sharedNativeKey
      levelParams := []
      type := tyB
      value := pfB
    }
  let some ciB := (← getEnv).find? `sharedNativeKey | throwError "missing sharedNativeKey for B"
  unless ciB.type == tyB && (← runsB.get) == 1 do
    throwError "expected nativeOwnerB sharedNativeKey with tyB"
  setEnv baseEnv
  realizeConst ``nativeOwnerA `sharedNativeKey do
    throwError "expected replay of nativeOwnerA memo"
  let some ciAReplay := (← getEnv).find? `sharedNativeKey | throwError "missing replayed A"
  unless ciAReplay.type == tyA && (← runsA.get) == 1 && (← runsB.get) == 1 do
    throwError "expected nativeOwnerA replay to keep tyA without rerunning"
  setEnv baseEnv
  realizeConst ``nativeOwnerB `sharedNativeKey do
    throwError "expected replay of nativeOwnerB memo"
  let some ciBReplay := (← getEnv).find? `sharedNativeKey | throwError "missing replayed B"
  unless ciBReplay.type == tyB && (← runsA.get) == 1 && (← runsB.get) == 1 do
    throwError "expected nativeOwnerB replay to keep tyB without rerunning"
  -- Replaying `B.outer` (whose callback requests B's memoized `sharedNativeKey` = 222) while the
  -- caller already sees A's `sharedNativeKey` = 111 must preserve 111 both immediately and on
  -- memo replay of `B.outer`, including native lookup and export (`Environment.lean:3118–3149`).
  setEnv baseEnv
  realizeConst ``nativeOwnerA `sharedNativeKey do
    throwError "expected replay of nativeOwnerA memo before B.outer"
  let afterA ← getEnv
  realizeConst ``nativeOwnerB `nativeOwnerB.outer do
    realizeConst ``nativeOwnerB `sharedNativeKey do
      throwError "expected replay of nativeOwnerB memo inside B.outer"
    let some ciInB := (← getEnv).find? `sharedNativeKey | throwError "missing sharedNativeKey inside B.outer"
    unless ciInB.type == tyB do
      throwError "expected B.outer callback to see B's sharedNativeKey (222)"
    addDecl <| .thmDecl {
      name := `nativeOwnerB.outer
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let some ciAfterOuter := (← getEnv).find? `sharedNativeKey | throwError "missing sharedNativeKey after B.outer"
  unless ciAfterOuter.type == tyA do
    throwError "expected caller to keep A's sharedNativeKey (111) after B.outer"
  unless (← getEnv).contains `nativeOwnerB.outer do
    throwError "expected nativeOwnerB.outer after B.outer"
  setEnv afterA
  realizeConst ``nativeOwnerB `nativeOwnerB.outer do
    throwError "expected replay of nativeOwnerB.outer from memo"
  let some ciAfterOuterReplay := (← getEnv).find? `sharedNativeKey | throwError "missing sharedNativeKey after B.outer memo replay"
  unless ciAfterOuterReplay.type == tyA do
    throwError "expected caller to keep A's sharedNativeKey (111) after B.outer memo replay"
  unless (← getEnv).contains `nativeOwnerB.outer do
    throwError "expected nativeOwnerB.outer after memo replay"

example : 111 = 111 := sharedNativeKey
example : True := nativeOwnerB.outer

-- 9. Nested `Core.State` frames routed through native `Term.elabTerm` must see the caller's live
--    `localRealizationCtxMap` and must not leak discarded nested enables globally.
elab "probe_nested_realize" : term => do
  unless (← getEnv).areRealizationsEnabledForConst `nestedOwner1 do
    throwError "expected nestedOwner1 to be enabled inside nested Term.elabTerm"
  withoutModifyingEnv do
    addDecl <| .defnDecl {
      name := `nestedOwner2
      levelParams := []
      type := mkConst ``Nat
      value := mkNatLit 62
      hints := .abbrev
      safety := .safe
    }
    enableRealizationsForConst `nestedOwner2
    unless (← getEnv).areRealizationsEnabledForConst `nestedOwner2 do
      throwError "expected nestedOwner2 to be enabled inside inner withoutModifyingEnv"
  unless (← getEnv).areRealizationsEnabledForConst `nestedOwner1 do
    throwError "expected nestedOwner1 to remain enabled after inner withoutModifyingEnv"
  if (← getEnv).areRealizationsEnabledForConst `nestedOwner2 then
    throwError "expected nestedOwner2 to be rolled back after inner withoutModifyingEnv"
  return mkNatLit 0

elab "probe_nested_realize_add" : term => do
  unless (← getEnv).areRealizationsEnabledForConst `nestedOwner1 do
    throwError "expected nestedOwner1 to be enabled inside nested add frame"
  addDecl <| .defnDecl {
    name := `nestedOwner3
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 63
    hints := .abbrev
    safety := .safe
  }
  enableRealizationsForConst `nestedOwner3
  return mkNatLit 0

run_cmd liftTermElabM do
  addDecl <| .defnDecl {
    name := `nestedOwner1
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 61
    hints := .abbrev
    safety := .safe
  }
  enableRealizationsForConst `nestedOwner1
  let _ ← Term.elabTerm (← `(probe_nested_realize)) none
  unless (← getEnv).areRealizationsEnabledForConst `nestedOwner1 do
    throwError "expected nestedOwner1 to remain enabled after Term.elabTerm"
  if (← getEnv).areRealizationsEnabledForConst `nestedOwner2 then
    throwError "expected nestedOwner2 not to leak out of Term.elabTerm"
  withoutModifyingEnv do
    let _ ← Term.elabTerm (← `(probe_nested_realize_add)) none
    unless (← getEnv).areRealizationsEnabledForConst `nestedOwner3 do
      throwError "expected nestedOwner3 inside outer withoutModifyingEnv"
  unless (← getEnv).areRealizationsEnabledForConst `nestedOwner1 do
    throwError "expected nestedOwner1 to survive outer withoutModifyingEnv"
  if (← getEnv).areRealizationsEnabledForConst `nestedOwner3 then
    throwError "expected nestedOwner3 to be discarded by outer withoutModifyingEnv"

run_cmd liftTermElabM do
  unless (← getEnv).areRealizationsEnabledForConst `nestedOwner1 do
    throwError "expected nestedOwner1 to persist into next command"
  if (← getEnv).areRealizationsEnabledForConst `nestedOwner2 then
    throwError "expected nestedOwner2 not to leak into next command"
  if (← getEnv).areRealizationsEnabledForConst `nestedOwner3 then
    throwError "expected nestedOwner3 not to leak into next command"

-- 10. Tactic backtracking rolling back a realization must not leave a stale host memo missing its
--     native installation.
def backtrackOwner : Nat := 77

theorem backtrackRealizeUse : 77 = 77 := by
  first
  | run_tac Lean.Elab.Tactic.withMainContext do
      let (ty77, pf77) := mkEqNat 77
      realizeConst ``backtrackOwner `backtrackOwner.aux_bt do
        addDecl <| .thmDecl {
          name := `backtrackOwner.aux_bt
          levelParams := []
          type := ty77
          value := pf77
        }
    fail
  | run_tac Lean.Elab.Tactic.withMainContext do
      let (ty77, pf77) := mkEqNat 77
      realizeConst ``backtrackOwner `backtrackOwner.aux_bt do
        addDecl <| .thmDecl {
          name := `backtrackOwner.aux_bt
          levelParams := []
          type := ty77
          value := pf77
        }
    exact backtrackOwner.aux_bt

-- 11. Retaining the head sibling installation after an intermediate sibling replay must export the
--     head installation (`104 = 104`), not the intermediate replay (`103 = 103`).
run_cmd liftTermElabM do
  addDecl <| .defnDecl {
    name := `localSwitchHeadOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 59
    hints := .abbrev
    safety := .safe
  }
  let pre ← getEnv
  enableRealizationsForConst `localSwitchHeadOwner
  let first ← getEnv
  setEnv pre
  modifyEnv fun env => auxLemmasExt.setState env {}
  enableRealizationsForConst `localSwitchHeadOwner
  let second ← getEnv
  let (ty1, pf1) := mkEqNat 103
  let (ty2, pf2) := mkEqNat 104
  setEnv first
  realizeConst `localSwitchHeadOwner `localSwitchHeadOwner.aux_same_key do
    addDecl <| .thmDecl {
      name := `localSwitchHeadOwner.aux_same_key
      levelParams := []
      type := ty1
      value := pf1
    }
  setEnv second
  realizeConst `localSwitchHeadOwner `localSwitchHeadOwner.aux_same_key do
    addDecl <| .thmDecl {
      name := `localSwitchHeadOwner.aux_same_key
      levelParams := []
      type := ty2
      value := pf2
    }
  let afterHead104 ← getEnv
  setEnv first
  realizeConst `localSwitchHeadOwner `localSwitchHeadOwner.aux_same_key do
    throwError "expected replay of first sibling memo"
  setEnv afterHead104

example : 104 = 104 := localSwitchHeadOwner.aux_same_key

-- 12. Inverse cross-command discard: create two sibling installations retaining neither, then in the
--     next command replay the first sibling ONLY inside `withoutModifyingEnv` — it must not export.
run_cmd liftTermElabM do
  addDecl <| .defnDecl {
    name := `localDiscardReplayOwner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 60
    hints := .abbrev
    safety := .safe
  }
  let pre ← getEnv
  enableRealizationsForConst `localDiscardReplayOwner
  let first ← getEnv
  setEnv pre
  modifyEnv fun env => auxLemmasExt.setState env {}
  enableRealizationsForConst `localDiscardReplayOwner
  let second ← getEnv
  let (ty1, pf1) := mkEqNat 105
  let (ty2, pf2) := mkEqNat 106
  setEnv first
  realizeConst `localDiscardReplayOwner `localDiscardReplayOwner.aux_same_key do
    addDecl <| .thmDecl {
      name := `localDiscardReplayOwner.aux_same_key
      levelParams := []
      type := ty1
      value := pf1
    }
  setEnv second
  realizeConst `localDiscardReplayOwner `localDiscardReplayOwner.aux_same_key do
    addDecl <| .thmDecl {
      name := `localDiscardReplayOwner.aux_same_key
      levelParams := []
      type := ty2
      value := pf2
    }
  -- Retain `first` (before `aux_same_key`), so neither installation is exported from this command.
  setEnv first

run_cmd liftTermElabM do
  withoutModifyingEnv do
    realizeConst `localDiscardReplayOwner `localDiscardReplayOwner.aux_same_key do
      throwError "expected replay of first sibling inside withoutModifyingEnv"
    unless (← getEnv).contains `localDiscardReplayOwner.aux_same_key do
      throwError "expected replayed sibling inside withoutModifyingEnv"
  if (← getEnv).contains `localDiscardReplayOwner.aux_same_key then
    throwError "expected discarded cross-command sibling replay to remain absent"

-- 13. Failing `Meta.realizeConst` callbacks memoize their error (running only once across retries)
--     and must not leak partial declarations added before throwing into the caller's environment.
run_cmd liftTermElabM do
  let failRuns ← IO.mkRef (0 : Nat)
  let runOnce : MetaM Bool :=
    try
      realizeConst ``Nat `Nat.aux_realize_fail_memo do
        failRuns.modify (· + 1)
        addDecl <| .thmDecl {
          name := `Nat.aux_realize_fail_partial
          levelParams := []
          type := mkConst ``True
          value := mkConst ``True.intro
        }
        throwError "intentional realize failure for memoization probe"
      pure false
    catch _ =>
      pure true
  let threw1 ← runOnce
  let threw2 ← runOnce
  unless threw1 && threw2 do
    throwError "expected both failing realizeConst calls to throw"
  let runs ← failRuns.get
  unless runs == 1 do
    throwError "expected failing realizeConst callback to run once and memoize its error, got {runs}"
  if (← getEnv).contains `Nat.aux_realize_fail_partial then
    throwError "expected partial declaration from throwing realizeConst callback not to leak to caller"

-- 14. Throwing `Meta.realizeConst` after `setEnv base` must not retract unrelated declarations
--     created on an earlier sibling branch (`afterSibling`).
run_cmd liftTermElabM do
  let base ← getEnv
  addDecl <| .defnDecl {
    name := `siblingAfterFail
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 61
    hints := .abbrev
    safety := .safe
  }
  let afterSibling ← getEnv
  setEnv base
  let threw ←
    try
      realizeConst ``Nat `Nat.aux_fail_after_set_env do
        throwError "intentional failure after setEnv base"
      pure false
    catch _ =>
      pure true
  unless threw do
    throwError "expected realizeConst to throw"
  setEnv afterSibling
  unless (← getEnv).contains `siblingAfterFail do
    throwError "expected siblingAfterFail to survive throwing realizeConst on older branch"

example : siblingAfterFail = 61 := rfl

-- 15. Same native owner shares one memo identity across recursive and outer `Meta.realizeConst` calls.
run_cmd liftTermElabM do
  let runs ← IO.mkRef (0 : Nat)
  let runFail : MetaM Bool :=
    try
      realizeConst ``nativeEarly `nativeEarly.aux_same_identity_fail do
        runs.modify (· + 1)
        throwError "intentional nativeEarly failure"
      pure false
    catch _ =>
      pure true
  realizeConst ``nativeEarly `nativeEarly.aux_outer_catch do
    let innerThrew ← runFail
    unless innerThrew do
      throwError "expected inner nativeEarly failure to throw"
    addDecl <| .thmDecl {
      name := `nativeEarly.aux_outer_catch
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let outerThrew ← runFail
  unless outerThrew do
    throwError "expected outer nativeEarly failure to throw"
  let n ← runs.get
  unless n == 1 do
    throwError "expected nativeEarly recursive+outer failure memo to run once, got {n}"

-- 16. A `Meta.realizeConst` callback starts from its owner's saved constants, not later realizations
--     already on the caller's branch; a nested request replays them onto the callback's branch.
--     An explicit captured outer `Environment` (`caller`) must still observe its own branch.
run_cmd liftTermElabM do
  realizeConst ``nativeEarly `nativeEarly.aux_k1 do
    addDecl <| .thmDecl {
      name := `nativeEarly.aux_k1
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  let caller ← getEnv
  unless caller.containsOnBranch `nativeEarly.aux_k1 do
    throwError "expected aux_k1 on caller branch"
  realizeConst ``nativeEarly `nativeEarly.aux_k2 do
    unless caller.containsOnBranch `nativeEarly.aux_k1 do
      throwError "expected captured caller env to still contain aux_k1 inside aux_k2"
    if (← getEnv).containsOnBranch `nativeEarly.aux_k1 then
      throwError "expected aux_k1 not to be on branch at entry of aux_k2"
    realizeConst ``nativeEarly `nativeEarly.aux_k1 do
      throwError "expected nested aux_k1 inside aux_k2 to replay from memo"
    unless (← getEnv).containsOnBranch `nativeEarly.aux_k1 do
      throwError "expected aux_k1 to be on branch after nested replay inside aux_k2"
    addDecl <| .thmDecl {
      name := `nativeEarly.aux_k2
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }

-- 17. Replayed `MapDeclarationExtension` entries (`congrKindsExt`) are visible via default `asyncMode`,
--     scoped per declaration in `(asyncMode := .async .mainEnv) (asyncDecl := ...)`, and remain absent
--     in `(asyncMode := .local)` immediately, on memo hit, and in a subsequent command.
run_cmd liftTermElabM do
  let pre ← getEnv
  let kA := `nativeEarly.aux_congr_ext
  let kB := `nativeEarly.aux_congr_ext_b
  realizeConst ``nativeEarly kA do
    addDecl <| .thmDecl {
      name := kA
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
    modifyEnv fun env => congrKindsExt.insert env kA #[.fixed]
  realizeConst ``nativeEarly kB do
    addDecl <| .thmDecl {
      name := kB
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
    modifyEnv fun env => congrKindsExt.insert env kB #[.fixed]
  let envAfter ← getEnv
  unless (congrKindsExt.find? envAfter kA).isSome && (congrKindsExt.find? envAfter kB).isSome do
    throwError "expected congrKindsExt.find? (default asyncMode) to see both replayed entries"
  let stA := congrKindsExt.toPersistentEnvExtension.getState envAfter (asyncMode := .async .mainEnv) (asyncDecl := kA)
  let stB := congrKindsExt.toPersistentEnvExtension.getState envAfter (asyncMode := .async .mainEnv) (asyncDecl := kB)
  unless stA.contains kA && !stA.contains kB do
    throwError "expected asyncDecl := kA state to contain only kA, not kB"
  unless stB.contains kB && !stB.contains kA do
    throwError "expected asyncDecl := kB state to contain only kB, not kA"
  if (congrKindsExt.find? (asyncMode := .local) envAfter kA).isSome then
    throwError "expected congrKindsExt.find? (asyncMode := .local) to remain absent immediately"
  setEnv pre
  realizeConst ``nativeEarly kA do
    throwError "expected replay of aux_congr_ext from memo"
  realizeConst ``nativeEarly kB do
    throwError "expected replay of aux_congr_ext_b from memo"
  let envReplay ← getEnv
  unless (congrKindsExt.find? envReplay kA).isSome && (congrKindsExt.find? envReplay kB).isSome do
    throwError "expected congrKindsExt.find? (default asyncMode) to see both entries on memo hit"
  let stAReplay := congrKindsExt.toPersistentEnvExtension.getState envReplay (asyncMode := .async .mainEnv) (asyncDecl := kA)
  unless stAReplay.contains kA && !stAReplay.contains kB do
    throwError "expected asyncDecl := kA state on memo hit to contain only kA"
  if (congrKindsExt.find? (asyncMode := .local) envReplay kA).isSome then
    throwError "expected congrKindsExt.find? (asyncMode := .local) to remain absent on memo hit"

run_cmd liftTermElabM do
  let env ← getEnv
  unless (congrKindsExt.find? env `nativeEarly.aux_congr_ext).isSome do
    throwError "expected congrKindsExt.find? (sync) to persist into next command"
  if (congrKindsExt.find? (asyncMode := .local) env `nativeEarly.aux_congr_ext).isSome then
    throwError "expected congrKindsExt.find? (asyncMode := .local) to stay absent in next command"

-- 18. A successful `Meta.realizeConst` callback that discards a temporary declaration inside
--     `withoutModifyingEnv` must not publish that discarded declaration immediately, on memo replay,
--     or in export.
run_cmd liftTermElabM do
  let pre ← getEnv
  let tmpName := `nativeEarly.aux_discarded_tmp
  let keepName := `nativeEarly.aux_kept_after_discard
  realizeConst ``nativeEarly keepName do
    withoutModifyingEnv do
      addDecl <| .thmDecl {
        name := tmpName
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
      unless (← getEnv).contains tmpName do
        throwError "expected tmpName inside withoutModifyingEnv"
    if (← getEnv).contains tmpName then
      throwError "expected tmpName absent after withoutModifyingEnv inside callback"
    addDecl <| .thmDecl {
      name := keepName
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  if (← getEnv).contains tmpName then
    throwError "expected discarded tmpName absent immediately after realizeConst"
  unless (← getEnv).contains keepName do
    throwError "expected keepName present after realizeConst"
  setEnv pre
  realizeConst ``nativeEarly keepName do
    throwError "expected keepName to replay from memo"
  if (← getEnv).contains tmpName then
    throwError "expected discarded tmpName absent after memo replay"
  unless (← getEnv).contains keepName do
    throwError "expected keepName present after memo replay"

run_cmd liftTermElabM do
  if (← getEnv).contains `nativeEarly.aux_discarded_tmp then
    throwError "expected discarded tmpName absent in next command"
  unless (← getEnv).contains `nativeEarly.aux_kept_after_discard do
    throwError "expected keepName present in next command"

-- 19. Memo replay invokes `EnvExtension.replay?` even when `oldState == newState` and the first
--     caller's state happened to be unchanged: a second caller with a different state still gets replayed.
run_cmd liftTermElabM do
  let owner := `replayUnchangedOwner
  let key := `replayUnchangedOwner.aux_k
  addDecl <| .defnDecl {
    name := owner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 65
    hints := .abbrev
    safety := .safe
  }
  modifyEnv fun env => congrKindsExt.insert env key #[.fixed]
  enableRealizationsForConst owner
  let pre ← getEnv
  -- First caller already has `key` in `congrKindsExt`; callback does NOT modify `congrKindsExt` (`old == new`).
  realizeConst owner key do
    addDecl <| .thmDecl {
      name := key
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
  -- Second caller restores `pre` and clears `congrKindsExt` in `checked` (`asyncMode := .sync`), then hits the memo for `key`.
  withoutModifyingEnv do
    setEnv pre
    modifyEnv fun env => congrKindsExt.toEnvExtension.modifyState (asyncMode := .sync) env fun st => { st with state := {} }
    if (congrKindsExt.find? (← getEnv) key).isSome then
      throwError "expected cleared congrKindsExt before memo replay"
    realizeConst owner key do
      throwError "expected replay of replayUnchangedOwner.aux_k from memo"
    unless (congrKindsExt.find? (← getEnv) key).isSome do
      throwError "expected EnvExtension.replay? to run on memo hit even when old == new"

-- 20. Post-enable `@[instance]` on a pre-existing declaration must not be visible inside an
--     earlier natively-enabled owner's `realizeValue`.
class LateRealizeClass (α : Type) where
  val : Nat

@[instance_reducible] def lateRealizeInstDef : LateRealizeClass Unit := ⟨42⟩

def nativeInstOwner : Nat := 66

attribute [instance] lateRealizeInstDef

run_cmd liftTermElabM do
  let res ← Meta.realizeValue ``nativeInstOwner ({ id := 98766 } : NativeRealizeKey) do
    let r ← Meta.trySynthInstance (mkApp (mkConst ``LateRealizeClass) (mkConst ``Unit))
    pure ({ sawLater := r.toOption.isSome } : NativeRealizeVal)
  if res.sawLater then
    throwError "expected post-enable @[instance] not to be synthesized inside nativeInstOwner.realizeValue"

-- 21. Enabling a new local owner after a checked-only replay (§17) must preserve the owner's saved
--     `checked` overlay inside its `realizeConst` callback (`.sync` sees `kA`, `.local` excludes `kA`).
run_cmd liftTermElabM do
  let owner := `checkedOverlayOwner
  addDecl <| .defnDecl {
    name := owner
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 67
    hints := .abbrev
    safety := .safe
  }
  enableRealizationsForConst owner
  realizeConst owner `checkedOverlayOwner.aux_probe do
    let envIn ← getEnv
    unless (congrKindsExt.find? (asyncMode := .sync) envIn `nativeEarly.aux_congr_ext).isSome do
      throwError "expected owner's saved checked overlay (.sync) to contain kA inside callback"
    if (congrKindsExt.find? (asyncMode := .local) envIn `nativeEarly.aux_congr_ext).isSome then
      throwError "expected owner's saved .local state to exclude kA inside callback"
    addDecl <| .thmDecl {
      name := `checkedOverlayOwner.aux_probe
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }

-- 22. Transitioning a diverged `checked` extension back to equal `base` via `setState (asyncMode := .sync)`
--     must clear the `checked` overlay immediately, across command boundaries, and in module export.
run_cmd liftTermElabM do
  let env0 ← getEnv
  unless (congrKindsExt.find? (asyncMode := .sync) env0 `nativeEarly.aux_congr_ext).isSome do
    throwError "expected kA present in .sync before clearing"
  let localSt := congrKindsExt.toEnvExtension.getState (asyncMode := .local) env0
  modifyEnv fun env => congrKindsExt.toEnvExtension.setState (asyncMode := .sync) env localSt
  if (congrKindsExt.find? (asyncMode := .sync) (← getEnv) `nativeEarly.aux_congr_ext).isSome then
    throwError "expected kA absent in .sync immediately after setState"

run_cmd liftTermElabM do
  if (congrKindsExt.find? (asyncMode := .sync) (← getEnv) `nativeEarly.aux_congr_ext).isSome then
    throwError "expected kA absent in .sync in the next command after setState"

-- 22b. Replacing one map entry with another (`remove A, add B`) in a single command via
--      `setState (asyncMode := .sync)` with no prior checked overlay must drop A and keep only B
--      in the next command and in module export.
def replaceMapA : Nat := 1
def replaceMapB : Nat := 2

run_cmd liftTermElabM do
  let env0 ← getEnv
  let stA := (congrKindsExt.toEnvExtension.getState (asyncMode := .sync) env0)
  let stA := { stA with state := stA.state.insert ``replaceMapA #[.fixed] }
  modifyEnv fun env => congrKindsExt.toEnvExtension.setState (asyncMode := .sync) env stA

run_cmd liftTermElabM do
  let env0 ← getEnv
  unless (congrKindsExt.find? (asyncMode := .sync) env0 ``replaceMapA).isSome do
    throwError "expected replaceMapA present in .sync before replacement"
  let st0 := congrKindsExt.toEnvExtension.getState (asyncMode := .sync) env0
  let stB := { st0 with state := (st0.state.erase ``replaceMapA).insert ``replaceMapB #[.fixed] }
  modifyEnv fun env => congrKindsExt.toEnvExtension.setState (asyncMode := .sync) env stB

run_cmd liftTermElabM do
  let env ← getEnv
  if (congrKindsExt.find? (asyncMode := .sync) env ``replaceMapA).isSome then
    throwError "expected replaceMapA absent in .sync after single-command replacement"
  unless (congrKindsExt.find? (asyncMode := .sync) env ``replaceMapB).isSome do
    throwError "expected replaceMapB present in .sync after single-command replacement"

-- 22c. A `.local`-only `setState` (both inside a forwarded `wrap_cmd` and directly) erasing
--      `replaceMapB` and adding a local-only entry with no prior checked overlay must only
--      update `.local`: `.sync` (and module export / importers) must keep `replaceMapB` and
--      exclude the local-only entries.
def replaceMapLocalFwd : Nat := 3
def replaceMapLocalOnly : Nat := 4

wrap_cmd run_cmd liftTermElabM do
  let env0 ← getEnv
  let st0 := congrKindsExt.toEnvExtension.getState (asyncMode := .local) env0
  let stLocal := { st0 with state := (st0.state.erase ``replaceMapB).insert ``replaceMapLocalFwd #[.fixed] }
  modifyEnv fun env => congrKindsExt.toEnvExtension.setState (asyncMode := .local) env stLocal

run_cmd liftTermElabM do
  let env ← getEnv
  if (congrKindsExt.find? (asyncMode := .local) env ``replaceMapB).isSome then
    throwError "expected replaceMapB absent in .local after forwarded .local setState"
  unless (congrKindsExt.find? (asyncMode := .local) env ``replaceMapLocalFwd).isSome do
    throwError "expected replaceMapLocalFwd present in .local after forwarded .local setState"
  unless (congrKindsExt.find? (asyncMode := .sync) env ``replaceMapB).isSome do
    throwError "expected replaceMapB still present in .sync after forwarded .local setState"
  if (congrKindsExt.find? (asyncMode := .sync) env ``replaceMapLocalFwd).isSome then
    throwError "expected replaceMapLocalFwd absent in .sync after forwarded .local setState"
  -- Re-sync `.local` to `.sync` so the direct `.local` test below also starts from a shared base.
  let syncSt := congrKindsExt.toEnvExtension.getState (asyncMode := .sync) env
  modifyEnv fun env => congrKindsExt.toEnvExtension.setState (asyncMode := .local) env syncSt

run_cmd liftTermElabM do
  let env0 ← getEnv
  let st0 := congrKindsExt.toEnvExtension.getState (asyncMode := .local) env0
  let stLocal := { st0 with state := (st0.state.erase ``replaceMapB).insert ``replaceMapLocalOnly #[.fixed] }
  modifyEnv fun env => congrKindsExt.toEnvExtension.setState (asyncMode := .local) env stLocal
  let env1 ← getEnv
  if (congrKindsExt.find? (asyncMode := .local) env1 ``replaceMapB).isSome then
    throwError "expected replaceMapB absent in .local immediately after .local setState"
  unless (congrKindsExt.find? (asyncMode := .local) env1 ``replaceMapLocalOnly).isSome do
    throwError "expected replaceMapLocalOnly present in .local immediately after .local setState"
  unless (congrKindsExt.find? (asyncMode := .sync) env1 ``replaceMapB).isSome do
    throwError "expected replaceMapB still present in .sync immediately after .local setState"
  if (congrKindsExt.find? (asyncMode := .sync) env1 ``replaceMapLocalOnly).isSome then
    throwError "expected replaceMapLocalOnly absent in .sync immediately after .local setState"

run_cmd liftTermElabM do
  let env ← getEnv
  if (congrKindsExt.find? (asyncMode := .local) env ``replaceMapB).isSome then
    throwError "expected replaceMapB absent in .local in next command after .local setState"
  unless (congrKindsExt.find? (asyncMode := .local) env ``replaceMapLocalOnly).isSome do
    throwError "expected replaceMapLocalOnly present in .local in next command after .local setState"
  unless (congrKindsExt.find? (asyncMode := .sync) env ``replaceMapB).isSome do
    throwError "expected replaceMapB still present in .sync in next command after .local setState"
  if (congrKindsExt.find? (asyncMode := .sync) env ``replaceMapLocalOnly).isSome then
    throwError "expected replaceMapLocalOnly absent in .sync in next command after .local setState"

-- 23. Callback that discards `X`, keeps `Y`, then reintroduces `X` with a distinct type must keep
--     the final `X` and `Y` in order without reintroducing the discarded `X`.
run_cmd liftTermElabM do
  let pre ← getEnv
  let (tyOld, pfOld) := mkEqNat 201
  let (tyNew, pfNew) := mkEqNat 202
  let xName := `nativeEarly.aux_reintro_x
  let yName := `nativeEarly.aux_reintro_y
  realizeConst ``nativeEarly xName do
    withoutModifyingEnv do
      addDecl <| .thmDecl {
        name := xName
        levelParams := []
        type := tyOld
        value := pfOld
      }
    addDecl <| .thmDecl {
      name := yName
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
    addDecl <| .thmDecl {
      name := xName
      levelParams := []
      type := tyNew
      value := pfNew
    }
  let some ciX := (← getEnv).find? xName | throwError "missing reintroduced X"
  unless ciX.type == tyNew && (← getEnv).contains yName do
    throwError "expected reintroduced X (202) and Y immediately"
  setEnv pre
  realizeConst ``nativeEarly xName do
    throwError "expected memo replay of reintroduced X"
  let some ciXReplay := (← getEnv).find? xName | throwError "missing reintroduced X on replay"
  unless ciXReplay.type == tyNew && (← getEnv).contains yName do
    throwError "expected reintroduced X (202) and Y on memo replay"

example : 202 = 202 := nativeEarly.aux_reintro_x
example : True := nativeEarly.aux_reintro_y

-- 24. Non-command (`run_tac`) checked-only memo replay must preserve checked-only provenance and
--     never leak `congrKindsExt` into `asyncMode := .local` immediately or in the next command.
--     Declare `nativeForwardedOwner` beforehand so §25 can test its first materialization inside a
--     forwarded command after this checked-only mutation.
def nativeForwardedOwner : Nat := 1

theorem checkedOnlyTacReplay : True := by
  run_tac do
    let pre ← getEnv
    let kTac := `nativeEarly.aux_congr_tac
    let kTacNested := `checkedOnlyTacReplay.aux_congr_tac
    let (eqTy, eqPf) := mkEqNat 210
    realizeConst ``nativeEarly kTac do
      addDecl <| .thmDecl {
        name := kTac
        levelParams := []
        type := eqTy
        value := eqPf
      }
      modifyEnv fun env => congrKindsExt.insert env kTac #[.fixed]
      backwardDefeqAttr.setTag kTac
    realizeConst ``nativeEarly kTacNested do
      addDecl <| .thmDecl {
        name := kTacNested
        levelParams := []
        type := mkConst ``True
        value := mkConst ``True.intro
      }
      modifyEnv fun env => congrKindsExt.insert env kTacNested #[.fixed]
    if (congrKindsExt.find? (asyncMode := .local) (← getEnv) kTac).isSome then
      throwError "expected kTac absent in .local immediately after run_tac realizeConst"
    unless (congrKindsExt.find? (asyncMode := .sync) (← getEnv) kTac).isSome do
      throwError "expected kTac present in .sync immediately after run_tac realizeConst"
    setEnv pre
    realizeConst ``nativeEarly kTac do
      throwError "expected kTac memo hit inside run_tac"
    realizeConst ``nativeEarly kTacNested do
      throwError "expected kTacNested memo hit inside run_tac"
    if (congrKindsExt.find? (asyncMode := .local) (← getEnv) kTac).isSome then
      throwError "expected kTac absent in .local after run_tac memo replay"
    unless (congrKindsExt.find? (asyncMode := .sync) (← getEnv) kTac).isSome do
      throwError "expected kTac present in .sync after run_tac memo replay"
  exact trivial

run_cmd liftTermElabM do
  let env ← getEnv
  if (congrKindsExt.find? (asyncMode := .local) env `nativeEarly.aux_congr_tac).isSome then
    throwError "expected kTac absent in .local in the next command after run_tac memo replay"
  unless (congrKindsExt.find? (asyncMode := .sync) env `nativeEarly.aux_congr_tac).isSome do
    throwError "expected kTac present in .sync in the next command after run_tac memo replay"

-- 25. First native materialization inside a forwarded command (`wrap_cmd`) after a checked-only
--     mutation must not inherit the later caller's `forwarded_checked_exts`.
wrap_cmd run_cmd liftTermElabM do
  unless (congrKindsExt.find? (asyncMode := .sync) (← getEnv) `nativeEarly.aux_congr_tac).isSome do
    throwError "expected caller forwarded command to see kTac in .sync"
  realizeConst ``nativeForwardedOwner `nativeForwardedOwner.aux_fwd_check do
    if (congrKindsExt.find? (asyncMode := .sync) (← getEnv) `nativeEarly.aux_congr_tac).isSome then
      throwError "expected earlier nativeForwardedOwner context not to see later kTac from forwarded_checked_exts"
    addDecl <| .thmDecl {
      name := `nativeForwardedOwner.aux_fwd_check
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
