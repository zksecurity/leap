import Lean.Elab.Command
import Lean.Elab.ElabRules
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.AbstractNestedProofs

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

  -- 2. Local owner: later Lean-only `mkAuxLemma` absent inside, inner entry absent outside.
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

  -- Retain `firstEnv` across the command boundary so the next command must see `seeded52`.
  setEnv firstEnv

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

-- 5. Speculative native `enable_realizations` (matcher registration) rolled back by tactic backtracking,
--    then retried after seeding `auxLemmasExt`, must still capture the seeded cache.
def speculativeMatcherRollback (x y : Nat) : Nat := by
  first
  | let m : Nat := match x, y with | 0, 0 => 0 | _, _ => 1
    fail
  | run_tac Lean.Elab.Tactic.withMainContext do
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
