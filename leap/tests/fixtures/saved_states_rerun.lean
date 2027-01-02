import Lean

open Lean Meta Elab Command Tactic

/-- Runs each `simp` and `simp_all` of `cmd` again, as a linter does, on every goal it had and in that goal's saved
state: the theorems that the runs used are `lemmas`. Every run takes its names from the generator of the saved states. -/
elab "again " lemmas:str cmd:command : command => do
  let start := (← get).infoState.trees.size
  elabCommand cmd
  let mut found := #[]
  for tree in (← get).infoState.trees.toArray.extract start do
    found := tree.foldInfo (init := found) fun ci info found => match info with
      | .ofTacticInfo i => if i.stx.isOfKind ``Parser.Tactic.simp || i.stx.isOfKind ``Parser.Tactic.simpAll then found.push (ci, i) else found
      | _ => found
  let mut used := #[]
  for (ci, i) in found do
    for goal in i.goalsBefore do
      let some decl := i.mctxBefore.decls.find? goal | throwError "no goal"
      let run : TermElabM Simp.UsedSimps := do
        let used ← IO.mkRef ({} : Simp.UsedSimps)
        discard <| Tactic.run goal do
          let all := i.stx.isOfKind ``Parser.Tactic.simpAll
          let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext i.stx (eraseLocal := all) (kind := if all then .simpAll else .simp) (ignoreStarArg := all)
          let stats ← if all then pure (← Meta.simpAll (← getMainGoal) ctx simprocs).2
            else dischargeWrapper.with fun discharge? => simpLocation ctx simprocs discharge? (expandOptLocation i.stx[5])
          used.set stats.usedTheorems
        used.get
      let lemmas ← liftCoreM <| ci.runMetaM decl.lctx do withMCtx i.mctxBefore run.run'
      used := used ++ lemmas.toArray.filterMap fun o => if let .decl n .. := o then some n else none
  let names := " ".intercalate (used.toList.map toString)
  unless names == lemmas.getString do throwError "the runs used {names}"

again "Nat.add_zero Nat.zero_add"
example (a : Nat) (p : Nat → Prop) (h : p a) : p (a + 0) ∧ p (0 + a) := by
  constructor
  all_goals simp
  all_goals exact h

again "Nat.zero_add Nat.add_zero"
example (a : Nat) (p : Nat → Prop) (h : p a) : p (0 + a) ∧ p (a + 0) := by
  constructor
  all_goals simp
  all_goals exact h

-- The two lemmas' variables have other types.
again "Nat.add_zero List.append_nil"
example (a : Nat) (l : List Nat) (p : Nat → Prop) (q : List Nat → Prop) (h : p a) (h' : q l) : p (a + 0) ∧ q (l ++ []) := by
  constructor
  all_goals simp
  · exact h
  · exact h'

again "Nat.zero_add Nat.mul_one Nat.add_zero"
example (a : Nat) (p : Nat → Prop) (h : p a) : p (a + 0) ∧ p (0 + a) ∧ p (a * 1) := by
  constructor
  rotate_left
  constructor
  all_goals simp_all

-- A term made through a name means the name's variable of now, also after two more declarations of it.
run_meta do
  let fresh := mkFreshExprMVar (mkConst ``Nat)
  let first ← getMCtx
  discard fresh
  let second ← getMCtx
  discard fresh
  let third ← getMCtx
  let names ← getNGen
  setMCtx first
  let a ← fresh
  let held := (← inferType (← mkEqRefl a)).appArg!
  setMCtx second
  setNGen names
  let b ← fresh
  discard <| inferType (← mkEqRefl b)
  setMCtx third
  setNGen names
  let x ← fresh
  let y ← fresh
  unless a == b && b == x do throwError "the names differ"
  y.mvarId!.assign held
  x.mvarId!.assign (mkNatLit 17)
  if ← isDefEq y (mkNatLit 99) then throwError "the first variable was assigned"
  unless (← instantiateMVars y) == mkNatLit 17 do throwError "the value is lost"
  setMCtx first

-- Also a universe metavariable's name.
run_meta do
  let first ← getMCtx
  discard mkFreshLevelMVar
  let second ← getMCtx
  discard mkFreshLevelMVar
  let third ← getMCtx
  let names ← getNGen
  setMCtx first
  let a ← mkFreshLevelMVar
  let held := (← inferType (mkSort a)).sortLevel!
  assignLevelMVar a.mvarId! Level.zero
  setMCtx second
  setNGen names
  let b ← mkFreshLevelMVar
  discard <| inferType (mkSort b)
  setMCtx third
  setNGen names
  let x ← mkFreshLevelMVar
  let y ← mkFreshLevelMVar
  unless a == b && b == x do throwError "the names differ"
  assignLevelMVar y.mvarId! held
  assignLevelMVar x.mvarId! Level.one
  if ← isLevelDefEq y Level.one then throwError "the first variable's value is used"
  unless ← isLevelDefEq y (mkLevelSucc Level.one) do throwError "the value is lost"
  setMCtx first
  unless (← instantiateLevelMVars a) == a do throwError "the first context has a later value"

-- A metavariable's type can mention it.
run_meta do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let type := mkApp (mkLambda `n .default (mkConst ``Nat) (mkConst ``Nat)) m
  m.mvarId!.setType type
  discard <| isDefEq (mkNatLit 0) (mkNatLit 1)
  unless (← inferType m) == type do throwError "another type"

-- After going back, a term of a metavariable that is no longer declared has no type.
run_meta do
  let base ← getMCtx
  let f ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let app := mkApp f (mkNatLit 0)
  unless (← inferType app) == mkConst ``Nat do throwError "another type"
  setMCtx base
  let accepted ← try discard <| inferType app; pure true catch _ => pure false
  if accepted then throwError "it still has one"
