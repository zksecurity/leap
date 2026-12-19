import LeapRefinement.Host.DeriveBodies
import LeapRefinement.Host.PureRun
import Lean

/-! # Dispatch and carrier proofs for the Twin evaluator -/

open Lean Elab Tactic Meta Command
open Aeneas Aeneas.Std
open Leap.Host.Occurrence (Body MBody)

namespace Layered.Stateful.KeyDispatch

/-- A fresh output of a bind has no frame facts until the call is inspected.
Discharge the engine-free cases by structure alone. -/
private partial def trivialKey? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``True then return some (mkConst ``True.intro)
  if ty.isAppOfArity ``And 2 then
    let a := ty.appFn!.appArg!
    let b := ty.appArg!
    let some l ← trivialKey? a | return none
    let some r ← trivialKey? b | return none
    return some (mkApp4 (mkConst ``And.intro) a b l r)
  return none

def closeTrivialKey : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some proof ← trivialKey? (← goal.getType) | return false
  goal.assign proof
  replaceMainGoal []
  return true

/-- Branch on a generated dispatch without rewriting the surrounding evaluator. -/
private theorem keyDite {α : Sort _} (P : α → Prop) (Q : Prop)
    (c : Prop) [Decidable c] (t : c → α) (e : ¬c → α) (run : P (dite c t e))
    (yes : ∀ h, P (t h) → Q) (no : ∀ h, P (e h) → Q) : Q := by
  by_cases h : c
  · rw [dite_eq_left h] at run
    exact yes h run
  · rw [dite_eq_right h] at run
    exact no h run

private theorem keyIte {α : Sort _} (P : α → Prop) (Q : Prop)
    (c : Prop) [Decidable c] (t e : α) (run : P (ite c t e))
    (yes : P t → Q) (no : P e → Q) : Q := by
  by_cases h : c
  · rw [ite_eq_left h] at run
    exact yes run
  · rw [ite_eq_right h] at run
    exact no run

/-- Eliminate an untracked discriminant with a motive over the run alone.
The key hypotheses and the continuation stay outside the case split. -/
private def splitKeyCases (run : Ident) (node : Expr) (major : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let type := (← instantiateMVars decl.type).headBeta.consumeMData
  let some (_, lhs, _) := type.eq? | throwError "expected run"
  let lhs := lhs.consumeMData
  let old := if lhs.isAppOf ``MBody.evalWith || lhs.isAppOf ``Body.eval then
    lhs.getArg! (lhs.getAppNumArgs - 3) else lhs
  let discr := node.getArg! major
  let domain ← inferType discr
  let info ← getConstInfoInduct node.getAppFn.constName!.getPrefix
  let motive ← withLocalDeclD `x domain fun x => do
    let body := mkAppN node.getAppFn (node.getAppArgs.set! major x)
    let selected := type.replace fun e => if e == old then some body else none
    mkLambdaFVars #[x] (← mkArrow selected (← goal.getType))
  let cases := mkConst (mkCasesOnName info.name) (.zero :: node.getAppFn.constLevels!.tail!)
  let mut proof := mkAppN cases (node.getAppArgs.extract 0 info.numParams ++ #[motive, discr])
  let mut goals := #[]
  for ctor in info.ctors do
    let branch ← mkFreshExprSyntheticOpaqueMVar (← inferType proof).bindingDomain!
    proof := mkApp proof branch
    let sub ← branch.mvarId!.clear decl.fvarId
    let (_, sub) ← sub.introN (← getConstInfoCtor ctor).numFields
    let (_, sub) ← sub.intro run.getId
    goals := goals.push sub
  goal.assign (mkApp proof decl.toExpr)
  replaceMainGoal goals.toList

private def splitKeyIf (run : Ident) (node : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let type ← instantiateMVars decl.type
  let alpha ← inferType node
  let pred ← withLocalDeclD `branch alpha fun b => mkLambdaFVars #[b] (type.replace fun e =>
    if e.consumeMData == node.consumeMData then some b else none)
  let dep := node.isAppOf ``dite
  let rule := if dep then ``keyDite else ``keyIte
  let proof := mkAppN (mkConst rule node.getAppFn.constLevels!)
    (#[alpha, pred, ← g.getType] ++ node.getAppArgs.extract 1 5 ++ #[decl.toExpr])
  let ty ← inferType proof
  let yes ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let no ← mkFreshExprSyntheticOpaqueMVar ty.bindingBody!.bindingDomain!
  g.assign (mkApp2 proof yes no)
  let mut goals := #[]
  for arg in #[yes, no] do
    let sub ← arg.mvarId!.clear decl.fvarId
    let (_, sub) ← sub.introN (if dep then 1 else 0)
    let (_, sub) ← sub.intro run.getId
    goals := goals.push sub
  replaceMainGoal goals.toList

def splitKeyRun (run : Ident) (node : Expr) : TacticM Unit := do
  let head := node.getAppFn
  let some nm := head.constName? | throwError "expected a generated dispatch, got {head}"
  let env ← getEnv
  if nm == ``dite || nm == ``ite then
    splitKeyIf run node
    return
  if let some matcher ← matchMatcherApp? node then
    for discr in matcher.discrs do
      let type ← inferType discr
      if type.isAppOf ``UScalar && !discr.isFVar then
        let actual ← Term.exprToSyntax discr
        let wordVar := mkIdent (← mkFreshUserName `word)
        evalTactic (← `(tactic| generalize $actual:term = $wordVar:ident at $run:ident))
    evalTactic (← `(tactic| split at $run:ident))
    return
  let major ← match env.find? nm with
    | some (.recInfo info) => pure (info.numParams + info.numMotives + info.numMinors + info.numIndices)
    | _ =>
      if nm.getString! != "casesOn" then throwError "expected a recursor, got {head}"
      let info ← getConstInfoInduct nm.getPrefix
      pure (info.numParams + 1 + info.numIndices)
  if nm.getPrefix == ``Option || nm.getPrefix == ``core.result.Result then
    splitKeyCases run node major
    return
  let discr := node.getArg! major
  let discrSyntax ← Term.exprToSyntax discr
  if discr.isFVar then
    evalTactic (← `(tactic| cases $discrSyntax:term))
  else
    evalTactic (← `(tactic| generalize shape : $discrSyntax:term = selected at $run:ident; cases selected))

/-- Compute only the selected dispatch, leaving the rest of the body opaque. -/
private partial def keyHead (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta.consumeMData
  if e.isHeadBetaTarget then return ← keyHead e.headBeta
  if e.isLet then return ← keyHead (e.letBody!.instantiate1 e.letValue!)
  if let some e ← reduceRecMatcher? e then return ← keyHead e
  return e

def reduceKeyBranch (run : Ident) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let type := (← instantiateMVars decl.type).headBeta.consumeMData
  let some (_, lhs, _) := type.eq? | throwError "expected run in branch"
  let lhs := lhs.consumeMData
  let old := if lhs.isAppOf ``MBody.evalWith || lhs.isAppOf ``Body.eval then
    lhs.getArg! (lhs.getAppNumArgs - 3) else lhs
  let reduced ← keyHead old
  let type := type.replace fun e => if e == old then some reduced else none
  if type != decl.type then
    replaceMainGoal [← (← getMainGoal).changeLocalDecl decl.fvarId type]

/-- Use the same test for the type and its carrier, so each concrete index
reduces to the instance synthesized at the selected leaf. -/
private def selectCarrier (C : Type → Type) (test : Bool) (left right : Type)
    (l : C left) (r : C right) : C (Bool.casesOn (motive := fun _ => Type) test left right) :=
  Bool.casesOn (motive := fun b => C (Bool.casesOn (motive := fun _ => Type) b left right)) test l r

private partial def carrierTree (carrier tree : Expr) : MetaM Expr := do
  let tree := tree.consumeMData
  if tree.isAppOfArity ``Bool.casesOn 4 then
    let left := tree.getArg! 2
    let right := tree.getArg! 3
    return mkApp6 (mkConst ``selectCarrier) carrier (tree.getArg! 1) left right
      (← carrierTree carrier left) (← carrierTree carrier right)
  if tree.hasLooseBVars then throwError "expected a concrete carrier leaf"
  synthInstance (mkApp carrier (← whnf tree))

elab "key_carrier% " cls:ident family:ident : term => do
  let decl ← realizeGlobalConstNoOverloadWithInfo family
  let some root := (← getConstInfo decl).value? | throwError "missing carrier family"
  let some familyName := root.constName? | throwError "expected a named carrier family"
  let some cases := (← getConstInfo familyName).value? | throwError "missing carrier tree"
  unless cases.isLambda do throwError "expected a generated type family"
  let carrier := mkConst (← realizeGlobalConstNoOverloadWithInfo cls)
  return mkLambda `i .default cases.bindingDomain! (← carrierTree carrier cases.bindingBody!)

partial def keyMemberNames (e : Expr) : MetaM (Array Name) := do
  let e := e.consumeMData
  if e.isLambda then return ← keyMemberNames e.bindingBody!
  let some head := e.getAppFn.constName? | throwError "expected generated Fin cases"
  if head == ``Fin.elim0 then return #[]
  unless head == ``Fin.cases do throwError "expected Fin.cases, got {head}"
  let some member := (e.getArg! 2).getAppFn.constName?
    | throwError "expected named generated body"
  return #[member] ++ (← keyMemberNames (e.getArg! 3))

/-- Expose just the selected constructor tree. -/
elab "key_member_run " run:ident member:ident x:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected run"
  let member ← realizeGlobalConstNoOverloadWithInfo member
  let some value := (← getConstInfo member).value? | throwError "missing body"
  let body := (mkApp value (← getLocalDeclFromUserName x.getId).toExpr).headBeta
  let args := lhs.getAppArgs
  let entry ← mkAppM ``MBody.entry #[body]
  let lhs := mkAppN lhs.getAppFn ((args.set! 6 body).set! 7 entry)
  replaceMainGoal [← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs rhs)]

def keyLift (run : Ident) (rule : Name) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected lift equation"
  let lhs := lhs.consumeMData
  let node := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData
  let result := rhs.appArg!
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let params := if lhs.isAppOf ``Body.eval then #[lhs.getArg! 1] else
    #[lhs.getArg! 1, lhs.getArg! 4, lhs.getArg! 2, lhs.getArg! 3, lhs.getArg! 5]
  let proof := mkAppN (mkConst rule) (params ++ #[target.getArg! 2, target.getArg! 1, node.appArg!,
    lhs.appArg!, result.appArg!, result.appFn!.appArg!, decl.toExpr])
  let sub ← mkFreshExprSyntheticOpaqueMVar (← inferType proof).bindingDomain!
  goal.assign (mkApp proof sub)
  let g ← sub.mvarId!.clear decl.fvarId
  let (_, g) ← g.intro run.getId
  replaceMainGoal [g]

universe u

private def rangeLeaf {n : Nat} (P : Fin n → Sort u) (j : Fin n) (arm : P j)
    (i : Fin n) (lo : j.val ≤ i.val) (hi : i.val < j.val + 1) : P i :=
  (show j = i from Fin.ext (Nat.le_antisymm lo (Nat.le_of_lt_succ hi))) ▸ arm

private def rangeSplit {n : Nat} (P : Fin n → Sort u) (lo mid hi : Nat)
    (left : ∀ i : Fin n, lo ≤ i.val → i.val < mid → P i)
    (right : ∀ i : Fin n, mid ≤ i.val → i.val < hi → P i)
    (i : Fin n) (lower : lo ≤ i.val) (upper : i.val < hi) : P i :=
  if h : i.val < mid then left i lower h else right i (Nat.le_of_not_gt h) upper

private def fullRange {n : Nat} (P : Fin n → Sort u)
    (tree : ∀ i : Fin n, 0 ≤ i.val → i.val < n → P i) (i : Fin n) : P i :=
  tree i (Nat.zero_le _) i.isLt

/-- Subdivide the interval without accumulating successor projections in the motive. -/
private partial def rangeTree (u : Level) (size motive : Expr) (arms : Array (Expr × Expr))
    (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    let (index, arm) := arms[lo]!
    mkApp4 (mkConst ``rangeLeaf [u]) size motive index arm
  else
    let mid := (lo + hi) / 2
    mkApp7 (mkConst ``rangeSplit [u]) size motive (mkNatLit lo) (mkNatLit mid) (mkNatLit hi)
      (rangeTree u size motive arms lo mid) (rangeTree u size motive arms mid hi)

/-- Assemble a family over the generated evaluator. The callback receives the
full Twin owner of each arm. Check the index independently of the arm's type,
since multiple members can have the same input and output types. -/
def evaluatorFamily (target : Expr) (arm : Name → MetaM Expr) : MetaM Expr := do
  let some value := (← getConstInfo `Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members).value?
    | throwError "missing evaluator members"
  let names ← keyMemberNames value
  let .forallE _ domain _ _ := target | throwError "expected a family"
  let_expr Fin size := domain | throwError "expected a finite family"
  let some n := (← whnf size).rawNatLit? | throwError "expected a fixed family size"
  unless names.size == n do throwError "expected {n} members, got {names.size}"
  let mut seen : NameSet := {}
  let mut cases := #[]
  for member in names do
    let owner := member.getPrefix
    unless member == owner ++ `member && (`Leap.Host.Twin.Body.Kernel.nbe).isPrefixOf owner do
      throwError "unexpected evaluator arm {member}"
    let index ← whnf (mkConst (owner ++ `index))
    let_expr Fin.mk _ pos _ := index | throwError "invalid index for {owner}"
    unless (← whnf pos).rawNatLit? == some cases.size do
      throwError "wrong index for {owner} at position {cases.size}"
    if seen.contains owner then throwError "duplicate evaluator member {owner}"
    seen := seen.insert owner
    cases := cases.push (index, ← arm owner)
  let motive := mkLambda target.bindingName! .default target.bindingDomain! target.bindingBody!
  if n == 0 then throwError "empty evaluator family"
  let u ← withLocalDeclD `i domain fun i => getLevel (mkApp motive i).headBeta
  return mkApp3 (mkConst ``fullRange [u]) size motive (rangeTree u size motive cases 0 n)

/-- Select a concrete member body from a generated evaluator table by kernel reflexivity. -/
elab "key_member_eq% " group:ident idx:ident body:ident : term => do
  let groupName ← realizeGlobalConstNoOverloadWithInfo group
  let idxName ← realizeGlobalConstNoOverloadWithInfo idx
  let bodyName ← realizeGlobalConstNoOverloadWithInfo body
  let rhs := mkConst bodyName
  mkAuxTheorem (← mkEq (mkApp (mkConst groupName) (mkConst idxName)) rhs) (← mkEqRefl rhs)

end Layered.Stateful.KeyDispatch
