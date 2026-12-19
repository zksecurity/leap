module

public import LeapRefinement.Fixpoint
public meta import Lean

/-!
# Unwinding an Accepted Call

`unwind h` decomposes a hypothesis `h : e = Result.ok v` about an extracted function body into the cases in
which it returns: it binds each opaque step, reduces binds of values and reassociates nested binds,
splits branches, and names the components of tuples bound by `let (a, b) := …`. `unwind h using
[l₁, …]` also records, for each opaque step `f … = Result.ok x`, what the lemmas `lᵢ` about `f` conclude
from it.

`peel h as ⟨x, hx⟩` works one step at a time. It normalizes the binds and pure lets in `h`, introduces
the result `x` of the first opaque call and its equation `hx`, and keeps the remaining equation as
`h`. When a branch comes first, it splits `h` into cases and retains equations for its scrutinees. A leading tuple let is reduced
before looking for the call or branch. When an `if` splits into two goals, use `case isTrue` and
`case isFalse` to select them. Use `rename_i` to name the branch's condition hypothesis.
-/

public section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Layered.Check

open Lean Elab Tactic Meta in
/-- Split a bound value of a product type into its components. -/
meta partial def unwindDestruct (x : Ident) : TacticM Unit := withMainContext do
  let ty ← whnfR (← instantiateMVars (← getLocalDeclFromUserName x.getId).type)
  if ty.isAppOf ``Prod then
    let a := mkIdent (← mkFreshUserName `a)
    let b := mkIdent (← mkFreshUserName `b)
    evalTactic (← `(tactic| obtain ⟨$a, $b⟩ := $x:ident))
    unwindDestruct a
    unwindDestruct b

open Lean Elab Tactic Meta in
/-- Expose a product at a destructuring let and retain its equation. -/
private meta def exposeProduct (h : Ident) (p : Expr) : TacticM Unit := do
  unless p.isAppOf ``Prod.mk do
    let v := mkIdent (← mkFreshUserName `v)
    let e := mkIdent (← mkFreshUserName `e)
    let ps ← Term.exprToSyntax p
    evalTactic (← `(tactic| generalize $e:ident : $ps = $v:ident at $h:ident))
    unwindDestruct v

open Lean Elab Tactic Meta in
/-- Reduce `uncurry f p` in `h`, naming the components of `p` when it is a computed product. -/
meta def unwindUncurry (h : Ident) (u : Expr) : TacticM Unit := do
  exposeProduct h (u.getArg! 4)
  evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair] at $h:ident))

open Lean Elab Tactic Meta in
/-- Reduce an administrative expression at the head of the call or of a bound computation. -/
private meta def unwindLet (h : Ident) (e : Expr) : TacticM Bool := do
  let head := e.getAppFn
  if e.isLet || head.isLambda || head.isLet then
    evalTactic (← `(tactic| dsimp only at $h:ident))
    return true
  if e.isAppOf ``Aeneas.Std.uncurry then
    unwindUncurry h e
    return true
  let some major := (if e.isAppOf ``Prod.casesOn || e.isAppOf ``Prod.recOn then e.getAppArgs[3]?
    else if e.isAppOf ``Prod.rec then e.getAppArgs[4]?
    else none) | return false
  exposeProduct h major
  evalTactic (← `(tactic| dsimp only at $h:ident))
  return true

open Lean Elab Tactic Meta in
/-- Replace the leading computation `m` of `h`'s left side (the side itself, or the first step of its leading bind)
by the definitionally equal `m'`. -/
meta def unwindLead (h : Ident) (m m' : Expr) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "unwind: not an equation"
  let lhs := lhs.consumeMData
  let isBind := lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind
  let newLhs := if isBind && (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData == m then
      mkAppN lhs.getAppFn (lhs.getAppArgs.set! (lhs.getAppNumArgs - 2) m')
    else if lhs == m then m' else lhs
  if newLhs == lhs then throwError "unwind: the step is not leading"
  let newTy ← mkEq newLhs rhs
  liftMetaTactic1 fun g => g.replaceLocalDeclDefEq decl.fvarId newTy

open Lean Elab Tactic Meta in
/-- Reduce the `if` that heads `h`'s left side, or heads the first step of its leading bind: by a hypothesis that
already decides its condition, or else by splitting on the condition with the `if`'s own decision procedure into
goals tagged `isTrue` and `isFalse`, each with the condition as an inaccessible hypothesis. -/
elab "unwind_cond " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | throwError "unwind_cond: not an equation"
  let lhs := lhs.consumeMData
  let isBind := lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind
  let m := if isBind then (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData else lhs
  unless m.isAppOf ``ite || m.isAppOf ``dite do throwError "unwind_cond: no leading if"
  let dep := m.isAppOf ``dite
  let c := m.getArg! 1
  let g ← getMainGoal
  -- Reduce the `if` in `g` by the hypothesis `hc : c` (positive) or `hc : ¬c`.
  let reduce (g : MVarId) (positive : Bool) (hc : Expr) : MetaM MVarId := g.withContext do
    let eqn := if dep then (if positive then ``dite_eq_left else ``dite_eq_right)
      else (if positive then ``ite_eq_left else ``ite_eq_right)
    let mEq ← mkAppOptM eqn #[c, m.getArg! 2, hc, m.getArg! 0, m.getArg! 3, m.getArg! 4]
    let hDecl ← getLocalDeclFromUserName h.getId
    let lhsEq ← if isBind then
        let motive ← withLocalDeclD `z (← inferType m) fun z =>
          mkLambdaFVars #[z] (mkAppN lhs.getAppFn (lhs.getAppArgs.set! (lhs.getAppNumArgs - 2) z))
        mkCongrArg motive mEq
      else pure mEq
    let proof ← mkEqTrans (← mkEqSymm lhsEq) hDecl.toExpr
    return (← g.replace hDecl.fvarId proof).mvarId
  -- A condition already decided by a hypothesis in context reduces without a split.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty == c then
      replaceMainGoal [← reduce g true d.toExpr]
      return
    if ty.isAppOfArity ``Not 1 && ty.appArg!.consumeMData == c then
      replaceMainGoal [← reduce g false d.toExpr]
      return
  let (pos, neg) ← g.byCasesDec c (m.getArg! 2) (← mkFreshUserName `h)
  replaceMainGoal [← reduce pos.mvarId true (mkFVar pos.fvarId), ← reduce neg.mvarId false (mkFVar neg.fvarId)]

open Lean Elab Tactic Meta in
/-- Reduce or split a branch `m` of `h`: a match with a single alternative (a tuple pattern) on a
computed value names the value's components and reduces; any other branch is split. -/
meta def unwindBranch (h : Ident) (m : Expr) : TacticM Unit := do
  if let some app ← matchMatcherApp? m then
    if app.alts.size == 1 then
      for d in app.discrs do
        unless d.isAppOf ``Prod.mk || d.isFVar do
          let v := mkIdent (← mkFreshUserName `v)
          let e := mkIdent (← mkFreshUserName `e)
          let ds ← Term.exprToSyntax d
          evalTactic (← `(tactic| generalize $e:ident : $ds = $v:ident at $h:ident))
          unwindDestruct v
        if d.isFVar then
          let some ldecl := (← getLCtx).find? d.fvarId! | pure ()
          unwindDestruct (mkIdent ldecl.userName)
      evalTactic (← `(tactic| simp only at $h:ident))
      return
  if m.isAppOf ``ite || m.isAppOf ``dite then
    evalTactic (← `(tactic| first
      | simp only [↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
          dite_true, dite_false] at $h:ident
      | unwind_cond $h:ident
      | split at $h:ident))
  else
    -- A match on a constructor reduces in place: the new equation is definitionally the old one.
    match ← reduceMatcher? m with
    | .reduced r => unwindLead h m r.headBeta
    | .stuck _ => evalTactic (← `(tactic| split at $h:ident))
    | _ => evalTactic (← `(tactic| first | simp only at $h:ident | split at $h:ident))

open Lean Elab Tactic Meta in
/-- The function a lemma's last hypothesis `f .. = Result.ok ..` is about. -/
meta def unwindLemmaHead (n : Name) : TacticM (Option Name) := withMainContext do
  let ty ← match (← getLCtx).findFromUserName? n with
    | some ld => instantiateMVars ld.type
    | none => pure (← getConstInfo (← realizeGlobalConstNoOverloadCore n)).type
  forallTelescopeReducing ty fun xs _ => do
    let some x := xs.back? | return none
    let some (_, l, _) := (← instantiateMVars (← inferType x)).eq? | return none
    return l.consumeMData.getAppFn.constName?

open Lean Elab Tactic Meta in
/-- Replace `h` by the equation `proof` proves from it. -/
meta def unwindReplace (h : Ident) (proof : Expr → MetaM Expr) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let p ← proof decl.toExpr
  liftMetaTactic1 fun g => do return (← g.replace decl.fvarId p).mvarId

open Lean Elab Tactic Meta in
/-- One step of decomposing an accepted call `h : e = Result.ok v`: reduce or reassociate a bind of a value
or of a bind, split a bound or outer branch, or bind an opaque first step and split the bound value
into its components; fails once `e` is a value or an opaque call. -/
meta def unwindStepCore (h : Ident) (lems : Array Ident) (ty : Expr) : TacticM Unit := withMainContext do
  let some (_, lhs, rhs) := ty.eq? | throwError "unwind: not an equation"
  let lhs := lhs.consumeMData
  -- A leading let or beta-redex reduces in place: the new equation is definitionally the old one.
  if lhs.isLet || lhs.getAppFn.isLambda then
    let reduced := if lhs.isLet then lhs.letBody!.instantiate1 lhs.letValue! else lhs.headBeta
    let decl ← getLocalDeclFromUserName h.getId
    let newTy ← mkEq reduced rhs
    liftMetaTactic1 fun g => g.replaceLocalDeclDefEq decl.fvarId newTy
    return
  if ← unwindLet h lhs then return
  else if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    if x.isAppOf ``Aeneas.Std.Result.ok then
      -- Rewrite only the leading bind of a value, by the instance of its equation.
      let k := lhs.getArg! (lhs.getAppNumArgs - 1)
      let eqn := if lhs.isAppOf ``Aeneas.Std.bind then ``Aeneas.Std.bind_ok else ``Aeneas.Std.bind_tc_ok
      unwindReplace h fun e => do
        mkEqTrans (← mkEqSymm (← mkAppM eqn #[x.appArg!, k])) e
    else if ← unwindLet h x then return
    else if x.isAppOf ``Bind.bind || x.isAppOf ``Aeneas.Std.bind then
      evalTactic (← `(tactic| simp only [bind_assoc_eq, Aeneas.Std.bind_assoc] at $h:ident))
    else if x.isAppOf ``ite || x.isAppOf ``dite || (← isMatcherApp x) then
      unwindBranch h x
    else
      let v := mkIdent (← mkFreshUserName `v)
      let hv := mkIdent (← mkFreshUserName `hv)
      evalTactic (← `(tactic| obtain ⟨$v, $hv, $h:ident⟩ := bind_eq_ok $h:ident))
      withMainContext do
        let hvTy ← instantiateMVars (← getLocalDeclFromUserName hv.getId).type
        let head := hvTy.eq?.bind fun (_, l, _) => l.consumeMData.getAppFn.constName?
        for lem in lems do
          if head.isSome && (← unwindLemmaHead lem.getId) == head then
            evalTactic (← `(tactic| have := $lem $hv))
      unwindDestruct v
  else if lhs.isAppOf ``Aeneas.Std.Result.ok then
    throwError "unwind: value"
  else
    unwindBranch h lhs

open Lean Elab Tactic Meta in
/-- One step of `unwind`. -/
elab "unwind_step " h:ident lems:ident* : tactic => withMainContext do
  unwindStepCore h lems (← instantiateMVars (← getLocalDeclFromUserName h.getId).type)

open Lean Elab Tactic Meta in
/-- Clear the recorded steps `e = Result.ok v` of an unwound call. -/
elab "clear_steps" : tactic => withMainContext do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    if let some (_, _, r) := (← instantiateMVars ld.type).eq? then
      if r.consumeMData.isAppOf ``Aeneas.Std.Result.ok then
        try liftMetaTactic1 fun g => g.clear ld.fvarId catch _ => pure ()

/-- Decompose an accepted call down to the values it returns, recording what the lemmas listed after `using` say
about each opaque step. -/
syntax "unwind " ident (" using " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| unwind $h:ident) => `(tactic| repeat' unwind_step $h:ident)
  | `(tactic| unwind $h:ident using [$ls,*]) => `(tactic| repeat' unwind_step $h:ident $(ls.getElems)*)

syntax &"peel " ident &" as " "⟨" ident ", " ident "⟩" : tactic

open Lean Elab Tactic Meta in
private meta partial def peelAccepted (h x hx : Ident) : TacticM Unit := do
  -- Simplify administrative binds without unfolding the extracted calls themselves.
  evalTactic (← `(tactic| try simp only [Aeneas.Std.bind_assoc, bind_assoc_eq,
    bind_ok, bind_tc_ok, lift] at $h:ident))
  if (← getGoals).isEmpty then return
  withMainContext do
    let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
    let some (_, lhs, rhs) := ty.eq? | throwErrorAt h "peel expects an equation"
    unless rhs.consumeMData.isAppOf ``Result.ok do
      throwErrorAt h "peel expects a successful result on the right of the equation"
    let lhs := lhs.consumeMData
    let isBind := lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind
    let first := if isBind then (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData else lhs
    if ← unwindLet h lhs then
      peelAccepted h x hx
    else if isBind && (← unwindLet h first) then
      peelAccepted h x hx
    else if first.isAppOf ``ite || first.isAppOf ``dite then
      evalTactic (← `(tactic| split at $h:ident))
    else if let some app ← matchMatcherApp? first then
      -- Name applied scrutinees before eliminating them, keeping the equations in scope.
      let mut discrs : Array (Ident × Ident × Term) := #[]
      for discr in app.discrs do
        unless discr.isFVar || (← isConstructorApp discr) do
          let eq := mkIdent (← mkFreshUserName `scrutineeEq)
          let var := mkIdent (← mkFreshUserName `scrutinee)
          discrs := discrs.push (eq, var, ← Term.exprToSyntax discr)
      for (eq, var, discr) in discrs do
        evalTactic (← `(tactic| try generalize $eq:ident : $discr = $var:ident at $h:ident))
      evalTactic (← `(tactic| split at $h:ident))
    else if isBind then
      evalTactic (← `(tactic|
        obtain ⟨$x:ident, $hx:ident, $h:ident⟩ := bind_eq_ok $h:ident))
    else
      throwErrorAt h "peel found no bind or branch to expose"

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| peel $h:ident as ⟨$x:ident, $hx:ident⟩) => peelAccepted h x hx

end Layered.Check
