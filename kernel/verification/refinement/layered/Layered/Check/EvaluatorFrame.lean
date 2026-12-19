import Layered.CoreBlock
import Layered.Check.Unwind
import LeapRefinement.Fixpoint

/-! # Pointwise admissibility and equation traversal for evaluator frames -/

open Leap.Refinement.Fixpoint
open Aeneas Aeneas.Std Result Kernel Lean Elab Meta Tactic Lean.Order
namespace Layered.Check.EvaluatorFrame
universe u v

def evaluatorComponents : CoreM (Array Name) := do
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) ``Kernel.nbe.reduction.Engine.scoped_whnf
    | throwError "missing evaluator block"
  return info.declNames.map fun orig => `Proof.Core ++ orig.replacePrefix `Kernel.nbe.Engine .anonymous

def frameProjection (i count : Nat) (frames : Expr) : Expr :=
  let tail := (List.range i).foldl (fun p _ => mkProj ``And 1 p) frames
  if i + 1 = count then tail else mkProj ``And 0 tail

/-- A getter projects from the evaluator tuple. Its frame follows the
same path through the conjunction of component predicates. -/
def getterFrame (n : Name) (frames : Expr) : MetaM Expr := do
  let some val := (← getConstInfo n).value? | throwError "expected getter {n}"
  let rec liftProj (e : Expr) : MetaM Expr := do
    match e with
    | .proj ``PProd i p => return mkProj ``And i (← liftProj p)
    | .bvar 0 => return frames
    | _ => throwError "invalid getter {n}"
  liftProj val.bindingBody!

private theorem admissibleReturn {α : Type} (P : α → Prop) :
    admissible (fun (v : Result α) => ∀ y, v = ok y → P y) := by
  apply admissible_pi
  exact fun y => admissible_eq_ok (P y) y

/-- Lift the return predicate through each ordinary argument using the
component's pointwise order. The projection theorem checks the frame. -/
partial def pointAdm (ty inst frame : Expr) : MetaM Expr := do
  if ty.isForall then
    let_expr Lean.Order.instCCPOPi dom family instances := inst |
      throwError "expected pointwise order"
    let (p, h) ← withLocalDeclD frame.bindingName! dom fun x => do
      let tail := frame.bindingBody!.instantiate1 x
      let pf ← pointAdm (ty.bindingBody!.instantiate1 x) (instances.beta #[x]) tail
      let pr := (← inferType pf).getArg! 2
      return (← mkLambdaFVars #[x] pr, ← mkLambdaFVars #[x] pf)
    return mkApp5 (mkConst ``Lean.Order.admissible_pi_apply [1,1]) dom family instances p h
  let_expr Result α := ty | throwError "expected a result"
  let p ← withLocalDeclD `out α fun y => do
    let post := frame.bindingBody!.instantiate1 y
    unless post.isForall && !post.bindingBody!.hasLooseBVars do throwError "expected implication"
    mkLambdaFVars #[y] post.bindingBody!
  return mkApp2 (mkConst ``admissibleReturn) α p

/-- The state invariant is fixed across all ordinary arguments of the call. -/
def contextualAdm (ty inst frame : Expr) : MetaM Expr := do
  let domain := frame.bindingDomain!
  withLocalDeclD frame.bindingName! domain fun ctx => do
    let pf ← pointAdm ty inst (frame.bindingBody!.instantiate1 ctx)
    let pred := (← inferType pf).getArg! 2
    let motive ← withLocalDeclD `fn ty fun fn =>
      mkLambdaFVars #[fn, ctx] (mkApp pred fn)
    mkAppOptM ``Lean.Order.admissible_pi
      #[some ty, some inst, some domain, some motive, some (← mkLambdaFVars #[ctx] pf)]

/-- Lift the component frames through their actual projection theorems and
combine them in the same right-nested order as the evaluator. -/
def declareFrames (declName : Name) (names : Array Name) (frameType : Name → Expr → MetaM Expr)
    (prove : Expr → Expr → Expr → MetaM Expr) : MetaM Unit := do
  let proofs ← names.toList.mapM fun getter => do
    let fnType ← withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs =>
      inferType (mkApp (mkConst getter) fs)
    withLocalDeclD `f fnType fun f => do
      let frame ← frameType getter f
      let pred ← mkLambdaFVars #[f] frame
      let lift := mkApp (mkConst (getter ++ `admissible)) pred
      let admTy ← inferType lift
      let_expr Lean.Order.admissible ty inst _ := admTy.bindingDomain! | throwError "expected admissibility"
      return mkApp lift (← prove ty inst frame)
  let mut some proof := proofs.getLast? | throwError "empty evaluator block"
  for next in proofs.dropLast.reverse do
    let p ← inferType next
    let q ← inferType proof
    proof := mkAppN (mkConst ``Lean.Order.admissible_and [1])
      #[p.getArg! 0, p.getArg! 1, p.getArg! 2, q.getArg! 2, next, proof]
  let type ← inferType proof
  let predicate := type.getArg! 2
  addDecl (.defnDecl {
    «name» := declName
    levelParams := []
    type := ← inferType predicate
    value := predicate
    hints := .regular 0
    safety := .safe })
  let checked := mkApp3 (mkConst ``Lean.Order.admissible [1]) (type.getArg! 0) (type.getArg! 1) (mkConst declName)
  addDecl (.thmDecl {
    «name» := declName ++ `admissible
    levelParams := []
    type := checked
    value := proof })

private partial def collectEdges (proof ty : Expr) (out : Array (Expr × Expr × Expr)) :
    MetaM (Array (Expr × Expr × Expr)) := do
  let ty ← whnf ty
  if let some (_, lhs, rhs) := ty.eq? then
    return out.push (lhs, rhs, proof)
  if ty.isAppOf ``And then
    let out ← collectEdges (mkProj ``And 0 proof) ty.appFn!.appArg! out
    collectEdges (mkProj ``And 1 proof) ty.appArg! out
  else return out

/-- A returned engine can pass through several binds. Follow the equalities
between the preserved fields in dataflow order, including joined branches. -/
private partial def solveEdges (target : Expr) (edges : Array (Expr × Expr × Expr)) :
    MetaM (Option Expr) := do
  let ty ← whnf target
  if ty.isConstOf ``True then return some (mkConst ``True.intro)
  if ty.isAppOf ``And then
    let some l ← solveEdges ty.appFn!.appArg! edges | return none
    let some r ← solveEdges ty.appArg! edges | return none
    return some (mkApp4 (mkConst ``And.intro) ty.appFn!.appArg! ty.appArg! l r)
  let some (_, lhs, rhs) := ty.eq? | return none
  let mut cur := lhs
  let mut proof := none
  for _ in [:edges.size + 1] do
    if ← isDefEq cur rhs then
      if let some p := proof then return some p
      return some (← mkEqRefl lhs)
    let some (_, y, h) ← edges.findM? (fun (x, _, _) => isDefEq cur x) | return none
    proof := some (← match proof with
      | none => pure h
      | some p => mkEqTrans p h)
    cur := y
  return none

def closeImpossible (call : Ident) : TacticM Bool := do
  let callHead ← withMainContext do
    let ty := (← getLocalDeclFromUserName call.getId).type
    pure (ty.eq?.bind fun (_, lhs, _) => lhs.getAppFn.constName?)
  if callHead == some ``Result.fail then
    evalTactic (← `(tactic| exact (vis_not_ok $call:ident).elim))
    return true
  if callHead == some ``Result.div then
    evalTactic (← `(tactic| exact (div_not_ok $call:ident).elim))
    return true
  withMainContext do
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      if rhs.isAppOf ``Result.ok then
        if lhs.isAppOf ``Result.fail then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (vis_not_ok $h:ident).elim))
          return true
        if lhs.isAppOf ``Result.div then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (div_not_ok $h:ident).elim))
          return true
    return false

def constructorFacts : TacticM (Array Ident) := withMainContext do
    let mut casesAt := #[]
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      let constructed (e : Expr) := e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr || e.isAppOf ``Prod.mk
      if constructed rhs && !constructed lhs then
        casesAt := casesAt.push (mkIdent ld.userName)
      else if constructed lhs && !constructed rhs then
        let reversed ← mkAppM ``Eq.symm #[ld.toExpr]
        let n ← mkFreshUserName `constructorAt
        let g ← (← getMainGoal).assert n (← inferType reversed) reversed
        let (_, g) ← g.intro1P
        replaceMainGoal [g]
        casesAt := casesAt.push (mkIdent n)
    pure casesAt

def projectJoined (keeps : Name) (d : LocalDecl) : MetaM (Expr × Expr) := do
  let ty := d.type
  unless ty.isAppOf keeps do return (d.toExpr, ty)
  let v := ty.appArg!
  unless v.isFVar || v.isApp do return (d.toExpr, ty)
  for ld in ← getLCtx do
    let some (_, lhs, rhs) := ld.type.eq? | continue
    let ctor := fun (e : Expr) => e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr || e.isAppOf ``Prod.mk
    let (toVal, eq) ← if lhs == v && ctor rhs then pure (rhs, ld.toExpr)
      else if rhs == v && ctor lhs then pure (lhs, ← mkEqSymm ld.toExpr)
      else continue
    let proof ← mkEqMP (← mkCongrArg ty.appFn! eq) d.toExpr
    return (proof, mkApp ty.appFn! toVal)
  return (d.toExpr, ty)

def closeEdges (keeps : Name) (facts : Array Ident) : TacticM Bool := withMainContext do
  let mut edges := #[]
  for fact in facts do
    let d ← getLocalDeclFromUserName fact.getId
    let (proof, ty) ← if d.userName.toString.startsWith "joinedFrame" then projectJoined keeps d else pure (d.toExpr, d.type)
    edges ← collectEdges proof ty edges
  let some proof ← solveEdges (← getMainTarget) edges | return false
  (← getMainGoal).assign proof
  replaceMainGoal []
  return true

theorem bindEqOk {α : Type u} {β : Type v} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = ok out) :
    ∃ v, a = ok v ∧ k v = ok out := by
  cases a using Result.cases with
  | ret v => exact ⟨v, rfl, by simpa using call⟩
  | vis i k' => exact (vis_not_ok ((bind_vis i k' k).symm.trans call)).elim
  | div => exact (div_not_ok ((bind_div k).symm.trans call)).elim

private theorem uncurryProjections {α : Type u} {β : Type v} {γ : Sort _}
    (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p
  rfl

private theorem splitReturn {α : Type u} {p : Prop} [Decidable p] {x y : Result α}
    {out : α} (P : Prop) (h : (if p then x else y) = ok out)
    (yes : p → x = ok out → P) (no : ¬p → y = ok out → P) : P := by
  by_cases hp : p
  · exact yes hp ((ite_eq_left hp).symm.trans h)
  · exact no hp ((ite_eq_right hp).symm.trans h)

private theorem splitDepReturn {α : Type u} {p : Prop} [Decidable p]
    {x : p → Result α} {y : ¬p → Result α} {out : α}
    (P : Prop) (h : dite p x y = ok out)
    (yes : ∀ hp, x hp = ok out → P) (no : ∀ hp, y hp = ok out → P) : P := by
  by_cases hp : p
  · exact yes hp ((dite_eq_left hp).symm.trans h)
  · exact no hp ((dite_eq_right hp).symm.trans h)

private def splitReturnGoal (call : Ident) (dep : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName call.getId
  let rule := if dep then ``splitDepReturn else ``splitReturn
  let k ← mkAppM rule #[← g.getType, decl.toExpr]
  let t ← inferType k
  let branches ← #[t.bindingDomain!, t.bindingBody!.bindingDomain!].mapM fun ty => do
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let g ← m.mvarId!.clear decl.fvarId
    let (_, g) ← g.intro1P
    let (_, g) ← g.intro call.getId
    return (m, g)
  g.assign (mkAppN k (branches.map Prod.fst))
  replaceMainGoal (branches.map Prod.snd).toList

private theorem bindStep {α : Type u} {β : Type v} {a : Result α} {k : α → Result β} {out : β}
    (P : Prop) (h : Aeneas.Std.bind a k = ok out)
    (step : ∀ x, a = ok x → k x = ok out → P) : P := by
  obtain ⟨x, hx, hr⟩ := bindEqOk h
  exact step x hx hr

/-- Keep the returned value intact and feed its equation directly to the
continuation. Projecting a tuple avoids rebuilding the context for each field. -/
private def passOpaqueBind (call : Ident) (decl : LocalDecl) : TacticM Unit := do
  let g ← getMainGoal
  let k ← mkAppM ``bindStep #[← g.getType, decl.toExpr]
  let t ← inferType k
  let sub ← mkFreshExprSyntheticOpaqueMVar t.bindingDomain!
  g.assign (mkApp k sub)
  let (_, g) ← sub.mvarId!.introN 2
  let g ← g.clear decl.fvarId
  let (_, g) ← g.intro call.getId
  replaceMainGoal [g]

open Layered.Check in
def advance (call : Ident) : TacticM Bool := do
  let saved ← saveState
  try
    withMainContext do
      let ty := (← getLocalDeclFromUserName call.getId).type
      let some (_, lhs, _) := ty.eq? | throwError "expected returned-call equation"
      if lhs.isAppOf ``ite || lhs.isAppOf ``dite then
        splitReturnGoal call (lhs.isAppOf ``dite)
      else if lhs.isAppOf ``Aeneas.Std.uncurry then
        unwindReplace call fun e => do
          let eq ← mkAppM ``uncurryProjections #[lhs.appFn!.appArg!, lhs.appArg!]
          mkEqTrans (← mkEqSymm eq) e
      else if lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind then
        let x := lhs.appFn!.appArg!.consumeMData
        if x.isAppOf ``Aeneas.Std.uncurry then
          let eq ← mkAppM ``uncurryProjections #[x.appFn!.appArg!, x.appArg!]
          let motive ← withLocalDeclD `v (← inferType x) fun v =>
            mkLambdaFVars #[v] (mkApp2 lhs.appFn!.appFn! v lhs.appArg!)
          unwindReplace call fun e => do mkEqTrans (← mkEqSymm (← mkCongrArg motive eq)) e
        else if x.isAppOf ``Result.ok || x.isLet || x.getAppFn.isLambda || x.isAppOf ``Aeneas.Std.bind || x.isAppOf ``Bind.bind then
          unwindStepCore call #[] ty
        else if x.isAppOf ``ite || x.isAppOf ``dite || (← isMatcherApp x) then unwindStepCore call #[] ty
        else passOpaqueBind call (← getLocalDeclFromUserName call.getId)
      else
        evalTactic (← `(tactic| unwind_step $call:ident))
    pure true
  catch _ =>
    saved.restore
    pure false

partial def walk (call : Ident) (splitBind finish : TacticM Unit) (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "frame proof did not terminate"
  let next ← withMainContext do
    let decl ← getLocalDeclFromUserName call.getId
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | return false
    let lhs := lhs.consumeMData
    let normalize := fun (e : Expr) =>
      let head := e.getAppFn.consumeMData
      match head with
      | .letE _ _ value body _ => (mkAppN (body.instantiate1 value) e.getAppArgs).headBeta.consumeMData
      | .lam .. => (mkAppN head e.getAppArgs).headBeta.consumeMData
      | _ => e
    let mut lhs' := normalize lhs
    for _ in [:10] do
      let step := normalize lhs'
      if step == lhs' then break
      lhs' := step
    if lhs' != lhs then
      let goal ← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs' rhs)
      replaceMainGoal [goal]
    let lhs := lhs'
    unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do return false
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    if x.isAppOf ``ite || x.isAppOf ``dite || (← isMatcherApp x) then
      splitBind
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      walk call splitBind finish (fuel - 1)
      let leftGoals ← getGoals
      setGoals [right]
      let frame := mkIdent (← mkFreshUserName `joinedFrame)
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $call:ident))
      walk call splitBind finish (fuel - 1)
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of frame obligations"
  else
    let reduced ← advance call
    if reduced then
      let goals ← getGoals
      let mut remaining := #[]
      for goal in goals do
        setGoals [goal]
        walk call splitBind finish (fuel - 1)
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else
      finish

/-- Each step is applied to the same functions and induction hypothesis. -/
def assemble (names : Array Name) (suffix : Name) (frames : Ident) : TacticM Unit := withMainContext do
  let h := (← getLocalDeclFromUserName frames.getId).toExpr
  let fs := (← inferType h).appArg!
  let steps := names.map fun n => mkApp2 (mkConst (n ++ suffix)) fs h
  let mut proof := steps.back!
  let mut ty ← inferType proof
  for step in steps.pop.reverse do
    let p ← inferType step
    proof := mkApp4 (mkConst ``And.intro) p ty step proof
    ty := mkApp2 (mkConst ``And) p ty
  (← getMainGoal).assign proof
  replaceMainGoal []

end Layered.Check.EvaluatorFrame
