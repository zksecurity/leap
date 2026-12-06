module
public import Lean.Elab.Tactic.Monotonicity
public meta import Lean

@[expose] public section

open Lean Meta Elab Tactic

namespace Kernel.Monotonicity

set_option maxHeartbeats 20000

/-- The projection and fixed arguments of a recursive function application. -/
private meta partial def recursiveCall (expression : Expr) : Option (Array Nat × Array Expr) := do
  if expression == .bvar 0 then return (#[], #[])
  if expression.isProj then
    let (projections, arguments) ← recursiveCall expression.projExpr!
    if !arguments.isEmpty then failure else
      pure (projections.push expression.projIdx!, #[])
  else
    let arguments := expression.getAppArgs
    let function := expression.getAppFn
    if (function.isConstOf ``PProd.fst || function.isConstOf ``PProd.snd) && arguments.size ≥ 3 then
      let (projections, previous) ← recursiveCall arguments[2]!
      if !previous.isEmpty then failure
      let fixed := arguments.extract 3 arguments.size
      if fixed.any Expr.hasLooseBVars then failure
      return (projections.push (if function.isConstOf ``PProd.fst then 0 else 1), fixed)
    if !expression.isApp then failure
    let (projections, previous) ← recursiveCall expression.appFn!
    if expression.appArg!.hasLooseBVars then failure
    return (projections, previous.push expression.appArg!)

private meta partial def parameterCall (expression : Expr) : Option (Expr × Array Expr) := do
  if expression.isApp && expression.appArg! == .bvar 0 && expression.appFn!.isFVar then
    return (expression.appFn!, #[])
  if !expression.isApp || expression.appArg!.hasLooseBVars then failure
  let (function, arguments) ← parameterCall expression.appFn!
  return (function, arguments.push expression.appArg!)

/-- Pointwise order gives recursive applications directly. -/
private meta def solveCall (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let_expr Lean.Order.monotone _ _ _ _ function := type | return false
  let function := function.headBeta
  if !function.isLambda then return false
  let expression := function.bindingBody!
  if let some (projections, arguments) := recursiveCall expression then
    let proof ← forallBoundedTelescope type (some 3) fun parameters _ => do
      let mut proof := parameters[2]!
      for projection in projections do
        proof := mkProj ``And projection proof
      mkLambdaFVars parameters (mkAppN proof arguments)
    goal.assign proof
    return true
  let some (parameter, arguments) := parameterCall expression | return false
  for declaration in ← getLCtx do
    let_expr Lean.Order.monotone _ _ _ _ candidate := declaration.type | continue
    if candidate != parameter then continue
    let proof ← forallBoundedTelescope type (some 3) fun parameters _ =>
      mkLambdaFVars parameters (mkAppN (mkAppN declaration.toExpr parameters) arguments)
    goal.assign proof
    return true
  return false

private meta def fastStep (goal : MVarId) : MetaM (Option (List MVarId)) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let_expr Lean.Order.monotone α instα β instβ function := type | return none
  let function := function.headBeta
  if !function.isLambda then return none
  let expression := function.bindingBody!
  if !expression.hasLooseBVars then
    let proof ← mkAppOptM ``Lean.Order.monotone_const
      #[α, instα, β, instβ, expression]
    goal.assign proof
    return some []
  if !expression.isLambda || expression.bindingDomain!.hasLooseBVars then return none
  let some orderInstance ← whnfUntil instβ ``Lean.Order.instOrderPi | return none
  let_expr Lean.Order.instOrderPi domain family pointwise := orderInstance | return none
  let (proof, goals) ← withLocalDeclD expression.bindingName! domain fun argument => do
    let body := expression.bindingBody!.instantiate1 argument
    let observed := function.updateLambdaE! function.bindingDomain! body
    let target ← mkAppOptM ``Lean.Order.monotone
      #[α, instα, mkApp family argument, mkApp pointwise argument, observed]
    let proof ← mkFreshExprSyntheticOpaqueMVar target
    return (← mkLambdaFVars #[argument] proof, [proof.mvarId!])
  let proof ← mkAppOptM ``Lean.Order.monotone_of_monotone_apply
    #[domain, family, α, instα, pointwise, function, proof]
  goal.assign proof
  return some goals

private meta partial def solve (goal : MVarId) : MetaM Unit := do
  if ← solveCall goal then return
  if let some goals ← fastStep goal then
    goals.forM solve
    return
  let goals ← Lean.Meta.Monotonicity.solveMonoStep (goal := goal)
  goals.forM solve

/-- Compositional monotonicity with direct tuple-order projection proofs. -/
elab "kernel_monotonicity" : tactic => liftMetaTactic fun goal => do
  solve goal
  return []

/-- Apply a factored body proof with the mutual group's existing order instance. -/
elab "kernel_monotonicity_using " lemma:ident : tactic => do
  let name ← realizeGlobalConstNoOverloadWithInfo lemma
  liftMetaTactic fun goal => goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let_expr Lean.Order.monotone domain order _ _ _ := type |
      throwError "expected a monotonicity goal"
    let proof ← mkAppOptM name #[domain, order]
    let goals ← goal.apply proof (cfg := { synthAssignedInstances := false })
    goals.forM solve
    return []

end Kernel.Monotonicity
