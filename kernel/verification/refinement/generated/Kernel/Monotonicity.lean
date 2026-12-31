module
public import Lean.Elab.Tactic.Monotonicity
public import Aeneas.Std.Primitives
public import Aeneas.Std.Scalar.Notations
public meta import Lean

@[expose] public section

open Lean Meta Elab Tactic

namespace Kernel.Monotonicity

-- Large extracted tables contain hundreds of u32 literals in a single declaration. Supply the
-- same bound by reduction, avoiding a separate tactic invocation for each numeral.
macro_rules
  | `($n:num#u32) => do
    unless (`Kernel.Funs).isPrefixOf (← Lean.MonadQuotation.getContext) do Lean.Macro.throwUnsupported
    `(Aeneas.Std.U32.ofNat $n (of_decide_eq_true rfl))

/-- A tuple pattern in a loop tail elaborates to nested applications of
`uncurry`. Expose the projected arguments for the pointwise order proof. -/
private meta partial def projectTuple (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Aeneas.Std.uncurry 5 then
    let pair := e.appArg!
    projectTuple (e.appFn!.appArg!.beta #[mkProj ``Prod 0 pair, mkProj ``Prod 1 pair])
  else e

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
  if let some (projections, arguments) := recursiveCall (projectTuple expression) then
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

private meta partial def pointOrder (ty : Expr) : MetaM Expr := do
  if !ty.isForall then return ← synthInstance (← mkAppM ``Lean.Order.PartialOrder #[ty])
  withLocalDeclD ty.bindingName! ty.bindingDomain! fun x => do
    let body := ty.bindingBody!.instantiate1 x
    let inst ← pointOrder body
    mkAppOptM ``Lean.Order.instOrderPi #[ty.bindingDomain!, ← mkLambdaFVars #[x] body,
      ← mkLambdaFVars #[x] inst]

/-- Derive the monotonicity of an open body in its first `arity` arguments.
Each callee is a monotone map from the same ordered domain. Introduce the
ordinary arguments together using the pointwise order on functions. -/
elab "derive_open_mono " fn:ident arity:num : command => Command.liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo fn
  let ci ← getConstInfo name
  unless ci.levelParams.isEmpty && ci.isDefinition do
    throwError "{name} must be a monomorphic definition"
  withLocalDecl `D .implicit (mkSort 1) fun d => do
    withLocalDecl `order .instImplicit (← mkAppM ``Lean.Order.PartialOrder #[d]) fun order => do
      let rec build (n : Nat) (ty : Expr) (params calls : Array Expr) : MetaM Unit := do
        if n > 0 then
          unless ty.isForall && !ty.bindingBody!.hasLooseBVars do
            throwError "expected {arity.getNat} nondependent callee arguments in {name}"
          let t := ty.bindingDomain!
          withLocalDeclD ty.bindingName! (← mkArrow d t) fun call => do
            let mono ← mkAppOptM ``Lean.Order.monotone #[d, order, t, ← pointOrder t, call]
            withLocalDeclD `h mono fun h =>
              build (n - 1) ty.bindingBody! (params.push call |>.push h) (calls.push call)
        else
          let f ← withLocalDeclD `r d fun r =>
            mkLambdaFVars #[r] (mkAppN (mkConst name) (calls.map (mkApp · r)))
          let target ← mkAppOptM ``Lean.Order.monotone #[d, order, ty, ← pointOrder ty, f]
          let proof ← forallBoundedTelescope target (some 3) fun rel _ => do
            forallTelescope ty fun args result => do
              let g ← withLocalDeclD `r d fun r => do
                let v := ci.value!.beta ((calls.map (mkApp · r)) ++ args)
                mkLambdaFVars #[r] v
              let t ← mkAppOptM ``Lean.Order.monotone #[d, order, result, ← pointOrder result, g]
              let m ← mkFreshExprSyntheticOpaqueMVar t
              solve m.mvarId!
              mkLambdaFVars (rel ++ args) (mkAppN (← instantiateMVars m) rel)
          addDecl (.thmDecl {
            name := name.appendAfter "_mono"
            levelParams := []
            type := ← mkForallFVars params target
            value := ← mkLambdaFVars params proof })
      build arity.getNat ci.type #[d, order] #[]

/-- Keep the monotonicity proof in a separate theorem so the fixed-point
declaration can be checked at the default recursion depth. -/
elab "kernel_monotonicity" : tactic => liftMetaTactic fun goal => do
  goal.withContext do
    let type ← goal.getType
    let proof ← mkFreshExprSyntheticOpaqueMVar type
    solve proof.mvarId!
    let value ← instantiateMVars proof
    if value.hasMVar then throwError "incomplete monotonicity proof"
    -- During partial_fixpoint elaboration the declaration name is unavailable.
    -- The self-call records the original identifier in its syntax metadata.
    let some call := type.find? hasRecAppSyntax | throwError "missing recursive call"
    let some syntaxRef := getRecAppSyntax? call | throwError "missing recursive syntax"
    let .str _ leaf := syntaxRef[0].getId | throwError "expected a named recursive call"
    let owner := (← getCurrNamespace).str leaf
    withDeclNameForAuxNaming (owner ++ `monotonicity) do
      withExporting do
        goal.assign (← mkAuxTheorem type value)
    return []

declare_syntax_cat openEntry
syntax ident "[" num,* "]" : openEntry

private meta def projectionMono (ty order : Expr) (size i : Nat) : Expr :=
  let rel := mkApp4 (mkConst ``Lean.Order.PartialOrder.rel [1]) ty order (.bvar 1) (.bvar 0)
  let tail := (List.range i).foldl (fun p _ => mkProj ``And 1 p) (mkBVar 0)
  let p := if i+1 == size then tail else mkProj ``And 0 tail
  mkLambda `x .default ty <| mkLambda `y .default ty <| mkLambda `h .default rel p

/-- Pack the emitted open bodies in declaration order. Each slot is the index
of a component of the same tuple. Its order proof projects the corresponding
conjunct of the pointwise order hypothesis. -/
elab "aeneas_fix% " "[" entries:openEntry,* "]" : term => do
  let rows ← entries.getElems.mapM fun row => do
    let `(openEntry| $fn:ident [$slots:num,*]) := row | throwError "expected a body"
    let name ← realizeGlobalConstNoOverloadWithInfo fn
    let mut ty := (← getConstInfo name).type
    for _ in slots.getElems do
      unless ty.isForall && !ty.bindingBody!.hasLooseBVars do
        throwError "invalid callee signature on {name}"
      ty := ty.bindingBody!
    let inst ← forallTelescope ty fun xs result => do
      mkInstPiOfInstsForall xs (← synthInstance (← mkAppM ``Lean.Order.CCPO #[result]))
    return (name, slots.getElems.map (·.getNat), ty, inst)
  let n := rows.size
  unless n ≥ 2 do throwError "expected a mutual group"
  let domain ← PProdN.pack 1 (rows.map (·.2.2.1))
  let inst ← PProdN.genMk mkInstCCPOPProd (rows.map (·.2.2.2))
  let order ← toPartialOrder inst domain
  let parts ← rows.mapM fun (name, slots, ty, leafInst) => do
    let mut value := mkConst name
    let mut proof := mkApp2 (mkConst (name.appendAfter "_mono")) domain order
    let mut next := 0
    for i in slots do
      unless next ≤ i && i < n do throwError "invalid callee index {i} for {name}"
      next := i + 1
      let proj := PProdN.proj n i domain (mkBVar 0)
      value := mkApp value proj
      proof := mkApp2 proof (mkLambda `r .default domain proj) (projectionMono domain order n i)
    return (ty, ← toPartialOrder leafInst ty, value, proof)
  let (ty, _, body, mono) ← PProdN.genMk (fun (a, ia, f, hf) (b, ib, g, hg) => do
    let prod := mkApp2 (mkConst ``PProd [1,1]) a b
    let pair := mkApp4 (mkConst ``PProd.mk [1,1]) a b f g
    let po := mkApp4 (mkConst ``Lean.Order.instPartialOrderPProd [1,1]) a b ia ib
    let proof := mkAppN (mkConst ``Lean.Order.PProd.monotone_mk [1,1,1])
      #[a,b,domain,ia,ib,order,mkLambda `r .default domain f,mkLambda `r .default domain g,hf,hg]
    return (prod, po, pair, proof)) parts
  return mkApp4 (mkConst ``Lean.Order.fix [1]) ty inst (mkLambda `r .default domain body) mono

private meta def unpackFix (name : Name) : CoreM (Expr × Expr × Expr × Expr) := do
  let some value := (← getConstInfo name).value? | throwError "expected a definition {name}"
  let_expr Lean.Order.fix ty inst fn mono := value | throwError "expected a fixpoint {name}"
  return (ty, inst, fn, mono)

private meta def components (fn : Expr) : Array Expr := Id.run do
  let mut parts := #[]
  let mut body := fn.bindingBody!
  while body.isAppOfArity ``PProd.mk 4 do
    parts := parts.push body.appFn!.appArg!
    body := body.appArg!
  return parts.push body

elab "aeneas_proj% " pack:ident idx:num : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo pack
  let (ty, _, fn, _) ← unpackFix name
  let n := (components fn).size
  unless idx.getNat < n do throwError "projection outside {name}"
  return PProdN.proj n idx.getNat ty (mkConst name)

private meta def projection (name : Name) : CoreM Expr := do
  let some value := (← getConstInfo name).value? | throwError "expected a getter {name}"
  let mut body := value
  let mut n := 0
  while body.isLambda do
    body := body.bindingBody!
    n := n + 1
  let args := body.getAppArgs
  unless args.size == n do throwError "invalid getter arity on {name}"
  for arg in args, i in [:n] do
    unless arg == mkBVar (n - i - 1) || arg.isConstOf ``Unit.unit do
      throwError "invalid getter argument on {name}"
  return body.getAppFn

private meta def projectionPack (proj : Expr) : CoreM Name := do
  let mut e := proj
  while e.isProj do
    e := e.projExpr!
  let some name := e.constName? | throwError "expected a packed constant"
  return name

private meta def ownerOf (part : Expr) : CoreM Name := do
  let .const (.str ns leaf) _ := part.getAppFn | throwError "expected an open body"
  unless leaf.endsWith "_open" do throwError "unexpected open body {leaf}"
  return .str ns (leaf.dropEnd 5).toString

/-- Project the fixed-point equation at the original arguments. The right
side names each actual callee, retaining repeated calls in the open body. -/
elab "derive_fix_eq " member:ident helper:ident "[" callees:ident,* "]" : command =>
    Command.liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo member
  let openName ← realizeGlobalConstNoOverloadWithInfo helper
  let calls ← callees.getElems.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let proj ← projection name
  let pack ← projectionPack proj
  let (ty, inst, fn, mono) ← unpackFix pack
  let parts := components fn
  let some i := parts.findIdx? (·.getAppFn.isConstOf openName) |
    throwError "missing body for {name}"
  unless (← ownerOf parts[i]!) == name && proj == PProdN.proj parts.size i ty (mkConst pack) do
    throwError "wrong projection for {name}"
  let slots := parts[i]!.getAppArgs
  unless calls.size == slots.size do throwError "wrong callee count for {name}"
  for call in calls, slot in slots do
    unless (← projection call) == slot.instantiate1 (mkConst pack) do
      throwError "wrong callee {call} for {name}"
  let eq := mkApp4 (mkConst ``Lean.Order.fix_eq [1]) ty inst fn mono
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let obs ← withLocalDeclD `fs ty fun fs =>
      mkLambdaFVars #[fs] (mkAppN (PProdN.proj parts.size i ty fs) xs)
    let proof ← mkAppM ``congrArg #[obs, eq]
    let lhs := mkAppN (mkConst name) xs
    let rhs := mkAppN (mkAppN (mkConst openName) (calls.map mkConst)) xs
    addDecl (.thmDecl {
      name := name ++ `eq_def
      levelParams := []
      type := ← mkForallFVars xs (← mkEq lhs rhs)
      value := ← mkLambdaFVars xs proof })

end Kernel.Monotonicity
