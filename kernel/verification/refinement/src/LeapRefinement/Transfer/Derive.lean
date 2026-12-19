module

public import LeapRefinement.Transfer.ReplyAgreement
public meta import Layered.Check.Unwind
public meta import Lean
public meta import Lean.Util.CollectAxioms

public meta section

open Lean Meta Elab Tactic
open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

private def addAgreementRule (rules : NameMap (Array Name)) (entry : Name × Name) :
    NameMap (Array Name) :=
  let (body, agreement) := entry
  rules.insert body ((rules.find? body).getD #[] |>.push agreement)

private initialize agreementRules : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addAgreementRule
    addImportedFn := fun modules =>
      modules.foldl (fun rules entries => entries.foldl addAgreementRule rules) {}
  }

private initialize manualAgreements : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun modules =>
      modules.foldl (fun s entries => entries.foldl (fun acc n => acc.insert n) s) {}
  }

private def attempt (action : TacticM Unit) : TacticM Bool := do
  let before ← saveState
  try
    Tactic.withoutRecover action
    unless (← getGoals).isEmpty do throwError "open goals"
    return true
  catch _ =>
    before.restore
    return false

private def caseDiscriminant (code : Expr) : MetaM (Option Expr) := do
  let some head := code.getAppFn.constName? | return none
  let args := code.getAppArgs
  if isCasesOnRecursor (← getEnv) head then
    let .inductInfo family ← getConstInfo head.getPrefix | return none
    return args[family.numParams + family.numIndices + 1]?
  if let .recInfo family ← getConstInfo head then
    return args[family.numParams + family.numMotives + family.numMinors + family.numIndices]?
  return none

private def normalizeBody (code : Expr) : MetaM Expr := do
  let code := code.consumeMData.headBeta
  if let some discr ← caseDiscriminant code then
    let discr ← whnfR discr
    if let some ctor := discr.getAppFn.constName? then
      if let .ctorInfo _ ← getConstInfo ctor then
        return ← whnfR code
  return code

private partial def packedProjections (value state : Expr) : MetaM (Array (Expr × Expr)) := do
  let value := value.consumeMData.headBeta
  if value.isAppOfArity ``Prod.mk 4 then
    let fields := value.getAppArgs
    return #[(value, state)] ++
      (← packedProjections fields[2]! (mkProj ``Prod 0 state)) ++
      (← packedProjections fields[3]! (mkProj ``Prod 1 state))
  return #[(value, state)]

private partial def reproject (base old replacement : Expr) : MetaM (Option Expr) := do
  if ← withoutModifyingState (isDefEq base old) then return some replacement
  if let .proj type field parent := base.consumeMData then
    return (← reproject parent old replacement).map (mkProj type field)
  return none

/-- The selected map is read through the flat branch of its optional backing. -/
private def guardedFlatBacking? (type : Expr) : Option Expr := do
  let .forallE _ _ (.forallE _ branch result _) _ := type | none
  guard (result.isAppOf ``FlatBaseOK)
  let (_, backing, _) ← branch.eq?
  return backing

/-- Once a map's flat branch is selected, carry the entries invariant into its lookup loop. -/
private def exposeSelectedFlatBases : TacticM (Array Expr) := withMainContext do
  let locals := (← getLCtx).getFVarIds
  let mut selected := #[]
  for candidate in locals do
    let some backing := guardedFlatBacking? (← candidate.getDecl).type | continue
    for branch in locals do
      let some (_, lhs, rhs) := (← branch.getDecl).type.eq? | continue
      let rhs := rhs.consumeMData.headBeta
      unless rhs.isAppOf ``Option.some do continue
      unless ← withoutModifyingState (withTransparency .default (isDefEq lhs backing)) do continue
      let proof := mkApp2 (.fvar candidate) rhs.appArg! (.fvar branch)
      let goal ← (← getMainGoal).assert `flatEntriesOK (← inferType proof) proof
      let (_, next) ← goal.intro1P
      setGoals [next]
      selected := selected.push backing
      break
  return selected

private def invariantFor (memberType input : Expr) (indexType : Expr) (selected : Array Expr) : MetaM Expr := do
  let inputs := (← getLCtx).getFVarIds
  withLocalDeclD `memberIndex indexType fun i =>
  withLocalDeclD `memberState (mkApp memberType i) fun x => do
    let packed ← packedProjections input x
    let mut facts := #[]
    for fvar in inputs do
      let info ← fvar.getDecl
      let prop ← whnfR info.type
      if prop.isAppOf ``FlatBaseOK then
        for (old, replacement) in packed do
          if let some base ← reproject prop.appArg! old replacement then
            facts := facts.push (← mkAppM ``FlatBaseOK #[prop.getAppArgs[1]!, base])
            break
      else if let some backing := guardedFlatBacking? prop then
        if selected.contains backing then continue
        for (old, replacement) in packed do
          if let some projected ← reproject backing old replacement then
            facts := facts.push (prop.replace fun e => if e == backing then some projected else none)
            break
    let invariant ← if facts.isEmpty then pure (mkConst ``True)
      else (facts.extract 0 (facts.size - 1)).foldrM (fun first rest => mkAppM ``And #[first, rest]) facts.back!
    mkLambdaFVars #[i, x] invariant

private def namedLocal (wanted : Name) : TacticM Expr := withMainContext do
  let mut found := none
  for decl in ← getLCtx do
    if decl.userName.eraseMacroScopes == wanted then found := some (Expr.fvar decl.fvarId)
  let some proof := found | throwError "expected loop hypothesis {wanted}"
  return proof

private partial def exposeFacts (proof : Expr) : TacticM Unit := withMainContext do
  let type ← whnfR (← inferType proof)
  if type.isAppOf ``And then
    let left ← mkAppM ``And.left #[proof]
    let right ← mkAppM ``And.right #[proof]
    exposeFacts left
    exposeFacts right
  else if type.isAppOf ``FlatBaseOK || (guardedFlatBacking? type).isSome then
    let goal ← (← getMainGoal).assert `baseOK type proof
    let (_, next) ← goal.intro1P
    setGoals [next]

private def solveFlatBaseAssumption : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← goal.getType)
  unless target.isAppOfArity ``FlatBaseOK 3 do
    return false
  let targetArgs := target.getAppArgs
  for candidate in ← getLCtx do
    if candidate.isImplementationDetail then continue
    let type := candidate.type.consumeMData.headBeta
    if !type.isAppOfArity ``FlatBaseOK 3 then continue
    let typeArgs := type.getAppArgs
    let state ← saveState
    if ← withTransparency .default (do
      unless ← isDefEq typeArgs[0]! targetArgs[0]! do return false
      unless ← isDefEq typeArgs[1]! targetArgs[1]! do return false
      isDefEq typeArgs[2]! targetArgs[2]!) then
      goal.assign candidate.toExpr
      replaceMainGoal []
      return true
    state.restore
  return false

private def solveBackingAssumption : TacticM Bool := withMainContext do
  if ← solveFlatBaseAssumption then return true
  let goal ← getMainGoal
  let target ← whnfR (← goal.getType)
  for candidate in ← getLCtx do
    if candidate.isImplementationDetail || (guardedFlatBacking? candidate.type).isNone then continue
    if target.isAppOfArity ``FlatBaseOK 3 then
      if ← attempt do
        setGoals (← goal.apply candidate.toExpr)
        evalTactic (← `(tactic| first | assumption | rfl | (symm; assumption)))
        then return true
    else if (guardedFlatBacking? target).isSome then
      let state ← saveState
      if ← withTransparency .default (isDefEq candidate.type target) then
        goal.assign candidate.toExpr
        replaceMainGoal []
        return true
      state.restore
  return false

mutual

/-- Follow the returning branch and unfold its result until the original base
premise applies to the returned projection. -/
private partial def baseFromRun (run : Ident) (fuel : Nat) : TacticM Unit := withMainContext do
  if ← solveBackingAssumption then return
  if fuel == 0 then throwError "returned projection recursion limit"
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "expected a run equation"
  let lhs := lhs.consumeMData.headBeta
  let localBody := lhs.isAppOf ``MBody.evalWith
  let some code := lhs.getAppArgs[if localBody then 6 else 2]?
    | throwError "expected a body run"
  let code := code.consumeMData.headBeta
  let head := code.getAppFn.constName?.getD .anonymous
  if head == ``MBody.bind || head == ``Body.bind then
    let tail := mkIdent (← mkFreshUserName `lastRun)
    if localBody then
      evalTactic (← `(tactic| obtain ⟨_, _, _, $tail:ident⟩ := MBody.evalWith_bind_ok $run:ident))
    else
      evalTactic (← `(tactic| obtain ⟨_, _, _, $tail:ident⟩ := body_bind_ok $run:ident))
    baseFromRun tail (fuel - 1)
    return
  if head == ``MBody.ofBody then
    let embedded := mkIdent (← mkFreshUserName `embeddedRun)
    evalTactic (← `(tactic| have $embedded:ident := MBody.evalWith_ofBody_ok $run:ident))
    baseFromRun embedded (fuel - 1)
    return
  if head == ``Body.lift || head == ``MBody.lift then
    if localBody then
      evalTactic (← `(tactic| have returned := (MBody.evalWith_lift_ok $run:ident).1))
    else
      evalTactic (← `(tactic| have returned := (body_lift_ok $run:ident).1))
    evalTactic (← `(tactic| unwind returned; all_goals cases Result.ok_injective returned))
    for goal in ← getGoals do
      setGoals [goal]
      solveInputBase (fuel - 1)
    return
  if head == ``dite || head == ``ite then
    let condition ← Term.exprToSyntax code.getAppArgs[1]!
    let branch := mkIdent (← mkFreshUserName `branch)
    evalTactic (← `(tactic| by_cases $branch:ident : $condition))
    let [yes, no] ← getGoals | throwError "expected two run branches"
    setGoals [yes]
    evalTactic (← `(tactic| first
      | rw [evalWith_dite_pos $branch] at $run:ident
      | rw [body_dite_pos $branch] at $run:ident
      | simp only [dif_pos $branch, if_pos $branch] at $run:ident))
    baseFromRun run (fuel - 1)
    setGoals [no]
    evalTactic (← `(tactic| first
      | rw [evalWith_dite_neg $branch] at $run:ident
      | rw [body_dite_neg $branch] at $run:ident
      | simp only [dif_neg $branch, if_neg $branch] at $run:ident))
    baseFromRun run (fuel - 1)
    return
  if (← getEnv).contains (head ++ `eq_body) then
    let eq := mkIdent (head ++ `eq_body)
    evalTactic (← `(tactic| rw [$eq:term] at $run:ident))
    baseFromRun run (fuel - 1)
    return
  if let some discr ← caseDiscriminant code then
    let value ← Term.exprToSyntax discr
    let branchValue := mkIdent (← mkFreshUserName `branchValue)
    let branchEq := mkIdent (← mkFreshUserName `branchEq)
    evalTactic (← `(tactic| generalize $branchEq:ident : $value:term = $branchValue:ident at $run:ident))
    evalTactic (← `(tactic| cases $branchValue:ident))
    for goal in ← getGoals do
      setGoals [goal]
      evalTactic (← `(tactic| try dsimp only at $run:ident))
      baseFromRun run (fuel - 1)
    return
  evalTactic (← `(tactic| split at $run:ident))
  for goal in ← getGoals do
    setGoals [goal]
    baseFromRun run (fuel - 1)

/-- Find a preceding run that returned the projected value. After opening a constructor,
its field can be the result of an earlier bind, so follow that run as well. -/
private partial def solveInputBase (fuel : Nat) : TacticM Unit := withMainContext do
  if ← solveBackingAssumption then return
  if fuel == 0 then throwError "returned projection recursion limit"
  for decl in ← getLCtx do
    if decl.userName.eraseMacroScopes != `captureEq then continue
    let eq := ← Term.exprToSyntax decl.toExpr
    if ← attempt do
      evalTactic (← `(tactic| rw [$eq:term]))
      unless ← solveBackingAssumption do throwError "expected a capture premise"
      then return
  let target ← whnfR (← getMainTarget)
  unless target.isAppOfArity ``FlatBaseOK 3 || (guardedFlatBacking? target).isSome do
    throwError "expected a flat-base goal"
  for decl in ← getLCtx do
    if decl.userName.eraseMacroScopes != `firstRun then continue
    let some (_, _, rhs) := decl.type.eq? | continue
    let .app _ pair := rhs | continue
    let some value := pair.getAppArgs[2]? | continue
    let relevant := value.find? fun sub =>
      match sub with
      | .fvar fid => target.containsFVar fid
      | _ => false
    if relevant.isNone then continue
    if ← attempt (baseFromRun (mkIdent decl.userName) fuel) then return
  throwError "expected the input flat-base premise for {target}"

end

elab "transfer_input_base" : tactic => solveInputBase 22

private partial def solveInvariant : TacticM Unit := withMainContext do
  let goal ← whnfR (← getMainTarget)
  if goal.isAppOf ``And then
    evalTactic (← `(tactic| apply And.intro))
    for goal in ← getGoals do
      setGoals [goal]
      solveInvariant
  else if goal.isAppOf ``FlatBaseOK || (guardedFlatBacking? goal).isSome then
    evalTactic (← `(tactic| transfer_input_base))
  else
    evalTactic (← `(tactic| first | assumption | exact True.intro | rfl))

private def changeBody (goal core newBody : Expr) (localBody : Bool) : TacticM Unit := do
  let pos := if localBody then 6 else 2
  let entry ← mkAppM (if localBody then ``MBody.entry else ``Body.entry) #[newBody]
  let evalArgs := ((core.getAppArgs).set! pos newBody).set! (pos + 1) entry
  let newCore := mkAppN core.getAppFn evalArgs
  let newGoal := mkAppN goal.getAppFn (goal.getAppArgs.set! 4 newCore)
  setGoals [← (← getMainGoal).change newGoal]

private def reuseAgreement (body : Name) : TacticM Bool := do
  let some rules := (agreementRules.getState (← getEnv)).find? body | return false
  for rule in rules do
    if ← attempt do
      let theoremTerm ← mkConstWithFreshMVarLevels rule
      let premises ← (← getMainGoal).apply theoremTerm
      for premise in premises do
        setGoals [premise]
        evalTactic (← `(tactic| transfer_input_base))
      then return true
  return false

/-- Expose the returned capture of a call once its prefix agreement has been proved. -/
private def exposeCaptureEq (firstRun : Ident) (firstCode firstAgreement : Expr) : TacticM Unit := withMainContext do
  let firstCode := firstCode.consumeMData.headBeta
  unless firstCode.isAppOf ``MBody.ofBody do return
  let body := firstCode.appArg!.consumeMData.headBeta
  let some head := body.getAppFn.constName? | return
  let recoveryName := head ++ `recovers
  unless (← getEnv).contains recoveryName do return
  let recovery := mkAppN (← mkConstWithFreshMVarLevels recoveryName) body.getAppArgs
  let recoveryType ← inferType recovery
  let some source := recoveryType.getAppArgs[3]!.getAppFn.constName? | return
  unless source.getRoot == `Kernel do return
  let frameName := (`Leap.Host.Transfer ++ source.replacePrefix `Kernel .anonymous).appendAfter "_capture_eq"
  unless (← getEnv).contains frameName do return
  let run := (← getLocalDeclFromUserName firstRun.getId).toExpr
  let legal ← namedLocal `firstLegal
  let sourceRun ← mkAppM ``PrefixAgreement.msource_eq #[recovery, firstAgreement, run, legal]
  let frame ← mkAppM frameName #[sourceRun]
  let goal ← (← getMainGoal).assert `captureEq (← inferType frame) frame
  let (_, next) ← goal.intro1P
  setGoals [next]

private def solveBind (code : Expr) (localBody : Bool) (action : TacticM Unit) : TacticM Unit := do
  if localBody then
    evalTactic (← `(tactic| apply PrefixAgreement.mbind))
  else
    evalTactic (← `(tactic| apply PrefixAgreement.bind))
  let first :: next :: _ ← getGoals | throwError "expected two bind agreement goals"
  setGoals [first]
  action
  setGoals [next]
  let firstRun := mkIdent (← mkFreshUserName `firstRun)
  evalTactic (← `(tactic| intro value cursor rest $firstRun:ident))
  let arguments := code.getAppArgs
  let firstCode := arguments[arguments.size - 2]!
  if localBody then
    evalTactic (← `(tactic| intro firstLegal))
    exposeCaptureEq firstRun code.getAppArgs[6]! (← instantiateMVars (.mvar first))
    if firstCode.getAppFn.constName? == some ``MBody.lift &&
        firstCode.appArg!.isAppOf ``core.option.Option.as_ref then
      evalTactic (← `(tactic| have hval := as_ref_ok (MBody.evalWith_lift_ok $firstRun:ident).1; subst value))
    evalTactic (← `(tactic| try (have hval := (MBody.evalWith_lift_ok $firstRun:ident).1
                                 simp only [lift, Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
                                   Kernel.nbe.Engine.view, Kernel.env.Environment.impl.decls] at hval
                                 cases Result.ok_injective hval)))
  else
    if firstCode.getAppFn.constName? == some ``Body.lift &&
        firstCode.appArg!.isAppOf ``core.option.Option.as_ref then
      evalTactic (← `(tactic| have hval := as_ref_ok (body_lift_ok $firstRun:ident).1; subst value))
    evalTactic (← `(tactic| try (have hval := (body_lift_ok $firstRun:ident).1
                                 simp only [lift, Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
                                   Kernel.nbe.Engine.view, Kernel.env.Environment.impl.decls] at hval
                                 cases Result.ok_injective hval)))
  action

private def solveEqBody (goal core code : Expr) (head : Name) (localBody : Bool)
    (action : TacticM Unit) : TacticM Unit := do
  let equation := mkIdent (head ++ `eq_body)
  let saved ← saveState
  try
    evalTactic (← `(tactic| rw [$equation:term]))
  catch _ =>
    saved.restore
    let eqTerm ← mkConstWithFreshMVarLevels (head ++ `eq_body)
    let eqType ← inferType (mkAppN eqTerm code.getAppArgs)
    let some (_, _, rhs) := eqType.eq? | throwError "body equation at {head}"
    changeBody goal core rhs localBody
  action

private def solveCases (discr : Expr) (action : TacticM Unit) : TacticM Unit := do
  let goal ← getMainGoal
  let (chosen, goal) ← if let .fvar id := discr then
      pure (id, goal)
    else
      let (vars, generalized) ← goal.generalize #[{expr := discr, hName? := some `caseEq}]
      pure (vars[0]!, generalized)
  let sides ← goal.cases chosen
  for side in sides do
    setGoals [side.mvarId]
    action

private def solveCall (goal core code : Expr) : TacticM Unit := do
  let args := code.getAppArgs
  let ih ← namedLocal `oracle
  let oracle := mkApp2 ih args[4]! args[5]!
  let oracleType ← inferType oracle
  let invariant := oracleType.getAppArgs[2]!.getAppArgs[4]!
  let own := goal.getAppArgs[3]!.appArg!
  let rule := mkAppN (mkConst ``PrefixAgreement.mcall)
    #[args[1]!, args[2]!, args[3]!, own, invariant, core.getAppArgs[5]!,
      args[4]!, args[5]!, oracle]
  setGoals (← (← getMainGoal).apply rule)
  solveInvariant

private def solveMutual (goal code : Expr) (action : TacticM Unit) : TacticM Unit := do
  let selected ← exposeSelectedFlatBases
  let args := code.getAppArgs
  unless ← isDefEq args[1]! (mkConst ``Unit) do throwError "non-Unit loop family"
  let invariant ← withMainContext <| invariantFor args[2]! args[6]! args[1]! selected
  let own := goal.getAppArgs[3]!.appArg!
  let rule := mkAppN (mkConst ``PrefixAgreement.mutual)
    #[args[1]!, args[2]!, args[3]!, own, args[4]!, args[5]!, args[6]!, invariant]
  let [member, start] ← (← getMainGoal).apply rule | throwError "expected member and initial invariant"
  setGoals [start]
  solveInvariant
  setGoals [member]
  evalTactic (← `(tactic| intro i state; cases i; intro calls oracle))
  evalTactic (← `(tactic| apply MemberAgreement.introCore))
  evalTactic (← `(tactic| intro invariantFacts))
  exposeFacts (← namedLocal `invariantFacts)
  action

private partial def solveAgreement (fuel : Nat) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "agreement recursion limit"
  let goal ← whnfR (← getMainTarget).consumeMData.headBeta
  unless goal.isAppOf ``PrefixAgreement do throwError "expected prefix agreement: {goal}"
  let core := goal.getAppArgs.back!.consumeMData.headBeta
  let localBody := core.isAppOf ``MBody.evalWith
  let some code := core.getAppArgs[if localBody then 6 else 2]?
    | throwError "expected an evaluated body: {core}"
  let action := solveAgreement (fuel - 1)
  if localBody then
    if ← attempt (evalTactic (← `(tactic| exact PrefixAgreement.mlift))) then return
  else if ← attempt (evalTactic (← `(tactic| exact PrefixAgreement.lift))) then return
  let reduced ← normalizeBody code
  if code != reduced then changeBody goal core reduced localBody
  let code := reduced
  let head := code.getAppFn.constName?.getD .anonymous
  if ← reuseAgreement head then return
  if head.toString.contains "storage.Base.get_packed" then
    let .inductInfo kind ← getConstInfo `Leap.Host.Generated.PageRecordKind
      | throwError "page record kinds"
    for ctor in kind.ctors do
      let arg := mkIdent ctor
      if ← attempt (evalTactic (← `(tactic| exact PrefixAgreement.packed $arg (by transfer_input_base)))) then return
  if head == ``Body.bind || head == ``MBody.bind then
    solveBind code localBody action; return
  if (← getEnv).contains (head ++ `eq_body) then
    solveEqBody goal core code head localBody action; return
  if let some discr ← caseDiscriminant code then
    solveCases discr action; return
  if head == ``dite then
    if localBody then
      evalTactic (← `(tactic| apply PrefixAgreement.mdite))
    else
      evalTactic (← `(tactic| apply PrefixAgreement.dite))
    for goal in ← getGoals do
      setGoals [goal]
      evalTactic (← `(tactic| intro conditionProof))
      action
    return
  if head == ``MBody.ofBody then
    evalTactic (← `(tactic| apply PrefixAgreement.membed))
    action
    return
  if head == ``MBody.call then
    solveCall goal core code; return
  if head == ``Body.mutual then
    solveMutual goal code action; return
  if ← attempt do
    evalTactic (← `(tactic| split))
    let goals ← getGoals
    for goal in goals do
      setGoals [goal]
      action
    then return
  throwError "agreement for {head}: {code}"

private def basePremise (base : Expr) : MetaM Expr := do
  let type ← whnf (← inferType base)
  unless type.isAppOf `Kernel.storage.Base do throwError "input projection does not select a storage base"
  let .inductInfo kind ← getConstInfo `Leap.Host.Generated.PageRecordKind
    | throwError "page record kinds"
  for ctor in kind.ctors do
    let tag := mkConst ctor
    let element ← mkAppM `Leap.Host.Generated.PageRecordKind.Elem #[tag]
    if ← isDefEq element type.appArg! then
      return ← mkAppM ``FlatBaseOK #[← mkAppM `Leap.Host.Generated.PageRecordKind.record #[tag], base]
  throwError "page record for {type}"

private def flatPremise (root : Expr) (path : Array Nat) : MetaM Expr := do
  let selected ← path.foldlM (fun current index => do
    let type ← whnf (← inferType current)
    let some record := type.getAppFn.constName? | throwError "unknown projection source"
    pure (mkProj record index current)) root
  if (← whnf (← inferType selected)).isAppOf ``Kernel.storage.Map then
    let backing := mkProj ``Kernel.storage.Map 0 selected
    let option ← whnf (← inferType backing)
    withLocalDeclD `flatMap option.appArg! fun flatMap => do
      let branch ← mkEq backing (← mkAppM ``Option.some #[flatMap])
      let valid ← basePremise (mkProj ``Kernel.storage.FlatMap 0 flatMap)
      mkForallFVars #[flatMap] (Expr.forallE `found branch valid .default)
  else
    basePremise selected

private def proveOne (output bodyName : Name) (paths : Array (Nat × Array Nat)) : TermElabM Unit := do
  let recovery ← mkConstWithFreshMVarLevels (bodyName ++ `recovers)
  forallTelescope (← inferType recovery) fun params recovers => do
    let args := recovers.getAppArgs
    let prems ← paths.mapM fun (position, path) => flatPremise params[position]! path
    let theorems := prems.map fun premise => (`baseOK, BinderInfo.default, fun _ => pure premise)
    withLocalDecls theorems fun assumptions => do
      withLocalDeclD `own (mkApp (mkConst ``Option [Level.zero]) (mkConst ``InputId)) fun own => do
        let legal ← mkAppM ``LegalReply #[mkConst ``pureClosures, own]
        let agreement ← mkAppM ``PrefixAgreement #[args[2]!, legal, args[4]!]
        let proof ← mkFreshExprSyntheticOpaqueMVar agreement
        let openGoals ← Tactic.run proof.mvarId! (Tactic.withoutRecover (solveAgreement 180))
        unless openGoals.isEmpty do throwError "open agreement goals"
        let agreementProof ← instantiateMVars proof
        let inputs := params.push own
        let locals := inputs.foldl (fun locals var => locals.setBinderInfo var.fvarId! .implicit) (← getLCtx)
        let agreementValue ← withLCtx locals (← getLocalInstances) do
          mkLambdaFVars (inputs ++ assumptions) agreementProof
        let agreementName := output ++ `agreement
        let agreementType ← inferType agreementValue
        addDecl (.thmDecl (TheoremVal.mk ⟨agreementName, [], agreementType⟩ agreementValue [agreementName]))
        let agreementProof := mkAppN (mkConst agreementName) (inputs ++ assumptions)
        let cursorTy ← mkAppM ``Cursor #[args[0]!]
        withLocalDeclD `q cursorTy fun q => withLocalDeclD `rest cursorTy fun rest =>
        withLocalDeclD `r args[1]! fun r => do
          let legalTy ← mkAppM ``AllReplies #[legal, q]
          let result ← mkAppM ``Aeneas.Std.Result.ok #[← mkAppM ``Prod.mk #[r, rest]]
          let runTy ← mkEq (mkApp args[4]! q) result
          withLocalDeclD `hq legalTy fun hq => withLocalDeclD `run runTy fun run => do
            let eq ← mkAppM ``PrefixAgreement.source_eq
              #[mkAppN recovery params, agreementProof, run, hq]
            let inferred := params ++ #[own, q, rest, r]
            let locals := inferred.foldl (fun locals var => locals.setBinderInfo var.fvarId! .implicit) (← getLCtx)
            let value ← withLCtx locals (← getLocalInstances) do
              mkLambdaFVars (inferred ++ assumptions ++ #[hq, run]) eq
            let type ← inferType value
            addDecl (.thmDecl (TheoremVal.mk ⟨output, [], type⟩ value [output]))
            let axioms ← collectAxioms output
            if axioms.contains `sorryAx then throwError "generated equation depends on sorryAx"
            if (manualAgreements.getState (← getEnv)).contains bodyName then
              throwError "manual agreement already registered for {bodyName}"
            modifyEnv (agreementRules.addEntry · (bodyName, agreementName))


private def solveAgreementGoal (fuel : Nat) : TacticM Unit := withMainContext do
  let goal ← whnfR (← getMainTarget).consumeMData.headBeta
  unless goal.isAppOf ``PrefixAgreement do
    throwError "expected prefix agreement: {goal}"
  setGoals [← (← getMainGoal).change goal]
  let _ ← exposeSelectedFlatBases
  solveAgreement fuel

/-- Prove a `PureReplyAgreement` or `PrefixAgreement` goal using the transfer agreement solver,
reusing local `FlatBaseOK` / guarded flat-backing facts, registered callee agreements, and an
optional local `oracle` hypothesis matching `solveMutual`. -/
elab "transfer_agreement" : tactic => Tactic.focus (solveAgreementGoal 180)

private def validAgreementTarget (bodyName : Name) (target : Expr) : Bool :=
  if !target.isAppOf ``PrefixAgreement then false
  else
    let args := target.getAppArgs
    match args[2]?, args[3]?, args[4]? with
    | some callArg, some legalArg, some coreArg =>
      let legalArg := legalArg.consumeMData.headBeta
      let core := coreArg.consumeMData.headBeta
      if !callArg.consumeMData.isConstOf ``pureSourceCall then false
      else if !legalArg.isAppOf ``LegalReply then false
      else if legalArg.getAppArgs[0]?.map (·.consumeMData.isConstOf ``pureClosures) != some true then false
      else if !core.isAppOf ``Body.eval then false
      else
        match core.getAppArgs[2]?, core.getAppArgs[3]? with
        | some codeArg, some entryArg =>
          let code := codeArg.consumeMData.headBeta
          let entry := entryArg.consumeMData.headBeta
          code.getAppFn.constName? == some bodyName &&
            entry.isAppOf ``Body.entry &&
            entry.appArg!.consumeMData.headBeta == code
        | _, _ => false
    | _, _, _ => false

private def registerAgreement (agreementName bodyName : Name) : MetaM Unit := do
  unless (`Leap.Host.Twin.Body).isPrefixOf bodyName do
    throwError "expected a generated Twin body under Leap.Host.Twin.Body, got {bodyName}"
  let .thmInfo info ← getConstInfo agreementName
    | throwError "expected a theorem declaration, got {agreementName}"
  forallTelescope info.type fun _ target => do
    let target ← whnfR target.consumeMData.headBeta
    unless validAgreementTarget bodyName target do
      throwError "expected PureReplyAgreement for Body.eval ({bodyName} ...) at Body.entry, got {target}"
  let axioms ← collectAxioms agreementName
  if axioms.contains `sorryAx then
    throwError "registered agreement depends on sorryAx"
  if (agreementRules.getState (← getEnv)).contains bodyName then
    throwError "agreement already registered for {bodyName}"
  modifyEnv fun env =>
    manualAgreements.addEntry (agreementRules.addEntry env (bodyName, agreementName)) bodyName

/-- Register a proved `PureReplyAgreement` / `PrefixAgreement` theorem for a generated Twin body
so downstream `derive_transfer_source` and `transfer_agreement` proofs reuse it via `reuseAgreement`.
Rejects axioms, non-Twin bodies, non-entry cores, `sorryAx`, and duplicate body registrations. -/
elab "register_transfer_agreement " agreement:ident " for " body:ident : command => do
  let agreementName ← Elab.Command.liftTermElabM (realizeGlobalConstNoOverload agreement)
  let bodyName ← Elab.Command.liftTermElabM (realizeGlobalConstNoOverload body)
  Elab.Command.liftTermElabM (registerAgreement agreementName bodyName)

/-- Derive a source equation from the generated recovery and checked page-reply agreement.
Each field path starts with the zero-based source argument number and selects a base or a map.
A map requires the flat base invariant on its entries when the flat branch is present. -/
elab "derive_transfer_source " output:ident " from " body:ident " with " paths:str* : command => do
  let bodyName ← Elab.Command.liftTermElabM (realizeGlobalConstNoOverload body)
  let fields ← paths.mapM fun path => do
    let parts := path.getString.splitOn "."
    let indices ← parts.toArray.mapM fun part =>
      match part.toNat? with
      | some n => pure n
      | none => throwErrorAt path "expected a dot-separated field path"
    return (indices[0]!, indices.extract 1 indices.size)
  Elab.Command.liftTermElabM <| Term.withoutErrToSorry (proveOne output.getId bodyName fields)

end Leap.Host.Transfer
