import Lean
import Aeneas

/-!
# Probe Tactics: Admissibility, Monad-Step, and Engine-Extension Helpers

Provides:
1. `admissible_spec` / `admissible_struct` — automatic CCPO admissibility over `MutualTuple`.
2. `mstep` / `mstep_ok` / `mstep_skip` / `mstep_contra` / `err_done` — monadic stepping for
   `Aeneas.Std.Result` goals.
3. `engine_ext_refl` — identity `EngineExtends` helper from `StoreExtends`.
-/

open Lean Elab Tactic Meta
open Aeneas Aeneas.Std Aeneas.Std.Result

namespace Probe.Tactics

/-! ### 1. Flat-CPO admissibility lemmas & tactics -/

unseal Result in
theorem fail_not_ok {α : Type} {e : Error} {x : α}
    (h : Result.fail e = Result.ok x) : False :=
  vis_not_ok h

unseal Result in
theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    change Aeneas.Std.bind (Result.vis i k) f = Result.ok y at h
    exact (vis_not_ok ((bind_vis i k f).symm.trans h)).elim
  | div =>
    change Aeneas.Std.bind Result.div f = Result.ok y at h
    exact (div_not_ok ((bind_div f).symm.trans h)).elim

section
unseal Result
theorem admissible_result_ok {α : Type _} (P : α → Prop) :
    @Lean.Order.admissible (Result α) inferInstance
      (fun r => ∀ a, r = Result.ok a → P a) := by
  intro c hchain hmem a ha
  exact hmem (Result.ok a) (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain ha) a rfl

theorem admissible_result_eq {α : Type _} (a : α) (P : Prop) :
    @Lean.Order.admissible (Result α) inferInstance
      (fun r => r = Result.ok a → P) := by
  intro c hchain hmem ha
  exact hmem (Result.ok a) (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain ha) rfl
end

theorem admissible_pi_prop {α : Type _} {β : Type _} {iβ : Lean.Order.CCPO β}
    {P : α → β → Prop}
    (h : ∀ a, @Lean.Order.admissible β iβ (P a)) :
    @Lean.Order.admissible β iβ (fun x => ∀ a, P a x) := by
  intro c hc hmem a
  exact h a c hc (fun x hx => hmem x hx a)

theorem admissible_imp_const {β : Type _} {iβ : Lean.Order.CCPO β}
    {Q : Prop} {P : β → Prop}
    (h : Q → @Lean.Order.admissible β iβ P) :
    @Lean.Order.admissible β iβ (fun x => Q → P x) := by
  intro c hc hmem hq
  exact h hq c hc (fun x hx => hmem x hx hq)

theorem admissible_and {β : Type _} [Lean.Order.CCPO β]
    {P Q : β → Prop}
    (hP : @Lean.Order.admissible β _ P)
    (hQ : @Lean.Order.admissible β _ Q) :
    @Lean.Order.admissible β _ (fun x => P x ∧ Q x) := by
  intro c hc hmem
  exact ⟨hP c hc (fun x hx => (hmem x hx).1), hQ c hc (fun x hx => (hmem x hx).2)⟩

theorem admissible_apply_arg {A : Type} {B : Type} {iB : Lean.Order.CCPO B}
    (a : A) {P : B → Prop} (h : @Lean.Order.admissible B iB P) :
    @Lean.Order.admissible (A → B) (@Lean.Order.instCCPOPi A (fun _ => B) (fun _ => iB))
      (fun fn => P (fn a)) :=
  @Lean.Order.admissible_apply A (fun _ => B) (fun _ => iB) (fun _ b => P b) a h

/-- Automatically prove `@Lean.Order.admissible β iβ P` for any Aeneas function spec
    `fun fn => ∀ a₁ ..., H₁ → ... → ∀ r₁ ..., fn a₁ ... = Result.ok (r₁, ...) → Post ...`. -/
elab "admissible_spec" : tactic => do
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "admissible_spec: out of fuel"
    | fuel + 1 => do
    let g ← getMainGoal
    let action ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let args := ty.getAppArgs
      if args.size < 3 then throwError "admissible_spec: expected Lean.Order.admissible, got {ty}"
      let pExpr := args[2]!
      let bTy := args[0]!
      let pLam ← do
        let p' ← whnf pExpr
        if p'.isLambda then pure p'
        else
          withLocalDeclD `fn bTy fun fn => do
            let body ← whnf (mkApp pExpr fn)
            mkLambdaFVars #[fn] body
      let .lam fnName fnTy body _ := pLam | throwError "admissible_spec: expected lambda {pLam}"
      let body' ← withLocalDeclD fnName fnTy fun fn => do
        let b := body.instantiate1 fn
        let b' ← whnf b
        mkLambdaFVars #[fn] b'
      let .lam _ _ body'' _ := body' | unreachable!
      if !body''.isForall then
        throwError "admissible_spec: cannot handle body {body''}"
      let dom := body''.bindingDomain!
      let isDomProp ← withLocalDeclD fnName fnTy fun fn => isProp (dom.instantiate1 fn)
      if isDomProp then
        if dom.hasLooseBVar 0 then
          let eqArgs := dom.getAppArgs
          if eqArgs.size == 3 then
            return Sum.inr eqArgs[1]!.getAppArgs
          else
            throwError "admissible_spec: unexpected dependent Prop binder {dom}"
        else
          return Sum.inl true
      else
        return Sum.inl false
    match action with
    | Sum.inl true =>
      evalTactic (← `(tactic| refine Probe.Tactics.admissible_imp_const fun _ => ?_))
      loop fuel
    | Sum.inl false =>
      evalTactic (← `(tactic| refine Probe.Tactics.admissible_pi_prop fun _ => ?_))
      loop fuel
    | Sum.inr fnArgs =>
      for arg in fnArgs do
        liftMetaTactic fun g => do
          let ty ← instantiateMVars (← g.getType)
          let gArgs := ty.getAppArgs
          let fnTy := gArgs[0]!
          let pExpr := gArgs[2]!
          let .forallE _ aTy bTy _ := fnTy | throwError "admissible_spec: expected arrow type {fnTy}"
          let pNew ← withLocalDeclD `y bTy fun y => do
            let pBody ← whnf pExpr
            let .lam fnN _ body _ := pBody | throwError "admissible_spec: expected lam {pBody}"
            withLocalDeclD fnN fnTy fun fn => do
              let inst := body.instantiate1 fn
              let target := mkApp fn arg
              let replaced := inst.replace fun e => if e == target then some y else none
              mkLambdaFVars #[y] replaced
          let iFn ← whnfCore gArgs[1]!
          let iB ← do
            if iFn.isAppOf ``Lean.Order.instCCPOPi && iFn.getAppNumArgs >= 3 then
              whnfCore (mkApp (iFn.getAppArgs[2]!) arg)
            else
              synthInstance (← mkAppM ``Lean.Order.CCPO #[bTy])
          let app := mkAppN (mkConst ``Probe.Tactics.admissible_apply_arg) #[aTy, bTy, iB, arg, pNew]
          g.apply app
      evalTactic (← `(tactic| exact Probe.Tactics.admissible_result_eq _ _))
  loop 80

/-- Automatically prove `@Lean.Order.admissible MutualTuple instCCPO_mutual (S ...)` for any
    structure `S` whose field names `<f>` correspond to `Probe.Mutual.admissible_proj_<f>`. -/
elab "admissible_struct" : tactic => do
  evalTactic (← `(tactic| intro c hc hmem))
  let g ← getMainGoal
  let structName ← g.withContext do
    let ty ← whnf (← g.getType)
    let some sn := ty.getAppFn.constName? | throwError "admissible_struct: goal is not a structure: {ty}"
    pure sn
  let env ← getEnv
  let some info := getStructureInfo? env structName
    | throwError "admissible_struct: {structName} is not a structure"
  evalTactic (← `(tactic| constructor))
  for fieldName in info.fieldNames do
    let admName := Name.mkStr2 "Probe" "Mutual" |>.str ("admissible_proj_" ++ fieldName.toString)
    let admId := mkIdent admName
    let fieldId := mkIdent fieldName
    evalTactic (← `(tactic|
      exact $admId _ (by admissible_spec) c hc (fun x hx => (hmem x hx).$fieldId)))

/-- `loop_induct fn [[fixed₁, ...]]`: apply `fn.fixpoint_induct fixed₁ ... M (by admissible_spec) ?_`
    by automatically abstracting `fn` (with its fixed args) out of the current goal to form `M`. -/
syntax "loop_induct " ident (" [" term,+ "]")? : tactic
elab_rules : tactic
  | `(tactic| loop_induct $fnId:ident $[ [ $fixedTerms,* ] ]?) => do
    let fnName ← resolveGlobalConstNoOverload fnId
    let indName := fnName ++ `fixpoint_induct
    -- Trigger Lean's on-demand reserved-name realization for `.fixpoint_induct`
    let _ ← Lean.realizeGlobalConstNoOverloadCore indName
    let fixedArr : Array Syntax := match fixedTerms with
      | some ts => ts.getElems
      | none => #[]
    let g ← getMainGoal
    let (motive, indApp) ← g.withContext do
      let fixedExprs ← fixedArr.mapM fun t => elabTerm t none
      let indApp ← mkAppM indName fixedExprs
      let indTy ← inferType indApp
      forallBoundedTelescope indTy (some 1) fun mVars body => do
        if mVars.size != 1 then
          throwError "loop_induct: unexpected type for {indName}: {indTy}"
        let mVar := mVars[0]!
        let .forallE _ fnTy _ _ ← whnf (← inferType mVar)
          | throwError "loop_induct: expected arrow motive type for {indName}"
        let targetFn ← forallTelescopeReducing body fun _ concl => do
          if concl.isApp then pure concl.appArg!
          else throwError "loop_induct: unexpected conclusion {concl}"
        let goalTy ← instantiateMVars (← g.getType)
        lambdaTelescope targetFn fun xs targetBody => do
          let patArgs := targetBody.getAppArgs
          let mut varPos : Array Nat := Array.replicate xs.size 0
          let mut fixedMask : Array (Option Expr) := Array.replicate patArgs.size none
          for i in [:patArgs.size] do
            match xs.idxOf? patArgs[i]! with
            | some j => varPos := varPos.set! j i
            | none => fixedMask := fixedMask.set! i (some patArgs[i]!)
          let motive ← withLocalDeclD `f fnTy fun f => do
            let replaced ← Meta.transform goalTy (post := fun e => do
              if e.isAppOf fnName && e.getAppNumArgs >= patArgs.size then
                let args := e.getAppArgs
                let mut ok := true
                for i in [:patArgs.size] do
                  if let some fArg := fixedMask[i]! then
                    if !(← isDefEq args[i]! fArg) then
                      ok := false
                      break
                if ok then
                  let mut vArgs : Array Expr := #[]
                  for j in [:xs.size] do
                    vArgs := vArgs.push args[varPos[j]!]!
                  let rest := args.extract patArgs.size args.size
                  return .done (mkAppN (mkAppN f vArgs) rest)
              return .continue)
            mkLambdaFVars #[f] replaced
          pure (motive, indApp)
    let subgoals ← g.apply (mkApp indApp motive)
    setGoals subgoals
    -- First subgoal is `Lean.Order.admissible motive`
    evalTactic (← `(tactic| admissible_spec))

/-! ### 2. Safe monad-step tactics for `Aeneas.Std.Result` -/

/-- Lightly normalize the LHS of `h : lhs = Result.ok rhs`:
    reduces `let`, `match` on constructors, `if true/false`, and `Result.ok a >>= f`
    without unfolding user definitions. -/
def normResultHyp (hName : Name) : TacticM Unit := do
  let hId := mkIdent hName
  evalTactic (← `(tactic|
    try simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.uncurry,
      Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte] at $hId:ident))
  evalTactic (← `(tactic|
    try dsimp only at $hId:ident))

/-- Check whether `h : lhs = Result.ok rhs` has a syntactic `Bind.bind` / `Result.bind` at the
    head of `lhs` (after reducible zeta/match normalization), and zeta-reduce leading `let`s if needed. -/
def prepareHeadBind (hName : Name) : TacticM Unit := do
  normResultHyp hName
  let g ← getMainGoal
  let needsDsimp ← g.withContext do
    let some ldecl := (← getLCtx).findFromUserName? hName
      | throwError "mstep: hypothesis `{hName}` not found"
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | throwError "mstep: `{hName}` is not an equality: {ty}"
    let fn := lhs.getAppFn
    if fn.isConstOf `Bind.bind || fn.isConstOf `Aeneas.Std.bind || fn.isConstOf `Aeneas.Std.Result.bind then
      return false
    let lhs' ← withTransparency .reducible (whnf lhs)
    let fn' := lhs'.getAppFn
    if !(fn'.isConstOf `Bind.bind || fn'.isConstOf `Aeneas.Std.bind || fn'.isConstOf `Aeneas.Std.Result.bind) then
      throwError "mstep: LHS of `{hName}` is not a bind (head is `{fn'}`): {lhs'}"
    return true
  if needsDsimp then
    let hId := mkIdent hName
    evalTactic (← `(tactic| dsimp only at $hId:ident))
    normResultHyp hName

/-- Look up the `FVarId` of hypothesis `hName` in the main goal (if present). -/
def findHypFVar? (hName : Name) : TacticM (Option FVarId) := do
  let g ← getMainGoal
  g.withContext do
    return ((← getLCtx).findFromUserName? hName).map (·.fvarId)

/-- Try clearing `oldFVar?` from all current goals (prevents shadowed `hrun` accumulation and
    prevents `subst` from resurrecting old shadowed hypotheses). -/
def tryClearOldHyp (oldFVar? : Option FVarId) : TacticM Unit := do
  let some fv := oldFVar? | return
  let gs ← getGoals
  let gs' ← gs.mapM fun g => g.tryClear fv
  setGoals gs'

/-- `mstep h => pat, hstep` (or `mstep h => pat, _`): peel one monadic bind from `h : (do let x ← m; f x) = ok r`,
    normalizing leading `let`/`if`/`lift`/`ok >>=`, binding `pat` and `hstep : m = ok pat`, and
    updating `h` to `f pat = ok r`. -/
syntax "mstep " ident " => " rcasesPat ", " binderIdent : tactic
elab_rules : tactic
  | `(tactic| mstep $h => $pat, $hstep:ident) => do
    prepareHeadBind h.getId
    let oldFv ← findHypFVar? h.getId
    evalTactic (← `(tactic| obtain ⟨$pat, $hstep, $h⟩ := Probe.Tactics.bind_eq_ok $h))
    tryClearOldHyp oldFv
  | `(tactic| mstep $h => $pat, _) => do
    prepareHeadBind h.getId
    let oldFv ← findHypFVar? h.getId
    evalTactic (← `(tactic| obtain ⟨$pat, _, $h⟩ := Probe.Tactics.bind_eq_ok $h))
    tryClearOldHyp oldFv

/-- `mstep_anon h => pat`: peel one bind, binding `pat` and discarding the step equality. -/
syntax "mstep_anon " ident " => " rcasesPat : tactic
elab_rules : tactic
  | `(tactic| mstep_anon $h => $pat) => do
    prepareHeadBind h.getId
    let oldFv ← findHypFVar? h.getId
    evalTactic (← `(tactic| obtain ⟨$pat, _, $h⟩ := Probe.Tactics.bind_eq_ok $h))
    tryClearOldHyp oldFv

/-- `mstep_skip h` / `mstep_skip n h`: peel `n` unused bind steps from `h`. -/
syntax "mstep_skip " ident : tactic
syntax "mstep_skip " num ident : tactic
elab_rules : tactic
  | `(tactic| mstep_skip $h:ident) => do
    prepareHeadBind h.getId
    let oldFv ← findHypFVar? h.getId
    evalTactic (← `(tactic| obtain ⟨_, _, $h⟩ := Probe.Tactics.bind_eq_ok $h))
    tryClearOldHyp oldFv
  | `(tactic| mstep_skip $n:num $h:ident) => do
    for _ in [:n.getNat] do
      prepareHeadBind h.getId
      let oldFv ← findHypFVar? h.getId
      evalTactic (← `(tactic| obtain ⟨_, _, $h⟩ := Probe.Tactics.bind_eq_ok $h))
      tryClearOldHyp oldFv

/-- Recursively split conjunctions of equalities and substitute variables (`subst`),
    closing contradictory constructor clashes automatically. -/
partial def destructEqHyp (hName : Name) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let hId := mkIdent hName
  -- Simplify tuple / Sum / Option / constructor-clash equalities
  evalTactic (← `(tactic|
    try simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
      reduceCtorEq] at $hId:ident))
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let kind ← g.withContext do
    let some ldecl := (← getLCtx).findFromUserName? hName | return 0
    let ty ← instantiateMVars ldecl.type
    if ty.isConstOf ``False then return 1
    if ty.isConstOf ``True then return 2
    if ty.isAppOfArity ``And 2 then return 3
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs == rhs then return 2
      return 4
    return 5
  match kind with
  | 0 => pure ()
  | 1 => evalTactic (← `(tactic| exact False.elim $hId))
  | 2 => evalTactic (← `(tactic| try clear $hId))
  | 3 =>
    let n1 ← mkFreshUserName `heq_l
    let n2 ← mkFreshUserName `heq_r
    let i1 := mkIdent n1
    let i2 := mkIdent n2
    evalTactic (← `(tactic| obtain ⟨$i1, $i2⟩ := $hId))
    destructEqHyp n1
    destructEqHyp n2
  | 4 =>
    -- Try `subst`; if that fails (non-variable equality or constructor clash), try `cases` only on clashes
    try
      evalTactic (← `(tactic| subst $hId))
    catch _ =>
      let isClash ← (← getMainGoal).withContext do
        let some ldecl := (← getLCtx).findFromUserName? hName | return false
        let some (_, lhs, rhs) := (← instantiateMVars ldecl.type).eq? | return false
        return (← isConstructorApp? lhs).isSome && (← isConstructorApp? rhs).isSome
      if isClash then
        evalTactic (← `(tactic| cases ($hId:ident)))
      else
        pure ()
  | _ => pure ()

/-- `mstep_ok h`: close `h : Result.ok a = Result.ok b` (or `vis/div = ok _`) by `ok_injective`,
    recursively splitting nested `Prod`/`Sum`/`Option` of any arity and substituting into the goal. -/
syntax "mstep_ok " ident : tactic
elab_rules : tactic
  | `(tactic| mstep_ok $h:ident) => do
    normResultHyp h.getId
    if (← getGoals).isEmpty then return
    let isVisOrDiv ← (← getMainGoal).withContext do
      let some ldecl := (← getLCtx).findFromUserName? h.getId
        | throwError "mstep_ok: hypothesis `{h.getId}` not found"
      let some (_, lhs, _) := (← instantiateMVars ldecl.type).eq? | return 0
      let lhs' ← withTransparency .reducible (whnfCore lhs)
      if lhs'.isAppOf ``Aeneas.Std.Result.vis then return 1
      if lhs'.isAppOf ``Aeneas.Std.Result.div then return 2
      if lhs'.isAppOf ``Aeneas.Std.Result.fail then return 3
      return 0
    if isVisOrDiv == 1 then
      evalTactic (← `(tactic| exact (Aeneas.Std.Result.vis_not_ok $h).elim))
      return
    if isVisOrDiv == 2 then
      evalTactic (← `(tactic| exact (Aeneas.Std.Result.div_not_ok $h).elim))
      return
    if isVisOrDiv == 3 then
      evalTactic (← `(tactic| exact (Probe.Tactics.fail_not_ok $h).elim))
      return
    let injName ← mkFreshUserName `h_ok_inj
    let injId := mkIdent injName
    evalTactic (← `(tactic| have $injId := Aeneas.Std.Result.ok_injective $h))
    evalTactic (← `(tactic| try clear $h))
    destructEqHyp injName

/-- `mstep_contra h`: discharge an impossible `Result` equality (`vis/div = ok`, `none = some`,
    `Sum.inl = Sum.inr`, `Err = Ok`, etc.). -/
syntax "mstep_contra " ident : tactic
elab_rules : tactic
  | `(tactic| mstep_contra $h:ident) => do
    evalTactic (← `(tactic| mstep_ok $h))
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| first | contradiction | (cases ($h:ident))))

/-- `msplit_if h [as hc]`: case-split on the leading `if`/`dite` condition in `h : lhs = Result.ok rhs`,
    simplify `h` in both branches, and auto-close any branch that immediately contradicts `h`. -/
syntax "msplit_if " ident (" as " binderIdent)? : tactic
elab_rules : tactic
  | `(tactic| msplit_if $h:ident $[as $hc?]?) => do
    normResultHyp h.getId
    let g ← getMainGoal
    let hcName ← match hc? with
      | some hc =>
        match hc with
        | `(binderIdent| $id:ident) => pure id.getId
        | _ => mkFreshUserName `hcond
      | none => mkFreshUserName `hcond
    let (gPos, gNeg) ← g.withContext do
      let some ldecl := (← getLCtx).findFromUserName? h.getId
        | throwError "msplit_if: hypothesis `{h.getId}` not found"
      let some (_, lhs, _) := (← instantiateMVars ldecl.type).eq?
        | throwError "msplit_if: `{h.getId}` is not an equality"
      let lhs' ← withTransparency .reducible (whnf lhs)
      let condExpr ←
        if lhs'.isAppOfArity ``ite 5 then pure lhs'.getAppArgs[1]!
        else if lhs'.isAppOfArity ``dite 5 then pure lhs'.getAppArgs[1]!
        else throwError "msplit_if: LHS of `{h.getId}` is not an `if`: {lhs'}"
      let decProof ← mkAppM ``Classical.propDecidable #[condExpr]
      let diteFn ← mkAppOptM ``dite #[some (← g.getType), some condExpr, some decProof]
      let [g1, g2] ← g.apply diteFn
        | throwError "msplit_if: dite apply failed"
      let (_, g1') ← g1.intro hcName
      let (_, g2') ← g2.intro hcName
      pure (g1', g2')
    let hcId := mkIdent hcName
    let mut remaining : List MVarId := []
    for gBranch in [gPos, gNeg] do
      setGoals [gBranch]
      evalTactic (← `(tactic|
        try simp only [$hcId:ident, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
          ↓reduceIte, ↓reduceDIte] at $h:ident))
      -- Try auto-closing impossible branches (`vis`, `div`, `Sum.inl = Sum.inr`, etc.)
      let closed ←
        try
          let s ← saveState
          evalTactic (← `(tactic| mstep_contra $h))
          if (← getGoals).isEmpty then pure true
          else do restoreState s; pure false
        catch _ => pure false
      if !closed then
        remaining := remaining ++ (← getGoals)
    setGoals remaining

/-- `err_done hwf he h`: close an `Err` branch of a `PreservesEngine W en en' ∧ (r = .Ok _ → _)` goal. -/
macro "err_done " hwf:term:arg he:term:arg h:ident : tactic =>
  `(tactic| (
    mstep_ok $h
    exact ⟨⟨$hwf, $he⟩, fun hc => by cases hc⟩))

/-- `engine_ext_refl hsext`: prove `EngineExtends en { en with s := ... }` from `hsext : StoreExtends en.s ...`. -/
macro "engine_ext_refl " hsext:term : tactic =>
  `(tactic| exact {
    nodesEq := rfl, metaEq := rfl, envEq := rfl, paramsEq := rfl, unsafeEq := rfl,
    scopeEq := rfl, dEq := rfl, depthEq := rfl, depthLimitEq := rfl,
    firstTrialEq := rfl, localsEq := rfl, storeExt := $hsext })

end Probe.Tactics
