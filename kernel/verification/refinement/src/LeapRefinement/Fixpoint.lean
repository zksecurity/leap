module

public import Aeneas
public meta import Lean
import all Init.Internal.Order.Basic

/-!
# Partial-fixpoint induction machinery for Aeneas-extracted `Result` functions

Lifted from `origin/kernel-proof@163810d336:kernel/verification/aeneas/lean/Proof/Fixpoint.lean`.
Provides `bind_eq_ok`, `admissible_ok_imp`, and `partial_induct` for partial-correctness
induction over extracted `partial_fixpoint` definitions in `Kernel.Funs`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open Lean.Order

namespace Leap.Refinement.Fixpoint

unseal Result in
/-- Partial correctness is admissible: a chain returning `y` contains that return. -/
theorem admissible_eq_ok {α : Type} (P : Prop) (y : α) :
    admissible (fun (x : Result α) => x = ok y → P) := by
  intro c hc h hs
  exact h _ (Data.Coinductive.ITree.csup_ret_mem hc hs) rfl

/-- A returning bind has a returning first computation and continuation. -/
theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    change Aeneas.Std.bind (Result.vis i k) f = ok y at h
    exact (vis_not_ok ((bind_vis i k f).symm.trans h)).elim
  | div =>
    change Aeneas.Std.bind Result.div f = ok y at h
    exact (div_not_ok ((bind_div f).symm.trans h)).elim

/-- Partial-correctness specifications remain admissible under dependent universal quantification over inputs and outputs. -/
theorem ok_imp_admissible {ι : Type} {α : ι → Type} (P : ∀ i, α i → Prop) :
    admissible (fun (f : ∀ i, Result (α i)) => ∀ i out, f i = ok out → P i out) := by
  apply admissible_pi_apply (fun i (x : Result (α i)) => ∀ out, x = ok out → P i out)
  intro i
  apply admissible_pi
  intro out
  exact admissible_eq_ok (P i out) out

/-- A partial-correctness predicate at one function argument is admissible. -/
theorem admissible_apply_eq_ok {γ : Type} {α : Type} (a : γ) (P : Prop) (y : α) :
    admissible (fun (f : γ → Result α) => f a = ok y → P) :=
  admissible_apply (fun _ (x : Result α) => x = ok y → P) a (admissible_eq_ok P y)

open Lean Elab Tactic Meta in
/-- Build pointwise admissibility for a fixed call one application at a time. -/
elab "admissible_call_eq_ok" : tactic => withMainContext do
  let goal ← getMainGoal
  let_expr Lean.Order.admissible _ _ motive := ← instantiateMVars (← goal.getType)
    | throwError "expected admissibility"
  lambdaTelescope motive fun arguments body => do
    let #[fn] := arguments | throwError "expected a one-argument motive"
    forallTelescope body fun inputs tail => do
      let mut selected := none
      for i in [:inputs.size] do
        if let some (_, called, result) := (← inferType inputs[i]!).eq? then
          if called.getAppFn == fn && result.isAppOf ``Result.ok then
            selected := some (i, called, result)
            break
      let some (index, called, result) := selected | throwError "expected a returning call"
      let post ← mkForallFVars (inputs.extract (index + 1) inputs.size) tail
      if (post.find? (fun e => e == fn || e == inputs[index]!)).isSome then
        throwError "expected a postcondition independent of the return equation"
      let proof ← mkAppM ``admissible_eq_ok #[post, result.appArg!]
      let types ← (called.getAppArgs).mapM fun arg => inferType arg
      let proof ← (called.getAppArgs.zip types).foldrM (fun (arg, inputType) proof => do
        let_expr Lean.Order.admissible resultType order predicate := ← inferType proof
          | throwError "expected pointwise admissibility"
        let (family, instances, predicate) ← withLocalDeclD `input inputType fun input => do
          return (← mkLambdaFVars #[input] resultType, ← mkLambdaFVars #[input] order,
            ← mkLambdaFVars #[input] predicate)
        mkAppOptM ``Lean.Order.admissible_apply
          #[some inputType, some family, some instances, some predicate, some arg, some proof]) proof
      let proof ← (inputs.extract 0 index).foldrM (fun input proof => do
        let_expr Lean.Order.admissible functionType order predicate := ← inferType proof
          | throwError "expected admissibility under an input"
        let quantified ← mkLambdaFVars #[input] proof
        let predicate ← withLocalDeclD `function functionType fun function =>
          mkLambdaFVars #[function, input] (mkApp predicate function)
        mkAppOptM ``Lean.Order.admissible_pi
          #[some functionType, some order, some (← inferType input), some predicate, some quantified]) proof
      unless ← isDefEq (← goal.getType) (← inferType proof) do
        throwError "the admissible call has a different postcondition"
      goal.assign proof
      replaceMainGoal []

/-- Close the admissibility goal for universally quantified `f args = ok out → P args out` specifications. Unfold specification definitions before invoking this tactic. -/
macro "admissible_ok_imp" : tactic =>
  `(tactic| first
  | (
    (repeat' apply Aeneas.DspecInduction.curry_admissible)
    beta_reduce
    (repeat' (apply admissible_pi; intro))
    (first
      | exact admissible_apply_eq_ok _ _ _
      | exact admissible_eq_ok _ _)
    done)
  | (admissible_call_eq_ok; done))

open Lean Elab Tactic Meta in
/-- Apply a single generated function's `fixpoint_induct` with the goal as motive and discharge admissibility. The remaining goal assumes the contract for recursive calls and proves it for the body. Fixed parameters remain fixed. -/
elab "partial_induct" func:ident : tactic => do
  let goal ← getMainGoal
  let goalTy ← instantiateMVars (← goal.getType)
  let fnName ← realizeGlobalConstNoOverloadWithInfo func
  let some info := Lean.Elab.PartialFixpoint.eqnInfoExt.find? (← getEnv) fnName
    | throwError "partial_induct: {fnName} is not a partial fixed point"
  unless info.declNames.size == 1 do
    throwError "partial_induct: use fixpoint_block for a mutual block"
  let fiName := fnName ++ `fixpoint_induct
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let fnParams ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels fnName))
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fiParams ← forallTelescope (← inferType fi)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fiParams := fiParams.extract 0 (fiParams.size - 3)
  let isConst := fnParams.map fun x => fiParams.contains x
  let some app := goalTy.find? (fun e => e.getAppFn.isConstOf fnName)
    | throwError "partial_induct: {fnName} does not occur in the goal"
  let args := app.getAppArgs
  let constArgs := (args.zip isConst).filterMap fun (x, b) => if b then some x else none
  let fiApp := mkAppN fi constArgs
  let fiTy ← whnf (← inferType fiApp)
  let .forallE _ motiveTy _ _ := fiTy | throwError "partial_induct: unexpected fixpoint_induct"
  let .forallE _ gTy _ _ := motiveTy | throwError "partial_induct: unexpected motive type"
  let motive ← withLocalDeclD `g gTy fun g => do
    let body := goalTy.replace fun e =>
      if e.getAppFn.isConstOf fnName then
        let eas := e.getAppArgs
        some (mkAppN g ((eas.zip isConst).filterMap fun (x, b) => if b then none else some x))
      else none
    mkLambdaFVars #[g] body
  let [gAdm, gStep] ← goal.apply (mkApp fiApp motive)
    | throwError "partial_induct: apply produced an unexpected number of goals"
  setGoals [gAdm]
  evalTactic (← `(tactic| admissible_ok_imp))
  unless (← getGoals).isEmpty do throwError "partial_induct: admissibility not closed"
  setGoals [gStep]

end Leap.Refinement.Fixpoint
