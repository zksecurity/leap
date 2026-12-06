module

public import Kernel.Funs
public import Layered.MutualFixpoint
public meta import Lean

@[expose] public section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000 in
-- Tight heartbeat ceiling for generating the 178-component mutual fixpoint harness.
fixpoint_block Proof.Core for Kernel.nbe.reduction.Engine.scoped_whnf relative_to Kernel.nbe.Engine

open Lean Elab Meta Command

/-- Retain a selected component body without repeatedly reducing the whole mutual tuple. -/
elab "core_component_body " fn:ident : command => liftTermElabM do
  let getterName ← realizeGlobalConstNoOverloadWithInfo fn
  let getter := mkConst getterName
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let applied := mkApp getter (mkApp (mkConst ``Proof.Core.body) fs)
    let value ← withTransparency .all (whnf applied)
    let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv)
        ``Kernel.nbe.reduction.Engine.scoped_whnf
      | throwError "missing evaluator block"
    let functionsType ← withTransparency .all (whnf (mkConst ``Proof.Core.Functions))
    let mut aliases : Std.HashMap Expr Expr := {}
    for i in [:info.declNames.size] do
      let aliasName := `Proof.Core ++
        (info.declNames[i]!.replacePrefix `Kernel.nbe.Engine .anonymous)
      aliases := aliases.insert (PProdN.proj info.declNames.size i
        functionsType fs) (mkApp (mkConst aliasName) fs)
    let value := value.replace fun expression => aliases[expression]?
    let bodyName := getterName ++ `body
    let type ← mkForallFVars #[fs] (← inferType value)
    let value ← mkLambdaFVars #[fs] value
    addDecl (.defnDecl {
      «name» := bodyName
      levelParams := []
      type := type
      value := value
      hints := .regular 0
      safety := .safe }) (forceExpose := true)
    let rhs := mkApp (mkConst bodyName) fs
    addDecl (.thmDecl {
      «name» := getterName ++ `eq_body
      levelParams := []
      type := ← mkForallFVars #[fs] (← mkEq applied rhs)
      value := ← mkLambdaFVars #[fs] (← mkEqRefl rhs) })

core_component_body Proof.Core.eval_lam_args_loop
core_component_body Proof.Core.iota
core_component_body Proof.Core.constructor_of_family
core_component_body Proof.Core.constructor_of_family_loop

core_component_body Proof.Core.quot
core_component_body Proof.Core.conv_step
core_component_body Proof.Core.conv_delta
core_component_body Proof.Core.delta_step
core_component_body Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once

open Lean Elab Tactic Meta in
/-- Compare staged bodies without expanding the mutual tuple's function aliases. -/
elab "core_opaque " body:tacticSeq : tactic =>
  withCanUnfoldPred (fun cfg info =>
    if (`Proof.Core).isPrefixOf info.name && info.name != ``Proof.Core.Functions then
      pure false
    else canUnfoldDefault cfg info) (evalTactic body)
