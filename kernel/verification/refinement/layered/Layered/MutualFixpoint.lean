module

public import LeapRefinement.Fixpoint
public import Lean.Elab.PreDefinition.PartialFixpoint.Eqns
public import Lean.Meta.PProdN
public meta import Lean

@[expose] public section

open Lean Elab Meta Command

namespace Proof.Fixpoint

private meta partial def liftProjectionAdmissible (inst : Expr) (i : Nat) (h : Expr) : MetaM Expr := do
  if let some pairInst ← whnfUntil inst ``Lean.Order.instCCPOPProd then
    let_expr Lean.Order.instCCPOPProd α β instα instβ := pairInst
      | throwError "expected a product order"
    if i == 0 then
      mkAppOptM ``Lean.Order.admissible_pprod_fst #[α, β, instα, instβ, none, h]
    else
      let h ← liftProjectionAdmissible instβ (i - 1) h
      mkAppOptM ``Lean.Order.admissible_pprod_snd #[α, β, instα, instβ, none, h]
  else
    unless i == 0 do throwError "projection index outside the mutual block"
    return h

private meta def componentOrders (n : Nat) (inst : Expr) : MetaM (Array Expr) := do
  let mut orders := #[]
  let mut tail := inst
  for _ in [:n - 1] do
    let_expr Lean.Order.instCCPOPProd _ _ head rest := tail
      | throwError "expected a product order"
    orders := orders.push head
    tail := rest
  return orders.push tail

/-- Expose a generated block with no fixed parameters as `N.Functions`, `N.body` and `N.functions`. Each function has a projection, an `eq_functions` theorem identifying its actual generated definition, and an `admissible` theorem lifting its contract to the whole block. `N.induct` proves any admissible simultaneous specification by one fixed-point induction; separate body lemmas may assume the whole specification. -/
elab "fixpoint_block " harness:ident " for " fn:ident " relative_to " owner:ident : command => liftTermElabM do
  let fnName ← realizeGlobalConstNoOverloadWithInfo fn
  let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv) fnName
    | throwError "{fnName} is not a partial fixed point"
  let ci ← getConstInfo info.declNameNonRec
  let value := ci.value!
  let_expr Lean.Order.fix α inst F mono := value
    | throwError "fixpoint_block requires a block with no fixed parameters"
  let ns := harness.getId
  let levels := ci.levelParams
  let addDef (declName : Name) (type value : Expr) (isAbbrev : Bool) : MetaM Unit := do
    addDecl (.defnDecl {
      «name» := declName
      levelParams := levels
      type := type
      value := value
      hints := if isAbbrev then .abbrev else .regular 0
      safety := .safe }) (forceExpose := true)
    if isAbbrev then setReducibilityStatus declName .reducible
  let functionsTy := mkConst (ns ++ `Functions) (levels.map mkLevelParam)
  let body := mkConst (ns ++ `body) (levels.map mkLevelParam)
  let functions := mkConst (ns ++ `functions) (levels.map mkLevelParam)
  addDef (ns ++ `Functions) (← inferType α) α true
  addDef (ns ++ `instCCPO) (← mkAppM ``Lean.Order.CCPO #[functionsTy]) inst false
  registerInstance (ns ++ `instCCPO) .global 1000
  addDef (ns ++ `body) (← mkArrow functionsTy functionsTy) F false
  addDef (ns ++ `functions) functionsTy (mkConst ci.name (levels.map mkLevelParam)) false
  let types ← PProdN.unpack α info.declNames.size
  let componentInsts ← componentOrders info.declNames.size inst
  for i in [:info.declNames.size] do
    let declName := ns ++ (info.declNames[i]!.replacePrefix owner.getId .anonymous)
    withLocalDeclD `fs functionsTy fun fs => do
      let projection := PProdN.proj info.declNames.size i α fs
      addDef declName (← mkArrow functionsTy types[i]!) (← mkLambdaFVars #[fs] projection) true
    let getter := mkConst declName (levels.map mkLevelParam)
    let actual := mkConst info.declNames[i]! (levels.map mkLevelParam)
    let eqType ← mkEq (mkApp getter functions) actual
    addDecl (.thmDecl {
      «name» := declName ++ `eq_functions
      levelParams := levels
      type := eqType
      value := ← mkEqRefl actual })
    withLocalDeclD `P (← mkArrow types[i]! (mkSort .zero)) fun pred => do
      let leafAdm ← mkAppOptM ``Lean.Order.admissible #[types[i]!, componentInsts[i]!, pred]
      withLocalDeclD `h leafAdm fun h => do
        let proof ← liftProjectionAdmissible inst i h
        let type ← inferType proof
        let type ← mkForallFVars #[pred, h] type
        let proof ← mkLambdaFVars #[pred, h] proof
        addDecl (.thmDecl { «name» := declName ++ `admissible, levelParams := levels, type := type, value := proof })
  withLocalDeclD `Spec (← mkArrow functionsTy (mkSort .zero)) fun spec => do
    let admTy ← mkAppOptM ``Lean.Order.admissible #[functionsTy, inst, spec]
    withLocalDeclD `hadm admTy fun hadm => do
      let stepTy ← withLocalDeclD `fs functionsTy fun fs => do
        mkForallFVars #[fs] (← mkArrow (mkApp spec fs) (mkApp spec (mkApp body fs)))
      withLocalDeclD `step stepTy fun step => do
        let proof ← mkAppOptM ``Lean.Order.fix_induct #[functionsTy, inst, body, mono, spec, hadm, step]
        let type ← mkForallFVars #[spec, hadm, step] (mkApp spec functions)
        let proof ← mkLambdaFVars #[spec, hadm, step] proof
        addDecl (.thmDecl { «name» := ns ++ `induct, levelParams := levels, type := type, value := proof })

end Proof.Fixpoint
