import Lean.Elab.Tactic.Simp

open Lean Meta Elab Tactic

structure Boxed where
  val : Unit

opaque one : Unit
opaque two : Unit

-- Unit eta makes all three projections match. Pick two explicit IDs that
-- stock visits before the ordinary binder z. Declare them in reverse order.
elab "check_order " arg:ident : tactic => withMainContext do
  let z ← getFVarId arg
  let names := (List.range 256).map fun i => Name.num `localKey i
  let a :: b :: _ := names.filter (fun n => Name.quickLt n z.name)
    | throwError "expected two earlier keys"
  let (x, y) : FVarId × FVarId := if Name.quickLt a b then (⟨b⟩, ⟨a⟩) else (⟨a⟩, ⟨b⟩)
  let ty := mkConst ``Boxed
  let lctx := ((← getLCtx).mkLocalDecl x `u ty .default).mkLocalDecl y `u ty .default
  withLCtx' lctx do
    let lhs := fun v => mkProj ``Boxed 0 (mkFVar v)
    withLocalDeclD `hx (← mkEq (lhs x) (mkConst ``one)) fun hx => do
      withLocalDeclD `hy (← mkEq (lhs y) (mkConst ``two)) fun hy => do
        withLocalDeclD `hz (← mkEq (lhs z) (mkConst ``Unit.unit)) fun hz => do
          for rules in [[hz, hx, hy], [hy, hz, hx], [hx, hy, hz]] do
            let mut thms : SimpTheorems := {}
            for rule in rules do
              thms ← thms.add (.fvar rule.fvarId!) #[] rule (post := false)
            for index in [false, true] do
              let ctx ← Simp.mkContext {index, singlePass := true} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
              let (result, _) ← simp (lhs x) ctx
              let expected := if index then mkConst ``one else mkConst ``two
              unless result.expr == expected do
                throwError "expected {expected}, got {result.expr}"

example (z : Boxed) : True := by
  check_order z
  trivial
