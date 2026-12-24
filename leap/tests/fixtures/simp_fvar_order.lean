import Lean.Elab.Tactic.Simp

open Lean Meta Elab Tactic

structure Boxed where
  val : Unit

opaque one : Unit
opaque two : Unit

-- The keys distinguish the projected locals, but both projections are
-- definitionally equal by Unit eta. The local declared second has the
-- smaller FVarId by Name.quickLt, regardless of the order the rules are added.
elab "check_order" : tactic => withMainContext do
  let (x, y) : FVarId × FVarId := if Name.quickLt `x `y then (⟨`y⟩, ⟨`x⟩) else (⟨`x⟩, ⟨`y⟩)
  let ty := mkConst ``Boxed
  let lctx := ((← getLCtx).mkLocalDecl x `u ty .default).mkLocalDecl y `u ty .default
  withLCtx' lctx do
    let lhs := fun v => mkProj ``Boxed 0 (mkFVar v)
    withLocalDeclD `hx (← mkEq (lhs x) (mkConst ``one)) fun hx => do
      withLocalDeclD `hy (← mkEq (lhs y) (mkConst ``two)) fun hy => do
        for (first, second) in [(hx, hy), (hy, hx)] do
          let thms ← ({} : SimpTheorems).add (.fvar first.fvarId!) #[] first (post := false)
          let thms ← thms.add (.fvar second.fvarId!) #[] second (post := false)
          for index in [false, true] do
            let ctx ← Simp.mkContext {index, singlePass := true} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
            let (result, _) ← simp (lhs x) ctx
            let expected := if index then mkConst ``one else mkConst ``two
            unless result.expr == expected do
              throwError "expected {expected}, got {result.expr}"

example : True := by
  check_order
  trivial
