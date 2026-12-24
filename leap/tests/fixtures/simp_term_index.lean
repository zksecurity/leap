import Lean.Elab.Tactic.Simp
import Lean.Elab.Tactic.Guard

open Lean Meta Elab Tactic

structure Boxed where
  val : Nat

-- The rule is indexed before simp is asked to unfold local definitions.
-- Only the original key can select it, even when the query unfolds the let.
elab "check_term_index" : tactic => withMainContext do
  let val := mkApp (mkConst ``Boxed.mk) (mkNatLit 0)
  withLetDecl `x (mkConst ``Boxed) val fun x => do
    let lhs := mkProj ``Boxed 0 x
    withLocalDeclD `h (← mkEq lhs (mkNatLit 1)) fun h => do
      let thms ← ({} : SimpTheorems).add (.fvar h.fvarId!) #[] h (post := false)
      for zetaDelta in [true, false] do
        let ctx ← Simp.mkContext {zetaDelta} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
        let (result, _) ← simp lhs ctx
        let expected := if zetaDelta then 0 else 1
        unless result.expr == mkNatLit expected do
          throwError "expected {expected}, got {result.expr}"

example : True := by
  check_term_index
  trivial

elab "check_big_key" : tactic => withMainContext do
  let n := mkRawNatLit 18446744073709551616
  withLocalDeclD `h (← mkEq n (mkNatLit 1)) fun h => do
    let #[rule] ← mkSimpTheoremFromExpr (.fvar h.fvarId!) #[] h (post := false) | throwError "expected one theorem"
    unless rule.keys == #[.lit (.natVal 18446744073709551616)] do
      throwError "unexpected key {rule.keys}"
    let thms := ({} : SimpTheorems).addSimpTheorem rule
    let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
    let (result, _) ← simp n ctx
    unless result.expr == mkNatLit 1 do
      throwError "expected 1, got {result.expr}"

example : True := by
  check_big_key
  trivial

-- Both rules match by Unit eta. The smaller natural key comes first even
-- though the larger literal entered the tree first.
opaque observe : Nat → Unit
opaque small : Unit
opaque large : Unit

theorem large_rule : observe 340282366920938463463374607431768211456 = large := rfl
theorem small_rule : observe 18446744073709551616 = small := rfl

example (p : Unit → Prop) (h : p small) : p (observe 0) := by
  simp -index only [↓large_rule, ↓small_rule]
  guard_target =ₛ p small
  exact h
