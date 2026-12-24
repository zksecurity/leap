import Lean.Elab.Tactic.Simp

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
