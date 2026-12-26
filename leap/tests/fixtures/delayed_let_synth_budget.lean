import Lean

/-!
Typeclass search whose local context contains a dependent `let` (or non-dependent `have`)
whose value carries a delayed-assigned proof must stay within the default
`synthInstance.maxHeartbeats` budget without repeatedly expanding that proof while building
optional instance cache keys.
-/

namespace DelayedLetSynthBudget

class Step (v : { n : Nat // n = n }) (k : Nat) : Prop where
  ok : True

class Chain (v : { n : Nat // n = n }) (k : Nat) : Prop where
  ok : True

instance (v : { n : Nat // n = n }) (k : Nat) : Step v k := ⟨trivial⟩
instance (v : { n : Nat // n = n }) : Chain v 0 := ⟨trivial⟩
instance (v : { n : Nat // n = n }) (k : Nat) [Step v k] [Chain v k] : Chain v (k + 1) := ⟨trivial⟩

theorem stepK (_k : Nat) {a : Nat} (h1 _h2 : a = a) : a = a := h1

def buildTree (xExpr hExpr : Lean.Expr) : Nat → Nat → Lean.Expr
  | 0, _ => hExpr
  | d + 1, idx =>
    let left := buildTree xExpr hExpr d (2 * idx + 1)
    let right := buildTree xExpr hExpr d (2 * idx + 2)
    Lean.mkApp4 (Lean.mkConst ``stepK) (Lean.mkNatLit idx) xExpr left right

elab "closed_delayed_tree" d:num : tactic => do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  mvarId.withContext do
    let lctx ← Lean.getLCtx
    let some xDecl := lctx.findFromUserName? `x | throwError "missing x"
    let some hDecl := lctx.findFromUserName? `h | throwError "missing h"
    mvarId.assign (buildTree xDecl.toExpr hDecl.toExpr d.getNat 0)

theorem delayed_let_synth_budget (x : Nat) : True := by
  refine let v : { n : Nat // n = n } := ⟨x,
    stepK 0 (stepK 1 (stepK 2 (stepK 3 ((?proof : x = x → x = x) (stepK 0 rfl rfl)) (?proof (stepK 1 rfl rfl)))
                              (stepK 4 (?proof (stepK 2 rfl rfl)) (?proof (stepK 3 rfl rfl))))
                     (stepK 5 (stepK 6 (?proof (stepK 4 rfl rfl)) (?proof (stepK 5 rfl rfl)))
                              (stepK 7 (?proof (stepK 6 rfl rfl)) (?proof (stepK 7 rfl rfl)))))
            (stepK 8 (stepK 9 (stepK 10 (?proof (stepK 8 rfl rfl)) (?proof (stepK 9 rfl rfl)))
                              (stepK 11 (?proof (stepK 10 rfl rfl)) (?proof (stepK 11 rfl rfl))))
                     (stepK 12 (stepK 13 (?proof (stepK 12 rfl rfl)) (?proof (stepK 13 rfl rfl)))
                               (stepK 14 (?proof (stepK 14 rfl rfl)) ?side)))⟩; ?main
  case proof =>
    intro h
    closed_delayed_tree 12
  case main =>
    have _c : Chain v 55 := inferInstance
    exact trivial
  case side =>
    exact rfl

theorem delayed_have_synth_budget (x : Nat) : True := by
  refine have v : { n : Nat // n = n } := ⟨x,
    stepK 0 (stepK 1 (stepK 2 (stepK 3 ((?proof : x = x → x = x) (stepK 0 rfl rfl)) (?proof (stepK 1 rfl rfl)))
                              (stepK 4 (?proof (stepK 2 rfl rfl)) (?proof (stepK 3 rfl rfl))))
                     (stepK 5 (stepK 6 (?proof (stepK 4 rfl rfl)) (?proof (stepK 5 rfl rfl)))
                              (stepK 7 (?proof (stepK 6 rfl rfl)) (?proof (stepK 7 rfl rfl)))))
            (stepK 8 (stepK 9 (stepK 10 (?proof (stepK 8 rfl rfl)) (?proof (stepK 9 rfl rfl)))
                              (stepK 11 (?proof (stepK 10 rfl rfl)) (?proof (stepK 11 rfl rfl))))
                     (stepK 12 (stepK 13 (?proof (stepK 12 rfl rfl)) (?proof (stepK 13 rfl rfl)))
                               (stepK 14 (?proof (stepK 14 rfl rfl)) ?side)))⟩; ?main
  case proof =>
    intro h
    closed_delayed_tree 12
  case main =>
    have _c : Chain v 55 := inferInstance
    exact trivial
  case side =>
    exact rfl

end DelayedLetSynthBudget
