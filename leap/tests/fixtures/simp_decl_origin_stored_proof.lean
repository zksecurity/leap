import Lean.Elab.Tactic.Simp

open Lean Meta Elab Tactic

def Foo.bar (n : Nat) : Nat := n + 1

theorem Foo.bar_eq {n m : Nat} (h : n ≤ m) (h' : m ≤ n) : Foo.bar n = m + 1 := by
  unfold Foo.bar
  omega

elab "my_tac" : tactic => withMainContext do
  let some hle := (← getLCtx).findFromUserName? `hle | throwError "my_tac: no hle"
  let some hge := (← getLCtx).findFromUserName? `hge | throwError "my_tac: no hge"
  let proof ← mkAppM ``Foo.bar_eq #[hle.toExpr, hge.toExpr]
  let thms ← (← ({} : SimpTheorems).addConst ``eq_self).add (.decl ``Foo.bar_eq) #[] proof
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
  match (← simpGoal (← getMainGoal) ctx).1 with
  | none => replaceMainGoal []
  | some (_, g) => throwError "my_tac: could not close\n{g}"

example (a b : Nat) (hle : a ≤ b) (hge : b ≤ a) : Foo.bar a = b + 1 := by
  my_tac

structure Baz where
  f : Nat → Nat
  eq : ∀ a b, (hle : a ≤ b) → (hge : b ≤ a) → Foo.bar a = b + 1 := by
    intro a b hle hge
    my_tac

def baz : Baz := { f := id }

-- The head of the stored rule is a local function applied to one argument.
-- Another function of the same type must keep its own applications.
theorem specialized (f : Nat → Nat) (h : ∀ i, f i = i) (i : Nat) : f i = i := h i

elab "simp_specialized" : tactic => withMainContext do
  let some f := (← getLCtx).findFromUserName? `f | throwError "expected f"
  let some h := (← getLCtx).findFromUserName? `h | throwError "expected h"
  let proof ← mkAppM ``specialized #[f.toExpr, h.toExpr]
  let thms ← (← ({} : SimpTheorems).addConst ``eq_self).add (.decl ``specialized) #[] proof
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
  let (result, _) ← simpGoal (← getMainGoal) ctx
  replaceMainGoal (result.toList.map Prod.snd)

example (f g : Nat → Nat) (h : ∀ i, f i = i) (x : Nat) : g (f x) = g x := by
  simp_specialized
