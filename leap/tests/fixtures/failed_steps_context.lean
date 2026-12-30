module
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Meta.AppBuilder
public meta import Mathlib.Tactic.Linter.UnusedTactic

/-! The messages of steps that fail in one proof show the goals and assignments of their own failure, whether a tactic
logs them at once, at its end, or after the state has gone on. -/

set_option linter.unusedTactic false

open Lean Meta Elab Tactic

class Missing (α : Type) where
  x : α

theorem needs {α : Type} [Missing α] {a b : α} (h : a = b) : a = b := h

/-- The message of applying `needs` to `e = e`, for whose type there is no instance. -/
meta def failure (e : Expr) : MetaM MessageData := do
  try discard <| mkAppM ``needs #[← mkEqRefl e]; return m!"no failure"
  catch ex => return ex.toMessageData

/-- An element of `Fin n`. -/
meta def element (n : Expr) : MetaM Expr := do mkFreshExprMVar (← mkAppM ``Fin #[n]) (userName := `element)

/-- The local declaration a caller names. -/
meta def localNamed (n : Name) : MetaM Expr := do
  let some d := (← getLCtx).findFromUserName? n | throwError "no {n}"
  return d.toExpr

/-- Fails `n` times on new variables, and logs the first, the last and every hundredth message at the end. -/
elab "many_failures " n:num : tactic => withMainContext do
  let mut kept := #[]
  for i in [0:n.getNat] do
    let m ← failure (← element (← localNamed `a))
    if i == 0 || i + 1 == n.getNat || i % 100 == 99 then kept := kept.push m
  for m in kept do logInfo m

/-- Failures on one variable: open, assigned, open again in the restored state, and assigned to another value. The
messages are logged after all of them, with the variable and the main goal. -/
elab "across_assignments" : tactic => withMainContext do
  let goal ← getMainGoal
  let size ← mkFreshExprMVar (mkConst ``Nat) (userName := `size)
  let e ← element size
  let shown (when_ : String) : MetaM MessageData := do
    try throwError "{when_}: size {size}, element {e}, goal {goal}" catch ex => return ex.toMessageData
  let mut kept := #[← failure e, ← shown "open"]
  let saved ← saveState
  size.mvarId!.assign (mkNatLit 3)
  kept := kept ++ #[← failure e, ← shown "assigned"]
  goal.setUserName `renamed
  kept := kept ++ #[← failure e, ← shown "goal renamed"]
  saved.restore
  kept := kept ++ #[← failure e, ← shown "restored"]
  size.mvarId!.assign (← localNamed `b)
  kept := kept ++ #[← failure e, ← shown "assigned again"]
  for m in kept do logInfo m

/-- Failures outside of a binder, under it, and outside again, logged outside. -/
elab "under_binder" : tactic => withMainContext do
  let outer ← element (← localNamed `a)
  let first ← failure outer
  let inner ← withLocalDeclD `inner (mkConst ``Nat) fun x => do failure (← element x)
  let last ← failure outer
  for m in #[first, inner, last] do logInfo m

example (a b : Nat) (h : a = b) : a = b := by
  many_failures 3
  have two := (rfl : [a, b].length = 2)
  have three := (rfl : [a, b, a].length = 3)
  many_failures 250
  have four := (rfl : [a, b, a, b].length = 4)
  many_failures 3
  across_assignments
  exact h

example (a b : Nat) (h : a = b) : a = b ∧ b = a := by
  constructor
  · across_assignments
    exact h
  · many_failures 3
    have c := h.symm
    many_failures 3
    under_binder
    across_assignments
    exact c

example (p q : Prop) (hp : p) : p ∧ q := by
  refine ⟨?left, ?right⟩
  case left => first | exact (by omega : p) | exact hp
  case right =>
    first | assumption | (intro x; exact x) | exact (inferInstance : Decidable q) | skip
    exact (hp : q)

example (f : Nat → Nat) (h : ∀ x, f x = 0) : f (f 1) = 1 := by
  try rw [h 2]
  try simp only [Nat.add_comm]
  try exact (h 1 : f 1 = 1)
  rw [h, Nat.add_comm]

example (xs : List Nat) : xs.length = 0 := by
  induction xs with
  | nil => first | exact absurd rfl (by simp) | rfl
  | cons x xs ih => first | exact ih | (rw [ih]; done) | exact (ih : (x :: xs).length = 0)

example (a b c : Nat) (h : a < b) : a < c := by
  repeat (first | omega | refine Nat.lt_trans ?_ (by omega) | constructor)
  all_goals first | omega | grind | exact Nat.lt_of_lt_of_le h ?rest
