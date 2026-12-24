/-
General elaborator compatibility checks:
1. A throwing deriving handler stops subsequent deriving classes on the same declaration.
2. `mkElimApp` checks target types via `ensureHasType` under `withAssignableSyntheticOpaque`.
3. `unifyEq?` recognizes `Fin` literals as constructors via `litToCtor` even at reducible transparency.
4. `applyCoe` invokes `mkCoe` directly instead of re-checking `isDefEq` unguarded on a synthetic `sorry`.
5. Batched `let` / `let mut` / reassignment chains in `do` match stock elaboration.
-/

/--
error: No deriving handlers have been implemented for class `ToString`
-/
#guard_msgs in
inductive DeriveStop where
  | a
  deriving ToString, NonexistentDerivingClass

inductive PN (n : Nat) : Nat → Prop
  | zero : PN n 0
  | succ (k : Nat) : PN n k → PN n (k + 1)

/--
error: Internal error in mkElimApp: Expected first 2 arguments of motive in conclusion to be one of the targets:
  ?_ k ?_
-/
#guard_msgs in
set_option pp.mvars false in
example {a : Nat} : ∃ n : Nat, ∀ (p : Nat × Nat) (k : Nat), a = p.1 → PN n k → n = a := by
  refine ⟨?w, ?q⟩
  case q =>
    intro p k h hp
    subst h
    induction hp with
    | zero => sorry
    | succ _ _ _ => sorry
  exact 0

theorem fin_lit_unify_eq (h : (1 : Fin 5) = (2 : Fin 5)) : False := by
  cases h

def batchedMutLoop (ys : List Nat) : StateM Nat Nat := do
  let mut a : Nat := 0
  let mut b : Nat := 1
  let mut c : Nat := 2
  let k : Nat := 3
  have h : k = 3 := rfl
  for y in ys do
    a := a + y
    b := b + y
    c := c + y
  pure (a + b + c + (match h with | rfl => k))

#guard ((batchedMutLoop [1, 2, 3]).run' 0).run == 24
