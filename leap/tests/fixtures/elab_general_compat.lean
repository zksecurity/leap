import CompPoly.Bivariate.Bytes

/-
General elaborator compatibility checks:
1. A throwing deriving handler (both registered Lean handlers and missing handlers, on inductives
   and definitions) preserves logged messages and stops subsequent deriving classes.
2. `mkElimApp` checks target types via `ensureHasType` under `withAssignableSyntheticOpaque`.
3. `unifyEq?` recognizes `Fin` literals as constructors via `litToCtor` even at reducible transparency.
4. `applyCoe` invokes `mkCoe` directly instead of re-checking `isDefEq` unguarded on a synthetic `sorry`.
5. Batched `let` / `let mut` / `have` / reassignment chains in `do` match stock elaboration,
   including mid-batch postponement, nested `if` reassignments, and later-element errors.
-/

/--
info: FailDerive handler ran for [DeriveHandlerStop]
---
error: FailDerive handler failed
-/
#guard_msgs in
inductive DeriveHandlerStop where
  | a
  deriving FailDerive, Repr

/--
error: failed to synthesize
  Repr DeriveHandlerStop

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Repr DeriveHandlerStop

/--
error: failed to synthesize instance of type class
  FailDerive Nat

Hint: Adding the command `deriving instance FailDerive for Nat` may allow Lean to derive the missing instance.
---
error: Failed to delta derive `FailDerive` instance for `DeriveDefStop`.

Note: Delta deriving tries the following strategies: (1) inserting the definition into each explicit non-out-param parameter of a class and (2) unfolding definitions further.
-/
#guard_msgs in
def DeriveDefStop : Type := Nat deriving FailDerive, Repr

/-- info: instReprDeriveDefStop -/
#guard_msgs in
#synth Repr DeriveDefStop

def DeriveDefStandalone : Type := Nat

/--
error: failed to synthesize instance of type class
  FailDerive Nat

Hint: Adding the command `deriving instance FailDerive for Nat` may allow Lean to derive the missing instance.
---
error: Failed to delta derive `FailDerive` instance for `DeriveDefStandalone`.

Note: Delta deriving tries the following strategies: (1) inserting the definition into each explicit non-out-param parameter of a class and (2) unfolding definitions further.
-/
#guard_msgs in
deriving instance FailDerive for DeriveDefStandalone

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

inductive PropStruct : Nat → n > 0 → Prop
  | mk (n) (q : n > 0) : PropStruct n q

/--
error: Invalid projection: Index `2` is invalid for this structure; the only valid index is 1

Note: The expression
  h2
has type `PropStruct m h'` which has only 1 field
-/
#guard_msgs in
example (h1 : PropStruct n h) (h2 : PropStruct m h') := h1.1 = h2.2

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

def batchedPostpone : StateM Nat Nat := do
  let a : Nat := 1
  let d := default
  let p := ⟨a, 2⟩
  let _q : Nat × Nat := p
  let b : Nat := d + p.1 + p.2
  pure b

#guard (batchedPostpone.run' 0).run == 3

def batchedMutIf (flag : Bool) : StateM Nat Nat := do
  let mut x : Nat := 1
  let mut y : Nat := 2
  let k : Nat := 10
  if flag then
    x := x + k
    y := y + x
  let z := x + y
  pure z

#guard ((batchedMutIf true).run' 0).run == 24
#guard ((batchedMutIf false).run' 0).run == 3

/--
error: Type mismatch
  "bad"
has type
  String
but is expected to have type
  Nat
-/
#guard_msgs in
def batchedLaterFail : StateM Nat Nat := do
  let a : Nat := 1
  let mut b : Nat := a + 1
  let c : Nat := "bad"
  b := b + c
  pure b

-- Batched reassignments inside a `while` loop whose continuation creates deferred instance
-- metavariables (matches `Lean.LibrarySuggestions.Selector.intersperse`): the synthetic unit
-- binder from `continueWithUnit` must stay in `lctx` and be eliminated on exit.
def batchedWhileDeferredMVar (xs ys : Array Nat) (limit : Nat) : Id (Array Nat) := do
  let mut acc := #[]
  let mut i := 0
  let mut j := 0
  while h : i < xs.size ∧ j < ys.size ∧ acc.size < limit do
    let total := i + j
    if total % 2 == 0 then
      acc := acc.push xs[i]
      i := i + 1
    else
      acc := acc.push ys[j]
      j := j + 1
  while h : i < xs.size ∧ acc.size < limit do
    acc := acc.push xs[i]
    i := i + 1
  return acc

#guard (batchedWhileDeferredMVar #[10, 20, 30] #[1, 2] 4).run == #[10, 1, 20, 2]

-- Batched `let mut` / reassignments whose values carry assigned `OfNat`/`HAdd` instance
-- metavariables and a `for` loop over many mutable variables (`close_batch_do_lets` fast path).
def batchedManyMutAssignedMVars (ys : List Nat) : StateM Nat Nat := do
  let mut x0 : Nat := 0
  let mut x1 : Nat := 0
  let mut x2 : Nat := 0
  let mut x3 : Nat := 0
  for y in ys do
    x0 := x0 + y
    x1 := x1 + y + 1
    x2 := x2 + x0
    x3 := x3 + x1
  pure (x0 + x1 + x2 + x3)

-- Assigned metavariable in a batched `let` value resolved by a later unification.
def batchedLetAssignedValMVar (n : Nat) : StateM Nat Nat := do
  let a : Nat := _
  let b : Nat := n + 1
  let c : Nat := a + b
  have : a = n := rfl
  pure (a + b + c)

#guard ((batchedManyMutAssignedMVars [1, 2, 3]).run' 0).run == 41
#guard ((batchedLetAssignedValMVar 5).run' 0).run == 22
