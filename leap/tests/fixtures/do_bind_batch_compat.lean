-- Batched `let [mut] x [: T] ← e` elaboration (`do_elab/elems.rs`, `do_elab/mod.rs`) matches
-- stock Lean on flat/mutable bind runs, `e >>= pure` contraction, `pure` fallback, partial
-- batches (open `Bind` instance / open `kResultTy` mid-run), coercions between bind result types,
-- deferred metavariables capturing synthetic `__r` binders, and postponed types/rhs.

private def stepNat (k : Nat) : StateM Nat Nat := do
  modify (· + k)
  get

private structure WrapA where
  val : Nat

private structure WrapB where
  val : Nat

private instance : Coe WrapA WrapB where
  coe a := ⟨a.val + 1⟩

private def stepWrapA (k : Nat) : StateM Nat WrapA := do
  modify (· + k)
  let s ← get
  pure ⟨s⟩

-- 1. Plain bind chain + `let mut` bind + `e >>= pure` contraction at the end.
def bindBatchPlainAndMut : StateM Nat Nat := do
  let a ← stepNat 1
  let mut b ← stepNat 2
  let c ← stepNat (a + b)
  b := c + 1
  let d ← stepNat b
  pure d

-- 2. Bind chain ending in `e >>= pure` where the body is an assigned metavariable (`_`)
-- resolving to `pure x`.
def bindBatchContractAssignedMVar : StateM Nat Nat := do
  let a ← stepNat 1
  let b ← stepNat a
  let r : StateM Nat Nat := _
  have : r = pure b := rfl
  r

-- 3. `pure` fallback mid-sequence (non-batched `PureFallback` arm).
def bindBatchPureFallback : StateM Nat Nat := do
  let a ← stepNat 1
  let b ← (pure (a + 1) : StateM Nat Nat)
  let c ← stepNat b
  pure (a + b + c)

-- 4. Coercion between bind result types (`WrapA` -> `WrapB`) and monad return type (`Nat` -> `Int`).
def bindBatchCoercions : StateM Nat Int := do
  let a ← stepWrapA 1
  let b : WrapB ← stepWrapA (a.val + 1)
  let c ← stepNat b.val
  pure c

-- 5. Partial batch: polymorphic monad with a `Bind` instance only known after an intermediate
-- call, plus an open intermediate result type resolved by a later use.
def bindBatchPartialPolymorphic {m : Type → Type} [Monad m] (f : Nat → m Nat) (g : Nat → m Bool) : m Nat := do
  let a ← f 1
  let b ← f a
  let c ← g b
  let d ← f (if c then a else b)
  pure (a + b + d)

def bindBatchPartialOpenType (act : {α : Type} → [Inhabited α] → StateM Nat α) : StateM Nat Nat := do
  let a ← stepNat 1
  let b ← act
  let c ← stepNat (a + b)
  pure (a + b + c)

def bindBatchOpenMonad : StateM Nat Nat :=
  let go := do
    let a ← (stepNat 1 : StateM _ Nat)
    let b ← stepNat a
    pure (a + b)
  go

-- 6. Deferred metavariable (unassigned `OfNat` / `HAdd` inside a `while` loop) created after
-- batched binds' synthetic `continueWithUnit` (`__r`) binders, plus a body inspecting the local
-- context so `__r` generalization matches stock.
def bindBatchDeferredMVarAfterUnit (xs : Array Nat) : StateM Nat Nat := do
  let a ← stepNat 1
  let b ← stepNat a
  let mut i := 0
  let mut acc := b
  while i < xs.size do
    acc := acc + xs[i]!
    i := i + 1
  pure acc

-- 7. Body explicitly capturing a unit binder via `by exact` inside a bind chain.
def bindBatchTacticBody : StateM Nat Nat := do
  let a ← stepNat 1
  let b ← stepNat a
  let c ← stepNat b
  pure (by exact a + b + c)

-- 8. Postponed type annotation on a batched bind (`let x : _ ← ...` resolved later).
def bindBatchPostponedType : StateM Nat (List Nat) := do
  let a ← stepNat 1
  let b : _ ← stepNat a
  let c ← stepNat (b + 1)
  pure [a, b, c]

-- 9. Macro scope parity: a nested batched `do` block closes before a later `assert!` with a nested
-- action, whose assertion string embeds the exact `__do_lift` macro scope.
def bindBatchAssertMacroScope : StateM Nat Nat := do
  let s ← (do
    let a ← stepNat 1
    let b ← stepNat a
    let c ← stepNat b
    pure (a + b + c))
  assert! (← get) == s
  pure s

-- 10. Binder type parity: a type hole assigned to a head-beta redex keeps the redex unreduced in
-- the emitted lambda binder (matching `MetavarContext.mkBinding`, which calls `headBeta` before
-- instantiating metavariables), while an explicit head-beta redex annotation is still reduced.
def mkBetaAction (n : Nat) : StateM Nat ((fun T => T) Nat) := stepNat n

theorem bindBatchHeadBetaBinderType :
    (do
      let a ← stepNat 1
      let b ← mkBetaAction a
      let c : (fun T => T) Nat ← stepNat b
      pure (a + b + c)) =
    (do
      let a ← stepNat 1
      let b ← mkBetaAction a
      let c : (fun T => T) Nat ← stepNat b
      pure (a + b + c)) := rfl
