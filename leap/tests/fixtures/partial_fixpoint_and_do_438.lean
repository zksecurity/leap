-- Lean 4.38: `partial_fixpoint` strong fixpoint induction (`hle : f' ⊑ f`) and
-- Option `partial_correctness` (`hle : ∀ x r, f' x = some r → f x = some r`).
def findZero438 (n : Nat) : Option Nat :=
  if n = 0 then some 0 else findZero438 (n - 1)
partial_fixpoint

/--
info: findZero438.fixpoint_induct (motive : (Nat → Option Nat) → Prop) (adm : Lean.Order.admissible motive)
  (h :
    ∀ (findZero438' : Nat → Option Nat),
      Lean.Order.PartialOrder.rel findZero438' findZero438 →
        motive findZero438' → motive fun n => if n = 0 then some 0 else findZero438' (n - 1)) :
  motive findZero438
-/
#guard_msgs in
#check findZero438.fixpoint_induct

/--
info: findZero438.partial_correctness (motive : Nat → Nat → Prop)
  (h :
    ∀ (findZero438' : Nat → Option Nat),
      (∀ (n r : Nat), findZero438' n = some r → findZero438 n = some r) →
        (∀ (n r : Nat), findZero438' n = some r → motive n r) →
          ∀ (n r : Nat), (if n = 0 then some 0 else findZero438' (n - 1)) = some r → motive n r)
  (n r✝ : Nat) : findZero438 n = some r✝ → motive n r✝
-/
#guard_msgs in
#check findZero438.partial_correctness

-- Lean 4.38: `do←` binders cannot shadow mutable variables.
def withOne438 {m : Type → Type} {α : Type} (f : Nat → m α) : m α := f 1

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
def badShadowDoForward438 : Id Nat := do
  let mut x := 0
  withOne438 fun x => do←
    return x

-- Lean 4.38: `meta.restrict` cannot be configured via `set_option` (command or term).
/--
error: Invalid `set_option` command: The option `meta.restrict` cannot be configured using `set_option`
-/
#guard_msgs in
set_option meta.restrict true

/--
error: Invalid `set_option` command: The option `meta.restrict` cannot be configured using `set_option`
-/
#guard_msgs in
def badTermSetOption438 : Nat := set_option meta.restrict false in 0
