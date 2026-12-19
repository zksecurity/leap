import Kernel
import LeapRefinement.Fixpoint

/-!
# Reserved Declarations (`builtins.rs`)

`builtins::validate` runs on every installed declaration. A declaration whose name is reserved
(`reserved_shape`) or a quotient name (`quotient_name`) passes only if it is safe and not partial;
this is what the evaluator's `ReservedSafe` premises on the `Known` builtins rest on.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Builtins

/-- The names `reserved_shape` (`builtins.rs:163-184`) fixes. -/
def reservedNames : List Str :=
  [toStr "False", toStr "True", toStr "True.intro", toStr "Eq", toStr "Eq.refl", toStr "Nat",
   toStr "Nat.zero", toStr "Nat.succ", toStr "Bool", toStr "Bool.false", toStr "Bool.true",
   toStr "Nonempty", toStr "Nonempty.intro", toStr "Iff", toStr "Iff.intro", toStr "propext",
   toStr "Classical.choice", toStr "Quot.sound", toStr "Lean.trustCompiler"]

/-- The names `quotient_name` (`builtins.rs:50-52`) fixes. -/
def quotientNames : List Str :=
  [toStr "Quot", toStr "Quot.mk", toStr "Quot.lift", toStr "Quot.ind"]

/-- The name text of declaration `n`, as `validate` reads it (`env.names()[n]`). -/
noncomputable def declName (env1 : env.Environment) (n : U32) : Result Str := do
  let a ← env.Environment.impl.names env1
  let i ← lift (UScalar.cast .Usize n)
  let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
  lift (alloc.sync.Arc.as_ref a1)

private theorem peel {α : Type} {nm s : Str} {x : α} {rest : Result (Option α)}
    (h : (do
      let b ← Str.Insts.CoreCmpPartialEqStr.eq nm s
      if b then ok (some x) else rest) = ok none) :
    nm ≠ s ∧ rest = ok none := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq at h
  by_cases hs : nm = s
  · simp [hs] at h
  · simp only [hs, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨hs, h⟩





end Layered.Builtins
