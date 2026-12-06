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
  let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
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

theorem quotient_name_false {nm : Str} (h : builtins.quotient_name nm = ok false) :
    nm ∉ quotientNames := by
  unfold builtins.quotient_name Str.Insts.CoreCmpPartialEqStr.eq at h
  simp only [bind_ok, decide_eq_true_eq] at h
  split_ifs at h with h1 h2 h3 h4
  all_goals first
    | (cases Result.ok_injective h; done)
    | (simp [quotientNames, h1, h2, h3, h4])

theorem reserved_shape_none {nm : Str} (h : builtins.reserved_shape nm = ok none) :
    nm ∉ reservedNames := by
  unfold builtins.reserved_shape at h
  obtain ⟨h1, h⟩ := peel h
  obtain ⟨h2, h⟩ := peel h
  obtain ⟨h3, h⟩ := peel h
  obtain ⟨h4, h⟩ := peel h
  obtain ⟨h5, h⟩ := peel h
  obtain ⟨h6, h⟩ := peel h
  obtain ⟨h7, h⟩ := peel h
  obtain ⟨h8, h⟩ := peel h
  obtain ⟨h9, h⟩ := peel h
  obtain ⟨h10, h⟩ := peel h
  obtain ⟨h11, h⟩ := peel h
  obtain ⟨h12, h⟩ := peel h
  obtain ⟨h13, h⟩ := peel h
  obtain ⟨h14, h⟩ := peel h
  obtain ⟨h15, h⟩ := peel h
  obtain ⟨h16, h⟩ := peel h
  obtain ⟨h17, h⟩ := peel h
  obtain ⟨h18, h⟩ := peel h
  obtain ⟨h19, h⟩ := peel h
  simp only [reservedNames, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- `builtins::validate` (`builtins.rs:68-137`): a declaration with a reserved or quotient name is
accepted only if it is safe and not partial. -/
theorem validate_reserved_safe {t t' : term.Terms} {env1 : env.Environment}
    {context : synthetic.Context} {d : env.Decl} {nm : Str}
    (h : builtins.validate t env1 context d = ok (.Ok (), t'))
    (hname : declName env1 d.name = ok nm)
    (hres : nm ∈ reservedNames ∨ nm ∈ quotientNames) :
    d.unsafe_ = false ∧ d.partial = false := by
  unfold builtins.validate at h
  unfold declName at hname
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨name', hname', h⟩ := bind_eq_ok h
  rw [ha] at hname; simp only [bind_ok] at hname
  rw [hi] at hname; simp only [bind_ok] at hname
  rw [ha1] at hname; simp only [bind_ok] at hname
  rw [hname'] at hname
  cases Result.ok_injective hname
  obtain ⟨q, hq, h⟩ := bind_eq_ok h
  obtain ⟨shape, hshape, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsInl : ∃ sh, s = .inl sh := by
    cases q with
    | true =>
      simp only [↓reduceIte] at hs
      exact ⟨_, (Result.ok_injective hs).symm⟩
    | false =>
      have hq' := quotient_name_false hq
      cases shape with
      | none =>
        have := reserved_shape_none hshape
        rcases hres with hr | hr
        · exact absurd hr this
        · exact absurd hr hq'
      | some sh =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        exact ⟨_, (Result.ok_injective hs).symm⟩
  obtain ⟨sh, rfl⟩ := hsInl
  dsimp only at h
  cases hu : d.unsafe_ with
  | true =>
    simp only [hu, ↓reduceIte] at h
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | false =>
    cases hp : d.partial with
    | true =>
      simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | false => exact ⟨rfl, rfl⟩

#print axioms validate_reserved_safe

end Layered.Builtins
