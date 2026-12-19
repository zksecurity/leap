import Layered.Check.Uniform

/-!
# Structural Equality of Supplied Recursors (`inductive.rs:120-145`)

`verify_recs` compares a supplied recursor's type and rule right-hand sides with the generated ones by
`same_term`, a structural walk that compares compound nodes child by child, leaves by `Node::eq`, and
remembers the pairs it has accepted. An accepted comparison means the two handles read to the same
raw term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

theorem allM_eq_true {f : U32 × U32 → Result Bool} (hf : ∀ p, f p = Result.ok (decide (p.1 = p.2))) :
    ∀ (xs ys : List U32), List.allM f (xs.zip ys) = Result.ok true → xs.length = ys.length → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ hl
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys hall hl
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons, hf, bind_tc_ok] at hall
      by_cases hxy : x = y
      · subst hxy
        simp only [decide_true, ↓reduceIte] at hall
        rw [ih ys hall (by simpa using hl)]
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hall
        exact absurd (Result.ok_injective hall) (by decide)

theorem vec_u32_eq_true {v1 v2 : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v1 v2 = Result.ok true) : v1.val = v2.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq at h
  split at h
  · rename_i hlen
    exact allM_eq_true (fun _ => rfl) _ _ h hlen
  · simp at h

theorem universeArgs_eq_true {x y : expr_ast.universe_args.UniverseArgs}
    (h : expr_ast.universe_args.UniverseArgs.Insts.CoreCmpPartialEqUniverseArgs.eq x y = Result.ok true) :
    UniverseArgs.toList x = UniverseArgs.toList y := by
  unfold expr_ast.universe_args.UniverseArgs.Insts.CoreCmpPartialEqUniverseArgs.eq at h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
  | some a =>
    cases y with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h
    | some b =>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, alloc.sync.Arc.eq] at h
      exact vec_u32_eq_true h

/-- `Node::eq` accepts only nodes that read alike. -/
theorem node_eq_same {l r : expr_ast.Node} (h : expr_ast.Node.Insts.CoreCmpPartialEqNode.eq l r = Result.ok true) :
    NodeSame l r := by
  cases l <;> cases r <;>
    (simp only [expr_ast.Node.Insts.CoreCmpPartialEqNode.eq, expr_ast.Node.read_discriminant, NodeSame,
      ↓reduceIte] at h ⊢)
  all_goals first
    | (simp at h; done)
    | (simp only [lift, core.cmp.impls.PartialEqU32.eq] at h
       exact of_decide_eq_true (Result.ok_injective h))
    | (simp only [lift, core.cmp.impls.PartialEqU32.eq, bind_ok] at h
       split at h
       · rename_i h1
         first
           | exact ⟨of_decide_eq_true h1, universeArgs_eq_true h⟩
           | exact ⟨of_decide_eq_true h1, of_decide_eq_true (Result.ok_injective h)⟩
           | (split at h
              · rename_i h2
                exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true (Result.ok_injective h)⟩
              · cases Result.ok_injective h)
       · cases Result.ok_injective h)
    | (unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint at h
       simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec] at h
       exact of_decide_eq_true (Result.ok_injective h))
    | (simp only [alloc.sync.Arc.eq, alloc.string.String.Insts.CoreCmpPartialEqString.eq] at h
       exact beq_iff_eq.mp (Result.ok_injective h))

/-- Membership in the seen set as `HashSet::contains` reports it. -/
theorem seen_contains {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
      alloc.alloc.Global} {k : U32 × U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.contains (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) seen k = Result.ok b) (hb : b = true) : SetMem seen k := by
  rw [hashset_contains _ _ _ (B := core.borrow.Borrow.Blanket (U32 × U32)) (f := id) (fun _ => rfl) _
    lawfulEq_pair_u32] at h
  subst hb
  obtain ⟨p, hp, hpe⟩ := List.find?_isSome.mp (Result.ok_injective h)
  simp only [id_eq, decide_eq_true_eq] at hpe
  exact List.mem_map.mpr ⟨p, hp, hpe⟩

end Layered.Check
