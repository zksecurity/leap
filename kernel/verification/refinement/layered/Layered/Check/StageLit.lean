import Layered.Check.LitCerts
import Layered.Nbe.LitInfer
import Layered.Check.EnvGrow
import Layered.Check.VerdictProvenance
import Layered.Check.WorldIn

/-!
# Node reachability and literal occurrence helpers
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell lookupDeclInMap termCell)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A node below a child of a node is below the node. -/
theorem NodeBelow.lift {nodes : Nat → Option expr_ast.Node} {root c e : U32} {x : expr_ast.Node}
    (h : NodeBelow nodes c e) (hx : nodes root.val = some x) (hc : c ∈ nodeChildren x) : NodeBelow nodes root e := by
  induction h with
  | root => exact .child .root hx hc
  | child _ hn hc' ih => exact .child ih hn hc'

theorem slice_next_total {α : Type} (it : core.slice.iter.Iter α) :
    ∃ r, core.slice.iter.IteratorSliceIter.next it = Result.ok r := by
  unfold core.slice.iter.IteratorSliceIter.next
  split <;> exact ⟨_, rfl⟩

/-- The literal check answers when every name lookup returns. -/
theorem literal_has_occ_loop_total (names : Slice U32) {ev : env.Environment} (hun : NameMapTotal ev) :
    ∀ (k : Nat) (iter : core.slice.iter.Iter Str), (sliceRest iter).length = k →
      ∃ b, inductive.literal_has_occ_loop names iter ev = Result.ok b := by
  intro k
  induction k with
  | zero =>
    intro iter hk
    obtain ⟨⟨o, iter1⟩, hr⟩ := slice_next_total iter
    obtain ⟨ho, -⟩ := slice_next_rest hr
    rw [List.length_eq_zero_iff.mp hk] at ho
    subst ho
    unfold inductive.literal_has_occ_loop
    rw [hr]
    simp only [bind_ok, List.head?_nil]
    exact ⟨false, rfl⟩
  | succ k ih =>
    intro iter hk
    obtain ⟨⟨o, iter1⟩, hr⟩ := slice_next_total iter
    obtain ⟨ho, hrest⟩ := slice_next_rest hr
    unfold inductive.literal_has_occ_loop
    rw [hr]
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨false, rfl⟩
    | some t =>
      have hk1 : (sliceRest iter1).length = k := by rw [hrest, List.length_tail, hk]; rfl
      simp only [env.Environment.impl.name_map, bind_ok]
      obtain ⟨o1, ho1⟩ := hun t
      rw [show storage.Map.get _ _ _ _ _ _ _ _ _ _ = Result.ok o1 from ho1, bind_ok]
      cases o1 with
      | none => exact ih iter1 hk1
      | some n =>
        dsimp only
        rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok]
        split
        · exact ⟨true, rfl⟩
        · exact ih iter1 hk1

/-- The literal check finds a literal name that resolves to one of the names. -/
theorem literal_has_occ_true {ev : env.Environment} {lits : Slice Str} {names : Slice U32}
    (hun : NameMapTotal ev)
    (hmem : ∃ t ∈ lits.val, ∃ n, nameGet ev t = Result.ok (some n) ∧ n ∈ names.val) :
    inductive.literal_has_occ ev lits names = Result.ok true := by
  unfold inductive.literal_has_occ SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  obtain ⟨b, hb⟩ := literal_has_occ_loop_total names hun _ _ rfl
  rw [hb]
  have hspec := literal_has_occ_loop_spec names ev _ b hb
  simp only [sliceRest, List.drop_zero] at hspec
  rw [hspec.mpr hmem]

end Layered.Check
