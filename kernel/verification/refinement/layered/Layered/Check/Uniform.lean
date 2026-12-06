import Layered.Check.Unwind
import Layered.Check.MapSpec
import Layered.Terms.Spine
import LeapRefinement.Levels.Universe
import Layered.Check.Instantiate

/-!
# Uniform Occurrences of a Block's Types

`inductive::uniform` (`inductive.rs:149-205`) walks a written constructor type and checks that the
block's types occur in it only applied to the block's parameters, as the bound variables of the
enclosing parameter binders, and at the block's universe levels; projections of the block's types and
literals whose support names are the block's are refused (ideas/inductive-admission.md §3). An
accepted walk is a `Uniform` certificate on the decoded term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- Where the block's types `names` may occur in a term under `d` binders: a maximal application of a
block type to at most `np` arguments is the type applied to exactly the `np` parameters, as the
bound variables of the outermost `np` binders, at the universe levels `levels`. -/
inductive Uniform (names levels : List U32) (np : Nat) (natOK strOK : Prop) : Nat → RawTerm → Prop where
  | hit {d : Nat} {e : RawTerm} {n : U32} {us : List U32} :
      (RawTerm.spine e).1 = .const n us → n ∈ names → (RawTerm.spine e).2.length = np →
      us = levels → np ≤ d →
      (∀ i, i < np → (RawTerm.spine e).2[i]? = some (.bound (d - 1 - i))) →
      Uniform names levels np natOK strOK d e
  | bound {d i : Nat} : Uniform names levels np natOK strOK d (.bound i)
  | free {d : Nat} {v : U32} : Uniform names levels np natOK strOK d (.free v)
  | sort {d : Nat} {l : U32} : Uniform names levels np natOK strOK d (.sort l)
  | const {d : Nat} {n : U32} {us : List U32} : n ∉ names →
      Uniform names levels np natOK strOK d (.const n us)
  | app {d : Nat} {f a : RawTerm} :
      (∀ n us, (RawTerm.spine (.app f a)).1 = .const n us → n ∈ names →
        np < (RawTerm.spine (.app f a)).2.length) →
      Uniform names levels np natOK strOK d f → Uniform names levels np natOK strOK d a →
      Uniform names levels np natOK strOK d (.app f a)
  | lam {d : Nat} {t b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK (d + 1) b → Uniform names levels np natOK strOK d (.lam t b)
  | pi {d : Nat} {t b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK (d + 1) b → Uniform names levels np natOK strOK d (.pi t b)
  | letE {d : Nat} {t v b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK d v → Uniform names levels np natOK strOK (d + 1) b →
      Uniform names levels np natOK strOK d (.letE t v b)
  | proj {d : Nat} {n i : U32} {s : RawTerm} : n ∉ names → Uniform names levels np natOK strOK d s →
      Uniform names levels np natOK strOK d (.proj n i s)
  | natLit {d k : Nat} : natOK → Uniform names levels np natOK strOK d (.natLit k)
  | strLit {d : Nat} {s : String} : strOK → Uniform names levels np natOK strOK d (.strLit s)

/-! ### The seen set -/

theorem lawfulEq_pair_u32 : LawfulEq (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  change Pair.Insts.CoreCmpPartialEqPair.eq _ _ (a1, a2) (b1, b2) = _
  unfold Pair.Insts.CoreCmpPartialEqPair.eq
  rw [Leap.Refinement.Models.eqSpec_u32 a1 b1]
  by_cases h1 : a1 = b1
  · subst h1
    simp only [decide_true, bind_ok, ↓reduceIte]
    by_cases h2 : a2 = b2 <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h2]
  · simp [h1]

/-- Inserting into the seen set reports whether the key was absent, and adds it. -/
theorem seen_insert {seen seen' : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
      alloc.alloc.Global} {k : U32 × U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen k = ok (b, seen')) :
    (b = true → ¬ SetMem seen k) ∧ (b = false → SetMem seen k) ∧
      ∀ q, SetMem seen' q ↔ q = k ∨ SetMem seen q :=
  hashset_insert_mem _ _ _ lawfulEq_pair_u32 h

/-! ### The walk -/

private theorem u32_sub_val {a b c : U32} (h : a - b = ok c) : b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have hs : UScalar.sub a b = ok c := h
  unfold UScalar.sub at hs
  split at hs
  · simp at hs
  · rename_i hge
    cases Result.ok_injective hs
    have hle : b.val ≤ a.val := by have : ¬ (a.val < b.val) := hge; omega
    have hlt : a.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using a.hBounds
    refine ⟨hle, ?_⟩
    change (a.val - b.val) % 2 ^ 32 = a.val - b.val
    exact Nat.mod_eq_of_lt (by omega)

private theorem u32_add_one {a c : U32} (h : a + 1#u32 = ok c) : c.val = a.val + 1 := by
  have hadd : UScalar.add a 1#u32 = ok c := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
  split at hadd
  · cases Result.ok_injective hadd; rfl
  · simp at hadd

private theorem usize_cast_u32 {i : Usize} (h : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

theorem slice_u32_ne_false {a b : Slice U32}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU32) a b =
      ok false) : a.val = b.val := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using Result.ok_injective h
  subst hc'
  unfold core.slice.cmp.PartialEqSlice.eq at hc
  split at hc
  · rename_i hlen
    have hlen' : a.val.length = b.val.length := by simpa [Slice.length] using hlen
    generalize a.val = xs at hc hlen' ⊢
    generalize b.val = ys at hc hlen' ⊢
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen'
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM] at hc
        obtain ⟨c, hc1, hc⟩ := bind_eq_ok hc
        have hc1' : c = decide (x.val = y.val) := by
          simp [liftFun2, core.cmp.impls.PartialEqU32.ne] at hc1
          exact hc1.symm
        subst hc1'
        by_cases hxy : x.val = y.val
        · have hxy' : x = y := UScalar.eq_of_val_eq hxy
          subst hxy'
          simp only [decide_true] at hc
          rw [ih ys hc (by simpa using hlen')]
        · simp [hxy, Pure.pure] at hc
  · simp at hc

private theorem node_ne_bound {n : expr_ast.Node} {i : U32} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default expr_ast.Node.Insts.CoreCmpPartialEqNode n (.Bound i) = ok b)
    (hb : b = false) : n = .Bound i := by
  subst hb
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  change expr_ast.Node.Insts.CoreCmpPartialEqNode.eq n (.Bound i) = ok true at hc
  unfold expr_ast.Node.Insts.CoreCmpPartialEqNode.eq at hc
  cases n <;> simp_all [expr_ast.Node.read_discriminant, lift, core.cmp.impls.PartialEqU32.eq]

/-- The argument loop of `uniform` (`inductive.rs:171-176`) checks that the argument at each
remaining position `j` is the bound variable `depth - 1 - j`. -/
private theorem uniform_loop_ok {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {e : U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {f : U32} {args : small_args.Arguments} {n : U32} {us : expr_ast.universe_args.UniverseArgs}
    {s : scope_backend.Storage} {sl : Slice U32} (hw : InMemoryArenaWF t.scope.nodes)
    (hlen : sl.val.length < 2 ^ 32) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.uniform_loop it t ev ctx e np depth seen f args n us s sl = ok r → r = .Ok () →
      it.iter.slice = sl → it.count.val = it.iter.i →
      ∀ j (hj : j < sl.val.length), it.iter.i ≤ j → j < depth.val ∧
        ∃ b : U32, b.val = depth.val - 1 - j ∧ arenaCell t.scope.nodes (sl.val[j]).val = some (.Bound b) := by
  partial_induct inductive.uniform_loop
  intro loop ih it r h hr hsl hcnt j hj hij
  beta_reduce at h
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨opt, iter'⟩, hn, hnext⟩ := bind_eq_ok hnext
  change core.slice.iter.IteratorSliceIter.next it.iter = ok (opt, iter') at hn
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
    simp only [Aeneas.Std.uncurry_apply_pair] at hnext
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hc1' : c1.val = it.count.val + 1 := by
      have hadd : UScalar.add it.count 1#usize = ok c1 := hc1
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
    cases Result.ok_injective hs2
    simp only [lift, bind_ok] at h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hi_lt : it.iter.i < sl.val.length := by
      rw [← hsl]; simpa [Slice.len] using hlt
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    · rename_i hbf
      have hbf' : b = false := by simpa using hbf
      have hnode := node_ne_bound hb hbf'
      obtain ⟨hle1, hv2⟩ := u32_sub_val hi2
      obtain ⟨hle2, hv4⟩ := u32_sub_val hi4
      have hcast : (UScalar.cast .U32 it.count).val = it.iter.i := by
        rw [usize_cast_u32 (by omega)]; exact hcnt
      rcases Nat.lt_or_ge it.iter.i j with hgt | heq
      · exact ih _ _ h hr hsl (by simp; rw [hc1', hcnt]) j hj (by simp; omega)
      · have hji : j = it.iter.i := by omega
        subst hji
        have hcell := arena_index_cell hw hn1
        rw [cast_usize_val, hnode] at hcell
        subst hsl
        have h1 : (1#u32 : U32).val = 1 := by simp
        rw [hcast] at hv4 hle2
        rw [h1] at hle1 hv2
        refine ⟨by omega, i4, by rw [hv4, hv2], hcell⟩
  · rename_i hge
    have : sl.val.length ≤ it.iter.i := by rw [← hsl]; simpa [Slice.len] using hge
    omega

/-- Every pair in the seen set is certified, or is one of the enclosing walks `S`. -/
def SeenOK (N : Nat → Option expr_ast.Node) (P : Nat → RawTerm → Prop)
    (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (S : List (U32 × U32)) : Prop :=
  ∀ k, SetMem seen k → (∃ r, RawTermDenotes N k.1 r ∧ P k.2.val r) ∨ k ∈ S

private theorem seenOK_insert {N : Nat → Option expr_ast.Node} {P : Nat → RawTerm → Prop}
    {seen seen1 : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {S : List (U32 × U32)} {k : U32 × U32} (h : SeenOK N P seen S)
    (hm : ∀ q, SetMem seen1 q ↔ q = k ∨ SetMem seen q) : SeenOK N P seen1 (k :: S) := by
  intro q hq
  rcases (hm q).mp hq with rfl | hq
  · exact .inr (.head _)
  · rcases h q hq with h1 | h1
    · exact .inl h1
    · exact .inr (.tail _ h1)

private theorem seenOK_close {N : Nat → Option expr_ast.Node} {P : Nat → RawTerm → Prop}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {S : List (U32 × U32)} {k : U32 × U32} {raw : RawTerm} (h : SeenOK N P seen (k :: S))
    (hr : RawTermDenotes N k.1 raw) (hp : P k.2.val raw) : SeenOK N P seen S := by
  intro q hq
  rcases h q hq with h1 | h1
  · exact .inl h1
  · rcases List.mem_cons.mp h1 with rfl | h1
    · exact .inl ⟨raw, hr, hp⟩
    · exact .inr h1

private theorem forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, List.Forall₂ R xs ys → xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ R x y
  | [], [], _, _, .nil, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hr _, h => by simp at h; subst h; exact ⟨_, rfl, hr⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hrest, h => by simpa using forall2_getElem? hrest (by simpa using h)

private theorem stack_push {N : Nat → Option expr_ast.Node} {S : List (U32 × U32)} {e d : U32}
    {raw child : RawTerm} (hr : RawTermDenotes N e raw)
    (hS : ∀ k ∈ S, ∀ r, RawTermDenotes N k.1 r → sizeOf raw < sizeOf r) (hc : sizeOf child < sizeOf raw) :
    ∀ k ∈ (e, d) :: S, ∀ r, RawTermDenotes N k.1 r → sizeOf child < sizeOf r := by
  intro k hk r hkr
  rcases List.mem_cons.mp hk with rfl | hk
  · rw [← RawTermDenotes.functional hr hkr]; exact hc
  · exact Nat.lt_trans hc (hS k hk r hkr)

/-- A term whose spine head is not a block type applied to at most `np` arguments. -/
def NotHit (names : List U32) (np : Nat) (e : RawTerm) : Prop :=
  ∀ n us, (RawTerm.spine e).1 = .const n us → n ∈ names → np < (RawTerm.spine e).2.length

/-- `inductive::uniform` (`inductive.rs:149-205`): an accepted walk of `e` under `depth` binders
certifies `Uniform` of its decoded term and keeps every pair of the seen set certified. -/
theorem uniform_sound {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {names levels : Slice U32} {np : Usize} (hw : InMemoryArenaWF t.scope.nodes) (hnp : np.val < 2 ^ 32) :
    ∀ (e depth : U32) (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
        alloc.alloc.Global) res,
      inductive.uniform t ev ctx e names levels np depth seen = ok res → res.1 = .Ok () →
      ∀ (raw : RawTerm) (S : List (U32 × U32)), RawTermDenotes (arenaCell t.scope.nodes) e raw →
      SeenOK (arenaCell t.scope.nodes) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)) seen S →
      (∀ k ∈ S, ∀ r, RawTermDenotes (arenaCell t.scope.nodes) k.1 r → sizeOf raw < sizeOf r) →
      Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
        depth.val raw ∧
      SeenOK (arenaCell t.scope.nodes) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)) res.2 S := by
  partial_induct inductive.uniform
  intro loop ih e depth seen res h hres raw S hr hseen hS
  beta_reduce at h
  obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨hbt, hbf, hmem⟩ := seen_insert hins
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hb
    have hnew : SeenOK (arenaCell t.scope.nodes) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false))
        seen1 ((e, depth) :: S) := seenOK_insert hseen hmem
    obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨hargsOK, hfh, hfargs⟩ := terms_spine_spec hw hr hsp
    simp only [Aeneas.Std.uncurry_apply_pair, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift,
      bind_ok] at h
    obtain ⟨nf, hnf, h⟩ := bind_eq_ok h
    have hcf := arena_index_cell hw hnf
    rw [cast_usize_val] at hcf
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    -- the head: a block type applied to at most `np` arguments is checked here
    have hhead : (∃ q, s1 = Sum.inr q ∧ q.2 = seen1 ∧ (q.1 = .Ok () →
          Uniform names.val levels.val np.val
            (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
            (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
            depth.val raw)) ∨
        (s1 = Sum.inl seen1 ∧ NotHit names.val np.val raw) := by
      have hlen : (argsVal args).length = (RawTerm.spine raw).2.length := hfargs.length_eq
      cases nf with
      | Const n1 us =>
        have hsh : (RawTerm.spine raw).1 = .const n1 (UniverseArgs.toList us) := by
          generalize (RawTerm.spine raw).1 = H at hfh
          cases hfh with
          | const hc => rw [hcf] at hc; cases hc; rfl
          | _ => rename_i hc; rw [hcf] at hc; cases hc
        dsimp only at hs1
        rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at hs1
        by_cases hn1 : n1 ∈ names.val
        · simp only [hn1, decide_true, ↓reduceIte] at hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          have hs2v := args_deref hargsOK hs2
          split at hs1
          · rename_i hle
            have hle' : (RawTerm.spine raw).2.length ≤ np.val := by
              rw [← hlen, ← hs2v]; simpa [Slice.len] using hle
            split at hs1
            · unwind hs1
              all_goals (cases Result.ok_injective hs1; exact .inl ⟨_, rfl, rfl, fun h => by cases h⟩)
            · rename_i hlenEq
              have hlenEq' : (RawTerm.spine raw).2.length = np.val := by
                have : s2.val.length = np.val := by simpa using hlenEq
                rw [← hlen, ← hs2v]; exact this
              obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
              have hs3v : s3.val = UniverseArgs.toList us := by
                unfold expr_ast.universe_args.UniverseArgs.Insts.CoreConvertAsRefSliceU32.as_ref at hs3
                exact universe_args_slice hs3
              obtain ⟨b2, hb2, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · unwind hs1
                all_goals (cases Result.ok_injective hs1; exact .inl ⟨_, rfl, rfl, fun h => by cases h⟩)
              · rename_i hb2f
                have hlv : UniverseArgs.toList us = levels.val := by
                  rw [← hs3v]; exact slice_u32_ne_false (by rw [← (show b2 = false by simpa using hb2f)]; exact hb2)
                split at hs1
                · unwind hs1
                  all_goals (cases Result.ok_injective hs1; exact .inl ⟨_, rfl, rfl, fun h => by cases h⟩)
                · rename_i hdep
                  have hdep' : np.val ≤ depth.val := by
                    have : ¬ depth.val < (UScalar.cast .U32 np).val := hdep
                    rw [usize_cast_u32 hnp] at this
                    omega
                  obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨iter, hiter, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨r, hloop, hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                  refine .inl ⟨_, rfl, rfl, fun hr0 => ?_⟩
                  simp only at hr0
                  subst hr0
                  have hiter' : iter.iter.slice = s2 ∧ iter.count.val = 0 ∧ iter.iter.i = 0 := by
                    simp only [core.slice.Slice.iter] at hi4
                    cases Result.ok_injective hi4
                    simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
                      core.iter.traits.iterator.Iterator.enumerate.default] at hiter
                    cases Result.ok_injective hiter
                    exact ⟨rfl, rfl, rfl⟩
                  have hslen : s2.val.length < 2 ^ 32 := by rw [hs2v, hlen, hlenEq']; exact hnp
                  refine Uniform.hit hsh hn1 hlenEq' hlv hdep' (fun i hi => ?_)
                  have hi' : i < s2.val.length := by rw [hs2v, hlen, hlenEq']; exact hi
                  obtain ⟨-, bv, hbv, hcell⟩ := uniform_loop_ok hw hslen _ _ hloop rfl hiter'.1
                    (by rw [hiter'.2.1, hiter'.2.2]) i hi' (by rw [hiter'.2.2]; omega)
                  have hx : (argsVal args)[i]? = some (s2.val[i]'hi') := by
                    rw [← hs2v]; exact List.getElem?_eq_getElem hi'
                  obtain ⟨y, hy, hry⟩ := forall2_getElem? hfargs hx
                  rw [hy]
                  cases hry with
                  | bound hc => rw [hcell] at hc; cases hc; rw [hbv]
                  | _ => rename_i hc; rw [hcell] at hc; cases hc
          · rename_i hgt
            cases Result.ok_injective hs1
            refine .inr ⟨rfl, fun n us' hh hn => ?_⟩
            rw [hsh] at hh
            cases hh
            rw [← hlen, ← hs2v]
            simpa [Slice.len] using hgt
        · simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte] at hs1
          cases Result.ok_injective hs1
          refine .inr ⟨rfl, fun n us' hh hn => ?_⟩
          rw [hsh] at hh
          cases hh
          exact absurd hn hn1
      | _ =>
        dsimp only at hs1
        cases Result.ok_injective hs1
        refine .inr ⟨rfl, fun n us' hh _ => ?_⟩
        rw [hh] at hfh
        cases hfh with
        | const hc => rw [hcf] at hc; cases hc
    rcases hhead with ⟨q, rfl, hq2, hq1⟩ | ⟨rfl, hnh⟩
    · simp only at h
      cases Result.ok_injective h
      have hp := hq1 hres
      refine ⟨hp, ?_⟩
      rw [hq2]
      exact seenOK_close hnew hr hp
    obtain ⟨ne, hne, h⟩ := bind_eq_ok h
    have hce := arena_index_cell hw hne
    rw [cast_usize_val] at hce
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases ne with
    | App a b1 =>
      obtain ⟨ra, rb, rfl, hra, hrb⟩ : ∃ ra rb, raw = .app ra rb ∧
          RawTermDenotes (arenaCell t.scope.nodes) a ra ∧ RawTermDenotes (arenaCell t.scope.nodes) b1 rb := by
        cases hr with
        | app hc h1 h2 => rw [hce] at hc; cases hc; exact ⟨_, _, rfl, h1, h2⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      dsimp only at hs2
      obtain ⟨⟨r, seen3⟩, h1, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega))
      dsimp only at hs2
      obtain ⟨⟨r1, seen4⟩, h2, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r1 with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp))
      cases Result.ok_injective hs2
      cases Result.ok_injective h
      have hp := Uniform.app hnh ua ub
      exact ⟨hp, seenOK_close kb hr hp⟩
    | Lam a b1 =>
      obtain ⟨ra, rb, hraw, hra, hrb⟩ : ∃ ra rb, raw = .lam ra rb ∧
          RawTermDenotes (arenaCell t.scope.nodes) a ra ∧ RawTermDenotes (arenaCell t.scope.nodes) b1 rb := by
        cases hr with
        | lam hc h1 h2 => rw [hce] at hc; cases hc; exact ⟨_, _, rfl, h1, h2⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨r, seen3⟩, h1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega))
      dsimp only at h
      obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
      have hd1' := u32_add_one hd1
      obtain ⟨⟨r1, seen4⟩, h2, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp))
      cases Result.ok_injective h
      rw [hd1'] at ub
      have hp := Uniform.lam ua ub
      exact ⟨hp, seenOK_close kb hr hp⟩
    | Pi a b1 =>
      obtain ⟨ra, rb, hraw, hra, hrb⟩ : ∃ ra rb, raw = .pi ra rb ∧
          RawTermDenotes (arenaCell t.scope.nodes) a ra ∧ RawTermDenotes (arenaCell t.scope.nodes) b1 rb := by
        cases hr with
        | pi hc h1 h2 => rw [hce] at hc; cases hc; exact ⟨_, _, rfl, h1, h2⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨r, seen3⟩, h1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega))
      dsimp only at h
      obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
      have hd1' := u32_add_one hd1
      obtain ⟨⟨r1, seen4⟩, h2, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp))
      cases Result.ok_injective h
      rw [hd1'] at ub
      have hp := Uniform.pi ua ub
      exact ⟨hp, seenOK_close kb hr hp⟩
    | Bound x =>
      have hraw : raw = .bound x.val := by
        cases hr with
        | bound hc => rw [hce] at hc; cases hc; rfl
        | _ => rename_i hc; rw [hce] at hc; cases hc
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact ⟨Uniform.bound, seenOK_close hnew hr Uniform.bound⟩
    | Free x =>
      have hraw : raw = .free x := by
        cases hr with
        | free hc => rw [hce] at hc; cases hc; rfl
        | _ => rename_i hc; rw [hce] at hc; cases hc
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact ⟨Uniform.free, seenOK_close hnew hr Uniform.free⟩
    | «Sort» x =>
      have hraw : raw = .sort x := by
        cases hr with
        | sort hc => rw [hce] at hc; cases hc; rfl
        | _ => rename_i hc; rw [hce] at hc; cases hc
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact ⟨Uniform.sort, seenOK_close hnew hr Uniform.sort⟩
    | Const n us =>
      have hraw : raw = .const n (UniverseArgs.toList us) := by
        cases hr with
        | const hc => rw [hce] at hc; cases hc; rfl
        | _ => rename_i hc; rw [hce] at hc; cases hc
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      have hp : Uniform names.val levels.val np.val
          (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
          depth.val (.const n (UniverseArgs.toList us)) :=
        Uniform.const fun hn => by
          have := hnh n (UniverseArgs.toList us) (by simp [RawTerm.spine]) hn
          simp [RawTerm.spine] at this
      exact ⟨hp, seenOK_close hnew hr hp⟩
    | Let a b1 c =>
      obtain ⟨ra, rb, rc, rfl, hra, hrb, hrc⟩ : ∃ ra rb rc, raw = .letE ra rb rc ∧
          RawTermDenotes (arenaCell t.scope.nodes) a ra ∧ RawTermDenotes (arenaCell t.scope.nodes) b1 rb ∧
          RawTermDenotes (arenaCell t.scope.nodes) c rc := by
        cases hr with
        | letE hc h1 h2 h3 => rw [hce] at hc; cases hc; exact ⟨_, _, _, rfl, h1, h2, h3⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      dsimp only at hs2
      obtain ⟨⟨r, seen3⟩, h1, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega))
      dsimp only at hs2
      obtain ⟨⟨r1, seen4⟩, h2, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r1 with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp; omega))
      dsimp only at hs2
      obtain ⟨d1, hd1, hs2⟩ := bind_eq_ok hs2
      have hd1' := u32_add_one hd1
      obtain ⟨⟨r2, seen5⟩, h3, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r2 with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨uc, kc⟩ := ih _ _ _ _ h3 rfl rc _ hrc kb (stack_push hr hS (by simp))
      cases Result.ok_injective hs2
      cases Result.ok_injective h
      rw [hd1'] at uc
      have hp := Uniform.letE ua ub uc
      exact ⟨hp, seenOK_close kc hr hp⟩
    | Proj n2 i2 a =>
      obtain ⟨ra, rfl, hra⟩ : ∃ ra, raw = .proj n2 i2 ra ∧ RawTermDenotes (arenaCell t.scope.nodes) a ra := by
        cases hr with
        | proj hc h1 => rw [hce] at hc; cases hc; exact ⟨_, rfl, h1⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      dsimp only at hs2
      rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at hs2
      by_cases hn2 : n2 ∈ names.val
      · simp only [hn2, decide_true, ↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      · simp only [hn2, decide_false, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨⟨r, seen3⟩, h1, hs2⟩ := bind_eq_ok hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at hs2
        cases r with
        | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
        | Ok _ =>
        obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp))
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        have hp := Uniform.proj (i := i2) hn2 ua
        exact ⟨hp, seenOK_close ka hr hp⟩
    | Nat k =>
      have hraw : ∃ m, raw = .natLit m := by
        cases hr with
        | natLit hc => exact ⟨_, rfl⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      obtain ⟨m, rfl⟩ := hraw
      dsimp only at hs2
      obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        have hp := Uniform.natLit (d := depth.val) (k := m) (names := names.val) (levels := levels.val)
          (np := np.val) (strOK := inductive.literal_has_occ ev ctx
            (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false) hb1
        exact ⟨hp, seenOK_close hnew hr hp⟩
    | Str k =>
      have hraw : ∃ m, raw = .strLit m := by
        cases hr with
        | strLit hc => exact ⟨_, rfl⟩
        | _ => rename_i hc; rw [hce] at hc; cases hc
      obtain ⟨m, rfl⟩ := hraw
      dsimp only at hs2
      obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        have hp := Uniform.strLit (d := depth.val) (s := m) (names := names.val) (levels := levels.val)
          (np := np.val) (natOK := inductive.literal_has_occ ev ctx
            (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false) hb1
        exact ⟨hp, seenOK_close hnew hr hp⟩
  · rename_i hb
    cases Result.ok_injective h
    have hin := hbf (by simpa using hb)
    have hcert : Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
        depth.val raw := by
      rcases hseen _ hin with ⟨r, hr', hp⟩ | hS'
      · rw [RawTermDenotes.functional hr hr']; exact hp
      · exact absurd (hS _ hS' raw hr) (Nat.lt_irrefl _)
    refine ⟨hcert, fun q hq => ?_⟩
    rcases (hmem q).mp hq with rfl | hq
    · exact hseen _ hin
    · exact hseen q hq

private theorem check_ctor_params_loop_ok {ps names levels : Slice U32} {inp : parse.Input} {np : Usize}
    {unsafe_ : Bool} (hw : InMemoryArenaWF inp.t.scope.nodes) (hnp : np.val < 2 ^ 32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor)
      (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.check_ctor_params_loop ps names levels iter inp np unsafe_ seen = ok r → r = .Ok () →
      SeenOK (arenaCell inp.t.scope.nodes) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES) names
          = ok false)
        (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
          names = ok false)) seen [] →
      (∀ c ∈ iter.slice.val.drop iter.i, ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) c.d.ty raw) →
      ∀ c ∈ iter.slice.val.drop iter.i, c.d.unsafe_ = unsafe_ ∧ c.d.params.val = ps.val ∧ c.params = np ∧
        ∀ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) c.d.ty raw →
          Uniform names.val levels.val np.val
            (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
              names = ok false)
            (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
              names = ok false) 0 raw := by
  partial_induct inductive.check_ctor_params_loop
  intro loop ih iter seen r h hr hseen hdec c hc
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    rename_i hun
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    rename_i hbf
    split at h
    · unwind h
      all_goals (cases Result.ok_injective h; cases hr)
    rename_i hnpe
    obtain ⟨⟨r0, seen1⟩, hu, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r0 with
    | Err _ => cases Result.ok_injective h; cases hr
    | Ok _ =>
    have hparams : (iter.slice[iter.i]'hlt).d.params.val = ps.val := by
      have := (vec_ne_u32 hb).not.mp (by simpa using hbf)
      simpa using this
    have hfacts : ∀ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) (iter.slice[iter.i]'hlt).d.ty raw →
        Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
            names = ok false)
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
            names = ok false) 0 raw := fun raw hraw =>
      (uniform_sound hw hnp _ _ _ _ hu rfl raw [] hraw hseen (fun _ hk => by cases hk)).1
    have hseen1 := fun raw hraw =>
      (uniform_sound (ctx := synthetic.Context.LIVE) hw hnp _ _ _ _ hu rfl raw [] hraw hseen
        (fun _ hk => by cases hk)).2
    rw [hdrop] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have h1 : (iter.slice[iter.i]'hlt).d.unsafe_ = unsafe_ := by simpa using hun
      have h2 : (iter.slice[iter.i]'hlt).params = np :=
        UScalar.eq_of_val_eq (by simpa using hnpe)
      exact ⟨h1, hparams, h2, hfacts⟩
    · have hseen1' : SeenOK (arenaCell inp.t.scope.nodes) (Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
            names = ok false)
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
            names = ok false)) seen1 [] := by
        obtain ⟨raw0, hraw0⟩ := hdec _ (by rw [hdrop]; exact .head _)
        exact hseen1 raw0 hraw0
      exact ih _ _ _ h hr hseen1' (fun c' hc' => hdec c' (by rw [hdrop]; exact List.mem_cons_of_mem _ (by simpa using hc')))
        c (by simpa using hc)
  · rename_i hge
    have : iter.slice.val.length ≤ iter.i := by simpa [Slice.len] using hge
    simp [List.drop_eq_nil_of_le this] at hc

/-- `inductive::check_ctor_params` (`inductive.rs:760-780`): every constructor of an accepted block
has the block's safety, universe parameters and parameter count, and its written type is uniform in
the block's types. -/
theorem check_ctor_params_sound {inp : parse.Input} {ctors : Slice inductive.Ctor} {ps names levels : Slice U32}
    {np : Usize} {unsafe_ : Bool} (hw : InMemoryArenaWF inp.t.scope.nodes) (hnp : np.val < 2 ^ 32)
    (hdec : ∀ c ∈ ctors.val, ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) c.d.ty raw)
    (h : inductive.check_ctor_params inp ctors ps np names levels unsafe_ = ok (.Ok ())) :
    ∀ c ∈ ctors.val, c.d.unsafe_ = unsafe_ ∧ c.d.params.val = ps.val ∧ c.params = np ∧
      ∀ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) c.d.ty raw →
        Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
            names = ok false)
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
            names = ok false) 0 raw := by
  unfold inductive.check_ctor_params at h
  obtain ⟨seen, hs, h⟩ := bind_eq_ok h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
    unwind hs
    all_goals (cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty])
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  have hempty : SeenOK (arenaCell inp.t.scope.nodes) (Uniform names.val levels.val np.val
      (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES) names
        = ok false)
      (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
        names = ok false)) seen [] := fun k hk => absurd hk (hnone k)
  intro c hc
  exact check_ctor_params_loop_ok hw hnp _ _ _ h rfl hempty (by simpa using hdec) c (by simpa using hc)

#print axioms uniform_sound
#print axioms check_ctor_params_sound

end Layered.Check
