import Layered.Nbe.Physical.KeyEnvFrames
import Layered.Nbe.Physical.Contracts

/-!
# Batch A2 Part 2: `union_vars`, `exact_vars`, `complete_env`, `prune_sparse`, `sparse_key`, `fast_key_env`

Discharges `FastKeyEnvSpec W` unconditionally (zero `sorry`, zero new axioms) by proving:
- `union_vars_spec`: strictly sorted union with binder-depth shift `bound`,
- `exact_vars_spec`: DFS computation of exact bound-variable sets preserving `ExactVarsOK` and `Inv`,
- `complete_env_spec`: marks complete environment chains in `s.complete_envs`, preserving `Inv`,
- `sparse_frame_spec` & `prune_sparse_spec`: constructs chained sparse frames matching `σ.sparseWindow`,
- `sparse_key_spec`: handles `sparse_keys`, `short_bound ≤ 64`, complete fast-path, and `sparse_envs`,
- `fast_key_env_spec : FastKeyEnvSpec W`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Collection, Arithmetic, and `EqSpec`/`BorrowSpec` Helpers -/

private theorem vec_index_usize_eq_ke {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

private theorem slice_index_usize_eq_ke {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

private theorem vec_push_val_ke {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem usize_add_val_ke {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have h1 := UScalar.add_equiv a b
  rw [h] at h1; exact h1.2.1

private theorem usize_sub_val_ke {a b c : Usize} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have hs : UScalar.sub a b = ok c := h
  unfold UScalar.sub at hs
  split at hs
  · simp at hs
  · rename_i hge
    cases Result.ok_injective hs
    have hle : b.val ≤ a.val := by have : ¬ (a.val < b.val) := hge; omega
    have hlt := a.hBounds
    refine ⟨hle, ?_⟩
    change (a.val - b.val) % 2 ^ UScalarTy.Usize.numBits = a.val - b.val
    exact Nat.mod_eq_of_lt (by omega)

private theorem u32_add_val_ke {a b c : U32} (h : a + b = ok c) : c.val = a.val + b.val := by
  have h1 := UScalar.add_equiv a b
  rw [h] at h1; exact h1.2.1

private theorem u32_sub_val_ke {a b c : U32} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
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

private theorem u64_shiftLeft_one_val {i : U32} {p : U64}
    (h : (1#u64 <<< i : Result U64) = ok p) :
    i.val < 64 ∧ p.val = 2 ^ i.val := by
  change UScalar.shiftLeft 1#u64 i = ok p at h
  unfold UScalar.shiftLeft at h
  split at h
  · rename_i hi
    have hi64 : i.val < 64 := by simpa [UScalarTy.U64_numBits_eq] using hi
    cases Result.ok_injective h
    have hlt : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi64
    refine ⟨hi64, ?_⟩
    change (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  · simp at h

private theorem u32_and_not_63 (x : U32) :
    let b := x &&& ~~~63#u32
    b.val % 64 = 0 ∧ b.val ≤ x.val ∧ x.val < b.val + 64 := by
  intro b
  have hnot : (~~~63#u32).val = (2 ^ 26 - 1) <<< 6 := by
    have : (~~~63#u32) = 4294967232#u32 := by decide
    rw [this]; decide
  have hbit : ∀ k, (b.val).testBit k = if k < 6 then false else x.val.testBit k := by
    intro k
    change (x.val &&& (~~~63#u32).val).testBit k = _
    rw [Nat.testBit_and]
    by_cases hk : k < 6
    · have hf : (~~~63#u32).val.testBit k = false := by
        rw [hnot, Nat.testBit_shiftLeft]
        simp [Nat.not_le_of_lt hk]
      simp only [hk, ↓reduceIte, hf, Bool.and_false]
    · by_cases hk32 : k < 32
      · have ht : (~~~63#u32).val.testBit k = true := by
          have hge : 6 ≤ k := by omega
          have hlt26 : k - 6 < 26 := by omega
          have h67 : (2 ^ 26 - 1 : Nat).testBit (k - 6) = true := by
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt26
          rw [hnot, Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and, h67]
        simp only [hk, ↓reduceIte, ht, Bool.and_true]
      · have hxLt : x.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using x.hBounds
        have hx : x.val.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxLt
            (Nat.pow_le_pow_right (by omega) (show 32 ≤ k by omega)))
        simp only [hk, ↓reduceIte, hx, Bool.false_and]
  have hdiv : b.val = (x.val / 64) * 64 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [hbit k]
    by_cases hk : k < 6
    · simp only [hk, ↓reduceIte]
      have hmul : (x.val / 64) * 64 = (x.val / 64) <<< 6 := by rw [Nat.shiftLeft_eq]
      rw [hmul, Nat.testBit_shiftLeft]
      simp [Nat.not_le_of_lt hk]
    · simp only [hk, ↓reduceIte]
      have hmul : (x.val / 64) * 64 = (x.val / 64) <<< 6 := by rw [Nat.shiftLeft_eq]
      rw [hmul, Nat.testBit_shiftLeft]
      have hge : 6 ≤ k := by omega
      simp only [hge, decide_true, Bool.true_and]
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        show 6 + (k - 6) = k by omega]
  omega

private theorem option_expect_eq {α : Type} {o : Option α} {msg : Str} {x : α}
    (h : core.option.Option.expect o msg = ok x) : o = some x := by
  unfold core.option.Option.expect at h
  cases o with
  | none => simp at h
  | some a => cases Result.ok_injective h; rfl

private theorem slice_last_spec {α : Type} {s : Slice α} {x : α}
    (h : core.slice.Slice.last s = ok (some x)) :
    0 < s.val.length ∧ s.val[s.val.length - 1]? = some x := by
  unfold core.slice.Slice.last at h
  cases hval : s.val with
  | nil => simp [hval] at h
  | cons a tl =>
    have hlast : s.val.getLast? = some x := by
      rw [hval] at h
      simpa [hval] using Result.ok_injective h
    rw [List.getLast?_eq_getElem?, hval] at hlast
    exact ⟨by simp, hlast⟩

private theorem vec_clone_u32_val {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v') :
    v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, Aeneas.Std.WP.spec_ok] at hsp
  exact congrArg Slice.val hsp.symm

private theorem eq_spec_u32_ke : KernelModel.EqSpec core.cmp.EqU32 := fun k q => by
  by_cases h : k = q <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h]

private theorem borrow_spec_u32_ke :
    KernelModel.BorrowSpec (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 id :=
  ⟨fun _ => rfl, eq_spec_u32_ke⟩

private theorem eq_spec_pair_u32_v :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩
  change (do
    let b ← core.cmp.EqU32.partialEqInst.eq a1 b1
    if b = true then nbe.V.Insts.CoreCmpPartialEqV.eq a2 b2 else ok false) =
      ok (@decide ((a1, a2) = (b1, b2)) (Classical.propDecidable _))
  rw [eq_spec_u32_ke a1 b1, bind_ok]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
    simp [nbe.V.Insts.CoreCmpPartialEqV.eq, h1, h2]

private theorem vec_deref_val_ke {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem eq_spec_vec_pair_u32_v :
    KernelModel.EqSpec (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)) := by
  intro v1 v2
  dsimp only [alloc.vec.Vec.Insts.CoreCmpEq, core.cmp.PartialEqVec]
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  have hall : ∀ (xs ys : List (U32 × nbe.V)), xs.length = ys.length →
      List.allM (fun x => match x with
        | (x0, x1) => Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 nbe.V.Insts.CoreCmpPartialEqV x0 x1)
        (xs.zip ys) = ok (@decide (xs = ys) (Classical.propDecidable _)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen
      cases ys with
      | nil => simp [Pure.pure]
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro ys hlen
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have hpair : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32
            nbe.V.Insts.CoreCmpPartialEqV x y = ok (@decide (x = y) (Classical.propDecidable _)) :=
          eq_spec_pair_u32_v x y
        rw [hpair]
        by_cases hxy : x = y
        · subst hxy
          have hdt : (@decide (x = x) (Classical.propDecidable _)) = true :=
            @decide_eq_true (x = x) (Classical.propDecidable _) rfl
          rw [hdt, ih ys (by simpa using hlen)]
          simp only [List.cons.injEq, true_and]
          change Std.bind (ok true) _ = _
          rw [bind_ok]; simp only [↓reduceIte]; congr 1; simp
        · have hdf : (@decide (x = y) (Classical.propDecidable _)) = false :=
            @decide_eq_false (x = y) (Classical.propDecidable _) hxy
          rw [hdf]
          simp only [List.cons.injEq, hxy, false_and, decide_false]
          change Std.bind (ok false) _ = _
          rw [bind_ok]; rfl
  by_cases hlen : v1.length = v2.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)]
    have hlen' : v1.val.length = v2.val.length := by simpa [alloc.vec.Vec.length] using hlen
    rw [hall v1.val v2.val hlen']
    have hveq : (v1.val = v2.val) ↔ (v1 = v2) :=
      ⟨fun h => by cases v1; cases v2; congr 1; exact Slice.ext _ _ h,
       congrArg alloc.vec.Vec.val⟩
    congr 1; simp [hveq]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlen)]
    have hne : v1 ≠ v2 := fun h => hlen (congrArg alloc.vec.Vec.length h)
    simp [hne]

private theorem eq_spec_sparse_env_key :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32
      (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
        (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq))) := by
  intro ⟨s1, v1⟩ ⟨s2, v2⟩
  change (do
    let b ← core.cmp.EqU32.partialEqInst.eq s1 s2
    if b = true then (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
        (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)).partialEqInst.eq v1 v2
    else ok false) = ok (@decide ((s1, v1) = (s2, v2)) (Classical.propDecidable _))
  rw [eq_spec_u32_ke s1 s2, bind_ok]
  by_cases hs : s1 = s2
  · subst hs
    have ht : (@decide (s1 = s1) (Classical.propDecidable _)) = true :=
      @decide_eq_true (s1 = s1) (Classical.propDecidable _) rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht), eq_spec_vec_pair_u32_v v1 v2]
    congr 1; simp
  · simp [hs]

private theorem borrow_spec_sparse_env_key :
    KernelModel.BorrowSpec
      (core.borrow.Borrow.Blanket (U32 × alloc.vec.Vec (U32 × nbe.V)))
      (Pair.Insts.CoreCmpEq core.cmp.EqU32
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
          (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)))
      id :=
  ⟨fun _ => rfl, eq_spec_sparse_env_key⟩

private theorem pairwise_lt_get {α : Type} {f : α → Nat} {l : List α}
    (hp : l.Pairwise (fun a b => f a < f b)) {i j : Nat} (hij : i < j)
    (hi : i < l.length) (hj : j < l.length) :
    f (l[i]'hi) < f (l[j]'hj) :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

private theorem pairwise_append_singleton {α : Type} {r : α → α → Prop} {l : List α} {x : α}
    (hp : l.Pairwise r) (hall : ∀ y ∈ l, r y x) : (l ++ [x]).Pairwise r :=
  List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun y hy z hz => by
    rw [List.mem_singleton.mp hz]; exact hall y hy⟩

private theorem mem_iff_exists_getElem_ge {α : Type} {l : List α} {k : Nat} {x : α} :
    x ∈ l.drop k ↔ ∃ i, k ≤ i ∧ ∃ hi : i < l.length, l[i]'hi = x := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    have hk : k + j < l.length := by simp at hj; omega
    exact ⟨k + j, by omega, hk, by rw [List.getElem_drop]⟩
  · rintro ⟨i, hik, hi, rfl⟩
    have hj : i - k < (l.drop k).length := by simp; omega
    have heq : (l.drop k)[i - k]'hj = l[i]'hi := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]; exact List.getElem_mem hj

/-! ### 2. `union_vars_spec` -/

private theorem union_vars_loop0_spec {body : Slice U32} {vars merged : alloc.vec.Vec U32}
    {bound : U32} (hbody : body.val.Pairwise (fun a b => a.val < b.val)) :
    ∀ (j j' : Usize),
      j.val ≤ body.val.length →
      (∀ (k : Nat) (hk : k < body.val.length), k < j.val → (body.val[k]'hk).val < bound.val) →
      nbe.union_vars_loop0 body vars bound merged j = ok j' →
      j'.val ≤ body.val.length ∧
      (∀ (k : Nat) (hk : k < body.val.length), k < j'.val → (body.val[k]'hk).val < bound.val) ∧
      (∀ (k : Nat) (hk : k < body.val.length), j'.val ≤ k → bound.val ≤ (body.val[k]'hk).val) := by
  partial_induct nbe.union_vars_loop0
  intro rec ih j j' hjLe hlt h
  dsimp only at h
  by_cases hltLen : j < Slice.len body
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hltLen)] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨b0, hb0, hs⟩ := bind_eq_ok hs
    have hb0Get := slice_index_usize_eq_ke hb0
    have hjLt : j.val < body.val.length := hltLen
    have hb0Eq : body.val[j.val]'hjLt = b0 := by
      rw [List.getElem?_eq_getElem hjLt] at hb0Get; exact Option.some.inj hb0Get
    by_cases hltB : b0 < bound
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltB)] at hs
      obtain ⟨j1, hj1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      dsimp only at h
      have hj1Val : j1.val = j.val + 1 := usize_add_val_ke hj1
      apply ih j1 j' (by omega) _ h
      intro k hk hkj1
      by_cases hkJ : k < j.val
      · exact hlt k hk hkJ
      · have heq : k = j.val := by omega
        subst heq; rw [hb0Eq]; exact hltB
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltB)] at hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      refine ⟨hjLe, hlt, fun k hk hjk => ?_⟩
      have hb0Ge : bound.val ≤ b0.val := by have : ¬ (b0.val < bound.val) := hltB; omega
      by_cases heq : k = j.val
      · subst heq; rw [hb0Eq]; exact hb0Ge
      · have hltK := pairwise_lt_get hbody (by omega : j.val < k) hjLt hk
        rw [hb0Eq] at hltK; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hltLen)] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective hs
    cases Result.ok_injective h
    have hjEq : j.val = body.val.length := by
      have : ¬ (j.val < body.val.length) := hltLen; omega
    exact ⟨hjLe, hlt, fun k hk hjk => by omega⟩

private theorem union_vars_loop1_spec {body : Slice U32} {vars : alloc.vec.Vec U32} {bound : U32}
    (hvars : vars.val.Pairwise (fun a b => a.val < b.val))
    (hbody : body.val.Pairwise (fun a b => a.val < b.val)) :
    ∀ (merged out : alloc.vec.Vec U32) (i j : Usize),
      i.val ≤ vars.val.length →
      j.val ≤ body.val.length →
      (∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k → bound.val ≤ (body.val[k]'hk).val) →
      merged.val.Pairwise (fun a b => a.val < b.val) →
      (∀ m ∈ merged.val, ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k → m.val < (vars.val[k]'hk).val) →
      (∀ m ∈ merged.val, ∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k → m.val < (body.val[k]'hk).val - bound.val) →
      nbe.union_vars_loop1 body vars bound merged i j = ok out →
      out.val.Pairwise (fun a b => a.val < b.val) ∧
      ∀ x : Nat,
        (∃ u ∈ out.val, u.val = x) ↔
          (∃ u ∈ merged.val, u.val = x) ∨
          (∃ u ∈ vars.val.drop i.val, u.val = x) ∨
          (∃ u ∈ body.val.drop j.val, u.val = x + bound.val) := by
  partial_induct nbe.union_vars_loop1
  intro rec ih merged out i j hiLe hjLe hgeB hmp hmlV hmlB h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr v =>
    cases Result.ok_injective h
    have hiGe : ¬ (i < vars.len) := by
      by_contra hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hs
      cases Result.ok_injective hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hiGe)] at hs
    have hjGe : ¬ (j < Slice.len body) := by
      by_contra hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hs
      cases Result.ok_injective hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hjGe)] at hs
    cases Result.ok_injective hs
    have hiGeNat : ¬ (i.val < vars.val.length) := hiGe
    have hjGeNat : ¬ (j.val < body.val.length) := hjGe
    have hd1 : vars.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hd2 : body.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨hmp, fun x => by simp [hd1, hd2]⟩
  | inl _ =>
    have hsome : i.val < vars.val.length ∨ j.val < body.val.length := by
      by_cases h1 : i < vars.len
      · exact .inl h1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hs
        by_cases h2 : j < Slice.len body
        · exact .inr h2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hs; cases Result.ok_injective hs
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i3, j1, next⟩, hpick, h⟩ := bind_eq_ok h
    obtain ⟨merged1, hpush, hrec⟩ := bind_eq_ok h
    have hpushVal : merged1.val = merged.val ++ [next] := vec_push_val_ke hpush
    -- Two cases: `s1 = Sum.inl ()` (take from `vars[i]`) or `s1 = Sum.inr (i3, j1, next)` (take from `body[j] - bound`)
    cases s1 with
    | inl _ =>
      obtain ⟨next1, hnext1, hpick⟩ := bind_eq_ok hpick
      obtain ⟨i4, hi4, hpick⟩ := bind_eq_ok hpick
      obtain ⟨hi3Eq, hpick2⟩ := Prod.mk.inj (Result.ok_injective hpick)
      obtain ⟨hj1Eq, hnextEq'⟩ := Prod.mk.inj hpick2
      have hi4Val : i4.val = i.val + 1 := usize_add_val_ke hi4
      have hnextGet := vec_index_usize_eq_ke hnext1
      have hiLt : i.val < vars.val.length := (List.getElem?_eq_some_iff.mp hnextGet).1
      have hnextEq : vars.val[i.val]'hiLt = next1 := by
        rw [List.getElem?_eq_getElem hiLt] at hnextGet; exact Option.some.inj hnextGet
      -- Either `j = body.len` or `next1 < body[j] - bound`
      have hltB : ∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k →
          next1.val < (body.val[k]'hk).val - bound.val := by
        intro k hk hjk
        by_cases hjEnd : j = Slice.len body
        · have : j.val = body.val.length := congrArg UScalar.val hjEnd
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjEnd)] at hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ =>
            dsimp only at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            by_cases hI : i < vars.len
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hI)] at hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hs1
              · cases Result.ok_injective hs1
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hI)] at hs1; cases Result.ok_injective hs1
          | inr _ =>
            have hiLt' : i < vars.len := hiLt
            rw [ite_eq_left_of_eq_true _ _ (eq_true hiLt')] at hs2
            obtain ⟨vi, hvi, hs2⟩ := bind_eq_ok hs2
            obtain ⟨bj, hbj, hs2⟩ := bind_eq_ok hs2
            obtain ⟨diff, hdiff, hs2⟩ := bind_eq_ok hs2
            have hviEq : vi = next1 := by
              have h1 := vec_index_usize_eq_ke hvi
              rw [hnextGet] at h1; exact Option.some.inj h1.symm
            have hbjGet := slice_index_usize_eq_ke hbj
            have hjLt : j.val < body.val.length := (List.getElem?_eq_some_iff.mp hbjGet).1
            have hbjEq : body.val[j.val]'hjLt = bj := by
              rw [List.getElem?_eq_getElem hjLt] at hbjGet; exact Option.some.inj hbjGet
            have hdiffVal := (u32_sub_val_ke hdiff).2
            have hlt0 : vi.val < diff.val := by
              by_contra hge
              have hge' : ¬ (vi < diff) := hge
              rw [ite_eq_right_of_eq_false _ _ (eq_false hge')] at hs2
              cases Result.ok_injective hs2
            rw [hviEq, hdiffVal] at hlt0
            by_cases heq : k = j.val
            · subst heq; rw [hbjEq]; exact hlt0
            · have hkGt := pairwise_lt_get hbody (by omega : j.val < k) hjLt hk
              rw [hbjEq] at hkGt; omega
      have hpushVal1 : merged1.val = merged.val ++ [next1] := by rw [hpushVal, ← hnextEq']
      have hmp1 : merged1.val.Pairwise (fun a b => a.val < b.val) := by
        rw [hpushVal1]
        exact pairwise_append_singleton hmp (fun m hm => hnextEq ▸ hmlV m hm i.val hiLt (Nat.le_refl _))
      have hmlV1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < vars.val.length), i4.val ≤ k →
          m.val < (vars.val[k]'hk).val := by
        intro m hm k hk hik
        rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hmlV m hm k hk (by omega)
        · rw [← hnextEq]; exact pairwise_lt_get hvars (by omega : i.val < k) hiLt hk
      have hmlB1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k →
          m.val < (body.val[k]'hk).val - bound.val := by
        intro m hm k hk hjk
        rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hmlB m hm k hk hjk
        · exact hltB k hk hjk
      have hrecIn : rec merged1 i4 j = ok out := by rw [hi3Eq, hj1Eq]; exact hrec
      obtain ⟨houtP, houtMem⟩ := ih merged1 out i4 j (by omega) hjLe hgeB hmp1 hmlV1 hmlB1 hrecIn
      refine ⟨houtP, fun x => ?_⟩
      rw [houtMem x]
      have hdropV : vars.val.drop i.val = next1 :: vars.val.drop i4.val := by
        rw [hi4Val, ← hnextEq]; exact List.drop_eq_getElem_cons hiLt
      simp only [hpushVal1, hdropV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨u, hu | rfl, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, heq⟩)
        · exact .inl ⟨u, hu, rfl⟩
        · exact .inr (.inl ⟨u, .inl rfl, rfl⟩)
        · exact .inr (.inl ⟨u, .inr hu, rfl⟩)
        · exact .inr (.inr ⟨u, hu, heq⟩)
      · rintro (⟨u, hu, rfl⟩ | ⟨u, rfl | hu, rfl⟩ | ⟨u, hu, heq⟩)
        · exact .inl ⟨u, .inl hu, rfl⟩
        · exact .inl ⟨u, .inr rfl, rfl⟩
        · exact .inr (.inl ⟨u, hu, rfl⟩)
        · exact .inr (.inr ⟨u, hu, heq⟩)
    | inr t =>
      obtain ⟨ht1Eq, hpick2⟩ := Prod.mk.inj (Result.ok_injective hpick)
      obtain ⟨ht2Eq, ht3Eq⟩ := Prod.mk.inj hpick2
      have hjNe : j ≠ Slice.len body := by
        intro heq; rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hs1; cases Result.ok_injective hs1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe)] at hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr _ => cases Result.ok_injective hs1
      | inl _ =>
        obtain ⟨bj, hbj, hs1⟩ := bind_eq_ok hs1
        obtain ⟨nextB, hnextB, hs1⟩ := bind_eq_ok hs1
        obtain ⟨j1', hj1', hs1⟩ := bind_eq_ok hs1
        have hbjGet := slice_index_usize_eq_ke hbj
        have hjLt : j.val < body.val.length := (List.getElem?_eq_some_iff.mp hbjGet).1
        have hbjEq : body.val[j.val]'hjLt = bj := by
          rw [List.getElem?_eq_getElem hjLt] at hbjGet; exact Option.some.inj hbjGet
        obtain ⟨hgeBJ, hnextBVal⟩ := u32_sub_val_ke hnextB
        have hj1'Val : j1'.val = j.val + 1 := usize_add_val_ke hj1'
        -- Either `i < vars.len` (with `nextB ≤ vars[i]`) or `i = vars.len`.
        have hleV : ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k →
            nextB.val ≤ (vars.val[k]'hk).val := by
          intro k hk hik
          have hiLt : i.val < vars.val.length := by omega
          have hiLt' : i < vars.len := hiLt
          rw [ite_eq_left_of_eq_true _ _ (eq_true hiLt')] at hs2
          obtain ⟨vi, hvi, hs2⟩ := bind_eq_ok hs2
          obtain ⟨bj', hbj', hs2⟩ := bind_eq_ok hs2
          obtain ⟨diff, hdiff, hs2⟩ := bind_eq_ok hs2
          have hbj'Eq : bj' = bj := by
            have h1 := slice_index_usize_eq_ke hbj'
            rw [hbjGet] at h1; exact Option.some.inj h1.symm
          have hdiffEq : diff = nextB := by
            rw [hbj'Eq] at hdiff
            exact Result.ok_injective (hdiff.symm.trans hnextB)
          have hviGet := vec_index_usize_eq_ke hvi
          have hviEq : vars.val[i.val]'hiLt = vi := by
            rw [List.getElem?_eq_getElem hiLt] at hviGet; exact Option.some.inj hviGet
          have hge0 : nextB.val ≤ vi.val := by
            by_contra hlt0
            have hltD : vi < diff := by change vi.val < diff.val; rw [hdiffEq]; omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hltD)] at hs2
            cases Result.ok_injective hs2
          by_cases heq : k = i.val
          · subst heq; rw [hviEq]; exact hge0
          · have hkGt := pairwise_lt_get hvars (by omega : i.val < k) hiLt hk
            rw [hviEq] at hkGt; omega
        -- Check whether `i` advances by 1 (when `vars[i] = nextB`) or stays at `i`:
        have hstepI :
            (j1 = j1' ∧ next = nextB ∧
             ((i3 = i ∧ ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k → nextB.val < (vars.val[k]'hk).val) ∨
              (∃ hiLt : i.val < vars.val.length, i3.val = i.val + 1 ∧ (vars.val[i.val]'hiLt).val = nextB.val))) := by
          by_cases hiLt : i < alloc.vec.Vec.len vars
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hiLt)] at hs1
            obtain ⟨vi, hvi, hs1⟩ := bind_eq_ok hs1
            have hviGet := vec_index_usize_eq_ke hvi
            have hiLt' : i.val < vars.val.length := hiLt
            have hviEq : vars.val[i.val]'hiLt' = vi := by
              rw [List.getElem?_eq_getElem hiLt'] at hviGet; exact Option.some.inj hviGet
            by_cases hveq : vi = nextB
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hveq)] at hs1
              obtain ⟨i7, hi7, hs1⟩ := bind_eq_ok hs1
              obtain ⟨he1, h23⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
              obtain ⟨he2, he3⟩ := Prod.mk.inj h23
              refine ⟨ht2Eq.symm.trans he2.symm, ht3Eq.symm.trans he3.symm,
                .inr ⟨hiLt', by rw [← ht1Eq, ← he1]; exact usize_add_val_ke hi7, by rw [hviEq, hveq]⟩⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hveq)] at hs1
              obtain ⟨he1, h23⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
              obtain ⟨he2, he3⟩ := Prod.mk.inj h23
              refine ⟨ht2Eq.symm.trans he2.symm, ht3Eq.symm.trans he3.symm,
                .inl ⟨ht1Eq.symm.trans he1.symm, fun k hk hik => ?_⟩⟩
              have hle := hleV k hk hik
              have hneI : nextB.val ≠ (vars.val[i.val]'hiLt').val := fun h =>
                hveq (UScalar.eq_of_val_eq (by rw [← hviEq, h]))
              by_cases heq : k = i.val
              · subst heq; omega
              · have hkGt := pairwise_lt_get hvars (by omega : i.val < k) hiLt' hk
                have hleI := hleV i.val hiLt' (Nat.le_refl _)
                omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hiLt)] at hs1
            obtain ⟨he1, h23⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
            obtain ⟨he2, he3⟩ := Prod.mk.inj h23
            have : ¬ (i.val < vars.val.length) := hiLt
            exact ⟨ht2Eq.symm.trans he2.symm, ht3Eq.symm.trans he3.symm,
              .inl ⟨ht1Eq.symm.trans he1.symm, fun k hk hik => by omega⟩⟩
        obtain ⟨hj1Eq', hnextEq', hIcase⟩ := hstepI
        have hpushVal1 : merged1.val = merged.val ++ [nextB] := by rw [hpushVal, hnextEq']
        have hmp1 : merged1.val.Pairwise (fun a b => a.val < b.val) := by
          rw [hpushVal1]
          exact pairwise_append_singleton hmp (fun m hm => by
            have := hmlB m hm j.val hjLt (Nat.le_refl _)
            rw [hbjEq] at this; omega)
        have hmlB1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < body.val.length), j1'.val ≤ k →
            m.val < (body.val[k]'hk).val - bound.val := by
          intro m hm k hk hjk
          rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hmlB m hm k hk (by omega)
          · have hkGt := pairwise_lt_get hbody (by omega : j.val < k) hjLt hk
            rw [hbjEq] at hkGt; omega
        have hdropB : body.val.drop j.val = bj :: body.val.drop j1'.val := by
          rw [hj1'Val, ← hbjEq]; exact List.drop_eq_getElem_cons hjLt
        rcases hIcase with ⟨hi3Eq', hltV⟩ | ⟨hiLt, hi3Val, hviEq⟩
        · have hmlV1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k →
              m.val < (vars.val[k]'hk).val := by
            intro m hm k hk hik
            rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact hmlV m hm k hk hik
            · exact hltV k hk hik
          have hrecIn : rec merged1 i j1' = ok out := by rw [← hi3Eq', ← hj1Eq']; exact hrec
          obtain ⟨houtP, houtMem⟩ := ih merged1 out i j1' hiLe (by omega)
            (fun k hk hjk => hgeB k hk (by omega)) hmp1 hmlV1 hmlB1 hrecIn
          refine ⟨houtP, fun x => ?_⟩
          rw [houtMem x]
          simp only [hpushVal1, hdropB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨u, hu | rfl, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, heq⟩)
            · exact .inl ⟨u, hu, rfl⟩
            · exact .inr (.inr ⟨bj, .inl rfl, by omega⟩)
            · exact .inr (.inl ⟨u, hu, rfl⟩)
            · exact .inr (.inr ⟨u, .inr hu, heq⟩)
          · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, rfl | hu, heq⟩)
            · exact .inl ⟨u, .inl hu, rfl⟩
            · exact .inr (.inl ⟨u, hu, rfl⟩)
            · exact .inl ⟨nextB, .inr rfl, by omega⟩
            · exact .inr (.inr ⟨u, hu, heq⟩)
        · have hmlV1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < vars.val.length), i3.val ≤ k →
              m.val < (vars.val[k]'hk).val := by
            intro m hm k hk hik
            rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact hmlV m hm k hk (by omega)
            · rw [← hviEq]; exact pairwise_lt_get hvars (by omega : i.val < k) hiLt hk
          have hrecIn : rec merged1 i3 j1' = ok out := by rw [← hj1Eq']; exact hrec
          obtain ⟨houtP, houtMem⟩ := ih merged1 out i3 j1' (by omega) (by omega)
            (fun k hk hjk => hgeB k hk (by omega)) hmp1 hmlV1 hmlB1 hrecIn
          refine ⟨houtP, fun x => ?_⟩
          rw [houtMem x]
          have hdropV : vars.val.drop i.val = (vars.val[i.val]'hiLt) :: vars.val.drop i3.val := by
            rw [hi3Val]; exact List.drop_eq_getElem_cons hiLt
          simp only [hpushVal1, hdropV, hdropB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨u, hu | rfl, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, heq⟩)
            · exact .inl ⟨u, hu, rfl⟩
            · exact .inr (.inr ⟨bj, .inl rfl, by omega⟩)
            · exact .inr (.inl ⟨u, .inr hu, rfl⟩)
            · exact .inr (.inr ⟨u, .inr hu, heq⟩)
          · rintro (⟨u, hu, rfl⟩ | ⟨u, rfl | hu, rfl⟩ | ⟨u, rfl | hu, heq⟩)
            · exact .inl ⟨u, .inl hu, rfl⟩
            · exact .inl ⟨nextB, .inr rfl, hviEq.symm⟩
            · exact .inr (.inl ⟨u, hu, rfl⟩)
            · exact .inl ⟨nextB, .inr rfl, by omega⟩
            · exact .inr (.inr ⟨u, hu, heq⟩)

theorem union_vars_spec {vars merged : alloc.vec.Vec U32} {body : Slice U32} {bound : U32}
    (hvars : vars.val.Pairwise (fun a b => a.val < b.val))
    (hbody : body.val.Pairwise (fun a b => a.val < b.val))
    (h : nbe.union_vars vars body bound = ok merged) :
    merged.val.Pairwise (fun a b => a.val < b.val) ∧
    ∀ x : Nat,
      (∃ u ∈ merged.val, u.val = x) ↔
        (∃ u ∈ vars.val, u.val = x) ∨ (∃ u ∈ body.val, u.val = x + bound.val) := by
  unfold nbe.union_vars at h
  obtain ⟨cap, _, h⟩ := bind_eq_ok h
  obtain ⟨j, hj, h⟩ := bind_eq_ok h
  obtain ⟨hjLe, hltB, hgeB⟩ := union_vars_loop0_spec hbody 0#usize j (Nat.zero_le _)
    (fun _ _ hk => by simp at hk) hj
  have hwcEmpty : (alloc.vec.Vec.with_capacity U32 cap).val = [] := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨hp, hmem⟩ := union_vars_loop1_spec hvars hbody _ merged 0#usize j
    (Nat.zero_le _) hjLe hgeB (by rw [hwcEmpty]; exact .nil)
    (fun m hm => by rw [hwcEmpty] at hm; cases hm)
    (fun m hm => by rw [hwcEmpty] at hm; cases hm) h
  refine ⟨hp, fun x => ?_⟩
  rw [hmem x]
  simp only [hwcEmpty, List.not_mem_nil, false_and, exists_false, false_or,
    show (0#usize).val = 0 by rfl, List.drop_zero]
  constructor
  · rintro (h1 | ⟨u, hu, heq⟩)
    · exact .inl h1
    · exact .inr ⟨u, List.mem_of_mem_drop hu, heq⟩
  · rintro (h1 | ⟨u, hu, heq⟩)
    · exact .inl h1
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hjk : j.val ≤ k := by
        by_contra hlt
        have := hltB k hk (by omega)
        omega
      exact .inr ⟨body.val[k]'hk, mem_iff_exists_getElem_ge.mpr ⟨k, hjk, hk, rfl⟩, heq⟩

/-! ### 3. `exact_vars_spec` -/

private theorem exact_vars_loop0_loop0_spec
    {t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 e1 ret e2 ready e3 ready1 i5} :
    ∀ (bits : U64) (vars out : alloc.vec.Vec U32),
      nbe.Engine.exact_vars_loop0_loop0 t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3
        b2 a b3 i4 v4 o1 b4 e1 ret e2 ready e3 ready1 bits vars i5 = ok out →
      out.val.map UScalar.val = vars.val.map UScalar.val ++ maskIndices 64 bits.val := by
  partial_induct nbe.Engine.exact_vars_loop0_loop0
  intro rec ih bits vars out h
  dsimp only at h
  by_cases hb0 : bits = 0#u64
  · subst hb0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    cases Result.ok_injective h
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    simp [hemp]
  · have hmt : ((bits != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hb0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨tz, htz, h⟩ := bind_eq_ok h
    obtain ⟨vars1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
    obtain ⟨bits1, hbits1, h⟩ := bind_eq_ok h
    simp only [lift] at hbits1
    have hbits1Eq : bits1 = bits &&& b1' := (Result.ok_injective hbits1).symm
    subst hbits1Eq
    have htzVal := u64_trailing_zeros_val htz
    have hpushVal := vec_push_val_ke hpush
    have hpos : 0 < bits.val := by
      by_contra h0; exact hb0 (UScalar.eq_of_val_eq (by change bits.val = 0; omega))
    have hclear := maskIndices_clear (width := 64)
      (by simpa [UScalarTy.U64_numBits_eq] using bits.hBounds) hpos
    have hnextVal := u64_sub_one_and_val hb0 hb1' rfl
    have hrec := ih (bits &&& b1') vars1 out h
    rw [hrec, hpushVal, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, htzVal, hnextVal, ← hclear]

private theorem avoids_iff_bound {W e j i} (h : W.node e = some (.Bound j)) :
    ¬ Avoids W e i ↔ j.val = i := by
  constructor
  · intro hna; by_contra hne; exact hna (.bound h hne)
  · intro heq ha; cases ha <;> simp_all

private theorem avoids_iff_app {W e f a i} (h : W.node e = some (.App f a)) :
    ¬ Avoids W e i ↔ ¬ Avoids W f i ∨ ¬ Avoids W a i := by
  constructor
  · intro hna
    by_cases hf : Avoids W f i
    · by_cases ha : Avoids W a i
      · exact absurd (.app h hf ha) hna
      · exact .inr ha
    · exact .inl hf
  · rintro (hf | ha) he <;> cases he <;> simp_all

private theorem avoids_iff_lam {W e d b i} (h : W.node e = some (.Lam d b)) :
    ¬ Avoids W e i ↔ ¬ Avoids W d i ∨ ¬ Avoids W b (i + 1) := by
  constructor
  · intro hna
    by_cases hd : Avoids W d i
    · by_cases hb : Avoids W b (i + 1)
      · exact absurd (.lam h hd hb) hna
      · exact .inr hb
    · exact .inl hd
  · rintro (hd | hb) he <;> cases he <;> simp_all

private theorem avoids_iff_pi {W e d b i} (h : W.node e = some (.Pi d b)) :
    ¬ Avoids W e i ↔ ¬ Avoids W d i ∨ ¬ Avoids W b (i + 1) := by
  constructor
  · intro hna
    by_cases hd : Avoids W d i
    · by_cases hb : Avoids W b (i + 1)
      · exact absurd (.pi h hd hb) hna
      · exact .inr hb
    · exact .inl hd
  · rintro (hd | hb) he <;> cases he <;> simp_all

private theorem avoids_iff_let {W e ty v b i} (h : W.node e = some (.Let ty v b)) :
    ¬ Avoids W e i ↔ ¬ Avoids W ty i ∨ ¬ Avoids W v i ∨ ¬ Avoids W b (i + 1) := by
  constructor
  · intro hna
    by_cases ht : Avoids W ty i
    · by_cases hv : Avoids W v i
      · by_cases hb : Avoids W b (i + 1)
        · exact absurd (.letE h ht hv hb) hna
        · exact .inr (.inr hb)
      · exact .inr (.inl hv)
    · exact .inl ht
  · rintro (ht | hv | hb) he <;> cases he <;> simp_all

private theorem avoids_iff_proj {W e n f s i} (h : W.node e = some (.Proj n f s)) :
    ¬ Avoids W e i ↔ ¬ Avoids W s i := by
  constructor
  · intro hna hs; exact hna (.proj h hs)
  · intro hs he; cases he <;> simp_all

private theorem exact_vars_loop0_spec {W G Δ} {self : nbe.Engine} {e1 : U32}
    (hworld : WorldMatches W self) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (s s' : nbe.Store),
      Inv W G Δ { self with s } →
      nbe.Engine.exact_vars_loop0 self ret self.t self.env self.context s
        self.params self.locals self.local_binders self.local_infer self.local_eval
        self.local_values self.scope self.unsafe_ self.known self.string_expansion_supported
        self.eager self.d self.depth self.depth_limit self.budget self.admission
        self.in_whnf self.first_trial_env self.trial_evals self.probe self.aborted e1 = ok s' →
      EnginePost W G Δ { self with s } { self with s := s' } G ∧
      s'.envs = s.envs ∧ s'.vals = s.vals ∧ s'.frame_values = s.frame_values ∧
      s'.frame_ids = s.frame_ids ∧ s'.sparse_envs = s.sparse_envs ∧
      s'.sparse_keys = s.sparse_keys ∧ s'.complete_envs = s.complete_envs := by
  partial_induct nbe.Engine.exact_vars_loop0
  intro rec ih ret s s' hinv h
  dsimp only at h
  obtain ⟨⟨o2, ret1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none =>
    cases Result.ok_injective h
    exact ⟨EnginePost.refl hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    obtain ⟨e2, ready⟩ := p
    obtain ⟨b5, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inl todo =>
      exact ih todo s s' hinv h
    | inr t3 =>
      -- `b5` must be false so we entered the `else` branch and inserted `(e2, vars)` into `exact_vars`
      have hb5F : b5 = false := by
        cases b5
        · rfl
        · simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1
      subst hb5F
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨vw, hvw, hs1⟩ := bind_eq_ok hs1
      obtain ⟨bits, hbits, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr _ => cases Result.ok_injective hs1
      | inl p1 =>
        obtain ⟨todo, vars⟩ := p1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨i8, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, hm⟩, hins, hs1⟩ := bind_eq_ok hs1
        have ht3Eq := Sum.inr.inj (Result.ok_injective hs1)
        subst ht3Eq
        dsimp only at h
        -- Show `ExactVarsEntry W e2 vars` from `hs2`!
        have hvwEq : nbe.Engine.view { self with s } = ok vw := by
          have henEq : ({ self with
              t := self.t, env := self.env, context := self.context, s := s,
              params := self.params, locals := self.locals, local_binders := self.local_binders,
              local_infer := self.local_infer, local_eval := self.local_eval,
              local_values := self.local_values, scope := self.scope, unsafe_ := self.unsafe_,
              known := self.known, string_expansion_supported := self.string_expansion_supported,
              eager := self.eager, d := self.d, depth := self.depth,
              depth_limit := self.depth_limit, budget := self.budget, admission := self.admission,
              in_whnf := self.in_whnf, first_trial_env := self.first_trial_env,
              trial_evals := self.trial_evals, probe := self.probe, aborted := self.aborted } :
              nbe.Engine) = { self with s } := by
            cases self; rfl
          rwa [henEq] at hvw
        have hentry : ExactVarsEntry W e2 vars := by
          by_cases hmask : ((bits != scope_backend.ALL_VARIABLES) = true)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmask)] at hs2
            obtain ⟨vars0, hloop, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2))
            have hneAll : bits ≠ scope_backend.ALL_VARIABLES := bne_iff_ne.mp hmask
            unfold nbe.View.mask at hbits
            obtain ⟨m, hmMeta, hbitsM⟩ := bind_eq_ok hbits
            have hmeta := hinv.world.metaMask vw e2 m bits hvwEq hmMeta hbitsM hneAll
            have hmap := exact_vars_loop0_loop0_spec bits (alloc.vec.Vec.new U32) vars0 hloop
            have hnewEmpty : (alloc.vec.Vec.new U32).val = [] := rfl
            rw [hnewEmpty, List.map_nil, List.nil_append] at hmap
            refine ⟨?_, fun idx => ?_⟩
            · have hp := maskIndices_pairwise 64 bits.val
              rw [← hmap] at hp
              exact List.pairwise_map.mp hp
            · rw [← hmeta idx]
              constructor
              · rintro ⟨u, hu, rfl⟩
                have hmem : u.val ∈ maskIndices 64 bits.val := hmap ▸ List.mem_map_of_mem hu
                exact maskIndices_mem.mp hmem
              · intro ⟨h64, htb⟩
                have hmem : idx ∈ vars0.val.map UScalar.val :=
                  hmap.symm ▸ maskIndices_mem.mpr ⟨h64, htb⟩
                exact List.mem_map.mp hmem
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmask)] at hs2
            cases ready with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
            | true =>
              simp only [↓reduceIte] at hs2
              obtain ⟨nd, hnd, hs2⟩ := bind_eq_ok hs2
              obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨todo', vars'⟩, hs4, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2))
              have hWnode : W.node e2 = some nd := hinv.world.node vw e2 nd hvwEq hnd
              have hgetExact : ∀ (sub : U32) (o3 : Option (alloc.vec.Vec U32)) (vs : alloc.vec.Vec U32),
                  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
                    s.exact_vars sub = ok o3 →
                  core.option.Option.expect o3 (toStr "cached variable set") = ok vs →
                  ExactVarsEntry W sub vs := by
                intro sub o3 vs hget hexp
                have ho3 := option_expect_eq hexp
                rw [ho3] at hget
                obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem borrow_spec_u32_ke hget
                have hkEq : k0 = sub := hk0
                rw [hkEq] at hmem
                exact hinv.cache.keyEnv.exactVars sub vs hmem
              cases nd with
              | Bound j =>
                obtain ⟨vs0, hpush0, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                have hvs0 : vs0.val = [j] := by simpa [alloc.vec.Vec.new] using vec_push_val_ke hpush0
                refine ⟨by rw [hvs0]; exact List.pairwise_singleton _ _, fun idx => ?_⟩
                rw [hvs0, avoids_iff_bound hWnode]
                simp
              | App a1 b6 =>
                obtain ⟨o3, ho3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨a2, ha2, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o4, ho4, hs3⟩ := bind_eq_ok hs3
                obtain ⟨b7, hb7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs0, hcl0, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs1, hun, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o4 b7 ho4 hb7
                have hclVal := vec_clone_u32_val hcl0
                obtain ⟨huP, huM⟩ := union_vars_spec (body := b7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hbP) hun
                refine ⟨huP, fun idx => ?_⟩
                rw [huM idx, vec_deref_val_ke, avoids_iff_app hWnode, hclVal, haM idx]
                simpa using Iff.or Iff.rfl (hbM idx)
              | Lam a1 b6 =>
                cases Result.ok_injective hs3
                obtain ⟨o3, ho3, hs4⟩ := bind_eq_ok hs4
                obtain ⟨a2, ha2, hs4⟩ := bind_eq_ok hs4
                obtain ⟨o4, ho4, hs4⟩ := bind_eq_ok hs4
                obtain ⟨b7, hb7, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs1, hcl1, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs2, hun, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o4 b7 ho4 hb7
                have hclVal := vec_clone_u32_val hcl1
                obtain ⟨huP, huM⟩ := union_vars_spec (body := b7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hbP) hun
                refine ⟨huP, fun idx => ?_⟩
                rw [huM idx, vec_deref_val_ke, avoids_iff_lam hWnode, hclVal, haM idx]
                simpa using Iff.or Iff.rfl (hbM (idx + 1))
              | Pi a1 b6 =>
                cases Result.ok_injective hs3
                obtain ⟨o3, ho3, hs4⟩ := bind_eq_ok hs4
                obtain ⟨a2, ha2, hs4⟩ := bind_eq_ok hs4
                obtain ⟨o4, ho4, hs4⟩ := bind_eq_ok hs4
                obtain ⟨b7, hb7, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs1, hcl1, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs2, hun, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o4 b7 ho4 hb7
                have hclVal := vec_clone_u32_val hcl1
                obtain ⟨huP, huM⟩ := union_vars_spec (body := b7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hbP) hun
                refine ⟨huP, fun idx => ?_⟩
                rw [huM idx, vec_deref_val_ke, avoids_iff_pi hWnode, hclVal, haM idx]
                simpa using Iff.or Iff.rfl (hbM (idx + 1))
              | Let a1 v6 b6 =>
                obtain ⟨o3, ho3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨a2, ha2, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o4, ho4, hs3⟩ := bind_eq_ok hs3
                obtain ⟨v7, hv7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o5, ho5, hs3⟩ := bind_eq_ok hs3
                obtain ⟨b7, hb7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs0, hcl0, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs1, hun1, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs2, hun2, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hvP, hvM⟩ := hgetExact v6 o4 v7 ho4 hv7
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o5 b7 ho5 hb7
                have hclVal := vec_clone_u32_val hcl0
                obtain ⟨hu1P, hu1M⟩ := union_vars_spec (body := v7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hvP) hun1
                obtain ⟨hu2P, hu2M⟩ := union_vars_spec (body := b7.deref) hu1P
                  (by rw [vec_deref_val_ke]; exact hbP) hun2
                refine ⟨hu2P, fun idx => ?_⟩
                rw [hu2M idx, hu1M idx, vec_deref_val_ke, vec_deref_val_ke,
                  avoids_iff_let hWnode, hclVal, haM idx]
                have h1 := hvM idx
                have h2 := hbM (idx + 1)
                change (¬ Avoids W a1 idx ∨ (∃ u ∈ v7.val, u.val = idx + 0)) ∨
                  (∃ u ∈ b7.val, u.val = idx + 1) ↔ _
                simp [h1, h2, or_assoc]
              | Proj n f a1 =>
                obtain ⟨o3, ho3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨v6, hv6, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs0, hcl0, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 v6 ho3 hv6
                have hclVal := vec_clone_u32_val hcl0
                refine ⟨hclVal.symm ▸ haP, fun idx => ?_⟩
                rw [avoids_iff_proj hWnode, hclVal]; exact haM idx
              | Free _ =>
                cases Result.ok_injective hs3; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                exact ⟨by simp [alloc.vec.Vec.new], fun idx => by simp [alloc.vec.Vec.new, Avoids.free hWnode]⟩
              | «Sort» _ =>
                cases Result.ok_injective hs3; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                exact ⟨by simp [alloc.vec.Vec.new], fun idx => by simp [alloc.vec.Vec.new, Avoids.sort hWnode]⟩
              | Const _ _ =>
                cases Result.ok_injective hs3; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                exact ⟨by simp [alloc.vec.Vec.new], fun idx => by simp [alloc.vec.Vec.new, Avoids.const hWnode]⟩
              | Nat _ =>
                cases Result.ok_injective hs3; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                exact ⟨by simp [alloc.vec.Vec.new], fun idx => by simp [alloc.vec.Vec.new, Avoids.nat hWnode]⟩
              | Str _ =>
                cases Result.ok_injective hs3; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                exact ⟨by simp [alloc.vec.Vec.new], fun idx => by simp [alloc.vec.Vec.new, Avoids.str hWnode]⟩
        -- Build `Inv` for `sNew := { s with exact_vars := hm, sparse_bytes := i8 }`
        let sNew : nbe.Store := { s with exact_vars := hm, sparse_bytes := i8 }
        let en1 : nbe.Engine := { self with s := sNew }
        have hx1 : StoreExtends (EngineRd { self with s }) (EngineRd en1) :=
          StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hexact1 : ExactVarsOK W (EngineRd en1) := by
          intro ex vs hmem
          rcases hashmap_insert_entries_mem eq_spec_u32_ke hins ex vs hmem with ⟨rfl, rfl⟩ | hold
          · exact hentry
          · exact hinv.cache.keyEnv.exactVars ex vs hold
        have hkey1 : KeyEnvCacheOK W G (EngineRd en1) :=
          { exactVars := hexact1
            frameIds := fun f hf => by
              obtain ⟨node, σ0, vs, hnd, hrep0, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩ :=
                hinv.cache.keyEnv.frameIds f hf
              exact ⟨node, σ0, vs, hx1.envs _ _ hnd, hrep0.mono hx1, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩
            pruned := fun e0 nd p hget hp hne => by
              obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
                hinv.cache.keyEnv.pruned e0 nd p hget hp hne
              exact ⟨σ0, σ0', pnd, h1.mono hx1, h2.mono hx1, hx1.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
            sparseEnvs := fun s0 vs0 c0 hm => by
              obtain ⟨fo0, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm
              exact ⟨fo0, σ0, hx1.substOpt h1, h2.mono hx1, h3,
                fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx1, hc⟩,
                fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx1⟩, h6⟩
            sparseKeys := fun k v htab => by
              obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k v htab
              exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx1, h3.mono hx1, h4, h5, h6⟩
            sparseFrameParent := hinv.cache.keyEnv.sparseFrameParent }
        have hcl1 : StoreClearable sNew := by
          have h0 := hinv.clearable; cases h0; constructor <;> assumption
        have hc1 : CacheOK W G (EngineRd en1) :=
          hinv.cache.of_cache_only hx1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx1 (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
            hkey1
            (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx1, ho⟩)
            (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx1, hev⟩)
            (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
              ⟨e0, ex, σ0, a0, h0, he0.mono hx1, ha0.mono hx1, h1, h2, h3⟩)
            (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
              ⟨s0, ex, f0, a0, h0, hx1.subst hs0, ha0.mono hx1, h1, h2, h3⟩)
        have hinv1 : Inv W G Δ en1 :=
          { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
            levels := hinv.levels
            clearable := hcl1
            localEvalClearable := hinv.localEvalClearable
            cache := hc1
            valsRead := valsRead_same_vals hinv.valsRead hx1 rfl
            envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx1⟩,
              hinv.envsRead.2⟩
            envOrigin := fun e0 σ0 j v hr0 hc0 => by
              obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
              obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
              exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx1 hσOld)
            valsClass := hinv.valsClass
            closureOrigin := hinv.closureOrigin
            neuOrigin := hinv.neuOrigin
            localHead := localHead_mono hinv.localHead hx1 (.refl _ _) rfl
            frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
            localEval := localEval_mono hinv.localEval hx1 (.refl _ _) rfl
            trialEvals := trialEvals_mono hinv.trialEvals hx1 (.refl _ _) rfl
            spinesPos := hinv.spinesPos
            extra := hinv.extra.mono hx1 (.refl _ _) }
        have hp1 : EnginePost W G Δ { self with s } en1 G :=
          ⟨hinv1, hx1, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hp2, h2e, h2v, h2fv, h2fi, h2se, h2sk, h2ce⟩ := ih todo sNew s' hinv1 h
        exact ⟨hp1.trans hp2, h2e, h2v, h2fv, h2fi, h2se, h2sk, h2ce⟩

theorem exact_vars_spec {W G Δ} {en en' : nbe.Engine} {e : U32}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.exact_vars en e = ok en') :
    EnginePost W G Δ en en' G ∧
    en'.s.envs = en.s.envs ∧ en'.s.vals = en.s.vals ∧ en'.s.frame_values = en.s.frame_values ∧
    en'.s.frame_ids = en.s.frame_ids ∧ en'.s.sparse_envs = en.s.sparse_envs ∧
    en'.s.sparse_keys = en.s.sparse_keys ∧ en'.s.complete_envs = en.s.complete_envs := by
  unfold nbe.Engine.exact_vars at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨EnginePost.refl hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨s', hs', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact exact_vars_loop0_spec hinv.world _ en.s s' hinv hs'

/-! ### 4. `complete_env_spec` -/

private theorem complete_env_loop0_spec
    {t e c v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4} :
    ∀ (s : nbe.Store) (env1 : nbe.EnvId) (todo : alloc.vec.Vec nbe.EnvId)
      (res : Sum (nbe.Store × U32 × alloc.vec.Vec nbe.EnvId) (nbe.Failure × nbe.Store)),
      nbe.Engine.complete_env_loop0 t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3
        i4 v4 o1 b4 env1 todo = ok res →
      match res with
      | .inl (s1, _, _) => s1 = s
      | .inr (_, s1) => s1 = s := by
  partial_induct nbe.Engine.complete_env_loop0
  intro rec ih s env1 todo res h
  dsimp only at h
  obtain ⟨_, hlift, h⟩ := bind_eq_ok h
  cases Result.ok_injective hlift
  obtain ⟨o2, _, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inl todo1 =>
    cases Result.ok_injective h; rfl
  | inr s2 =>
    cases s2 with
    | inr p =>
      cases Result.ok_injective h
      -- Extract `p.2 = s` from `hs1`
      cases hnone : core.option.Option.is_none o2 with
      | false => rw [hnone] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1; cases Result.ok_injective hs1
      | true =>
        rw [hnone] at hs1; simp only [↓reduceIte, lift, bind_ok] at hs1
        obtain ⟨node, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨todo1, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr s3' =>
          have hs3Eq : s3' = .inr p := Sum.inr.inj (Result.ok_injective hs1)
          subst hs3Eq
          by_cases hl0 : node.len = 0#u32
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hl0)] at hs2'; cases Result.ok_injective hs2'
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hl0)] at hs2'
            obtain ⟨s3, hs3, hs2'⟩ := bind_eq_ok hs2'
            cases s3 with
            | inl _ => cases Result.ok_injective hs2'
            | inr s4 =>
              cases s4 with
              | inl _ => cases Result.ok_injective hs2'
              | inr p' =>
                have hpEq : p' = p := Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs2'))
                subst hpEq
                by_cases hfs : ((node.frame_start != nbe.NONE) = true)
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hfs)] at hs3
                  obtain ⟨b6, _, hs3⟩ := bind_eq_ok hs3
                  cases b6 with
                  | true => simp only [↓reduceIte] at hs3; cases Result.ok_injective hs3
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
                    obtain ⟨width, _, hs3⟩ := bind_eq_ok hs3
                    by_cases hw : width > 64#u32
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at hs3
                      obtain ⟨f, _, hs3⟩ := bind_eq_ok hs3
                      cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs3)); rfl
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at hs3
                      obtain ⟨mask, _, hs3⟩ := bind_eq_ok hs3
                      by_cases hpm : ((node.presence != mask) = true)
                      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpm)] at hs3
                        obtain ⟨f, _, hs3⟩ := bind_eq_ok hs3
                        cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs3)); rfl
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpm)] at hs3
                        cases Result.ok_injective hs3
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hfs)] at hs3
                  cases Result.ok_injective hs3
    | inl t3 =>
      -- Extract `t3.2.2.2.1 = s` (store is unchanged across recursion)
      cases hnone : core.option.Option.is_none o2 with
      | false => rw [hnone] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1; cases Result.ok_injective hs1
      | true =>
        rw [hnone] at hs1; simp only [↓reduceIte, lift, bind_ok] at hs1
        obtain ⟨node, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨todo1, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr s3' =>
          have hs3Eq : s3' = .inl t3 := Sum.inr.inj (Result.ok_injective hs1)
          subst hs3Eq
          by_cases hl0 : node.len = 0#u32
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hl0)] at hs2'; cases Result.ok_injective hs2'
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hl0)] at hs2'
            obtain ⟨s3, _, hs2'⟩ := bind_eq_ok hs2'
            cases s3 with
            | inr s4 => cases s4 <;> cases Result.ok_injective hs2'
            | inl env2 =>
              dsimp only at hs2'
              have ht3Eq := Sum.inl.inj (Sum.inr.inj (Result.ok_injective hs2'))
              subst ht3Eq
              dsimp only at h
              exact ih s env2 todo1 res h

private theorem complete_env_loop1_spec {W G Δ} {self : nbe.Engine} :
    ∀ (todo : alloc.vec.Vec nbe.EnvId) (s s' : nbe.Store),
      Inv W G Δ { self with s } →
      nbe.Engine.complete_env_loop1 todo s = ok s' →
      EnginePost W G Δ { self with s } { self with s := s' } G := by
  partial_induct nbe.Engine.complete_env_loop1
  intro rec ih todo s s' hinv h
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact EnginePost.refl hinv
  | some env1 =>
    obtain ⟨i, hlift, h⟩ := bind_eq_ok h
    cases Result.ok_injective hlift
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    have hclT := TableClearable.insert hinv.clearable.complete_envs ht'
    let s1 : nbe.Store := { s with complete_envs := t' }
    let en1 : nbe.Engine := { self with s := s1 }
    have hx1 : StoreExtends (EngineRd { self with s }) (EngineRd en1) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hcl1 : StoreClearable s1 := by
      have h0 := hinv.clearable; cases h0; constructor <;> assumption
    have hc1 : CacheOK W G (EngineRd en1) :=
      hinv.cache.of_cache_only hx1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx1 (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
        (hinv.cache.keyEnv.mono_same hx1 (.refl _ _) rfl rfl rfl rfl rfl)
        (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx1, ho⟩)
        (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx1, hev⟩)
        (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
          ⟨e0, ex, σ0, a0, h0, he0.mono hx1, ha0.mono hx1, h1, h2, h3⟩)
        (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
          ⟨s0, ex, f0, a0, h0, hx1.subst hs0, ha0.mono hx1, h1, h2, h3⟩)
    have hinv1 : Inv W G Δ en1 :=
      { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
        levels := hinv.levels
        clearable := hcl1
        localEvalClearable := hinv.localEvalClearable
        cache := hc1
        valsRead := valsRead_same_vals hinv.valsRead hx1 rfl
        envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx1⟩,
          hinv.envsRead.2⟩
        envOrigin := fun e0 σ0 j v hr0 hc0 => by
          obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
          obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
          exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx1 hσOld)
        valsClass := hinv.valsClass
        closureOrigin := hinv.closureOrigin
        neuOrigin := hinv.neuOrigin
        localHead := localHead_mono hinv.localHead hx1 (.refl _ _) rfl
        frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
        localEval := localEval_mono hinv.localEval hx1 (.refl _ _) rfl
        trialEvals := trialEvals_mono hinv.trialEvals hx1 (.refl _ _) rfl
        spinesPos := hinv.spinesPos
        extra := hinv.extra.mono hx1 (.refl _ _) }
    have hp1 : EnginePost W G Δ { self with s } en1 G :=
      ⟨hinv1, hx1, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hp1.trans (ih todo1 s1 s' hinv1 h)

theorem complete_env_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId}
    {r : core.result.Result Unit nbe.Failure}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.complete_env en env1 = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.complete_env at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok h
  have hloop0 := complete_env_loop0_spec en.s env1 (alloc.vec.Vec.new nbe.EnvId) res hres
  cases res with
  | inl t =>
    obtain ⟨s1, _, todo⟩ := t
    dsimp only at hloop0 h
    subst hloop0
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact complete_env_loop1_spec todo en.s s2 hinv hs2
  | inr p =>
    obtain ⟨f, s1⟩ := p
    dsimp only at hloop0 h
    subst hloop0
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact EnginePost.refl hinv

/-! ### 5. `sparse_frame_spec` and `prune_sparse_spec` -/

private theorem inv_push_frame_value {W G Δ} {en : nbe.Engine} {v : nbe.V}
    {fv1 : alloc.vec.Vec nbe.V}
    (hinv : Inv W G Δ en)
    (hpush : alloc.vec.Vec.push en.s.frame_values v = ok fv1) :
    let en1 : nbe.Engine := { en with s := { en.s with frame_values := fv1 } }
    EnginePost W G Δ en en1 G := by
  intro en1
  have hfvVal : fv1.val = en.s.frame_values.val ++ [v] := vec_push_val_ke hpush
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun _ _ h => h
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun j x hj => by
        have hlt := (List.getElem?_eq_some_iff.mp hj).1
        change fv1.val[j]? = some x
        rw [hfvVal, List.getElem?_append_left hlt]; exact hj
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_growth hx (.refl _ _) rfl
      (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
      (same_vals_dom hinv.cache hx (.refl _ _) rfl)
      (same_vals_red hinv.cache hx (.refl _ _) rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
      hinv.cache.envChain (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl)
      rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have hinv1 : Inv W G Δ en1 :=
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j u hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j u hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `nbe.Engine.sparse_frame` appends a non-dense sparse frame node representing `σNew`,
assigning it origin `oNew` when every cell of the new node has origin usable by `oNew`. -/
private theorem sparse_frame_spec {W G Δ} {en en' : nbe.Engine}
    {parent id' : nbe.EnvId} {len subst start : U32} {mask : U64}
    {σNew : CEnv} {oNew : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hstartNe : start ≠ nbe.NONE)
    (_hstartNotDense : isDenseFrameWord start = false)
    (hparentLen : len.val ≤ 64 → ∃ pn, (EngineRd en).envAt parent = some pn ∧ pn.len = 0#u32)
    (h : nbe.Engine.sparse_frame en parent len subst mask start = ok (id', en'))
    (hrepNew : EnvRep (EngineRd en') id' σNew)
    (horigNew : ∀ j v, EnvHasCell (EngineRd en') id' j v → UsableBy oNew (G.handles.val v)) :
    let G' := G.withEnv id' oNew
    EnginePost W G Δ en en' G' ∧
    G'.handles.env id' = oNew ∧
    en'.s.envs.val[id'.val]? = some
      { parent := parent, value := 0#u32, len := len, subst := subst,
        frame_start := start, base := id', presence := mask,
        pruned := nbe.ROOT, pruned_before := nbe.ROOT } := by
  intro G'
  unfold nbe.Engine.sparse_frame at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hi1Val, hi1Lt⟩ := nbe_id_spec hi1
  have hmax : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hnoneVal : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
  have hi1NeNone : i1 ≠ nbe.NONE := fun heq => by have := congrArg UScalar.val heq; omega
  have hi1Len : i1.val = en.s.envs.val.length := by simpa [alloc.vec.Vec.len] using hi1Val
  let newNode : nbe.EnvNode :=
    { parent := parent, value := 0#u32, len := len, subst := subst,
      frame_start := start, base := i1, presence := mask,
      pruned := nbe.ROOT, pruned_before := nbe.ROOT }
  have henvs1Val : envs1.val = en.s.envs.val ++ [newNode] := vec_push_val_ke henvs1
  let en1 : nbe.Engine := { en with s := { en.s with envs := envs1 } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun e0 x he0 => by
        simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
        obtain ⟨raw, hraw, rfl⟩ := he0
        have hlt := (List.getElem?_eq_some_iff.mp hraw).1
        exact ⟨raw, by change envs1.val[e0.val]? = _; rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun _ _ h => h
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hnewGet : en1.s.envs.val[i1.val]? = some newNode := by
    change envs1.val[i1.val]? = some newNode
    rw [henvs1Val, hi1Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hfresh : (EngineRd en).envAt i1 = none := by
    simp only [Rd.envAt, Option.map_eq_none_iff]
    exact List.getElem?_eq_none (by omega)
  have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hfresh
  have hGi1 : G'.handles.env i1 = oNew := by simp [G', Ghost.withEnv]
  have hprunedNew : ∀ (e0 : nbe.EnvId) (raw : nbe.EnvNode), en1.s.envs.val[e0.val]? = some raw →
      en.s.envs.val[e0.val]? = some raw ∨ (raw.pruned = nbe.ROOT ∧ raw.pruned_before = nbe.ROOT) := by
    intro e0 raw hraw
    change envs1.val[e0.val]? = some raw at hraw
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_singleton] at hlenR
      have h0 : e0.val - en.s.envs.val.length = 0 := by omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw; exact .inr ⟨rfl, rfl⟩
  have hch1 : EnvChainOK (EngineRd en1) := by
    intro e0 nd he0 hfs hlen0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    change envs1.val[e0.val]? = some raw at hraw
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      have hrawAt : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
      obtain ⟨bn, hbn, h1, h2, hpar⟩ := hinv.cache.envChain e0 _ hrawAt hfs hlen0
      refine ⟨bn, hx.envs _ _ hbn, h1, h2, ?_⟩
      rcases hpar with ⟨h3, h4⟩ | ⟨pn, hpn, h3, h4, h5, h6⟩
      · exact .inl ⟨h3, h4⟩
      · exact .inr ⟨pn, hx.envs _ _ hpn, h3, h4, h5, h6⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_singleton] at hlenR
      have h0 : e0.val - en.s.envs.val.length = 0 := by omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      exact absurd hfs hstartNe
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hkey1 : KeyEnvCacheOK W G' (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f0 hf0 => by
        obtain ⟨nd0, σ0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinv.cache.keyEnv.frameIds f0 hf0
        have hmapEq : vs.map G'.handles.val = vs.map G.handles.val := rfl
        refine ⟨nd0, σ0, vs, hx.envs _ _ h1, h2.mono hx, h3, h4, h5, h6, h7, h8, ?_⟩
        rw [hmapEq, hg.envOrigin h2]; exact h9
      pruned := fun e0 nd p hget hp hne => by
        rcases hprunedNew e0 nd hget with hold | ⟨hp0, hpb0⟩
        · obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
            hinv.cache.keyEnv.pruned e0 nd p hold hp hne
          exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
            by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩
        · rcases hp with rfl | rfl
          · exact absurd hp0 hne
          · exact absurd hpb0 hne
      sparseEnvs := fun s0 vs0 c0 hm0 => by
        obtain ⟨fo, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm0
        have hmapEq : vs0.val.map (fun p => G'.handles.val p.2) =
            vs0.val.map (fun p => G.handles.val p.2) := rfl
        exact ⟨fo, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩,
          by rw [hmapEq, hg.envOrigin h2]; exact h6⟩
      sparseKeys := fun k0 e0 htab0 => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k0 e0 htab0
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5,
          by rw [hg.envOrigin h2, hg.envOrigin h3]; exact h6⟩
      sparseFrameParent := fun e0 nd hnd hfs hnotDense hle64 => by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd
        obtain ⟨raw, hraw, rfl⟩ := hnd
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw
          obtain ⟨pn, hpn, hlen0⟩ := hinv.cache.keyEnv.sparseFrameParent e0 _
            (by simp [Rd.envAt, hraw]) hfs hnotDense hle64
          exact ⟨pn, hx.envs _ _ hpn, hlen0⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlenR
          have h0 : e0.val - en.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw
          obtain ⟨pn, hpn, hlen0⟩ := hparentLen hle64
          exact ⟨pn, hx.envs _ _ hpn, hlen0⟩ }
  have hc1 : CacheOK W G' (EngineRd en1) :=
    hinv.cache.of_growth hx hg rfl
      (same_vals_whnf hinv.cache hx hg rfl)
      (same_vals_dom hinv.cache hx hg rfl)
      (same_vals_red hinv.cache hx hg rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono hg (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx hg (fun _ h => h)⟩
      hch1 (hinv.cache.substRoots_mono hx hg rfl) rfl hkey1 rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have henvsRead1 : EnvsReadOK (EngineRd en1) := by
    refine ⟨fun e0 nd he0 => ?_, ?_⟩
    · simp only [Rd.envAt, Option.map_eq_some_iff] at he0
      obtain ⟨raw, hraw, rfl⟩ := he0
      change envs1.val[e0.val]? = some raw at hraw
      rw [henvs1Val] at hraw
      by_cases hlt : e0.val < en.s.envs.val.length
      · rw [List.getElem?_append_left hlt] at hraw
        have hrawAt : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
        obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 _ hrawAt
        exact ⟨σ0, hσ0.mono hx⟩
      · have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_append, List.length_singleton] at hlenR
        have heq : e0 = i1 := UScalar.eq_of_val_eq (by omega)
        subst heq; exact ⟨σNew, hrepNew⟩
    · change envs1.val[nbe.NONE.val]? = none
      rw [henvs1Val]
      have hge : en.s.envs.val.length ≤ nbe.NONE.val :=
        List.getElem?_eq_none_iff.mp hinv.envsRead.2
      have hltNone : en.s.envs.val.length < nbe.NONE.val := by
        have : i1.val ≠ nbe.NONE.val := fun h => hi1NeNone (UScalar.eq_of_val_eq h)
        omega
      exact List.getElem?_eq_none (by simp; omega)
  have henvOrigin1 : EnvOriginOK G' (EngineRd en1) := by
    intro e0 σ0 j v hrep0 hcell0
    obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
    by_cases heq : e0 = i1
    · subst heq
      rw [hGi1]
      exact horigNew j v hcell0
    · have hndOld : (EngineRd en).envAt e0 = some nd0 := by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd0 ⊢
        obtain ⟨raw, hraw, rfl⟩ := hnd0
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact ⟨raw, hraw, rfl⟩
        · have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_append, List.length_singleton] at hlenR
          exact absurd (UScalar.eq_of_val_eq (by omega)) heq
      obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hndOld
      have hcellOld := hcell0.back_of_envRep hx hσOld
      rw [hg.envOrigin hσOld]
      exact hinv.envOrigin e0 σOld j v hσOld hcellOld
  have hinv1 : Inv W G' Δ en1 :=
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := henvsRead1
      envOrigin := henvOrigin1
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead hg rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx hg rfl
      localHead := localHead_mono hinv.localHead hx hg rfl
      frame := frame_mono hinv.frame hg rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx hg rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx hg rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx hg }
  exact ⟨⟨hinv1, hx, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hGi1, hnewGet⟩

private theorem prune_sparse_loop0_loop0_spec {values : Slice (U32 × nbe.V)}
    {i len subst parent «end» base i1 v s e1 c}
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    ∀ (en en' : nbe.Engine) (first first' : Usize) (hflt : first.val < values.val.length),
      base.val ≤ (values.val[first.val]'hflt).1.val →
      nbe.Engine.prune_sparse_loop0_loop0 values en i len subst parent «end» base first i1 v s e1 c =
        ok (en', first') →
      en' = en ∧ first'.val ≤ first.val ∧
      (∀ (k : Nat) (hk : k < values.val.length), first'.val ≤ k → base.val ≤ (values.val[k]'hk).1.val) ∧
      (∀ (k : Nat) (hk : k < values.val.length), k < first'.val → (values.val[k]'hk).1.val < base.val) := by
  partial_induct nbe.Engine.prune_sparse_loop0_loop0
  intro rec ih en en' first first' hflt hge h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inl _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, Nat.le_refl _, fun k hk hfk => ?_, fun k hk hkf => ?_⟩
    · by_cases heq : k = first.val
      · subst heq; exact hge
      · have := pairwise_lt_get hsorted (by omega : first.val < k) hflt hk; omega
    · by_cases hpos : first > 0#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)] at hs1
        obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨i3, _⟩, hi3, hs1⟩ := bind_eq_ok hs1
        have hi2Val : i2.val = first.val - 1 := (usize_sub_val_ke hi2).2
        have hi3Get := slice_index_usize_eq_ke hi3
        have hlt1 : first.val - 1 < values.val.length := by omega
        have hi3Eq : (values.val[first.val - 1]'hlt1).1 = i3 := by
          rw [hi2Val, List.getElem?_eq_getElem hlt1] at hi3Get
          exact congrArg Prod.fst (Option.some.inj hi3Get)
        have hltB : i3.val < base.val := by
          by_contra hlt3
          have hge3 : i3 ≥ base := Nat.le_of_not_lt hlt3
          change (if i3 ≥ base then _ else _) = _ at hs1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hge3)] at hs1; cases Result.ok_injective hs1
        by_cases heq : k = first.val - 1
        · subst heq; rw [hi3Eq]; exact hltB
        · have := pairwise_lt_get hsorted (by omega : k < first.val - 1) hk hlt1
          rw [hi3Eq] at this; omega
      · have : ¬ (0 < first.val) := hpos; omega
  | inr t =>
    by_cases hpos : first > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)] at hs1
      obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨i3, _⟩, hi3, hs1⟩ := bind_eq_ok hs1
      have hi2Val : i2.val = first.val - 1 := (usize_sub_val_ke hi2).2
      have hi3Get := slice_index_usize_eq_ke hi3
      have hlt1 : first.val - 1 < values.val.length := by omega
      have hi3Eq : (values.val[first.val - 1]'hlt1).1 = i3 := by
        rw [hi2Val, List.getElem?_eq_getElem hlt1] at hi3Get
        exact congrArg Prod.fst (Option.some.inj hi3Get)
      change (if i3 ≥ base then _ else _) = _ at hs1
      by_cases hge3 : i3 >= base
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge3)] at hs1
        cases Sum.inr.inj (Result.ok_injective hs1)
        dsimp only at h
        have hrec := ih en en' i2 first' (by omega) (by
          have : (values.val[i2.val]'(by omega)).1 = i3 := by
            rw [List.getElem?_eq_getElem (by omega)] at hi3Get
            exact congrArg Prod.fst (Option.some.inj hi3Get)
          rw [this]; exact hge3) h
        exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge3)] at hs1; cases Result.ok_injective hs1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hs1; cases Result.ok_injective hs1

private theorem prune_sparse_loop0_loop1_spec {W G Δ} {values : Slice (U32 × nbe.V)}
    {«end» : Usize} {base : U32}
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hendLe : «end».val ≤ values.val.length) :
    ∀ (en en' : nbe.Engine) (mask mask' : U64) (i : Usize),
      Inv W G Δ en →
      i.val ≤ «end».val →
      (∀ (k : Nat) (hk : k < «end».val), i.val ≤ k →
        base.val ≤ (values.val[k]'(by omega)).1.val ∧ (values.val[k]'(by omega)).1.val < base.val + 64) →
      (∀ b, mask.val.testBit b = true → ∀ (k : Nat) (hk : k < «end».val), i.val ≤ k →
        b < (values.val[k]'(by omega)).1.val - base.val) →
      nbe.Engine.prune_sparse_loop0_loop1 values en «end» base mask i = ok (en', mask') →
      EnginePost W G Δ en en' G ∧
      en'.s.frame_values.val = en.s.frame_values.val ++ ((values.val.drop i.val).take («end».val - i.val)).map Prod.snd ∧
      (∀ b, mask'.val.testBit b = true ↔
        mask.val.testBit b = true ∨
        ∃ k, i.val ≤ k ∧ ∃ hk : k < «end».val, (values.val[k]'(by omega)).1.val - base.val = b) := by
  partial_induct nbe.Engine.prune_sparse_loop0_loop1
  intro rec ih en en' mask mask' i hinv hiLe hrange hmaskLt h
  dsimp only at h
  by_cases hlt : i < «end»
  · have hltNat : i.val < «end».val := hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨⟨i1, v⟩, hv, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨mask1, hmask1, h⟩ := bind_eq_ok h
    simp only [lift] at hmask1
    have hmask1Eq : mask1 = mask ||| i3 := (Result.ok_injective hmask1).symm
    subst hmask1Eq
    obtain ⟨fv1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hvGet := slice_index_usize_eq_ke hv
    have hiLtV : i.val < values.val.length := by omega
    have hvEq : values.val[i.val]'hiLtV = (i1, v) := by
      rw [List.getElem?_eq_getElem hiLtV] at hvGet; exact Option.some.inj hvGet
    obtain ⟨_, hi2Val⟩ := u32_sub_val_ke hi2
    obtain ⟨hi2_64, hi3Val⟩ := u64_shiftLeft_one_val hi3
    have hi4Val : i4.val = i.val + 1 := usize_add_val_ke hi4
    have hpushVal := vec_push_val_ke hpush
    have hp1 := inv_push_frame_value hinv hpush
    have hmask1Bit : ∀ b, (mask ||| i3).val.testBit b = true ↔ mask.val.testBit b = true ∨ b = i2.val := by
      intro b
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hi3Val, Nat.testBit_two_pow,
        decide_eq_true_eq, @eq_comm _ i2.val b]
    have hmaskLt1 : ∀ b, (mask ||| i3).val.testBit b = true →
        ∀ (k : Nat) (hk : k < «end».val), i4.val ≤ k → b < (values.val[k]'(by omega)).1.val - base.val := by
      intro b hb k hk hik
      rcases (hmask1Bit b).mp hb with h1 | rfl
      · exact hmaskLt b h1 k hk (by omega)
      · have hkGt := pairwise_lt_get hsorted (by omega : i.val < k) hiLtV (by omega)
        rw [hvEq] at hkGt; dsimp only at hkGt
        have hr0 := hrange i.val hltNat (Nat.le_refl _)
        rw [hvEq] at hr0; dsimp only at hr0
        omega
    obtain ⟨hp2, hfv2, hmask2⟩ := ih { en with s := { en.s with frame_values := fv1 } } en'
      (mask ||| i3) mask' i4 hp1.inv (by omega)
      (fun k hk hik => hrange k hk (by omega)) hmaskLt1 h
    refine ⟨hp1.trans hp2, ?_, fun b => ?_⟩
    · have hslice : ((values.val.drop i.val).take («end».val - i.val)) =
          (i1, v) :: (values.val.drop i4.val).take («end».val - i4.val) := by
        rw [List.drop_eq_getElem_cons hiLtV, hvEq, show «end».val - i.val = («end».val - i4.val) + 1 by omega,
          List.take_succ_cons, ← hi4Val]
      rw [hfv2, hpushVal, hslice, List.map_cons, List.append_assoc, List.singleton_append]
    · rw [hmask2 b, hmask1Bit b]
      constructor
      · rintro ((hm | rfl) | ⟨k, hik, hk, hkb⟩)
        · exact .inl hm
        · exact .inr ⟨i.val, Nat.le_refl _, hltNat, by rw [hvEq]; exact hi2Val.symm⟩
        · exact .inr ⟨k, by omega, hk, hkb⟩
      · rintro (hm | ⟨k, hik, hk, hkb⟩)
        · exact .inl (.inl hm)
        · by_cases heq : k = i.val
          · subst heq
            have h1 : (values.val[i.val]'(by omega)).1 = i1 := congrArg Prod.fst hvEq
            rw [h1] at hkb
            exact .inl (.inr (by omega))
          · exact .inr ⟨k, by omega, hk, hkb⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have heq : «end».val - i.val = 0 := by have : ¬ (i.val < «end».val) := hlt; omega
    refine ⟨EnginePost.refl hinv, by simp [heq], fun b => ?_⟩
    constructor
    · exact .inl
    · rintro (hm | ⟨k, hik, hk, _⟩)
      · exact hm
      · omega

private theorem nat_lt_two_pow_of_testBit_false {x n : Nat}
    (h : ∀ b, n ≤ b → x.testBit b = false) : x < 2 ^ n := by
  have hmod : x % 2 ^ n = x := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, h k (by omega)]
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

private theorem prune_sparse_loop0_spec {W G0 Δ} {en0 : nbe.Engine} {env1 : nbe.EnvId} {σ : CEnv}
    {values : Slice (U32 × nbe.V)} {len subst : U32} {sStr eEnv cCtx}
    (hrep0 : EnvRep (EngineRd en0) env1 σ)
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hcells : ∀ p ∈ values.val, EnvHasCell (EngineRd en0) env1 p.1.val p.2)
    (hsub0 : (EngineRd en0).SubstOptReads subst σ.substOpt)
    (hlastLen : ∀ p ∈ values.val, p.1.val < len.val)
    (hlenLast : ∀ hne : 0 < values.val.length,
      len.val = (values.val[values.val.length - 1]'(by omega)).1.val + 1)
    (hallowV : ∀ p ∈ values.val, (G0.handles.val p.2).Allows Δ) :
    let oNew := LocalOrigin.joinList (values.val.map (fun p => G0.handles.val p.2))
    ∀ (G : Ghost) (en en' : nbe.Engine) (parent parent' : nbe.EnvId) («end» : Usize) (base base' : U32),
      Inv W G Δ en →
      StoreExtends (EngineRd en0) (EngineRd en) →
      GhostExtends G0 G (EngineRd en0) →
      «end».val ≤ values.val.length →
      base.val ≤ len.val →
      («end».val = values.val.length → ∃ pn, (EngineRd en).envAt parent = some pn ∧ pn.len = 0#u32) →
      («end».val < values.val.length →
        base.val % 64 = 0 ∧ base.val < len.val ∧
        EnvRep (EngineRd en) parent (σ.sparseWindow (values.val.map (·.1.val)) base.val (len.val - base.val)) ∧
        (∀ j v, EnvHasCell (EngineRd en) parent j v → ∃ p ∈ values.val, p.2 = v) ∧
        G.handles.env parent = oNew) →
      (∀ (k : Nat) (hk : k < values.val.length), k < «end».val → (values.val[k]'hk).1.val < base.val) →
      (∀ (k : Nat) (hk : k < values.val.length), «end».val ≤ k → base.val ≤ (values.val[k]'hk).1.val) →
      nbe.Engine.prune_sparse_loop0 values en env1 len subst parent «end» base sStr eEnv cCtx =
        ok (en', parent', base') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        («end».val > 0 ∨ «end».val < values.val.length →
          base'.val % 64 = 0 ∧ base'.val < len.val ∧
          (∀ p ∈ values.val, base'.val ≤ p.1.val) ∧
          EnvRep (EngineRd en') parent' (σ.sparseWindow (values.val.map (·.1.val)) base'.val (len.val - base'.val)) ∧
          (∀ j v, EnvHasCell (EngineRd en') parent' j v → ∃ p ∈ values.val, p.2 = v) ∧
          G'.handles.env parent' = oNew) := by
  intro oNew
  partial_induct nbe.Engine.prune_sparse_loop0
  intro rec ih G en en' parent parent' «end» base base' hinv hx0 hg0 hendLe hbaseLe hparRoot hparInv hltB hgeB h
  dsimp only at h
  by_cases hpos : «end» > 0#usize
  · have hposNat : 0 < «end».val := hpos
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, v⟩, hv, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    simp only [lift] at hi3
    have hi3Eq : i3 = ~~~63#u32 := (Result.ok_injective hi3).symm
    subst hi3Eq
    obtain ⟨base1, hbase1, h⟩ := bind_eq_ok h
    simp only [lift] at hbase1
    have hbase1Eq : base1 = i2 &&& ~~~63#u32 := (Result.ok_injective hbase1).symm
    subst hbase1Eq
    obtain ⟨⟨e1, first⟩, hloop0, h⟩ := bind_eq_ok h
    obtain ⟨start, hstart, h⟩ := bind_eq_ok h
    obtain ⟨⟨e2, mask⟩, hloop1, h⟩ := bind_eq_ok h
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    obtain ⟨⟨parent1, self1⟩, hsf, h⟩ := bind_eq_ok h
    have hi1Val : i1.val = «end».val - 1 := (usize_sub_val_ke hi1).2
    have hi1Lt : i1.val < values.val.length := by omega
    have hvGet := slice_index_usize_eq_ke hv
    have hvEq : values.val[i1.val]'hi1Lt = (i2, v) := by
      rw [List.getElem?_eq_getElem hi1Lt] at hvGet; exact Option.some.inj hvGet
    obtain ⟨hb1Mod, hb1Le, hb1Hi⟩ := u32_and_not_63 i2
    have hi2LtLen : i2.val < len.val := hlastLen (i2, v) (hvEq ▸ List.getElem_mem hi1Lt)
    have hi2LtBase : i2.val < base.val := by
      have := hltB i1.val hi1Lt (by omega)
      rw [hvEq] at this; exact this
    have hfirstGe : (i2 &&& ~~~63#u32).val ≤ (values.val[i1.val]'hi1Lt).1.val := by
      rw [hvEq]; exact hb1Le
    obtain ⟨he1Eq, hfirstLe, hfirstGeAll, hfirstLtAll⟩ :=
      prune_sparse_loop0_loop0_spec hsorted en e1 i1 first hi1Lt hfirstGe hloop0
    subst e1
    obtain ⟨hstartVal, hstartNe, hstartNotDense⟩ := frame_id_not_dense hstart
    have hstartLen : start.val = en.s.frame_values.val.length := by
      simpa [alloc.vec.Vec.len] using hstartVal
    have hrange1 : ∀ (k : Nat) (hk : k < «end».val), first.val ≤ k →
        (i2 &&& ~~~63#u32).val ≤ (values.val[k]'(by omega)).1.val ∧
        (values.val[k]'(by omega)).1.val < (i2 &&& ~~~63#u32).val + 64 := by
      intro k hk hfk
      refine ⟨hfirstGeAll k (by omega) hfk, ?_⟩
      by_cases heq : k = i1.val
      · subst heq; rw [hvEq]; exact hb1Hi
      · have hkLt := pairwise_lt_get hsorted (by omega : k < i1.val) (by omega) hi1Lt
        rw [hvEq] at hkLt; dsimp only at hkLt; omega
    obtain ⟨hp1, hfv2, hmask2⟩ := prune_sparse_loop0_loop1_spec hsorted hendLe en e2 0#u64 mask first
      hinv (by omega) hrange1 (fun b hb => by simp at hb) hloop1
    obtain ⟨_, hi6Val⟩ := u32_sub_val_ke hi6
    have hmaskBit : ∀ b, mask.val.testBit b = true ↔
        ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
          (values.val[k]'(by omega)).1.val - (i2 &&& ~~~63#u32).val = b := by
      intro b
      simpa using hmask2 b
    -- Show `EnvRep (EngineRd self1) parent1 (σ.sparseWindow ... base1 (len - base1))`
    let base1Val := (i2 &&& ~~~63#u32).val
    let idxList := values.val.map (·.1.val)
    -- Extract the new node from `sparse_frame` definition
    have hsfRaw := hsf
    unfold nbe.Engine.sparse_frame at hsfRaw
    obtain ⟨id1, hid1, hsfRaw⟩ := bind_eq_ok hsfRaw
    obtain ⟨envs1, henvs1, hsfRaw⟩ := bind_eq_ok hsfRaw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsfRaw)
    have hid1Len : id1.val = e2.s.envs.val.length := by
      simpa [alloc.vec.Vec.len] using (nbe_id_spec hid1).1
    let newNode : nbe.EnvNode :=
      { parent := parent, value := 0#u32, len := i6, subst := subst,
        frame_start := start, base := id1, presence := mask,
        pruned := nbe.ROOT, pruned_before := nbe.ROOT }
    have henvs1Val : envs1.val = e2.s.envs.val ++ [newNode] := vec_push_val_ke henvs1
    let self1 : nbe.Engine := { e2 with s := { e2.s with envs := envs1 } }
    have hx2 : StoreExtends (EngineRd e2) (EngineRd self1) :=
      { levels := fun _ _ h => h
        vals := fun _ _ h => h
        envs := fun e0 x he0 => by
          simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
          obtain ⟨raw, hraw, rfl⟩ := he0
          have hlt := (List.getElem?_eq_some_iff.mp hraw).1
          exact ⟨raw, by change envs1.val[e0.val]? = _; rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
        spines := fun _ _ h => h
        spine_args := fun _ _ h => h
        frame_values := fun _ _ h => h
        lists := fun _ _ h => h
        nats := fun _ _ h => h
        substs := fun _ _ h => h
        locals := fun _ _ h => h }
    have hnewGet : self1.s.envs.val[id1.val]? = some newNode := by
      change envs1.val[id1.val]? = some newNode
      rw [henvs1Val, hid1Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hnewAt : (EngineRd self1).envAt id1 = some (Rd.EnvCore.ofNode newNode) := by
      simp [Rd.envAt, hnewGet]
    -- Window width and tail
    let tail := if «end».val < values.val.length then len.val - base.val else 0
    let width := (len.val - base1Val) - tail
    have hwidthEq : width + tail = len.val - base1Val := by
      dsimp only [width, tail]
      split
      · omega
      · omega
    have hbitsWin : ∀ j, j < width → (mask.val.testBit j = true ↔ base1Val + j ∈ idxList) := by
      intro j hj
      rw [hmaskBit j]
      constructor
      · rintro ⟨k, hfk, hk, hkb⟩
        have h1 : (values.val[k]'(by omega)).1.val = base1Val + j := by
          have := (hrange1 k hk hfk).1; omega
        exact List.mem_map.mpr ⟨values.val[k]'(by omega), List.getElem_mem (by omega), h1⟩
      · intro hmem
        obtain ⟨⟨ix, vx⟩, hmemV, hix⟩ := List.mem_map.mp hmem
        dsimp only at hix
        obtain ⟨k, hkV, hgetK⟩ := List.getElem_of_mem hmemV
        have hfk : first.val ≤ k := by
          by_contra hltF
          have := hfirstLtAll k (by omega)
          rw [hgetK] at this; dsimp only at this; omega
        have hkEnd : k < «end».val := by
          by_contra hgeE
          have hge := hgeB k hkV (by omega)
          rw [hgetK] at hge; dsimp only at hge
          have hltW : base1Val + j < base.val := by
            dsimp only [width, tail] at hj
            split at hj
            · omega
            · have : «end».val = values.val.length := by omega
              omega
          omega
        exact ⟨k, hfk, hkEnd, by rw [hgetK]; dsimp only; omega⟩
    -- Mapping set bits of `mask` to `frame_values[start + bitsBelow mask j]`
    have hfvAt : ∀ j, j < width → mask.val.testBit j = true →
        ∃ v', frameValue self1.s (Rd.EnvCore.ofNode newNode).region j = some v' ∧
          EnvHasCell (EngineRd en0) env1 (base1Val + j) v' := by
      intro j hj htb
      obtain ⟨k, hfk, hkEnd, hkb⟩ := (hmaskBit j).mp htb
      have hposOff : k - first.val < «end».val - first.val := by omega
      -- Show `bitsBelow mask.val j = k - first.val`!
      have hbitsEq : bitsBelow mask.val j = k - first.val := by
        have hsubList : (List.range j).filter (mask.val.testBit ·) =
            ((values.val.drop first.val).take (k - first.val)).map (fun p => p.1.val - base1Val) := by
          have hpairL : ((List.range j).filter (mask.val.testBit ·)).Pairwise (· < ·) :=
            List.Pairwise.filter _ List.pairwise_lt_range
          have hpairR : (((values.val.drop first.val).take (k - first.val)).map
              (fun p => p.1.val - base1Val)).Pairwise (· < ·) := by
            rw [List.pairwise_map]
            have hsubP : ((values.val.drop first.val).take (k - first.val)).Pairwise
                (fun a b => a.1.val < b.1.val) :=
              hsorted.drop.take
            have hlenSub : ((values.val.drop first.val).take (k - first.val)).length = k - first.val := by
              simp; omega
            rw [List.pairwise_iff_getElem] at hsubP ⊢
            intro a b ha hb hab
            have h1 := hsubP a b ha hb hab
            have ha' : first.val + a < «end».val := by omega
            have hgeA : base1Val ≤ (((values.val.drop first.val).take (k - first.val))[a]'ha).1.val := by
              rw [List.getElem_take, List.getElem_drop]
              exact (hrange1 (first.val + a) ha' (by omega)).1
            omega
          -- Two strictly increasing lists of Nat with the same elements are equal!
          have hext : ∀ (xs ys : List Nat), xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
              (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys := by
            intro xs
            induction xs with
            | nil =>
              intro ys _ _ hiff
              cases ys with
              | nil => rfl
              | cons y _ => exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
            | cons x xs ih =>
              intro ys hpx hpy hiff
              cases ys with
              | nil => exact absurd ((hiff x).mp List.mem_cons_self) (by simp)
              | cons y ys =>
                have hxy : x = y := by
                  have h1 : x ∈ y :: ys := (hiff x).mp List.mem_cons_self
                  have h2 : y ∈ x :: xs := (hiff y).mpr List.mem_cons_self
                  rcases List.mem_cons.mp h1 with h1 | h1
                  · exact h1
                  · rcases List.mem_cons.mp h2 with h2 | h2
                    · exact h2.symm
                    · have := (List.pairwise_cons.mp hpx).1 y h2
                      have := (List.pairwise_cons.mp hpy).1 x h1
                      omega
                subst hxy
                congr 1
                apply ih ys (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2
                intro z
                constructor
                · intro hz
                  have hne : x ≠ z := Nat.ne_of_lt ((List.pairwise_cons.mp hpx).1 z hz)
                  rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem _ hz)) with rfl | hmem
                  · exact absurd rfl hne
                  · exact hmem
                · intro hz
                  have hne : x ≠ z := Nat.ne_of_lt ((List.pairwise_cons.mp hpy).1 z hz)
                  rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hmem
                  · exact absurd rfl hne
                  · exact hmem
          apply hext _ _ hpairL hpairR
          intro z
          simp only [List.mem_filter, List.mem_range, hmaskBit z, List.mem_map]
          constructor
          · rintro ⟨hzj, m, hfm, hmEnd, hmb⟩
            have hmk : m < k := by
              by_contra hge
              by_cases heq : m = k
              · subst heq; omega
              · have := pairwise_lt_get hsorted (by omega : k < m) (by omega) (by omega)
                have := (hrange1 k hkEnd hfk).1
                omega
            refine ⟨values.val[m]'(by omega), ?_, hmb⟩
            have hidxT : m - first.val < ((values.val.drop first.val).take (k - first.val)).length := by
              simp; omega
            have heqEl : ((values.val.drop first.val).take (k - first.val))[m - first.val]'hidxT =
                values.val[m]'(by omega) := by
              rw [List.getElem_take, List.getElem_drop]; congr 1; omega
            rw [← heqEl]; exact List.getElem_mem hidxT
          · rintro ⟨p, hp, hpb⟩
            obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
            have htk : t < k - first.val := by simp at ht; omega
            have hgetT : ((values.val.drop first.val).take (k - first.val))[t]'ht =
                values.val[first.val + t]'(by omega) := by
              rw [List.getElem_take, List.getElem_drop]
            rw [hgetT] at hpb
            have hltK := pairwise_lt_get hsorted (by omega : first.val + t < k) (by omega) (by omega)
            have hgeT := (hrange1 (first.val + t) (by omega) (by omega)).1
            exact ⟨by omega, first.val + t, by omega, by omega, hpb⟩
        change ((List.range j).filter (mask.val.testBit ·)).length = k - first.val
        rw [hsubList, List.length_map, List.length_take, List.length_drop]
        omega
      let v' := (values.val[k]'(by omega)).2
      refine ⟨v', ?_, ?_⟩
      · change e2.s.frame_values.val[start.val + bitsBelow mask.val j]? = some v'
        rw [hbitsEq, hfv2, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        have hlenM : k - first.val < (((values.val.drop first.val).take («end».val - first.val)).map Prod.snd).length := by
          simp; omega
        rw [List.getElem?_eq_getElem hlenM, List.getElem_map, List.getElem_take, List.getElem_drop]
        exact congrArg some (congrArg Prod.snd (by congr 1; omega))
      · have hcellK := hcells (values.val[k]'(by omega)) (List.getElem_mem (by omega))
        have hixEq : (values.val[k]'(by omega)).1.val = base1Val + j := by
          have := (hrange1 k hkEnd hfk).1; omega
        rwa [hixEq] at hcellK
    have hrepNew : EnvRep (EngineRd self1) id1 (σ.sparseWindow idxList base1Val (len.val - base1Val)) := by
      have h1 := sparse_window_frame (tail := tail) (width := width) (base := base1Val)
        hrep0 ((hx0.trans hp1.ext).trans hx2) hnewAt hstartNe hstartNotDense rfl
        (((hx0.trans hp1.ext).trans hx2).substOpt hsub0) (by change i6.val = width + tail; omega)
        hbitsWin hfvAt ?_ ?_
      · rwa [hwidthEq] at h1
      · intro htail0
        have hendFull : «end».val = values.val.length := by
          by_contra hne
          have hlt : «end».val < values.val.length := by omega
          dsimp only [tail] at htail0; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at htail0
          have := (hparInv hlt).2.1; omega
        have hwVal : width = len.val - base1Val := by dsimp only [width]; omega
        have hi2Last : len.val = i2.val + 1 := by
          have h1 := hlenLast (by omega)
          have hidxEq : i1.val = values.val.length - 1 := by omega
          have h2 : (values.val[values.val.length - 1]'(by omega)).1 = i2 := by
            have := hvEq; simp only [hidxEq] at this; exact congrArg Prod.fst this
          rw [h2] at h1; exact h1
        refine ⟨by omega, nat_lt_two_pow_of_testBit_false fun b hb => ?_⟩
        by_contra hnt
        have htb : mask.val.testBit b = true := Bool.eq_true_of_not_eq_false hnt
        obtain ⟨k, hfk, hkEnd, hkb⟩ := (hmaskBit b).mp htb
        have hkLe : (values.val[k]'(by omega)).1.val ≤ i2.val := by
          by_cases heq : k = i1.val
          · subst heq; rw [hvEq]
          · have := pairwise_lt_get hsorted (by omega : k < i1.val) (by omega) hi1Lt
            rw [hvEq] at this; dsimp only at this; omega
        omega
      · intro htailPos
        have hendLt : «end».val < values.val.length := by
          by_contra hge; dsimp only [tail] at htailPos
          rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at htailPos; omega
        obtain ⟨hbMod, hbLt, hparRep, _, _⟩ := hparInv hendLt
        have hwVal : width = base.val - base1Val := by
          dsimp only [width, tail]; rw [ite_eq_left_of_eq_true _ _ (eq_true hendLt)]; omega
        have h64 : 64 ≤ width := by omega
        refine ⟨h64, ?_⟩
        have hparMono := (hparRep.mono hp1.ext).mono hx2
        rwa [show base1Val + width = base.val by omega, show tail = len.val - base.val by
          dsimp only [tail]; rw [ite_eq_left_of_eq_true _ _ (eq_true hendLt)]]
    -- Check `EnvOriginOK` for `id1` with `oNew`: every cell of `id1` is either in `values[first..end)` or in `parent`!
    have horigNew : ∀ j u, EnvHasCell (EngineRd self1) id1 j u → UsableBy oNew (G.handles.val u) := by
      intro j u hc
      have hmemVal : ∃ p ∈ values.val, p.2 = u := by
        cases hc with
        | consZero he hf _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
        | consSucc he hf _ _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
        | dense he _ hd _ _ =>
          rw [hnewAt] at he; cases he
          change isDenseFrameWord start = true at hd; rw [hstartNotDense] at hd; cases hd
        | frame he _ _ hj64 _ htb hfv =>
          rw [hnewAt] at he; cases he
          obtain ⟨k, hfk, hkEnd, hkb⟩ := (hmaskBit j).mp htb
          -- `hfv` reads `e2.s.frame_values[start + bitsBelow mask j] = some u`
          have hlenSub : bitsBelow mask.val j < (((values.val.drop first.val).take («end».val - first.val)).map Prod.snd).length := by
            have hcnt : bitsBelow mask.val j < (maskIndices 64 mask.val).length :=
              (List.getElem?_eq_some_iff.mp (maskIndices_at hj64 htb)).1
            -- Actually easier: `frameValue` is in `e2.s.frame_values[start + b]`, which is `en.s.frame_values ++ slice`!
            -- Since `start = en.s.frame_values.length`, `e2.s.frame_values[start + b] = some u` directly gives `u ∈ slice`!
            by_contra hge
            change e2.s.frame_values.val[start.val + bitsBelow mask.val j]? = some u at hfv
            rw [hfv2, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left] at hfv
            have := (List.getElem?_eq_some_iff.mp hfv).1
            omega
          change e2.s.frame_values.val[start.val + bitsBelow mask.val j]? = some u at hfv
          rw [hfv2, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left] at hfv
          have huMem : u ∈ (((values.val.drop first.val).take («end».val - first.val)).map Prod.snd) :=
            List.mem_of_getElem? hfv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp huMem
          exact ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take hp), rfl⟩
        | chain he _ _ _ _ hge hcPar =>
          rw [hnewAt] at he; cases he
          have hendLt : «end».val < values.val.length := by
            by_contra hgeE
            have hendFull : «end».val = values.val.length := by omega
            have h1 := hlenLast (by omega)
            have hidxEq : i1.val = values.val.length - 1 := by omega
            have h2 : (values.val[values.val.length - 1]'(by omega)).1 = i2 := by
              have := hvEq; simp only [hidxEq] at this; exact congrArg Prod.fst this
            rw [h2] at h1
            change 64 + _ ≤ i6.val at hge; omega
          obtain ⟨_, _, hparRep, hparMem, _⟩ := hparInv hendLt
          have hcPar0 : EnvHasCell (EngineRd en) parent _ u :=
            hcPar.back_of_envRep (hp1.ext.trans hx2) hparRep
          exact hparMem _ u hcPar0
      obtain ⟨p, hp, rfl⟩ := hmemVal
      obtain ⟨a, _, ha⟩ := (hcells p hp).reads hrep0
      rw [hg0.valOrigin ha]
      exact origin_mem_joinList_refines (List.mem_map.mpr ⟨p, hp, rfl⟩)
        (fun o ho => let ⟨q, hq, hqEq⟩ := List.mem_map.mp ho; hqEq ▸ hallowV q hq)
    have hparLen1 : i6.val ≤ 64 → ∃ pn, (EngineRd e2).envAt parent = some pn ∧ pn.len = 0#u32 := by
      intro hle64
      by_cases hendFull : «end».val = values.val.length
      · obtain ⟨pn, hpn, hlen0⟩ := hparRoot hendFull
        exact ⟨pn, hp1.ext.envs _ _ hpn, hlen0⟩
      · obtain ⟨hbMod, hbLt, _, _, _⟩ := hparInv (by omega)
        -- `base1Val < base.val` (both multiples of 64) and `base.val < len.val`, so `len.val - base1Val > 64`!
        omega
    obtain ⟨hp2, hG2id, _⟩ := sparse_frame_spec hp1.inv hstartNe hstartNotDense hparLen1 hsf hrepNew horigNew
    have hparInv1 : first.val < values.val.length →
        (i2 &&& ~~~63#u32).val % 64 = 0 ∧ (i2 &&& ~~~63#u32).val < len.val ∧
        EnvRep (EngineRd self1) id1 (σ.sparseWindow idxList base1Val (len.val - base1Val)) ∧
        (∀ j u, EnvHasCell (EngineRd self1) id1 j u → ∃ p ∈ values.val, p.2 = u) ∧
        (G.withEnv id1 oNew).handles.env id1 = oNew := fun _ =>
      ⟨hb1Mod, by omega, hrepNew, fun j u hc => by
        cases hc with
        | consZero he hf _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
        | consSucc he hf _ _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
        | dense he _ hd _ _ =>
          rw [hnewAt] at he; cases he
          change isDenseFrameWord start = true at hd; rw [hstartNotDense] at hd; cases hd
        | frame he _ _ _ _ _ hfv =>
          rw [hnewAt] at he; cases he
          change e2.s.frame_values.val[start.val + bitsBelow mask.val j]? = some u at hfv
          rw [hfv2, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left] at hfv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hfv)
          exact ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take hp), rfl⟩
        | chain he _ _ _ _ hge hcPar =>
          rw [hnewAt] at he; cases he
          have hendLt : «end».val < values.val.length := by
            by_contra hgeE
            have hendFull : «end».val = values.val.length := by omega
            have h1 := hlenLast (by omega)
            have hidxEq : i1.val = values.val.length - 1 := by omega
            have h2 : (values.val[values.val.length - 1]'(by omega)).1 = i2 := by
              have := hvEq; simp only [hidxEq] at this; exact congrArg Prod.fst this
            rw [h2] at h1
            change 64 + _ ≤ i6.val at hge; omega
          obtain ⟨_, _, hparRep, hparMem, _⟩ := hparInv hendLt
          exact hparMem _ u (hcPar.back_of_envRep (hp1.ext.trans hx2) hparRep),
        hG2id⟩
    have hp12 : EnginePost W G Δ en self1 (G.withEnv id1 oNew) := hp1.trans hp2
    obtain ⟨G', hp3, hfin⟩ := ih (G.withEnv id1 oNew) self1 en' id1 parent' first (i2 &&& ~~~63#u32) base'
      hp12.inv (hx0.trans hp12.ext) (hg0.trans hp12.ghost hx0) (by omega) (by omega)
      (fun heq => by omega) hparInv1 hfirstLtAll hfirstGeAll h
    exact ⟨G', hp12.trans hp3, fun _ => hfin (.inr (by omega))⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at h
    obtain ⟨rfl, h23⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    have hend0 : «end».val = 0 := by have : ¬ (0 < «end».val) := hpos; omega
    refine ⟨G, EnginePost.refl hinv, fun hne => ?_⟩
    have hlt : «end».val < values.val.length := by rcases hne with h1 | h2 <;> omega
    obtain ⟨hbMod, hbLt, hrepP, hmemP, hGP⟩ := hparInv hlt
    refine ⟨hbMod, hbLt, fun p hp => ?_, hrepP, hmemP, hGP⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact hgeB k hk (by omega)

theorem prune_sparse_spec {W G Δ} {en en' : nbe.Engine} {env1 canonical : nbe.EnvId}
    {values : Slice (U32 × nbe.V)} {σ : CEnv}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hcells : ∀ p ∈ values.val, EnvHasCell (EngineRd en) env1 p.1.val p.2)
    (h : nbe.Engine.prune_sparse en env1 values = ok (canonical, en')) :
    ∃ G' σ',
      EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') canonical σ' ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ p ∈ values.val, ∃ a, ReadsVal (EngineRd en') p.2 a ∧ σ'.cell p.1.val = some a) ∧
      (∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal (EngineRd en') p.2 a) ∧
      UsableBy (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2)))
        (G'.handles.env canonical) ∧
      UsableBy (G.handles.env env1) (G'.handles.env canonical) := by
  have hallowV : ∀ p ∈ values.val, (G.handles.val p.2).Allows Δ := fun p hp =>
    hinv.envOrigin env1 σ p.1.val p.2 hrep (hcells p hp) Δ hallow
  have hrefV : (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2))).Refines
      (G.handles.env env1) := by
    apply origin_joinList_refines
    intro o ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    exact hinv.envOrigin env1 σ p.1.val p.2 hrep (hcells p hp)
  unfold nbe.Engine.prune_sparse at h
  obtain ⟨oLast, hoLast, h⟩ := bind_eq_ok h
  obtain ⟨⟨iLast, vLast⟩, hexp, h⟩ := bind_eq_ok h
  have hoLastSome := option_expect_eq hexp
  rw [hoLastSome] at hoLast
  obtain ⟨hneV, hlastGet⟩ := slice_last_spec hoLast
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  obtain ⟨_, hlift, h⟩ := bind_eq_ok h
  cases Result.ok_injective hlift
  obtain ⟨enNode, henNode, h⟩ := bind_eq_ok h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨parent0, hroot, h⟩ := bind_eq_ok h
  obtain ⟨⟨eMid, parent1, base⟩, hloop0, h⟩ := bind_eq_ok h
  have hlenVal : len.val = iLast.val + 1 := u32_add_val_ke hlen
  have hlastLen : ∀ p ∈ values.val, p.1.val < len.val := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    by_cases heq : k = values.val.length - 1
    · have hget : values.val[values.val.length - 1]'(by omega) = (iLast, vLast) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlastGet; exact Option.some.inj hlastGet
      subst heq; rw [hget]; dsimp only; omega
    · have hlt := pairwise_lt_get hsorted (by omega : k < values.val.length - 1) hk (by omega)
      have hget : values.val[values.val.length - 1]'(by omega) = (iLast, vLast) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlastGet; exact Option.some.inj hlastGet
      rw [hget] at hlt; dsimp only at hlt; omega
  have hlenLast : ∀ _ : 0 < values.val.length,
      len.val = (values.val[values.val.length - 1]'(by omega)).1.val + 1 := by
    intro _
    have hget : values.val[values.val.length - 1]'(by omega) = (iLast, vLast) := by
      rw [List.getElem?_eq_getElem (by omega)] at hlastGet; exact Option.some.inj hlastGet
    rw [hget]; exact hlenVal
  have henNodeGet := vec_index_usize_eq_ke henNode
  rw [cast_u32_usize_val] at henNodeGet
  have hsub0 : (EngineRd en).SubstOptReads enNode.subst σ.substOpt := by
    obtain ⟨nd, hnd, hsr, _⟩ := hrep.nodeOpt
    have h1 : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode enNode) := by simp [Rd.envAt, henNodeGet]
    rw [h1] at hnd; cases hnd; exact hsr
  let oNew := LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2))
  let idxList := values.val.map (·.1.val)
  have hparRoot0 : (Slice.len values).val = values.val.length →
      ∃ pn, (EngineRd en).envAt parent0 = some pn ∧ pn.len = 0#u32 := by
    intro _
    obtain ⟨hrootRep, _⟩ := view_root_of_spec hinv hvw hrep hroot
    obtain ⟨pn, hpn, _, hpnLen⟩ := hrootRep.node
    exact ⟨pn, hpn, UScalar.eq_of_val_eq (by simpa [CEnv.cells] using hpnLen)⟩
  obtain ⟨G1, hp1, hfin1⟩ := prune_sparse_loop0_spec hrep hsorted hcells hsub0 hlastLen hlenLast hallowV
    G en eMid parent0 parent1 (Slice.len values) len base
    hinv (.refl _) (.refl _ _) (Nat.le_refl _) (Nat.le_refl _) hparRoot0
    (fun hlt => absurd hlt (lt_irrefl _))
    (fun k hk _ => hlastLen _ (List.getElem_mem hk))
    (fun k hk hge => by simp [Slice.len] at hge; omega) hloop0
  obtain ⟨hbMod, hbLt, hallGeB, hrepP1, hmemP1, hGP1⟩ := hfin1 (.inl hneV)
  -- Helper: finish once we have `EnvRep (EngineRd en') canonical (σ.sparseWindow idxList 0 len.val)`
  -- and `G'.handles.env canonical = oNew`!
  have hfinish : ∀ {G' : Ghost} {en' : nbe.Engine} {can : nbe.EnvId},
      EnginePost W G Δ en en' G' →
      EnvRep (EngineRd en') can (σ.sparseWindow idxList 0 len.val) →
      G'.handles.env can = oNew →
      ∃ G' σ',
        EnginePost W G Δ en en' G' ∧
        EnvRep (EngineRd en') can σ' ∧
        σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
        (∀ p ∈ values.val, ∃ a, ReadsVal (EngineRd en') p.2 a ∧ σ'.cell p.1.val = some a) ∧
        (∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal (EngineRd en') p.2 a) ∧
        UsableBy oNew (G'.handles.env can) ∧
        UsableBy (G.handles.env env1) (G'.handles.env can) := by
    intro G' en' can hp' hrepC hGC
    refine ⟨G', σ.sparseWindow idxList 0 len.val, hp', hrepC, rfl, ?_, ?_, ?_,
      by rw [hGC]; exact .refl _, by rw [hGC]; exact hrefV⟩
    · refine ⟨rfl, fun i a hc => ?_⟩
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · simpa using hc
      · cases hc
    · intro p hp
      obtain ⟨a, hσc, ha⟩ := (hcells p hp).reads hrep
      refine ⟨a, ha.mono hp'.ext, ?_⟩
      rw [CEnv.sparseWindow_cell]
      have hlt : p.1.val < len.val := hlastLen p hp
      have hmem : p.1.val ∈ idxList := List.mem_map.mpr ⟨p, hp, rfl⟩
      simp only [Nat.zero_add, hlt, true_and, hmem, ↓reduceIte, hσc]
    · intro i a hc
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · rename_i hcond
        rw [Nat.zero_add] at hcond hc
        obtain ⟨p, hp, hp1Eq⟩ := List.mem_map.mp hcond.2
        obtain ⟨b, hσc, hb⟩ := (hcells p hp).reads hrep
        rw [hp1Eq] at hσc
        rw [hσc] at hc
        cases Option.some.inj hc
        exact ⟨p, hp, hp1Eq, hb.mono hp'.ext⟩
      · cases hc
  change (if base > 0#u32 then _ else _) = ok (canonical, en') at h
  by_cases hbPos : base > 0#u32
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbPos)] at h
    obtain ⟨start, hstart, h⟩ := bind_eq_ok h
    obtain ⟨hstartVal, hstartNe, hstartNotDense⟩ := frame_id_not_dense hstart
    have hsfRaw := h
    unfold nbe.Engine.sparse_frame at hsfRaw
    obtain ⟨id1, hid1, hsfRaw⟩ := bind_eq_ok hsfRaw
    obtain ⟨envs1, henvs1, hsfRaw⟩ := bind_eq_ok hsfRaw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsfRaw)
    have hid1Len : id1.val = eMid.s.envs.val.length := by
      simpa [alloc.vec.Vec.len] using (nbe_id_spec hid1).1
    let newNode : nbe.EnvNode :=
      { parent := parent1, value := 0#u32, len := len, subst := enNode.subst,
        frame_start := start, base := id1, presence := 0#u64,
        pruned := nbe.ROOT, pruned_before := nbe.ROOT }
    have henvs1Val : envs1.val = eMid.s.envs.val ++ [newNode] := vec_push_val_ke henvs1
    let enF : nbe.Engine := { eMid with s := { eMid.s with envs := envs1 } }
    have hxF : StoreExtends (EngineRd eMid) (EngineRd enF) :=
      { levels := fun _ _ h => h
        vals := fun _ _ h => h
        envs := fun e0 x he0 => by
          simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
          obtain ⟨raw, hraw, rfl⟩ := he0
          have hlt := (List.getElem?_eq_some_iff.mp hraw).1
          exact ⟨raw, by change envs1.val[e0.val]? = _; rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
        spines := fun _ _ h => h
        spine_args := fun _ _ h => h
        frame_values := fun _ _ h => h
        lists := fun _ _ h => h
        nats := fun _ _ h => h
        substs := fun _ _ h => h
        locals := fun _ _ h => h }
    have hnewGet : enF.s.envs.val[id1.val]? = some newNode := by
      change envs1.val[id1.val]? = some newNode
      rw [henvs1Val, hid1Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hnewAt : (EngineRd enF).envAt id1 = some (Rd.EnvCore.ofNode newNode) := by
      simp [Rd.envAt, hnewGet]
    have hbase64 : 64 ≤ base.val := by have : 0 < base.val := hbPos; omega
    have hrepF : EnvRep (EngineRd enF) id1 (σ.sparseWindow idxList 0 len.val) := by
      have h1 := sparse_window_frame (tail := len.val - base.val) (width := base.val) (base := 0)
        hrep (hp1.ext.trans hxF) hnewAt hstartNe hstartNotDense rfl
        ((hp1.ext.trans hxF).substOpt hsub0) (by change len.val = base.val + (len.val - base.val); omega)
        (fun i hi => by
          change (0 : Nat).testBit i = true ↔ 0 + i ∈ idxList
          rw [Nat.zero_testBit, Nat.zero_add]
          constructor
          · intro hc; cases hc
          · intro hmem
            obtain ⟨p, hp, hp1Eq⟩ := List.mem_map.mp hmem
            have := hallGeB p hp; omega)
        (fun i _ htb => by change (0 : Nat).testBit i = true at htb; simp at htb)
        (fun h0 => by omega)
        (fun _ => ⟨hbase64, by rw [Nat.zero_add]; exact hrepP1.mono hxF⟩)
      rwa [show base.val + (len.val - base.val) = len.val by omega] at h1
    have horigF : ∀ j u, EnvHasCell (EngineRd enF) id1 j u → UsableBy oNew (G1.handles.val u) := by
      intro j u hc
      cases hc with
      | consZero he hf _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
      | consSucc he hf _ _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
      | dense he _ hd _ _ =>
        rw [hnewAt] at he; cases he
        change isDenseFrameWord start = true at hd; rw [hstartNotDense] at hd; cases hd
      | frame he _ _ _ _ htb _ =>
        rw [hnewAt] at he; cases he; change (0 : Nat).testBit j = true at htb; simp at htb
      | chain he _ _ _ _ _ hcPar =>
        rw [hnewAt] at he; cases he
        obtain ⟨p, hp, rfl⟩ := hmemP1 _ u (hcPar.back_of_envRep hxF hrepP1)
        obtain ⟨a, _, ha⟩ := (hcells p hp).reads hrep
        rw [hp1.ghost.valOrigin ha]
        exact origin_mem_joinList_refines (List.mem_map.mpr ⟨p, hp, rfl⟩)
          (fun o ho => let ⟨q, hq, hqEq⟩ := List.mem_map.mp ho; hqEq ▸ hallowV q hq)
    obtain ⟨hp2, hG2id, _⟩ := sparse_frame_spec hp1.inv hstartNe hstartNotDense (fun hle64 => by omega)
      h hrepF horigF
    exact hfinish (hp1.trans hp2) hrepF hG2id
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbPos)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hb0 : base.val = 0 := by have : ¬ (0 < base.val) := hbPos; omega
    rw [hb0, Nat.sub_zero] at hrepP1
    exact hfinish hp1 hrepP1 hGP1

/-! ### 6. `sparse_key_spec` and `fast_key_env_spec` -/

private theorem sparse_key_loop0_spec {vars : alloc.vec.Vec U32} :
    ∀ (mask mask' : U64) (i : Usize),
      i.val ≤ vars.val.length →
      nbe.Engine.sparse_key_loop0 vars mask i = ok mask' →
      ∀ b, mask'.val.testBit b = true ↔
        mask.val.testBit b = true ∨ ∃ k, i.val ≤ k ∧ ∃ hk : k < vars.val.length, (vars.val[k]'hk).val = b := by
  partial_induct nbe.Engine.sparse_key_loop0
  intro rec ih mask mask' i hiLe h
  dsimp only at h
  by_cases hlt : i < alloc.vec.Vec.len vars
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨vi, hvi, h⟩ := bind_eq_ok h
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨mask1, hmask1, h⟩ := bind_eq_ok h
    simp only [lift] at hmask1
    have hmask1Eq : mask1 = mask ||| p := (Result.ok_injective hmask1).symm
    subst hmask1Eq
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hviGet := vec_index_usize_eq_ke hvi
    have hiLt : i.val < vars.val.length := hlt
    have hviEq : vars.val[i.val]'hiLt = vi := by
      rw [List.getElem?_eq_getElem hiLt] at hviGet; exact Option.some.inj hviGet
    obtain ⟨_, hpVal⟩ := u64_shiftLeft_one_val hp
    have hi4Val : i4.val = i.val + 1 := usize_add_val_ke hi4
    have hrec := ih (mask ||| p) mask' i4 (by omega) h
    intro b
    rw [hrec b, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hpVal, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ((hm | rfl) | ⟨k, hik, hk, hkb⟩)
      · exact .inl hm
      · exact .inr ⟨i.val, Nat.le_refl _, hiLt, hviEq.symm ▸ rfl⟩
      · exact .inr ⟨k, by omega, hk, hkb⟩
    · rintro (hm | ⟨k, hik, hk, hkb⟩)
      · exact .inl (.inl hm)
      · by_cases heq : k = i.val
        · subst heq; rw [hviEq] at hkb; exact .inl (.inr hkb)
        · exact .inr ⟨k, by omega, hk, hkb⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    cases Result.ok_injective h
    have hiGe : vars.val.length ≤ i.val := by have : ¬ (i.val < vars.val.length) := hlt; omega
    intro b
    constructor
    · exact .inl
    · rintro (hm | ⟨k, hik, hk, _⟩)
      · exact hm
      · omega

private theorem sparse_key_loop1_loop0_spec {en : nbe.Engine} {env1 : nbe.EnvId} {index : U32}
    (her : EnvsReadOK (EngineRd en)) (hsp : SparseFrameParentOK (EngineRd en)) :
    ∀ (offset offset' : U32) (cur cur' : nbe.EnvId) (node node' : nbe.EnvNode),
      en.s.envs.val[cur.val]? = some node →
      offset.val ≤ index.val →
      index.val < offset.val + node.len.val →
      (∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset.val + j) v) →
      nbe.Engine.sparse_key_loop1_loop0 en offset cur index node = ok (offset', cur', node') →
      en.s.envs.val[cur'.val]? = some node' ∧
      offset'.val ≤ index.val ∧
      offset'.val + node'.len.val = offset.val + node.len.val ∧
      (node'.frame_start = nbe.NONE → offset'.val = index.val ∧ node'.len ≠ 0#u32) ∧
      (∀ j v, EnvHasCell (EngineRd en) cur' j v → EnvHasCell (EngineRd en) env1 (offset'.val + j) v) := by
  partial_induct nbe.Engine.sparse_key_loop1_loop0
  intro rec ih offset offset' cur cur' node node' hcur hoffLe hidxLt hlift h
  dsimp only at h
  by_cases hlt : offset < index
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨⟨cursor, width⟩, hcw, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨_, hi1Val⟩ := u32_sub_val_ke hi1
    have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
    obtain ⟨σcur, hσcur⟩ := her.1 cur _ hcurAt
    have hcwSpec : cursor = node.parent ∧
        ((node.frame_start = nbe.NONE ∧ width = 1#u32) ∨
         (node.frame_start ≠ nbe.NONE ∧ isDenseFrameWord node.frame_start = true ∧ width = node.len) ∨
         (node.frame_start ≠ nbe.NONE ∧ isDenseFrameWord node.frame_start = false ∧
          ∃ pn, en.s.envs.val[node.parent.val]? = some pn ∧ width.val = node.len.val - pn.len.val)) := by
      by_cases hfs : node.frame_start = nbe.NONE
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfs)] at hcw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcw)
        exact ⟨rfl, .inl ⟨hfs, rfl⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hfs)] at hcw
        obtain ⟨b, hb, hcw⟩ := bind_eq_ok hcw
        have hbEq := is_dense_frame_spec hb
        cases b with
        | true =>
          simp only [↓reduceIte] at hcw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcw)
          exact ⟨rfl, .inr (.inl ⟨hfs, hbEq.symm, rfl⟩)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcw
          obtain ⟨pn, hpn, hcw⟩ := bind_eq_ok hcw
          obtain ⟨w1, hw1, hcw⟩ := bind_eq_ok hcw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcw)
          have hpnGet := vec_index_usize_eq_ke hpn
          rw [cast_u32_usize_val] at hpnGet
          exact ⟨rfl, .inr (.inr ⟨hfs, hbEq.symm, pn, hpnGet, (u32_sub_val_ke hw1).2⟩)⟩
    obtain ⟨rfl, hcwCases⟩ := hcwSpec
    by_cases hltW : i1 < width
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltW)] at h
      obtain ⟨rfl, h23⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
      have hnodeEq : ({ node with parent := node.parent } : nbe.EnvNode) = node := by cases node; rfl
      rw [hnodeEq]
      refine ⟨hcur, hoffLe, rfl, fun hfs => ?_, hlift⟩
      rcases hcwCases with ⟨_, rfl⟩ | ⟨hfsNe, _, _⟩ | ⟨hfsNe, _, _⟩
      · have hlt1 : i1.val < 1 := hltW
        have : offset.val < index.val := hlt
        omega
      · exact absurd hfs hfsNe
      · exact absurd hfs hfsNe
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltW)] at h
      obtain ⟨_, hlift1, h⟩ := bind_eq_ok h
      cases Result.ok_injective hlift1
      obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
      obtain ⟨offset1, hoff1, h⟩ := bind_eq_ok h
      have hnode1Get := vec_index_usize_eq_ke hnode1
      rw [cast_u32_usize_val] at hnode1Get
      have hoff1Val : offset1.val = offset.val + width.val := u32_add_val_ke hoff1
      have hgeW : width.val ≤ i1.val := by have : ¬ (i1.val < width.val) := hltW; omega
      have hstepInv : offset1.val + node1.len.val = offset.val + node.len.val ∧
          ∀ j v, EnvHasCell (EngineRd en) node.parent j v →
            EnvHasCell (EngineRd en) env1 (offset1.val + j) v := by
        rcases hcwCases with ⟨hfs, rfl⟩ | ⟨hfsNe, hdense, rfl⟩ | ⟨hfsNe, hnotDense, pn, hpnGet, hwVal⟩
        · cases hσcur with
          | root he0 _ hl0 _ =>
            rw [hcurAt] at he0; cases he0
            change node.len = 0#u32 at hl0
            have : node.len.val = 0 := congrArg UScalar.val hl0
            omega
          | cons he0 hf0 hlen0 _ _ hpar =>
            rw [hcurAt] at he0; cases he0
            obtain ⟨pn0, hpn0, _, hpnLen⟩ := EnvRep.node hpar
            change (EngineRd en).envAt node.parent = some pn0 at hpn0
            have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode node1) := by
              simp [Rd.envAt, hnode1Get]
            rw [hpAt] at hpn0; cases hpn0
            change node.len.val = _ + 1 at hlen0
            change node1.len.val = _ at hpnLen
            simp only [CEnv.cells] at hpnLen
            have hne0 : node.len ≠ 0#u32 := fun h0 => by
              have := congrArg UScalar.val h0; change node.len.val = 0 at this; omega
            refine ⟨by change offset1.val = offset.val + 1 at hoff1Val; omega, fun j v hc => ?_⟩
            have hstep := hlift (j + 1) v (.consSucc hcurAt hfs hne0 hc)
            change offset1.val = offset.val + 1 at hoff1Val
            rwa [show offset.val + (j + 1) = offset1.val + j by omega] at hstep
          | dense he0 hf0 _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
          | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
          | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
        · -- `dense`: `width = node.len`, contradicting `i1 ≥ width` and `index < offset + node.len`!
          omega
        · cases hσcur with
          | root he0 hf0 _ _ => rw [hcurAt] at he0; cases he0; exact absurd hf0 hfsNe
          | cons he0 hf0 _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hf0 hfsNe
          | dense he0 _ hd0 _ _ _ _ _ _ =>
            rw [hcurAt] at he0; cases he0
            dsimp only [Rd.EnvCore.ofNode] at hd0
            rw [hnotDense] at hd0; cases hd0
          | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
            rw [hcurAt] at he0; cases he0
            obtain ⟨pn0, hpn0, hpnLen0⟩ := hsp cur _ hcurAt hfsNe hnotDense hle64
            have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode pn) := by
              simp [Rd.envAt, hpnGet]
            dsimp only [Rd.EnvCore.ofNode] at hpn0
            rw [hpAt] at hpn0; cases hpn0
            change pn.len = 0#u32 at hpnLen0
            have h0 : pn.len.val = 0 := congrArg UScalar.val hpnLen0
            omega
          | chain he0 _ _ _ hwide _ hpar hpos _ hlenC _ _ _ =>
            rw [hcurAt] at he0; cases he0
            have hpnEq : node1 = pn := Option.some.inj (hnode1Get.symm.trans hpnGet)
            subst hpnEq
            obtain ⟨pn0, hpn0, _, hpnLen⟩ := EnvRep.node hpar
            change (EngineRd en).envAt node.parent = some pn0 at hpn0
            have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode node1) := by
              simp [Rd.envAt, hnode1Get]
            rw [hpAt] at hpn0; cases hpn0
            change node.len.val = _ + _ at hlenC
            change node1.len.val = _ at hpnLen
            simp only [CEnv.cells] at hpnLen
            refine ⟨by omega, fun j v hc => ?_⟩
            have hstep := hlift (j + (node.len.val - node1.len.val)) v
              (.chain hcurAt hfsNe hnotDense hpAt (show 0 < node1.len.val by omega)
                (show 64 + node1.len.val ≤ node.len.val by omega) hc)
            rwa [show offset.val + (j + (node.len.val - node1.len.val)) = offset1.val + j by omega] at hstep
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih offset1 offset' node.parent cur' node1 node'
        hnode1Get (by omega) (by omega) hstepInv.2 h
      exact ⟨h1, h2, h3.trans hstepInv.1, h4, h5⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    obtain ⟨rfl, h23⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    have hoffEq : offset.val = index.val := by have : ¬ (offset.val < index.val) := hlt; omega
    have hne0 : node.len ≠ 0#u32 := fun h0 => by
      have := congrArg UScalar.val h0; change node.len.val = 0 at this; omega
    exact ⟨hcur, hoffLe, rfl, fun _ => ⟨hoffEq, hne0⟩, hlift⟩

/-- Non-inline postcondition for `sparse_key` / `fast_key_env`. -/
def FastKeyOk (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (env1 : nbe.EnvId)
    (e : U32) (σ : CEnv) (r : core.result.Result nbe.EnvId nbe.Failure) (en' : nbe.Engine) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok keyEnv =>
      ∃ σ', EnvRep (EngineRd en') keyEnv σ' ∧
        Agree W e σ' σ ∧ σ'.Restricts σ ∧
        (∀ k, σ.Below k → σ'.Below k) ∧
        UsableBy (G.handles.env env1) (G'.handles.env keyEnv)

private theorem inv_insert_sparse_key {W G Δ} {en : nbe.Engine}
    {env1 keyEnv : nbe.EnvId} {e : U32} {cache_key : U64}
    {σ σ' : CEnv} {t' : table.Table nbe.EnvId}
    (hinv : Inv W G Δ en)
    (hpack : cache_key.val = env1.val * 2 ^ 32 + e.val)
    (hrep1 : EnvRep (EngineRd en) env1 σ)
    (hrepK : EnvRep (EngineRd en) keyEnv σ')
    (hag : Agree W e σ' σ)
    (hres : σ'.Restricts σ)
    (hu : UsableBy (G.handles.env env1) (G.handles.env keyEnv))
    (hins : table.Table.insert nbe.EnvId.Insts.CoreMarkerCopy nbe.EnvId.Insts.CoreDefaultDefault
      en.s.sparse_keys cache_key keyEnv = ok t') :
    EnginePost W G Δ en { en with s := { en.s with sparse_keys := t' } } G := by
  let en1 : nbe.Engine := { en with s := { en.s with sparse_keys := t' } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hclT := TableClearable.insert hinv.clearable.sparse_keys hins
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hsk1 : SparseKeysOK W G (EngineRd en1) := by
    intro k v htab
    rcases table_insert_has hins htab with ⟨rfl, rfl⟩ | hold
    · exact ⟨env1, e, σ, σ', hpack, hrep1.mono hx, hrepK.mono hx, hag, hres, hu⟩
    · obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k v hold
      exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
  have hkey1 : KeyEnvCacheOK W G (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f hf => by
        obtain ⟨node, σ0, vs, hnd, hrep0, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩ :=
          hinv.cache.keyEnv.frameIds f hf
        exact ⟨node, σ0, vs, hx.envs _ _ hnd, hrep0.mono hx, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩
      pruned := fun e0 nd p hget hp hne => by
        obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hinv.cache.keyEnv.pruned e0 nd p hget hp hne
        exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
      sparseEnvs := fun s0 vs0 c0 hm => by
        obtain ⟨fo0, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm
        exact ⟨fo0, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩, h6⟩
      sparseKeys := hsk1
      sparseFrameParent := hinv.cache.keyEnv.sparseFrameParent }
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      hkey1
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem inv_insert_sparse_env {W G Δ} {en : nbe.Engine}
    {subst : U32} {values : alloc.vec.Vec (U32 × nbe.V)} {canonical : nbe.EnvId}
    {fo : Option (Assign → Assign)} {σ' : CEnv} {old} {hm}
    (hinv : Inv W G Δ en)
    (hsub : (EngineRd en).SubstOptReads subst fo)
    (hrepC : EnvRep (EngineRd en) canonical σ')
    (hso : σ'.substOpt = fo)
    (hall : ∀ p ∈ values.val, ∃ a, ReadsVal (EngineRd en) p.2 a ∧ σ'.cell p.1.val = some a)
    (hcell : ∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal (EngineRd en) p.2 a)
    (hu : UsableBy (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2)))
      (G.handles.env canonical))
    (hins : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global (Pair.Insts.CoreCmpEq core.cmp.EqU32
          nbe.V.Insts.CoreCmpEq)))
        (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash (alloc.vec.Vec.Insts.CoreHashHash
          alloc.alloc.Global (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.V.Insts.CoreHashHash)))
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        en.s.sparse_envs (subst, values) canonical = ok (old, hm)) :
    EnginePost W G Δ en { en with s := { en.s with sparse_envs := hm } } G := by
  let en1 : nbe.Engine := { en with s := { en.s with sparse_envs := hm } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hse1 : SparseEnvsOK G (EngineRd en1) := by
    intro s0 vs0 c0 hmem
    rcases hashmap_insert_entries_mem eq_spec_sparse_env_key hins (s0, vs0) c0 hmem with ⟨hk, rfl⟩ | hold
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨fo, σ', hx.substOpt hsub, hrepC.mono hx, hso,
        fun p hp => let ⟨a, ha, hc⟩ := hall p hp; ⟨a, ha.mono hx, hc⟩,
        fun i a hc => let ⟨p, hp, hi, ha⟩ := hcell i a hc; ⟨p, hp, hi, ha.mono hx⟩, hu⟩
    · obtain ⟨fo0, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hold
      exact ⟨fo0, σ0, hx.substOpt h1, h2.mono hx, h3,
        fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
        fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩, h6⟩
  have hkey1 : KeyEnvCacheOK W G (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f hf => by
        obtain ⟨node, σ0, vs, hnd, hrep0, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩ :=
          hinv.cache.keyEnv.frameIds f hf
        exact ⟨node, σ0, vs, hx.envs _ _ hnd, hrep0.mono hx, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩
      pruned := fun e0 nd p hget hp hne => by
        obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hinv.cache.keyEnv.pruned e0 nd p hget hp hne
        exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
      sparseEnvs := hse1
      sparseKeys := fun k v htab => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k v htab
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      sparseFrameParent := hinv.cache.keyEnv.sparseFrameParent }
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      hkey1
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem inv_set_sparse_bytes {W G Δ} {en : nbe.Engine} {sb : Usize}
    (hinv : Inv W G Δ en) :
    EnginePost W G Δ en { en with s := { en.s with sparse_bytes := sb } } G := by
  let en1 : nbe.Engine := { en with s := { en.s with sparse_bytes := sb } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl)
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-inline postcondition for `sparse_key_loop1`. -/
private def SparseLoop1Ok (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (env1 : nbe.EnvId)
    (e : U32) (σ : CEnv) (res : Sum (nbe.Failure × nbe.Engine) (nbe.EnvId × nbe.Engine)) : Prop :=
  match res with
  | .inl (_, en') => ∃ G', EnginePost W G Δ en en' G'
  | .inr (keyEnv, en') =>
    ∃ G' σ', EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') keyEnv σ' ∧
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      (∀ k, σ.Below k → σ'.Below k) ∧
      UsableBy (G.handles.env env1) (G'.handles.env keyEnv)

private theorem sparse_key_loop1_spec {W G Δ} {en : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {cache_key : U64} {vars : alloc.vec.Vec U32} {σ : CEnv} {envNode : nbe.EnvNode}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hpack : cache_key.val = env1.val * 2 ^ 32 + e.val)
    (henvGet : en.s.envs.val[env1.val]? = some envNode)
    (hvarsEntry : ExactVarsEntry W e vars)
    (hvarsLt : ∀ u ∈ vars.val, u.val < envNode.len.val) :
    ∀ (values : alloc.vec.Vec (U32 × nbe.V)) (i1 : Usize) (offset : U32) (cur : nbe.EnvId)
      (curNode : nbe.EnvNode) (res : Sum (nbe.Failure × nbe.Engine) (nbe.EnvId × nbe.Engine)),
      i1.val ≤ vars.val.length →
      en.s.envs.val[cur.val]? = some curNode →
      offset.val + curNode.len.val = envNode.len.val →
      (∀ (k : Nat) (hk : k < vars.val.length), i1.val ≤ k → offset.val ≤ (vars.val[k]'hk).val) →
      (∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset.val + j) v) →
      values.val.map Prod.fst = vars.val.take i1.val →
      (∀ p ∈ values.val, EnvHasCell (EngineRd en) env1 p.1.val p.2) →
      nbe.Engine.sparse_key_loop1 en env1 cache_key vars values i1 offset cur = ok res →
      SparseLoop1Ok W G Δ en env1 e σ res := by
  partial_induct nbe.Engine.sparse_key_loop1
  intro rec ih values i1 offset cur curNode res hi1Le hcurGet hoffSum hoffLeV hlift hmapFst hcells h
  dsimp only at h
  by_cases hlt : i1 < alloc.vec.Vec.len vars
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨index, hindex, h⟩ := bind_eq_ok h
    obtain ⟨_, hlift0, h⟩ := bind_eq_ok h
    cases Result.ok_injective hlift0
    obtain ⟨node, hnode, h⟩ := bind_eq_ok h
    obtain ⟨⟨offset1, cur1, node1⟩, hloop0, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hidxGet := vec_index_usize_eq_ke hindex
    have hi1Lt : i1.val < vars.val.length := hlt
    have hidxEq : vars.val[i1.val]'hi1Lt = index := by
      rw [List.getElem?_eq_getElem hi1Lt] at hidxGet; exact Option.some.inj hidxGet
    have hnodeGet := vec_index_usize_eq_ke hnode
    rw [cast_u32_usize_val, hcurGet] at hnodeGet
    cases hnodeGet
    have hidxLtEnv : index.val < envNode.len.val := hvarsLt index (hidxEq ▸ List.getElem_mem hi1Lt)
    have hoffLeIdx : offset.val ≤ index.val := hidxEq ▸ hoffLeV i1.val hi1Lt (Nat.le_refl _)
    obtain ⟨hcur1Get, hoff1Le, hoff1Sum, hnone1, hlift1⟩ :=
      sparse_key_loop1_loop0_spec hinv.envsRead hinv.cache.keyEnv.sparseFrameParent
        offset offset1 cur cur1 curNode node1 hcurGet hoffLeIdx (by omega) hlift hloop0
    cases s with
    | inr p =>
      cases Result.ok_injective h
      -- Show `p.2 = en` from `hs`!
      have hp2Eq : p.2 = en := by
        by_cases hfs : node1.frame_start = nbe.NONE
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hfs)] at hs; cases Result.ok_injective hs
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hfs)] at hs
          obtain ⟨b, _, hs⟩ := bind_eq_ok hs
          cases b with
          | true =>
            simp only [↓reduceIte] at hs
            obtain ⟨rel, _, hs⟩ := bind_eq_ok hs
            by_cases hge : rel >= node1.len
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              cases Sum.inr.inj (Result.ok_injective hs); rfl
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨rel, _, hs⟩ := bind_eq_ok hs
            obtain ⟨s1, _, hs⟩ := bind_eq_ok hs
            cases s1 with
            | inr _ => cases Result.ok_injective hs
            | inl _ =>
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              cases Sum.inr.inj (Result.ok_injective hs); rfl
      dsimp only [SparseLoop1Ok]
      rw [hp2Eq]; exact ⟨G, EnginePost.refl hinv⟩
    | inl val =>
      obtain ⟨values1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      have hpushVal := vec_push_val_ke hpush
      have hi6Val : i6.val = i1.val + 1 := usize_add_val_ke hi6
      -- Show `EnvHasCell (EngineRd en) env1 index.val val` from `hs`!
      have hcur1At : (EngineRd en).envAt cur1 = some (Rd.EnvCore.ofNode node1) := by simp [Rd.envAt, hcur1Get]
      have hcellIdx : EnvHasCell (EngineRd en) env1 index.val val := by
        by_cases hfs : node1.frame_start = nbe.NONE
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hfs)] at hs
          cases Sum.inl.inj (Result.ok_injective hs)
          obtain ⟨hoffEq, hne0⟩ := hnone1 hfs
          have hc0 := hlift1 0 node1.value (.consZero hcur1At hfs hne0)
          rwa [show offset1.val + 0 = index.val by omega] at hc0
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hfs)] at hs
          obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
          have hbEq := is_dense_frame_spec hb
          cases b with
          | true =>
            simp only [↓reduceIte] at hs
            have hdense : isDenseFrameWord node1.frame_start = true := hbEq.symm
            obtain ⟨rel, hrel, hs⟩ := bind_eq_ok hs
            obtain ⟨_, hrelVal⟩ := u32_sub_val_ke hrel
            by_cases hge : rel >= node1.len
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hs
              have hrelLt : rel.val < node1.len.val := by have : ¬ (node1.len.val ≤ rel.val) := hge; omega
              obtain ⟨df, hdf, hs⟩ := bind_eq_ok hs
              have hdfEq : df = DENSE_FRAME_MASK := Result.ok_injective (hdf.symm.trans dense_frame_val)
              subst hdfEq
              obtain ⟨_, h1, hs⟩ := bind_eq_ok hs; cases Result.ok_injective h1
              obtain ⟨_, h2, hs⟩ := bind_eq_ok hs; cases Result.ok_injective h2
              obtain ⟨i8, hi8, hs⟩ := bind_eq_ok hs
              obtain ⟨_, h3, hs⟩ := bind_eq_ok hs; cases Result.ok_injective h3
              obtain ⟨val0, hval0, hs⟩ := bind_eq_ok hs
              cases Sum.inl.inj (Result.ok_injective hs)
              have hvalGet := vec_index_usize_eq_ke hval0
              rw [cast_u32_usize_val, u32_add_val_ke hi8,
                dense_word_clear_mask (dense_word_ge_mask_k hdense)] at hvalGet
              have hfv : denseFrameValue en.s node1.frame_start rel.val = some val := hvalGet
              have hc := hlift1 rel.val val (.dense hcur1At hfs hdense hrelLt hfv)
              rwa [show offset1.val + rel.val = index.val by omega] at hc
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            have hnotDense : isDenseFrameWord node1.frame_start = false := hbEq.symm
            obtain ⟨rel, hrel, hs⟩ := bind_eq_ok hs
            obtain ⟨_, hrelVal⟩ := u32_sub_val_ke hrel
            obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
            cases s1 with
            | inl _ => obtain ⟨_, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
            | inr v0 =>
              cases Sum.inl.inj (Result.ok_injective hs)
              by_cases hge64 : rel >= 64#u32
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hge64)] at hs1; cases Result.ok_injective hs1
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hge64)] at hs1
                have hrel64 : rel.val < 64 := by have : ¬ (64 ≤ rel.val) := hge64; omega
                obtain ⟨i6', hi6', hs1⟩ := bind_eq_ok hs1
                obtain ⟨_, h1, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective h1
                by_cases hbit0 : (node1.presence &&& i6') = 0#u64
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hbit0)] at hs1; cases Result.ok_injective hs1
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hbit0)] at hs1
                  obtain ⟨i8, hi8, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, h2, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective h2
                  obtain ⟨cnt, hcnt, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨i10, hi10, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, h3, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective h3
                  obtain ⟨v1, hv1, hs1⟩ := bind_eq_ok hs1
                  cases Sum.inr.inj (Result.ok_injective hs1)
                  have hbitTrue : node1.presence.val.testBit rel.val = true := by
                    obtain ⟨_, hi6'Val⟩ := u64_shiftLeft_one_val hi6'
                    by_contra hnt
                    have hbf : node1.presence.val.testBit rel.val = false :=
                      Bool.eq_false_iff.mpr hnt
                    apply hbit0; apply UScalar.eq_of_val_eq; apply Nat.eq_of_testBit_eq
                    intro k
                    rw [UScalar.val_and, Nat.testBit_and, hi6'Val, Nat.testBit_two_pow]
                    change (node1.presence.val.testBit k && decide (rel.val = k)) = (0 : Nat).testBit k
                    rw [Nat.zero_testBit]
                    by_cases heq : rel.val = k
                    · subst heq; simp [hbf]
                    · simp [heq]
                  have hcntVal := u64_bit_below_count_ones hrel64 hi6' hi8 rfl hcnt
                  have hv1Get := vec_index_usize_eq_ke hv1
                  rw [cast_u32_usize_val, u32_add_val_ke hi10, hcntVal] at hv1Get
                  have hfv : frameValue en.s (Rd.EnvCore.ofNode node1).region rel.val = some val := hv1Get
                  have hidxLtLen : index.val < envNode.len.val :=
                    hvarsLt index (hidxEq ▸ List.getElem_mem hi1Lt)
                  have hc := hlift1 rel.val val
                    (.frame hcur1At hfs hnotDense hrel64 (show rel.val < node1.len.val by omega) hbitTrue hfv)
                  rwa [show offset1.val + rel.val = index.val by omega] at hc
      have hoffSum1 : offset1.val + node1.len.val = envNode.len.val := by omega
      have hoffLeV1 : ∀ (k : Nat) (hk : k < vars.val.length), i6.val ≤ k → offset1.val ≤ (vars.val[k]'hk).val := by
        intro k hk hik
        have := pairwise_lt_get hvarsEntry.1 (by omega : i1.val < k) hi1Lt hk
        rw [hidxEq] at this; omega
      have hmap1 : values1.val.map Prod.fst = vars.val.take i6.val := by
        rw [hpushVal, List.map_append, List.map_singleton, hmapFst, hi6Val,
          List.take_succ_eq_append_getElem hi1Lt, hidxEq]
      have hcells1 : ∀ p ∈ values1.val, EnvHasCell (EngineRd en) env1 p.1.val p.2 := by
        intro p hp
        rw [hpushVal, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hcells p hp
        · exact hcellIdx
      exact ih values1 i6 offset1 cur1 node1 res (by omega) hcur1Get hoffSum1 hoffLeV1 hlift1 hmap1 hcells1 h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    have hi1Eq : i1.val = vars.val.length := by have : ¬ (i1.val < vars.val.length) := hlt; omega
    have hmapFull : values.val.map Prod.fst = vars.val := by
      rw [hmapFst, hi1Eq, List.take_of_length_le (Nat.le_refl _)]
    have hsortedVals : values.val.Pairwise (fun a b => a.1.val < b.1.val) := by
      have hp := hvarsEntry.1
      rw [← hmapFull, List.pairwise_map] at hp
      exact hp
    obtain ⟨_, hlift0, h⟩ := bind_eq_ok h; cases Result.ok_injective hlift0
    obtain ⟨enNd, henNd, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨⟨e1, canonical⟩, hcan, h⟩ := bind_eq_ok h
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have henNdGet := vec_index_usize_eq_ke henNd
    rw [cast_u32_usize_val, henvGet] at henNdGet
    cases henNdGet
    have hsubEnv : (EngineRd en).SubstOptReads envNode.subst σ.substOpt := by
      obtain ⟨nd, hnd, hsr, _⟩ := hrep.nodeOpt
      have h1 : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNode) := by simp [Rd.envAt, henvGet]
      rw [h1] at hnd; cases hnd; exact hsr
    have hvalUs : (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2))).Refines
        (G.handles.env env1) := by
      apply origin_joinList_refines
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hinv.envOrigin env1 σ p.1.val p.2 hrep (hcells p hp)
    -- Obtain `G1, σ', EnginePost en e1 G1`, `EnvRep e1 canonical σ'`, `Agree`, `Restricts`, `UsableBy`
    have hcanSpec : ∃ G1 σ',
        EnginePost W G Δ en e1 G1 ∧
        EnvRep (EngineRd e1) canonical σ' ∧
        Agree W e σ' σ ∧ σ'.Restricts σ ∧
        UsableBy (G.handles.env env1) (G1.handles.env canonical) := by
      cases o with
      | some can0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcan)
        obtain ⟨⟨s0, vs0⟩, hkEq, hmem⟩ := hashmap_get_some_mem borrow_spec_sparse_env_key ho
        obtain ⟨hs0Eq, hvs0Eq⟩ := Prod.mk.inj hkEq
        rw [hs0Eq, hvs0Eq] at hmem
        obtain ⟨fo, σ', hsub0, hrepC, hso, hallC, hcellC, huC⟩ :=
          hinv.cache.keyEnv.sparseEnvs envNode.subst values can0 hmem
        have hfoEq : fo = σ.substOpt := Rd.SubstOptReads.functional hsub0 hsubEnv
        have hsubOptEq : σ'.substOpt = σ.substOpt := hso.trans hfoEq
        have hresC : σ'.Restricts σ := by
          refine ⟨hsubOptEq, fun i a hc => ?_⟩
          obtain ⟨p, hp, hp1Eq, ha⟩ := hcellC i a hc
          obtain ⟨b, hσc, hb⟩ := (hcells p hp).reads hrep
          have hab : a = b := Reads.functional ha hb
          rw [← hp1Eq, hab]; exact hσc
        have hagC : Agree W e σ' σ := by
          refine ⟨by simp [CEnv.subst, hsubOptEq], fun i hna => ?_⟩
          obtain ⟨u, hu, huVal⟩ := (hvarsEntry.2 i).mpr hna
          rw [← hmapFull] at hu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          obtain ⟨a, ha, hc'⟩ := hallC p hp
          obtain ⟨b, hσc, hb⟩ := (hcells p hp).reads hrep
          have hab : a = b := Reads.functional ha hb
          rw [← huVal, hc', hσc, hab]
        exact ⟨G, σ', EnginePost.refl hinv, hrepC, hagC, hresC, huC.trans hvalUs⟩
      | none =>
        obtain ⟨_, _, hcan⟩ := bind_eq_ok hcan
        obtain ⟨_, _, hcan⟩ := bind_eq_ok hcan
        obtain ⟨sb, _, hcan⟩ := bind_eq_ok hcan
        obtain ⟨⟨can1, self0⟩, hps, hcan⟩ := bind_eq_ok hcan
        obtain ⟨⟨old, hm⟩, hins, hcan⟩ := bind_eq_ok hcan
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcan)
        have hp0 := inv_set_sparse_bytes (sb := sb) hinv
        have hrep0 : EnvRep (EngineRd { en with s := { en.s with sparse_bytes := sb } }) env1 σ :=
          hrep.mono hp0.ext
        have hcells0 : ∀ p ∈ values.deref.val,
            EnvHasCell (EngineRd { en with s := { en.s with sparse_bytes := sb } }) env1 p.1.val p.2 :=
          fun p hp => (hcells p (by rw [vec_deref_val_ke] at hp; exact hp)).mono hp0.ext
        obtain ⟨G1, σ', hp1, hrepC, hsubOptEq, hresC, hallC, hcellC, huVal, huEnv⟩ :=
          prune_sparse_spec (values := values.deref) hp0.inv hrep0 hallow
            (by rw [vec_deref_val_ke]; exact hsortedVals) hcells0 hps
        rw [vec_deref_val_ke] at hallC hcellC huVal
        have hmapG : values.val.map (fun p => G1.handles.val p.2) =
            values.val.map (fun p => G.handles.val p.2) := by
          apply List.map_congr_left
          intro p hp
          obtain ⟨a, _, ha⟩ := (hcells p hp).reads hrep
          exact (hp0.ghost.trans hp1.ghost hp0.ext).valOrigin ha
        have hp2 := inv_insert_sparse_env hp1.inv
          ((hp0.ext.trans hp1.ext).substOpt hsubEnv) hrepC hsubOptEq hallC hcellC
          (hmapG ▸ huVal) hins
        have hpAll := (hp0.trans hp1).trans hp2
        have hagC : Agree W e σ' σ := by
          refine ⟨by simp [CEnv.subst, hsubOptEq], fun i hna => ?_⟩
          obtain ⟨u, hu, huVal'⟩ := (hvarsEntry.2 i).mpr hna
          rw [← hmapFull] at hu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          obtain ⟨a, ha, hc'⟩ := hallC p hp
          obtain ⟨b, hσc, hb⟩ := (hcells p hp).reads hrep
          have hab : a = b := Reads.functional ha (hb.mono (hp0.ext.trans hp1.ext))
          rw [← huVal', hc', hσc, hab]
        exact ⟨G1, σ', hpAll, hrepC.mono hp2.ext, hagC, hresC, huEnv⟩
    obtain ⟨G1, σ', hp1, hrepC, hagC, hresC, huC⟩ := hcanSpec
    have hp2 := inv_insert_sparse_key hp1.inv hpack (hrep.mono hp1.ext) hrepC hagC hresC
      (by rw [hp1.ghost.envOrigin hrep]; exact huC) ht'
    exact ⟨G1, σ', hp1.trans hp2, hrepC.mono hp2.ext, hagC, hresC,
      fun k hbk => CEnv.Below.of_restricts hresC hbk, huC⟩

theorem sparse_key_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Failure}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.sparse_key en env1 e = ok (r, en')) :
    FastKeyOk W G Δ en env1 e σ r en' := by
  unfold nbe.Engine.sparse_key at h
  obtain ⟨cache_key, hpack, h⟩ := bind_eq_ok h
  have hpackVal : cache_key.val = env1.val * 2 ^ 32 + e.val := pack_val hpack
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some key =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have htab : TableHas en.s.sparse_keys cache_key key :=
      table_get_has' ho
    obtain ⟨env0, e0, σ0, σ', hk0, hrep0, hrepK, hag0, hres0, hu0⟩ :=
      hinv.cache.keyEnv.sparseKeys cache_key key htab
    have hltE : e.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using e.hBounds
    have hltE0 : e0.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using e0.hBounds
    have henvEq : env0 = env1 := UScalar.eq_of_val_eq (by omega)
    have heEq : e0 = e := UScalar.eq_of_val_eq (by omega)
    subst henvEq; subst heEq
    have hσEq : σ0 = σ := Reads.functional hrep0 hrep
    subst hσEq
    exact ⟨G, EnginePost.refl hinv, σ', hrepK, hag0, hres0,
      fun k hbk => CEnv.Below.of_restricts hres0 hbk, hu0⟩
  | none =>
    obtain ⟨self1, hexact, h⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨vars, hexp, h⟩ := bind_eq_ok h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    obtain ⟨hp1, h1envs, _, _, _, _, _, _⟩ := exact_vars_spec hinv hexact
    have ho1Some := option_expect_eq hexp
    rw [ho1Some] at ho1
    obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem borrow_spec_u32_ke ho1
    have hkEq : k0 = e := hk0
    rw [hkEq] at hmem
    have hvarsEntry : ExactVarsEntry W e vars := hp1.inv.cache.keyEnv.exactVars e vars hmem
    have hrep1 : EnvRep (EngineRd self1) env1 σ := hrep.mono hp1.ext
    by_cases hsbLe : sb <= 64#u16
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsbLe)] at h
      obtain ⟨mask, hmask, h⟩ := bind_eq_ok h
      obtain ⟨⟨r0, self2⟩, hmk, h⟩ := bind_eq_ok h
      have hmaskBit : ∀ b, mask.val.testBit b = true ↔ ∃ u ∈ vars.val, u.val = b := by
        intro b
        have h1 := sparse_key_loop0_spec 0#u64 mask 0#usize (Nat.zero_le _) hmask b
        simp only [show (0#u64).val = 0 by rfl, Nat.zero_testBit, Bool.false_eq_true, false_or,
          show (0#usize).val = 0 by rfl, Nat.zero_le, true_and] at h1
        rw [h1]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨vars.val[k]'hk, List.getElem_mem hk, rfl⟩
        · rintro ⟨u, hu, rfl⟩; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu; exact ⟨k, hk, rfl⟩
      have hpruned := masked_key_spec hp1.inv hrep1 hallow hmk
      obtain ⟨G2, hp2, hmkPost⟩ := hpruned
      cases r0 with
      | Err f =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp1.trans hp2, trivial⟩
      | Ok val =>
        obtain ⟨t', ht', h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨σ', hrepV, hsubOpt, hresV, hagreeM, huV⟩ := hmkPost
        have hagV : Agree W e σ' σ := by
          refine ⟨by simp [CEnv.subst, hsubOpt], fun i hna => ?_⟩
          have hi64 : i < 64 := hp1.inv.world.metaShortBoundLe vw e m sb hvw hm hsb hsbLe i hna
          have hbit : mask.val.testBit i = true := (hmaskBit i).mpr ((hvarsEntry.2 i).mpr hna)
          exact hagreeM i hi64 hbit
        have hp3 := inv_insert_sparse_key hp2.inv hpackVal (hrep1.mono hp2.ext) hrepV hagV hresV
          (by rw [hp2.ghost.envOrigin hrep1]; exact huV) ht'
        exact ⟨G2, (hp1.trans hp2).trans hp3, σ', hrepV.mono hp3.ext, hagV, hresV,
          fun k hbk => CEnv.Below.of_restricts hresV hbk, huV⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsbLe)] at h
      obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inr p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        -- Must have taken the `i3 >= en.len` Err branch (`p = (.Err _, self1)`)
        cases bEmp with
        | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨i3, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, h1, hs⟩ := bind_eq_ok hs; cases Result.ok_injective h1
          obtain ⟨enNd', _, hs⟩ := bind_eq_ok hs
          by_cases hge : i3 >= enNd'.len
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hs
            obtain ⟨f, _, hs⟩ := bind_eq_ok hs
            obtain ⟨hp1Eq, hp2Eq⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs))
            cases p with | mk r0 e0 =>
            simp only at hp1Eq hp2Eq
            rw [← hp1Eq, ← hp2Eq]
            exact ⟨G, hp1, trivial⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hs; cases Result.ok_injective hs
      | inl _ =>
        obtain ⟨_, h1, h⟩ := bind_eq_ok h; cases Result.ok_injective h1
        obtain ⟨enNd, henNd, h⟩ := bind_eq_ok h
        obtain ⟨_, h2, h⟩ := bind_eq_ok h; cases Result.ok_injective h2
        have henNdGet := vec_index_usize_eq_ke henNd
        rw [cast_u32_usize_val] at henNdGet
        -- From `hs = ok (.inl ())`, every `u ∈ vars` satisfies `u.val < enNd.len.val`!
        have hvarsLt : ∀ u ∈ vars.val, u.val < enNd.len.val := by
          intro u hu
          cases bEmp with
          | true =>
            unfold alloc.vec.Vec.is_empty at hbEmp
            have h0 : vars.val.length = 0 := by simpa using Result.ok_injective hbEmp
            rw [List.eq_nil_of_length_eq_zero h0] at hu; cases hu
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
            obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
            obtain ⟨_, h3, hs⟩ := bind_eq_ok hs; cases Result.ok_injective h3
            obtain ⟨enNd', henNd', hs⟩ := bind_eq_ok hs
            have henNd'Eq : enNd' = enNd := by
              have h4 := vec_index_usize_eq_ke henNd'
              rw [cast_u32_usize_val, henNdGet] at h4; exact Option.some.inj h4.symm
            rw [henNd'Eq] at hs
            have hltLast : i3.val < enNd.len.val := by
              by_contra hge
              have hge' : i3 >= enNd.len := Nat.le_of_not_lt hge
              rw [ite_eq_left_of_eq_true _ _ (eq_true hge')] at hs
              obtain ⟨_, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
            have hi2Val : i2.val = vars.val.length - 1 := by
              have := (usize_sub_val_ke hi2).2; simpa [alloc.vec.Vec.len] using this
            have hi3Get := vec_index_usize_eq_ke hi3
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
            have hlastLt : vars.val.length - 1 < vars.val.length := by omega
            have hi3Eq : vars.val[vars.val.length - 1]'hlastLt = i3 := by
              rw [hi2Val, List.getElem?_eq_getElem hlastLt] at hi3Get; exact Option.some.inj hi3Get
            by_cases heq : k = vars.val.length - 1
            · subst heq; rw [hi3Eq]; exact hltLast
            · have := pairwise_lt_get hvarsEntry.1 (by omega : k < vars.val.length - 1) hk hlastLt
              rw [hi3Eq] at this; omega
        by_cases hlenEq : alloc.vec.Vec.len vars = UScalar.cast .Usize enNd.len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlenEq)] at h
          obtain ⟨⟨r0, self2⟩, hcomp, h⟩ := bind_eq_ok h
          have hp2 := complete_env_spec hp1.inv hcomp
          cases r0 with
          | Err f =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hp1.trans hp2, trivial⟩
          | Ok _ =>
            obtain ⟨t', ht', h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hagR : Agree W e σ σ := ⟨rfl, fun _ _ => rfl⟩
            have hresR : σ.Restricts σ := ⟨rfl, fun _ _ hc => hc⟩
            have hp3 := inv_insert_sparse_key hp2.inv hpackVal (hrep1.mono hp2.ext) (hrep1.mono hp2.ext)
              hagR hresR (.refl _) ht'
            exact ⟨G, (hp1.trans hp2).trans hp3, σ, (hrep1.mono hp2.ext).mono hp3.ext, hagR, hresR,
              fun _ hb => hb, .refl _⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlenEq)] at h
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          have hwcEmpty : (alloc.vec.Vec.with_capacity (U32 × nbe.V) vars.len).val = [] := by
            simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
          have hloop1 := sparse_key_loop1_spec hp1.inv hrep1 hallow hpackVal henNdGet hvarsEntry hvarsLt
            (alloc.vec.Vec.with_capacity (U32 × nbe.V) vars.len) 0#usize 0#u32 env1 enNd s1
            (Nat.zero_le _) henNdGet (by simp) (fun _ _ _ => Nat.zero_le _)
            (fun j v hc => by simpa using hc) (by simp [hwcEmpty])
            (fun p hp => by rw [hwcEmpty] at hp; cases hp) hs1
          cases s1 with
          | inl p =>
            obtain ⟨f, e1⟩ := p
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G2, hp2⟩ := hloop1
            exact ⟨G2, hp1.trans hp2, trivial⟩
          | inr p =>
            obtain ⟨ei, e1⟩ := p
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G2, σ', hp2, hrepK, hagK, hresK, hbelK, huK⟩ := hloop1
            exact ⟨G2, hp1.trans hp2, σ', hrepK, hagK, hresK, hbelK, huK⟩

/-- Unconditional soundness theorem for `nbe.Engine.fast_key_env_with_meta`, discharging `FastKeyEnvSpec W`. -/
theorem fast_key_env_spec (W : World) : FastKeyEnvSpec W := by
  intro G Δ en en' vw env1 e m σ r hinv hrep _ hallow hvw hm h
  unfold nbe.Engine.fast_key_env_with_meta at h
  obtain ⟨⟨support, mask⟩, hks, h⟩ := bind_eq_ok h
  unfold scope_backend.Meta.impl.key_support at hks
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hks)
  cases hsup : m.key_support with
  | Closed =>
    rw [hsup] at h
    obtain ⟨vw', hvw', h⟩ := bind_eq_ok h
    obtain ⟨root, hroot, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw' hrep hroot
    have hclosed := hinv.world.metaKeySupportClosed vw e m hvw hm hsup
    have hag : Agree W e (.mk σ.substOpt []) σ :=
      ⟨rfl, fun i hna => absurd (hclosed i) hna⟩
    have hres : (CEnv.mk σ.substOpt []).Restricts σ :=
      ⟨rfl, fun i a hc => by simp [CEnv.cell, CEnv.cells] at hc⟩
    exact ⟨G, EnginePost.refl hinv, .mk σ.substOpt [], hrootRep, hag, hres,
      fun _ _ => CEnv.Below.root, by rw [hrootOrig]; exact fun _ _ => trivial⟩
  | Masked =>
    rw [hsup] at h
    obtain ⟨G', hp, hmkPost⟩ := masked_key_spec hinv hrep hallow h
    cases r with
    | Err _ => exact ⟨G', hp, trivial⟩
    | Ok keyEnv =>
      obtain ⟨σ', hrepK, hsubOpt, hresK, hagreeM, huK⟩ := hmkPost
      have hmasked := hinv.world.metaKeySupportMasked vw e m hvw hm hsup
      have hag : Agree W e σ' σ := by
        refine ⟨by simp [CEnv.subst, hsubOpt], fun i hna => ?_⟩
        obtain ⟨h64, hbit⟩ := hmasked i hna
        exact hagreeM i h64 hbit
      exact ⟨G', hp, σ', hrepK, hag, hresK,
        fun k hbk => CEnv.Below.of_restricts hresK hbk, huK⟩
  | Sparse =>
    rw [hsup] at h
    obtain ⟨_, h1, h⟩ := bind_eq_ok h; cases Result.ok_injective h1
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨_, h2, h⟩ := bind_eq_ok h; cases Result.ok_injective h2
    by_cases hgt : i1 > core.convert.num.FromU64U32.from node.len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      obtain ⟨complete, _, h⟩ := bind_eq_ok h
      cases complete with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact sparse_key_spec hinv hrep hallow h
      | true =>
        simp only [↓reduceIte] at h
        by_cases hle128 : node.len <= 128#u32
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hle128)] at h
          obtain ⟨vw2, _, h⟩ := bind_eq_ok h
          obtain ⟨nd, _, h⟩ := bind_eq_ok h
          obtain ⟨b1, _, h⟩ := bind_eq_ok h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            exact sparse_key_spec hinv hrep hallow h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, σ, hrep, ⟨rfl, fun _ _ => rfl⟩,
              ⟨rfl, fun _ _ hc => hc⟩, fun _ hb => hb, .refl _⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hle128)] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, σ, hrep, ⟨rfl, fun _ _ => rfl⟩,
            ⟨rfl, fun _ _ hc => hc⟩, fun _ hb => hb, .refl _⟩

end Layered.Nbe.Physical
