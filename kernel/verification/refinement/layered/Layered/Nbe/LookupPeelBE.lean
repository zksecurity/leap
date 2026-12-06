import Layered.Nbe.EnvPrimitiveBE

/-!
# Environment Lookup and Application-Peeling Specs (`LookupPeelBE`)

Proves sound specifications for two read-only `nbe.View` helpers used by Batch A:
1. `nbe.View.lookup` → `EnvHasCell` and `σ.cell i = some a ∧ ReadsVal R v a`
   (handling all five `EnvNode` layouts: `root`, `cons` + `base`-jump, `dense`,
   `frame` with `U64.count_ones`, and `chain`).
2. `nbe.View.peel_apps` → `PeelApps W e head args` (outermost-first argument slice)
   plus `Derives.eval_of_peelApps` to reconstruct `Derives W Δ (.eval σ e R)` from
   evaluating `head`, evaluating `args.reverse`, and `Derives W Δ (.applySpine ...)`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe

/-! ### 1. Bit-counting and dense-frame word helpers -/

private theorem countOnes_eq_bitsBelow : ∀ (w n : Nat),
    StdModel.countOnes w n = bitsBelow n w
  | 0, _ => by simp [StdModel.countOnes, bitsBelow]
  | w + 1, n => by
    rw [StdModel.countOnes, countOnes_eq_bitsBelow w (n / 2)]
    unfold bitsBelow
    rw [List.range_succ_eq_map, List.filter_cons]
    have hmap : (List.map (· + 1) (List.range w)).filter (fun x => n.testBit x) =
        ((List.range w).filter (fun x => (n / 2).testBit x)).map (· + 1) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp [Nat.testBit_succ]
    rw [hmap, Nat.testBit_zero]
    by_cases hmod : n % 2 = 1
    · simp [hmod, List.length_map, Nat.add_comm]
    · have h0 : n % 2 = 0 := by omega
      simp [h0, List.length_map]

private theorem testBit_two_pow_sub_one (i j : Nat) :
    (2 ^ i - 1).testBit j = decide (j < i) := by
  have hlt : 2 ^ i - 1 < 2 ^ i := by
    have := Nat.two_pow_pos i; omega
  by_cases hj : j < i
  · simp only [hj, decide_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    have hpos : 0 < 2 ^ (i - j) := Nat.two_pow_pos _
    have hge2 : 2 ≤ 2 ^ (i - j) := by
      have : 1 ≤ i - j := by omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (i - j) := Nat.pow_le_pow_right (by omega) this
    have hdiv : (2 ^ i - 1) / 2 ^ j = 2 ^ (i - j) - 1 := by
      have h1 : 2 ^ i - 1 = (2 ^ j - 1) + (2 ^ (i - j) - 1) * 2 ^ j := by
        have hposj := Nat.two_pow_pos j
        have hmul : (2 ^ (i - j) - 1) * 2 ^ j = 2 ^ (i - j) * 2 ^ j - 2 ^ j := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [hmul, Nat.mul_comm (2 ^ (i - j)), ← hpow]
        have hle : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hj)
        omega
      rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (by have := Nat.two_pow_pos j; omega), Nat.zero_add]
    rw [hdiv]
    have heven : 2 ^ (i - j) % 2 = 0 := by
      have : i - j = (i - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hodd : (2 ^ (i - j) - 1) % 2 = 1 := by omega
    rw [Nat.and_comm, Nat.and_one_is_mod, hodd]; decide
  · simp only [hj, decide_false]
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))

private theorem bitsBelow_mask_eq (m i w : Nat) (hiw : i ≤ w) :
    bitsBelow (m &&& (2 ^ i - 1)) w = bitsBelow m i := by
  unfold bitsBelow
  have hsplit : List.range w = List.range i ++ (List.range (w - i)).map (· + i) := by
    have h1 : w = i + (w - i) := by omega
    conv_lhs => rw [h1, List.range_add]
    congr 1
    apply List.map_congr_left
    intro x _; omega
  rw [hsplit, List.filter_append, List.length_append]
  have hleft : (List.range i).filter (fun x => (m &&& (2 ^ i - 1)).testBit x) =
      (List.range i).filter (fun x => m.testBit x) := by
    apply List.filter_congr
    intro x hx
    have hxi : x < i := List.mem_range.mp hx
    rw [Nat.testBit_and, testBit_two_pow_sub_one, decide_eq_true hxi, Bool.and_true]
  have hright : ((List.range (w - i)).map (· + i)).filter (fun x => (m &&& (2 ^ i - 1)).testBit x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have hnot : ¬ (y + i < i) := by omega
    rw [Nat.testBit_and, testBit_two_pow_sub_one, decide_eq_false hnot, Bool.and_false]
    decide
  rw [hleft, hright, List.length_nil, Nat.add_zero]

private theorem u64_count_ones_val {x : U64} {r : U32}
    (h : core.num.U64.count_ones x = ok r) :
    r.val = bitsBelow x.val 64 := by
  unfold core.num.U64.count_ones at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact countOnes_eq_bitsBelow 64 x.val
  · simp at h

private theorem u64_shift_one_val {i : U32} {r : U64} (hi : i.val < 64)
    (h : (1#u64 <<< i : Result U64) = ok r) :
    r.val = 2 ^ i.val := by
  change UScalar.shiftLeft 1#u64 i = ok r at h
  unfold UScalar.shiftLeft at h
  simp only [UScalarTy.U64_numBits_eq, hi, ↓reduceIte] at h
  cases Result.ok_injective h
  have hlt : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi
  change (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]

private theorem dense_word_ge_mask_of_isDense {fs : U32}
    (h : isDenseFrameWord fs = true) :
    DENSE_FRAME_MASK.val ≤ fs.val := by
  unfold isDenseFrameWord at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hne : (fs &&& DENSE_FRAME_MASK).val ≠ 0 := fun hz =>
    h.2 (UScalar.eq_of_val_eq hz)
  have htb : (fs &&& DENSE_FRAME_MASK).val.testBit 31 = true := by
    by_contra hf
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk; exact Bool.eq_false_iff.mpr hf
    · change (fs.val &&& (2147483648 : Nat)).testBit k = false
      rw [Nat.testBit_and]
      have hdm : (2147483648 : Nat).testBit k = false := by
        have h2 : (2147483648 : Nat) = 2 ^ 31 := by decide
        rw [h2, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
      rw [hdm, Bool.and_false]
  change (fs.val &&& (2147483648 : Nat)).testBit 31 = true at htb
  rw [Nat.testBit_and, Bool.and_eq_true] at htb
  have h1 : fs.val.testBit 31 = true := htb.1
  have hdiv : (fs.val / 2 ^ 31) % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h1
    simpa [Nat.and_one_is_mod] using h1
  have hge : 2 ^ 31 ≤ fs.val := by
    by_contra hlt
    have h0 : fs.val / 2 ^ 31 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
    rw [h0] at hdiv; simp at hdiv
  simpa [DENSE_FRAME_MASK] using hge

private theorem dense_word_clear_mask_val {fs : U32}
    (h : isDenseFrameWord fs = true) :
    (fs &&& ~~~DENSE_FRAME_MASK).val = fs.val - DENSE_FRAME_MASK.val := by
  have hge := dense_word_ge_mask_of_isDense h
  have hlt : fs.val < 2 ^ 32 := fs.hBounds
  have hsubLt : fs.val - 2 ^ 31 < 2 ^ 31 := by
    have : DENSE_FRAME_MASK.val = 2 ^ 31 := by decide
    omega
  have hnotMask : (~~~DENSE_FRAME_MASK).val = 2 ^ 31 - 1 := by decide
  change fs.val &&& (~~~DENSE_FRAME_MASK).val = fs.val - DENSE_FRAME_MASK.val
  rw [hnotMask]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_two_pow_sub_one]
  by_cases hk : k < 31
  · simp only [hk, decide_true, Bool.and_true]
    have hpow : fs.val = (fs.val - 2 ^ 31) + 2 ^ 31 := by
      have : DENSE_FRAME_MASK.val = 2 ^ 31 := by decide
      omega
    have hsub : fs.val - DENSE_FRAME_MASK.val = fs.val - 2 ^ 31 := rfl
    rw [hsub]
    conv_lhs => rw [hpow]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdivPow : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    rw [hdivPow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have heven : 2 ^ (31 - k) % 2 = 0 := by
      have : 31 - k = (31 - k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    simp [Nat.add_mod, heven]
  · simp only [hk, decide_false, Bool.and_false]
    symm
    apply Nat.testBit_lt_two_pow
    have hsub : fs.val - DENSE_FRAME_MASK.val = fs.val - 2 ^ 31 := rfl
    rw [hsub]
    exact Nat.lt_of_lt_of_le hsubLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk))

/-! ### 2. `nbe.View.lookup_loop` and `nbe.View.lookup` -/

private theorem lookup_loop_spec (self : nbe.View) :
    ∀ (t : term.Terms) (s : nbe.Store) (e : env.Environment)
      (c : synthetic.Context) (k : nbe.Known) (i0 i1 : U32) (node : nbe.EnvNode)
      (res : _root_.Sum (core.result.Result nbe.V nbe.Failure) nbe.V),
      nbe.View.lookup_loop self t s e c k i0 i1 node = ok res →
      s = self.s → e = self.env →
      ∀ (cur : nbe.EnvId) (σ : CEnv),
        (⟨self.s, self.env⟩ : Rd).envAt cur = some (Rd.EnvCore.ofNode node) →
        EnvRep ⟨self.s, self.env⟩ cur σ →
        i1.val < node.len.val →
        (∀ v, (res = Sum.inl (.Ok v) ∨ res = Sum.inr v) →
          EnvHasCell ⟨self.s, self.env⟩ cur i1.val v) := by
  partial_induct nbe.View.lookup_loop
  intro f ih t s e c k i0 i1 node res h hs he cur σ hcur hrep hlt v hres
  subst hs; subst he
  by_cases hnf : node.frame_start ≠ nbe.NONE
  · simp only [bne_iff_ne, ne_eq, hnf, not_false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbEq : b = isDenseFrameWord node.frame_start := by
      unfold nbe.is_dense_frame at hb
      have hdm : nbe.DENSE_FRAME = ok DENSE_FRAME_MASK := by unfold nbe.DENSE_FRAME DENSE_FRAME_MASK; rfl
      rw [hdm] at hb
      simp only [bne_iff_ne, ne_eq, hnf, not_false_eq_true, ↓reduceIte, lift, bind_ok] at hb
      cases Result.ok_injective hb
      simp [isDenseFrameWord, hnf]
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hres_s1 : s1 = Sum.inl (.Ok v) ∨ ∃ t1, s1 = Sum.inr t1 ∧
        f t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1 t1.2.2.2.2.1 t1.2.2.2.2.2.1 t1.2.2.2.2.2.2.1 t1.2.2.2.2.2.2.2 = ok res := by
      cases s1 with
      | inl r =>
        have hok := Result.ok_injective h
        rcases hres with h1 | h1
        · rw [h1] at hok; cases hok; exact .inl rfl
        · rw [h1] at hok; cases hok
      | inr t1 => exact .inr ⟨t1, rfl, h⟩
    cases b with
    | true =>
      have hd : isDenseFrameWord node.frame_start = true := hbEq.symm
      simp only [↓reduceIte] at hs1
      obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
      have hi2Eq : i2 = DENSE_FRAME_MASK := by
        have hdm : nbe.DENSE_FRAME = ok DENSE_FRAME_MASK := by unfold nbe.DENSE_FRAME DENSE_FRAME_MASK; rfl
        rw [hdm] at hi2; exact (Result.ok_injective hi2).symm
      subst hi2Eq
      simp only [lift, bind_ok] at hs1
      obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
      obtain ⟨v0, hv0, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      rcases hres_s1 with h1 | ⟨_, h1, _⟩
      · cases h1
        rw [alloc.vec.Vec.index_slice_index] at hv0
        unfold alloc.vec.Vec.index_usize at hv0
        split at hv0
        · simp at hv0
        · rename_i hget
          cases Result.ok_injective hv0
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
          have hi4Val : i4.val = (node.frame_start &&& ~~~DENSE_FRAME_MASK).val + i1.val := by
            have := UScalar.add_equiv (node.frame_start &&& ~~~DENSE_FRAME_MASK) i1
            rw [hi4] at this; exact this.2.1
          rw [hi4Val, dense_word_clear_mask_val hd] at hget
          exact .dense hcur hnf hd hlt hget
      · cases h1
    | false =>
      have hd : isDenseFrameWord node.frame_start = false := hbEq.symm
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      by_cases hge64 : i1 ≥ 64#u32
      · simp only [hge64, ↓reduceIte] at hs1
        simp only [lift, bind_ok] at hs1
        obtain ⟨en, hen, hs1⟩ := bind_eq_ok hs1
        rw [alloc.vec.Vec.index_slice_index] at hen
        unfold alloc.vec.Vec.index_usize at hen
        split at hen
        · simp at hen
        · rename_i henGet
          cases Result.ok_injective hen
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at henGet
          have hparAt : (⟨self.s, self.env⟩ : Rd).envAt node.parent = some (Rd.EnvCore.ofNode en) := by
            simp [Rd.envAt, henGet]
          obtain ⟨width, hwidth, hs1⟩ := bind_eq_ok hs1
          have hwidthVal : width.val = node.len.val - en.len.val := by
            change UScalar.sub node.len en.len = ok width at hwidth
            unfold UScalar.sub at hwidth
            split at hwidth
            · simp at hwidth
            · cases Result.ok_injective hwidth
              exact Nat.mod_eq_of_lt (by have := node.len.hBounds; omega)
          by_cases hltw : i1 < width
          · simp only [hltw, ↓reduceIte] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            rcases hres_s1 with h1 | ⟨_, h1, _⟩ <;> cases h1
          · simp only [hltw, ↓reduceIte] at hs1
            obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
            have hi4Val : i4.val = i1.val - width.val := by
              change UScalar.sub i1 width = ok i4 at hi4
              unfold UScalar.sub at hi4
              split at hi4
              · simp at hi4
              · cases Result.ok_injective hi4
                exact Nat.mod_eq_of_lt (by have := i1.hBounds; omega)
            obtain ⟨node1, hnode1, hs1⟩ := bind_eq_ok hs1
            rw [alloc.vec.Vec.index_slice_index] at hnode1
            unfold alloc.vec.Vec.index_usize at hnode1
            split at hnode1
            · simp at hnode1
            · rename_i hnode1Get
              cases Result.ok_injective hnode1
              rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnode1Get
              rw [henGet] at hnode1Get; cases hnode1Get
              cases Result.ok_injective hs1
              rcases hres_s1 with h1 | ⟨_, h1, hfCall⟩
              · cases h1
              · cases h1
                cases hrep with
                | root he0 hf0 _ _ => rw [hcur] at he0; cases he0; exact absurd hf0 hnf
                | cons he0 hf0 _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hf0 hnf
                | dense he0 _ hd0 _ _ _ _ _ _ =>
                  rw [hcur] at he0; cases he0
                  change isDenseFrameWord node.frame_start = true at hd0
                  rw [hd] at hd0; cases hd0
                | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
                  rw [hcur] at he0; cases he0
                  change node.len.val ≤ 64 at hle64
                  have : 64 ≤ i1.val := hge64
                  omega
                | @chain _ _ _ _ _ _ tail w0 he0 _ _ _ hw64 _ hparRep htailPos hclen hlen0 _ _ _ =>
                  rw [hcur] at he0; cases he0
                  obtain ⟨pn0, hpn0, _, hplen0⟩ := EnvRep.node hparRep
                  change (⟨self.s, self.env⟩ : Rd).envAt node.parent = some pn0 at hpn0
                  rw [hparAt] at hpn0; cases hpn0
                  change en.len.val = tail.length at hplen0
                  change node.len.val = w0 + tail.length at hlen0
                  have hltPar : i4.val < en.len.val := by
                    have : width.val ≤ i1.val := Nat.not_lt.mp hltw
                    omega
                  have hparCell := ih t self.s self.env c k i0 i4 en res hfCall rfl rfl
                    node.parent _ hparAt hparRep hltPar v hres
                  have hchain := EnvHasCell.chain hcur hnf hd hparAt
                    (by change 0 < en.len.val; omega)
                    (by change 64 + en.len.val ≤ node.len.val; omega)
                    hparCell
                  change EnvHasCell ⟨self.s, self.env⟩ cur (i4.val + (node.len.val - en.len.val)) v at hchain
                  have hiEq : i4.val + (node.len.val - en.len.val) = i1.val := by
                    have : width.val ≤ i1.val := Nat.not_lt.mp hltw
                    omega
                  rwa [hiEq] at hchain
      · simp only [hge64, ↓reduceIte] at hs1
        have hi64 : i1.val < 64 := Nat.lt_of_not_ge hge64
        obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
        have hi2Val : i2.val = 2 ^ i1.val := u64_shift_one_val hi64 hi2
        simp only [lift, bind_ok] at hs1
        by_cases hzero : (node.presence &&& i2) = 0#u64
        · simp only [hzero, ↓reduceIte] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          rcases hres_s1 with h1 | ⟨_, h1, _⟩ <;> cases h1
        · simp only [hzero, ↓reduceIte] at hs1
          obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
          have hi4Val : i4.val = 2 ^ i1.val - 1 := by
            change UScalar.sub i2 1#u64 = ok i4 at hi4
            unfold UScalar.sub at hi4
            split at hi4
            · simp at hi4
            · cases Result.ok_injective hi4
              have hltPow : 2 ^ i1.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi64
              change (i2.val - 1) % 2 ^ 64 = 2 ^ i1.val - 1
              rw [hi2Val, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨i5, hi5, hs1⟩ := bind_eq_ok hs1
          have hi5Val : i5.val = bitsBelow node.presence.val i1.val := by
            rw [u64_count_ones_val hi5]
            change bitsBelow (node.presence.val &&& i4.val) 64 = bitsBelow node.presence.val i1.val
            rw [hi4Val]
            exact bitsBelow_mask_eq node.presence.val i1.val 64 (Nat.le_of_lt hi64)
          obtain ⟨i6, hi6, hs1⟩ := bind_eq_ok hs1
          have hi6Val : i6.val = node.frame_start.val + bitsBelow node.presence.val i1.val := by
            have := UScalar.add_equiv node.frame_start i5
            rw [hi6] at this; rw [this.2.1, hi5Val]
          obtain ⟨v0, hv0, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          rcases hres_s1 with h1 | ⟨_, h1, _⟩
          · cases h1
            rw [alloc.vec.Vec.index_slice_index] at hv0
            unfold alloc.vec.Vec.index_usize at hv0
            split at hv0
            · simp at hv0
            · rename_i hget
              cases Result.ok_injective hv0
              rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val, hi6Val] at hget
              have htb : node.presence.val.testBit i1.val = true := by
                by_contra htf
                apply hzero
                apply UScalar.eq_of_val_eq
                change node.presence.val &&& i2.val = 0
                rw [hi2Val]
                apply Nat.eq_of_testBit_eq
                intro j
                rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases hj : i1.val = j
                · subst hj; simp [Bool.eq_false_iff.mpr htf]
                · simp [hj]
              exact .frame hcur hnf hd hi64 hlt htb hget
          · cases h1
  · have hfs : node.frame_start = nbe.NONE := Decidable.of_not_not hnf
    simp only [hfs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have hlne : node.len ≠ 0#u32 := fun h0 => by rw [h0] at hlt; cases hlt
    by_cases hi0z : i1 = 0#u32
    · simp only [hi0z, ↓reduceIte] at h
      have hok := Result.ok_injective h
      subst hi0z
      rcases hres with h1 | h1
      · rw [h1] at hok; cases hok
      · rw [h1] at hok; cases hok
        exact .consZero hcur hfs hlne
    · simp only [hi0z, ↓reduceIte] at h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi1Pos : 0 < i1.val := by
        by_contra hle; apply hi0z; exact UScalar.eq_of_val_eq (by change i1.val = 0; omega)
      have hi2Val : i2.val = i1.val - 1 := by
        change UScalar.sub i1 1#u32 = ok i2 at hi2
        unfold UScalar.sub at hi2
        split at hi2
        · simp at hi2
        · cases Result.ok_injective hi2
          exact Nat.mod_eq_of_lt (by have := i1.hBounds; omega)
      simp only [lift, bind_ok] at h
      obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
      rw [alloc.vec.Vec.index_slice_index] at hnode1
      unfold alloc.vec.Vec.index_usize at hnode1
      split at hnode1
      · simp at hnode1
      · rename_i hnode1Get
        cases Result.ok_injective hnode1
        rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnode1Get
        have hparAt : (⟨self.s, self.env⟩ : Rd).envAt node.parent = some (Rd.EnvCore.ofNode node1) := by
          simp [Rd.envAt, hnode1Get]
        cases hrep with
        | root he0 _ hl0 _ => rw [hcur] at he0; cases he0; exact absurd hl0 hlne
        | dense he0 hf0 _ _ _ _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hfs hf0
        | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hfs hf0
        | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [hcur] at he0; cases he0; exact absurd hfs hf0
        | @cons _ _ _ _ _ cells he0 _ hlen0 _ _ hparRep =>
          rw [hcur] at he0; cases he0
          obtain ⟨pn0, hpn0, _, hplen0⟩ := EnvRep.node hparRep
          change (⟨self.s, self.env⟩ : Rd).envAt node.parent = some pn0 at hpn0
          rw [hparAt] at hpn0; cases hpn0
          change node1.len.val = cells.length at hplen0
          have hltPar : i2.val < node1.len.val := by
            change node.len.val = cells.length + 1 at hlen0; omega
          have hparCell := ih t self.s self.env c k i0 i2 node1 res h rfl rfl
            node.parent _ hparAt hparRep hltPar v hres
          have hsucc := EnvHasCell.consSucc hcur hfs hlne hparCell
          have hiEq : i2.val + 1 = i1.val := by omega
          rwa [hiEq] at hsucc

/-- `nbe.View.lookup` returning `Ok v` certifies both physical cell membership
(`EnvHasCell`) and semantic cell reading (`σ.cell i = some a ∧ ReadsVal R v a`). -/
theorem view_lookup_spec {e : nbe.Engine} {vw : nbe.View} {env1 : nbe.EnvId} {i : U32}
    {v : nbe.V} {σ : CEnv}
    (hvw : nbe.Engine.view e = ok vw)
    (hch : EnvChainOK (EngineRd e))
    (henv : EnvRep (EngineRd e) env1 σ)
    (h : nbe.View.lookup vw env1 i = ok (.Ok v)) :
    EnvHasCell (EngineRd e) env1 i.val v ∧
    ∃ a, σ.cell i.val = some a ∧ ReadsVal (EngineRd e) v a := by
  cases Result.ok_injective hvw
  unfold nbe.View.lookup at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hnode
  unfold alloc.vec.Vec.index_usize at hnode
  split at hnode
  · simp at hnode
  · rename_i hnodeGet
    cases Result.ok_injective hnode
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnodeGet
    have hcurAt : (EngineRd e).envAt env1 = some (Rd.EnvCore.ofNode node) := by
      simp [Rd.envAt, hnodeGet]
    by_cases hge : i ≥ node.len
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · simp only [hge, ↓reduceIte] at h
      have hlt : i.val < node.len.val := Nat.lt_of_not_ge hge
      have hcell : EnvHasCell (EngineRd e) env1 i.val v := by
        obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
        cases s0 with
        | inr r =>
          have hok : r = .Ok v := Result.ok_injective h
          subst hok
          split at hs0
          · rename_i hi0
            split at hs0
            · rename_i hfs
              have hr := Sum.inr.inj (Result.ok_injective hs0)
              cases hr
              subst hi0
              exact .consZero hcurAt hfs (fun h0 => by change node.len = 0#u32 at h0; rw [h0] at hlt; cases hlt)
            · cases Result.ok_injective hs0
          · cases Result.ok_injective hs0
        | inl _ =>
          obtain ⟨⟨i2, en⟩, hjmp, h⟩ := bind_eq_ok h
          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
          have hres : s1 = Sum.inl (.Ok v) ∨ s1 = Sum.inr v := by
            cases s1 with
            | inl r =>
              have hok := Result.ok_injective h
              exact .inl (congrArg Sum.inl hok)
            | inr v0 =>
              have hok := Result.ok_injective h
              cases hok; exact .inr rfl
          by_cases hcond : i ≥ 4#u32 ∧ node.frame_start = nbe.NONE
          · obtain ⟨hge4, hfs⟩ := hcond
            simp only [hge4, hfs, ↓reduceIte] at hjmp
            obtain ⟨base, hbase, hjmp⟩ := bind_eq_ok hjmp
            rw [alloc.vec.Vec.index_slice_index] at hbase
            unfold alloc.vec.Vec.index_usize at hbase
            split at hbase
            · simp at hbase
            · rename_i hbaseGet
              cases Result.ok_injective hbase
              rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hbaseGet
              have hbaseAt : (EngineRd e).envAt node.base = some (Rd.EnvCore.ofNode base) := by
                simp [Rd.envAt, hbaseGet]
              obtain ⟨run, hrun, hjmp⟩ := bind_eq_ok hjmp
              have hrunVal : run.val = node.len.val - base.len.val := by
                change UScalar.sub node.len base.len = ok run at hrun
                unfold UScalar.sub at hrun
                split at hrun
                · simp at hrun
                · cases Result.ok_injective hrun
                  exact Nat.mod_eq_of_lt (by have := node.len.hBounds; omega)
              by_cases hgerun : i ≥ run
              · simp only [hgerun, ↓reduceIte] at hjmp
                obtain ⟨i5, hi5, hjmp⟩ := bind_eq_ok hjmp
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hjmp)
                have hi5Val : i5.val = i.val - run.val := by
                  change UScalar.sub i run = ok i5 at hi5
                  unfold UScalar.sub at hi5
                  split at hi5
                  · simp at hi5
                  · cases Result.ok_injective hi5
                    exact Nat.mod_eq_of_lt (by have := i.hBounds; omega)
                have hlne : node.len ≠ 0#u32 := fun h0 => by rw [h0] at hlt; cases hlt
                obtain ⟨⟨_, hbaseRep⟩, hlift⟩ :=
                  envChain_base_walk hch (node.len.val - base.len.val)
                    hcurAt hfs hlne hbaseAt rfl henv
                have hltBase : i5.val < base.len.val := by
                  have : run.val ≤ i.val := hgerun
                  omega
                have hbaseCell := lookup_loop_spec _ _ _ _ _ _ _ _ _ _ hs1 rfl rfl
                  node.base _ hbaseAt hbaseRep hltBase v hres
                have hlifted := hlift i5.val v hbaseCell
                have hiEq : i5.val + (node.len.val - base.len.val) = i.val := by
                  have : run.val ≤ i.val := hgerun
                  omega
                rwa [hiEq] at hlifted
              · simp only [hgerun, ↓reduceIte] at hjmp
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hjmp)
                exact lookup_loop_spec _ _ _ _ _ _ _ _ _ _ hs1 rfl rfl
                  env1 σ hcurAt henv hlt v hres
          · have hstay : i = i2 ∧ node = en := by
              by_cases hge4 : i ≥ 4#u32
              · have hfs : node.frame_start ≠ nbe.NONE := fun h0 => hcond ⟨hge4, h0⟩
                simp only [hge4, hfs, ↓reduceIte] at hjmp
                exact Prod.mk.inj (Result.ok_injective hjmp)
              · simp only [hge4, ↓reduceIte] at hjmp
                exact Prod.mk.inj (Result.ok_injective hjmp)
            obtain ⟨rfl, rfl⟩ := hstay
            exact lookup_loop_spec _ _ _ _ _ _ _ _ _ _ hs1 rfl rfl
              env1 σ hcurAt henv hlt v hres
      exact ⟨hcell, hcell.reads henv⟩

/-! ### 3. Application spine peeling (`PeelApps` and `nbe.View.peel_apps`) -/

/-- `PeelApps W e head args` holds when `e` is the iterated application of `head`
to `args.reverse` (so `args` is outermost-first, matching `nbe.View.peel_apps`). -/
inductive PeelApps (W : World) : U32 → U32 → List U32 → Prop where
  | refl (e : U32) : PeelApps W e e []
  | step {e f a head args} :
      W.node e = some (.App f a) →
      PeelApps W f head args →
      PeelApps W e head (a :: args)

theorem PeelApps.trans {W : World} {e1 e2 e3 : U32} {xs ys : List U32}
    (h1 : PeelApps W e1 e2 xs) (h2 : PeelApps W e2 e3 ys) :
    PeelApps W e1 e3 (xs ++ ys) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hn _ ih => exact .step hn (ih h2)

theorem Derives.applySpine_append_inv {W : World} {Δ : Ctx} {f : CVal}
    {xs ys : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine f (xs ++ ys) r)) :
    ∃ mid, Derives W Δ (.applySpine f xs mid) ∧ Derives W Δ (.applySpine mid ys r) := by
  induction xs generalizing f with
  | nil => exact ⟨f, .applySpineNil, h⟩
  | cons a xs ih =>
    simp only [List.cons_append] at h
    cases h with
    | applySpineCons happ hrest =>
      obtain ⟨mid, h1, h2⟩ := ih hrest
      exact ⟨mid, .applySpineCons happ h1, h2⟩

private theorem forall₂_snoc_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [a]) ys) :
    ∃ ysInit b, ys = ysInit ++ [b] ∧ List.Forall₂ R xs ysInit ∧ R a b := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons ha hnil =>
      cases hnil
      exact ⟨[], _, rfl, .nil, ha⟩
  | cons x xs ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨ysInit, b, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: ysInit, b, rfl, .cons hx h1, h2⟩

/-- Reconstruct `Derives W Δ (.eval σ e R)` from `PeelApps W e head revArgs`,
evaluating `head` to `F`, evaluating `revArgs.reverse` pointwise to `vals`,
and applying `applySpine F vals R`. -/
theorem Derives.eval_of_peelApps {W : World} {Δ : Ctx} {σ : CEnv}
    {e head : U32} {revArgs : List U32} {F R : CVal} {vals : List CVal}
    (hpeel : PeelApps W e head revArgs)
    (hhead : Derives W Δ (.eval σ head F))
    (hargs : List.Forall₂ (fun a v => Derives W Δ (.eval σ a v)) revArgs.reverse vals)
    (hsp : Derives W Δ (.applySpine F vals R)) :
    Derives W Δ (.eval σ e R) := by
  induction hpeel generalizing R vals with
  | refl _ =>
    cases hargs
    cases hsp
    exact hhead
  | @step e f a head rest hn _ ih =>
    rw [List.reverse_cons] at hargs
    obtain ⟨valsInit, A, rfl, hinit, hA⟩ := forall₂_snoc_inv hargs
    obtain ⟨F', hspInit, hspLast⟩ := Derives.applySpine_append_inv hsp
    have hF' : Derives W Δ (.eval σ f F') := ih hhead hinit hspInit
    cases hspLast with
    | applySpineCons happ hnil =>
      cases hnil
      exact .app hn hF' hA happ

private theorem peel_apps_loop0_loop0_spec {W : World} (self : nbe.View)
    (hnode : ∀ x nd, nbe.View.node self x = ok nd → W.node x = some nd)
    (t : term.Terms) (s : nbe.Store) (e1 : env.Environment)
    (c : synthetic.Context) (k : nbe.Known)
    (ht : t = self.t) (hs : s = self.s) (he1 : e1 = self.env)
    (hc : c = self.context) (hk : k = self.known) :
    ∀ (e : U32) (spill : alloc.vec.Vec U32)
      (res : U32 × alloc.vec.Vec U32),
      nbe.View.peel_apps_loop0_loop0 self e t s e1 c k spill = ok res →
      ∃ extra : List U32,
        res.2.val = spill.val ++ extra ∧
        PeelApps W e res.1 extra ∧
        (∃ nd, W.node res.1 = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  subst ht; subst hs; subst he1; subst hc; subst hk
  partial_induct nbe.View.peel_apps_loop0_loop0
  intro fn ih e spill res h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hwn : W.node e = some nd := hnode e nd hnd
  cases nd with
  | App f a =>
    obtain ⟨spill1, hpush, h⟩ := bind_eq_ok h
    have hsp1Val : spill1.val = spill.val ++ [a] := by
      unfold alloc.vec.Vec.push at hpush
      dsimp only at hpush
      split at hpush
      · cases Result.ok_injective hpush; simp
      · simp at hpush
    obtain ⟨extra, hval, hpeel, hnotApp⟩ := ih f spill1 res h
    refine ⟨a :: extra, ?_, .step hwn hpeel, hnotApp⟩
    rw [hval, hsp1Val, List.append_assoc, List.singleton_append]
  | Bound _ | Free _ | «Sort» _ | Const _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ | Proj _ _ _ =>
    cases Result.ok_injective h
    exact ⟨[], by simp, .refl e, _, hwn, fun _ _ hne => by cases hne⟩

private theorem array_update_take {α : Type} {m : Usize} {buf buf1 : Array α m} {n : Usize} {a : α}
    (hlt : n.val < m.val)
    (h : Array.update buf n a = ok buf1) :
    buf1.val.take (n.val + 1) = buf.val.take n.val ++ [a] := by
  unfold Array.update at h
  have hlen : buf.val.length = m.val := buf.property
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp only [Array.from_val]
    apply List.ext_getElem
    · simp [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt hlt),
        Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    · intro i hi1 hi2
      rw [List.getElem_take, List.getElem_set]
      have hlenTake : (buf.val.take n.val).length = n.val :=
        List.length_take_of_le (Nat.le_of_lt (hlt.trans_eq hlen.symm))
      by_cases hni : n.val = i
      · subst hni
        simp only [↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp [hlenTake]
      · simp only [hni, ↓reduceIte]
        have hiLt : i < n.val := by
          simp only [List.length_take, List.length_set, hlen] at hi1; omega
        rw [List.getElem_append_left (by omega), List.getElem_take]

private theorem peel_apps_loop0_spec {W : World} (self : nbe.View)
    (hnode : ∀ x nd, nbe.View.node self x = ok nd → W.node x = some nd)
    (t : term.Terms) (s : nbe.Store) (e1 : env.Environment)
    (c : synthetic.Context) (k : nbe.Known) (spill : alloc.vec.Vec U32)
    (ht : t = self.t) (hs : s = self.s) (he1 : e1 = self.env)
    (hc : c = self.context) (hk : k = self.known) (hspill : spill.val = []) :
    ∀ (e : U32) (buf : Array U32 16#usize) (n : Usize)
      (res : U32 × Slice U32 × Array U32 16#usize × alloc.vec.Vec U32),
      nbe.View.peel_apps_loop0 self e t s e1 c k buf spill n = ok res →
      n.val ≤ 16 →
      ∃ extra : List U32,
        res.2.1.val = buf.val.take n.val ++ extra ∧
        PeelApps W e res.1 extra ∧
        (∃ nd, W.node res.1 = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  subst ht; subst hs; subst he1; subst hc; subst hk
  partial_induct nbe.View.peel_apps_loop0
  intro fn ih e buf n res h hle
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hwn : W.node e = some nd := hnode e nd hnd
  cases nd with
  | App f a =>
    by_cases hfull : n = nbe.SPINE
    · simp only [hfull, ↓reduceIte, lift, bind_ok] at h
      have hn16 : n.val = 16 := by rw [hfull]; unfold nbe.SPINE; rfl
      obtain ⟨spill1, hext, h⟩ := bind_eq_ok h
      have hsp1Val : spill1.val = buf.val := by
        unfold alloc.vec.Vec.extend_from_slice at hext
        split at hext
        · obtain ⟨cloned, hcl, hext⟩ := bind_eq_ok hext
          cases Result.ok_injective hext
          have hclEq : ∀ (xs : List U32) (ys : { l' : List U32 // l'.length = xs.length }),
              List.clone core.clone.CloneU32.clone xs = ok ys → ys.val = xs := by
            intro xs
            induction xs with
            | nil => intro ys h0; cases Result.ok_injective h0; rfl
            | cons x xs ihx =>
              intro ys h0
              unfold List.clone List.mapM_with_length at h0
              obtain ⟨ys', hys', h0⟩ := bind_eq_ok h0
              obtain ⟨y, hy, h0⟩ := bind_eq_ok h0
              have hyEq : y = x := (Result.ok_injective hy).symm
              cases Result.ok_injective h0
              exact congrArg₂ List.cons hyEq (ihx ys' hys')
          have hclVal := hclEq (Array.to_slice buf).val cloned hcl
          simp [hspill, hclVal, Array.to_slice]
        · simp at hext
      obtain ⟨⟨e2, spill2⟩, hloop, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨extra, hval, hpeel, hnotApp⟩ :=
        peel_apps_loop0_loop0_spec self hnode self.t self.s self.env self.context self.known
          rfl rfl rfl rfl rfl e spill1 (e2, spill2) hloop
      have htake16 : buf.val.take n.val = buf.val := by
        rw [hn16, List.take_of_length_le (by rw [buf.property]; rfl)]
      refine ⟨extra, ?_, hpeel, hnotApp⟩
      simpa [alloc.vec.Vec.deref, htake16, hsp1Val] using hval
    · simp only [hfull, ↓reduceIte] at h
      have hlt16 : n.val < 16 := by
        have hne : n.val ≠ 16 := fun h16 =>
          hfull (UScalar.eq_of_val_eq (h16.trans (by unfold nbe.SPINE; rfl)))
        omega
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
      have hn2Val : n2.val = n.val + 1 := by
        have := UScalar.add_equiv n 1#usize
        rw [hn2] at this; exact this.2.1
      have htake := array_update_take hlt16 ha1
      obtain ⟨extra, hval, hpeel, hnotApp⟩ :=
        ih f a1 n2 res h (by omega)
      refine ⟨a :: extra, ?_, .step hwn hpeel, hnotApp⟩
      rw [hval, hn2Val, htake, List.append_assoc, List.singleton_append]
  | Bound _ | Free _ | «Sort» _ | Const _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ | Proj _ _ _ =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs1Val : s1.val = buf.val.take n.val := by
      rw [Array.index_SliceIndexRangeToUsizeSlice] at hs1
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs1
      split at hs1
      · cases Result.ok_injective hs1
        simp [Array.to_slice, List.slice]
      · simp at hs1
    exact ⟨[], by simpa using hs1Val, .refl e, _, hwn, fun _ _ hne => by cases hne⟩

/-- `nbe.View.peel_apps` with empty `spill` returns `(head, args)` satisfying
`PeelApps W e head args.val` and `head` is not an `App` node. -/
theorem view_peel_apps_spec {W : World} {vw : nbe.View} {e head : U32}
    {buf buf1 : Array U32 16#usize} {spill spill1 : alloc.vec.Vec U32}
    {args : Slice U32}
    (hnode : ∀ x nd, nbe.View.node vw x = ok nd → W.node x = some nd)
    (hspill : spill.val = [])
    (h : nbe.View.peel_apps vw e buf spill = ok ((head, args), (buf1, spill1))) :
    PeelApps W e head args.val ∧
    (∃ nd, W.node head = some nd ∧ ∀ f a, nd ≠ .App f a) := by
  unfold nbe.View.peel_apps at h
  obtain ⟨⟨head0, args0, buf0, spill0⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨extra, hval, hpeel, hnotApp⟩ :=
    peel_apps_loop0_spec vw hnode vw.t vw.s vw.env vw.context vw.known spill
      rfl rfl rfl rfl rfl hspill e buf 0#usize (head0, args0, buf0, spill0) hloop (by decide)
  have heq : args0.val = extra := by simpa using hval
  exact ⟨heq ▸ hpeel, hnotApp⟩

end Layered.Nbe
