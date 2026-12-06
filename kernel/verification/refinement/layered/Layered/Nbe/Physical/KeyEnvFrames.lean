import Layered.Nbe.Physical.Inv
import Layered.Nbe.LookupPeelBE
import Layered.Nbe.SpineNeutralBE

/-!
# Batch A2 Part 1: Bit-Mask Pruning, `intern_frame`, `collect_values_slice`, `prune`, `masked_key`

Proves:
- Bit-manipulation helpers (`maskIndices`, `maskIndices_at`, `maskIndices_clear`, `bitsBelow_maskIndices`,
  `u64_trailing_zeros_val`, `u64_leading_zeros_bound`, `u64_count_ones_eq_maskIndices_len`),
- `CEnv.sparseWindow` and `sparse_window_frame` (building `EnvRep` for pruned `frame` and `chain` nodes),
- `intern_frame_spec` (preserving `Inv`, `FrameIdsOK`, `EnvOriginOK`, `EnvsReadOK`),
- `collect_values_slice_spec` (all 3 loops: `loop0`, `loop0_loop0`, `loop0_loop1`),
- `prune_spec` (mutating only `pruned`/`pruned_before`, preserving `EngineRd` and `PrunedCacheOK`),
- `masked_key_spec`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Bit-Mask, `maskIndices`, and `U64` Helpers -/

/-- Selected variable indices in increasing order within `[0, width)`. -/
def maskIndices (width mask : Nat) : List Nat :=
  (List.range width).filter (mask.testBit ·)

theorem maskIndices_mem {width mask i : Nat} :
    i ∈ maskIndices width mask ↔ i < width ∧ mask.testBit i = true := by
  simp [maskIndices]

theorem maskIndices_length_eq_bitsBelow (width mask : Nat) :
    (maskIndices width mask).length = bitsBelow mask width := rfl

theorem maskIndices_at {width mask i : Nat} (hi : i < width) (hb : mask.testBit i = true) :
    (maskIndices width mask)[bitsBelow mask i]? = some i := by
  induction width with
  | zero => omega
  | succ w ih =>
    by_cases hlt : i < w
    · have hrec := ih hlt
      have hidx := (List.getElem?_eq_some_iff.mp hrec).1
      simp only [maskIndices, List.range_succ, List.filter_append] at hrec hidx ⊢
      rw [List.getElem?_append_left hidx]
      exact hrec
    · have heq : i = w := by omega
      subst heq
      simp [maskIndices, List.range_succ, List.filter_append, hb, bitsBelow]

theorem maskIndices_pairwise (width mask : Nat) :
    (maskIndices width mask).Pairwise (· < ·) := by
  induction width with
  | zero => simp [maskIndices]
  | succ w ih =>
    simp only [maskIndices, List.range_succ, List.filter_append]
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · by_cases hb : mask.testBit w = true <;> simp [hb]
    · intro a ha b hb
      have haw : a < w := (List.mem_filter.mp ha).1 |> List.mem_range.mp
      by_cases hbw : mask.testBit w = true
      · simp only [List.filter_cons, hbw, ↓reduceIte, List.filter_nil, List.mem_singleton] at hb
        omega
      · simp [hbw] at hb

theorem bitsBelow_maskIndices {width mask k i : Nat}
    (hget : (maskIndices width mask)[k]? = some i) :
    bitsBelow mask i = k := by
  have hmem : i ∈ maskIndices width mask := List.mem_of_getElem? hget
  obtain ⟨hi, hb⟩ := maskIndices_mem.mp hmem
  have hget2 := maskIndices_at hi hb
  have hlt1 : k < (maskIndices width mask).length := (List.getElem?_eq_some_iff.mp hget).1
  have hlt2 : bitsBelow mask i < (maskIndices width mask).length := (List.getElem?_eq_some_iff.mp hget2).1
  have hnodup : (maskIndices width mask).Nodup :=
    (maskIndices_pairwise width mask).imp (fun h => Nat.ne_of_lt h)
  have hval : (maskIndices width mask)[k]'hlt1 = (maskIndices width mask)[bitsBelow mask i]'hlt2 := by
    have h1 := List.getElem?_eq_getElem hlt1
    have h2 := List.getElem?_eq_getElem hlt2
    rw [h1] at hget; rw [h2] at hget2
    exact (Option.some.inj hget).trans (Option.some.inj hget2).symm
  exact ((List.Nodup.getElem_inj_iff hnodup).mp hval).symm

theorem maskIndices_succ (width mask : Nat) :
    maskIndices (width + 1) mask =
      (if mask % 2 = 1 then [0] else []) ++ (maskIndices width (mask / 2)).map Nat.succ := by
  simp only [maskIndices, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have heq : (List.range width).filter ((mask.testBit ·) ∘ Nat.succ) =
      (List.range width).filter ((mask / 2).testBit ·) := by
    apply List.filter_congr
    intro i _
    simp [Function.comp, Nat.testBit_succ]
  rw [heq]
  rcases Nat.mod_two_eq_zero_or_one mask with h | h <;> simp [Nat.testBit_zero, h]

theorem maskIndices_clear {width mask : Nat} (hb : mask < 2 ^ width) (hz : 0 < mask) :
    maskIndices width mask = StdModel.trailingZeros width mask ::
      maskIndices width (mask &&& (mask - 1)) := by
  induction width generalizing mask with
  | zero => simp at hb; omega
  | succ width ih =>
    have hq : mask / 2 < 2 ^ width := by rw [Nat.pow_succ] at hb; omega
    by_cases heven : mask % 2 = 0
    · have hqp : 0 < mask / 2 := by omega
      have hclear : (mask &&& (mask - 1)) / 2 = (mask / 2) &&& (mask / 2 - 1) := by
        rw [Nat.and_div_two, show (mask - 1) / 2 = mask / 2 - 1 by omega]
      have hbit : (mask &&& (mask - 1)) % 2 = 0 := by
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, heven]
        omega
      rw [maskIndices_succ, maskIndices_succ, hclear, hbit]
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, List.nil_append, ih hq hqp,
        List.map_cons, StdModel.trailingZeros, heven, Nat.succ_eq_add_one, Nat.add_comm]
    · have hodd : mask % 2 = 1 := by omega
      have hclear : (mask &&& (mask - 1)) / 2 = mask / 2 := by
        rw [Nat.and_div_two, show (mask - 1) / 2 = mask / 2 by omega, Nat.and_self]
      have hbit : (mask &&& (mask - 1)) % 2 = 0 := by
        have hm : (mask - 1) % 2 = 0 := by omega
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, hm]
        omega
      rw [maskIndices_succ, maskIndices_succ, hclear, hbit]
      simp [StdModel.trailingZeros, hodd]

theorem trailingZeros_le {width mask i : Nat} (hi : i < width)
    (hb : mask.testBit i = true) : StdModel.trailingZeros width mask ≤ i := by
  induction width generalizing mask i with
  | zero => omega
  | succ width ih =>
    by_cases heven : mask % 2 = 0
    · simp only [StdModel.trailingZeros, heven, ↓reduceIte]
      cases i with
      | zero => simp [Nat.testBit_zero, heven] at hb
      | succ i =>
        have hrec := ih (mask := mask / 2) (i := i) (by omega)
          (by simpa only [Nat.testBit_succ] using hb)
        omega
    · simp [StdModel.trailingZeros, heven]

theorem maskIndices_add (a b mask : Nat) :
    maskIndices (a + b) mask = maskIndices a mask ++
      (maskIndices b (mask >>> a)).map (a + ·) := by
  simp only [maskIndices, List.range_add, List.filter_append, List.filter_map]
  congr 2
  apply List.filter_congr
  intro i _
  simp [Nat.testBit_shiftRight]

theorem maskIndices_truncate {a b mask : Nat} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → mask.testBit i = false) : maskIndices b mask = maskIndices a mask := by
  rw [show b = a + (b - a) by omega, maskIndices_add]
  have hempty : maskIndices (b - a) (mask >>> a) = [] := by
    simp only [maskIndices, List.filter_eq_nil_iff, List.mem_range]
    intro i _
    simp [Nat.testBit_shiftRight, hz (a + i) (by omega)]
  simp [hempty]

theorem maskIndices_shift {width offset mask : Nat} (hoff : offset ≤ width)
    (hb : mask < 2 ^ width) (hlo : ∀ i ∈ maskIndices width mask, offset ≤ i) :
    maskIndices width mask = (maskIndices width (mask >>> offset)).map (offset + ·) := by
  have hlozero : maskIndices offset mask = [] := by
    simp only [maskIndices, List.filter_eq_nil_iff, List.mem_range]
    intro i hi hbit
    have hm : i ∈ maskIndices width mask := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hbit⟩
    have := hlo i hm
    omega
  have hhi : maskIndices width (mask >>> offset) = maskIndices (width - offset) (mask >>> offset) := by
    apply maskIndices_truncate (by omega)
    intro i hi
    rw [Nat.testBit_shiftRight]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
  conv_lhs => rw [show width = offset + (width - offset) by omega, maskIndices_add]
  rw [hlozero, List.nil_append, hhi]

theorem u64_trailing_zeros_val {m : U64} {r : U32}
    (h : core.num.U64.trailing_zeros m = ok r) :
    r.val = StdModel.trailingZeros 64 m.val := by
  unfold core.num.U64.trailing_zeros at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [U64.numBits]
  · simp at h

theorem u64_sub_one_and_val {m m1 m2 : U64} (hne : m ≠ 0#u64)
    (hsub : m - 1#u64 = ok m1) (hand : m &&& m1 = m2) :
    m2.val = m.val &&& (m.val - 1) := by
  have hpos : 0 < m.val := by
    by_contra h0
    exact hne (UScalar.eq_of_val_eq (by change m.val = 0; omega))
  have hm1 : m1.val = m.val - 1 := by
    have hs : UScalar.sub m 1#u64 = ok m1 := hsub
    unfold UScalar.sub at hs
    split at hs
    · rename_i hlt; change m.val < 1 at hlt; omega
    · cases Result.ok_injective hs
      change (m.val - 1) % 2 ^ 64 = m.val - 1
      have hmLt : m.val < 2 ^ 64 := by simpa [UScalarTy.U64_numBits_eq] using m.hBounds
      exact Nat.mod_eq_of_lt (by omega)
  rw [← hand, UScalar.val_and, hm1]

theorem u64_leading_zeros_bound {m : U64} {len : U32}
    (h : (64#u32 - core.num.U64.leading_zeros m : Result U32) = ok len) :
    len.val ≤ 64 ∧ m.val < 2 ^ len.val := by
  have hlt64 : m.val < 2 ^ 64 := by simpa [UScalarTy.U64_numBits_eq] using m.hBounds
  have hsub : UScalar.sub 64#u32 (core.num.U64.leading_zeros m) = ok len := h
  unfold UScalar.sub at hsub
  split at hsub
  · simp at hsub
  · rename_i hge
    cases Result.ok_injective hsub
    have hnot : ¬ (64 < (core.num.U64.leading_zeros m).val) := hge
    have hlenVal : (64 - (core.num.U64.leading_zeros m).val) % 2 ^ 32 =
        64 - (core.num.U64.leading_zeros m).val :=
      Nat.mod_eq_of_lt (by omega)
    change (64 - (core.num.U64.leading_zeros m).val) % 2 ^ 32 ≤ 64 ∧
      m.val < 2 ^ ((64 - (core.num.U64.leading_zeros m).val) % 2 ^ 32)
    rw [hlenVal]
    refine ⟨by omega, ?_⟩
    by_cases hm0 : m.val = 0
    · rw [hm0]; exact Nat.two_pow_pos _
    · have hlogLt : Nat.log 2 m.val < 64 := Nat.log_lt_of_lt_pow hm0 hlt64
      have hzeros : (core.num.U64.leading_zeros m).val = 64 - Nat.log 2 m.val - 1 := by
        unfold core.num.U64.leading_zeros Aeneas.Std.BitVec.leadingZeros
        have hdiff : ¬ (m.bv = 0) := fun hz => hm0 (congrArg BitVec.toNat hz)
        simp only [hdiff, ↓reduceIte, UScalar.val]
        change (64 - Nat.log 2 m.val - 1) % 2 ^ 32 = 64 - Nat.log 2 m.val - 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hzeros]
      have heq : 64 - (64 - Nat.log 2 m.val - 1) = Nat.log 2 m.val + 1 := by omega
      rw [heq]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m.val

private theorem countOnes_eq_bitsBelow_k (w m : Nat) : StdModel.countOnes w m = bitsBelow m w := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih =>
    simp only [StdModel.countOnes, bitsBelow, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have hmap : ((List.range w).filter (fun x => m.testBit (Nat.succ x))).length =
        ((List.range w).filter (fun x => (m / 2).testBit x)).length := by
      congr 1; apply List.filter_congr; intro x _
      simp [Nat.testBit_succ]
    have hih := ih (m / 2)
    simp only [bitsBelow] at hih
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp only [h, Nat.testBit_zero, show (0 : Nat) ≠ 1 by decide, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_map, Function.comp_def, hmap, hih, Nat.zero_add]
    · simp only [h, Nat.testBit_zero, decide_true, ↓reduceIte, List.length_cons,
        List.length_map, Function.comp_def, hmap, hih]
      omega

theorem u64_count_ones_eq_maskIndices_len {m : U64} {r : U32}
    (h : core.num.U64.count_ones m = ok r) :
    r.val = (maskIndices 64 m.val).length := by
  unfold core.num.U64.count_ones at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact countOnes_eq_bitsBelow_k 64 m.val
  · simp at h

theorem u64_bit_below_count_ones {mask : U64} {i : U32} {p p1 below : U64} {r : U32}
    (hi : i.val < 64)
    (hp : (1#u64 <<< i : Result U64) = ok p)
    (hp1 : p - 1#u64 = ok p1)
    (hbelow : mask &&& p1 = below)
    (hcnt : core.num.U64.count_ones below = ok r) :
    r.val = bitsBelow mask.val i.val := by
  have hpVal : p.val = 2 ^ i.val := by
    change UScalar.shiftLeft 1#u64 i = ok p at hp
    unfold UScalar.shiftLeft at hp
    simp only [UScalarTy.U64_numBits_eq, hi, ↓reduceIte] at hp
    cases Result.ok_injective hp
    have hlt : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi
    change (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  have hp1Val : p1.val = 2 ^ i.val - 1 := by
    have hs : UScalar.sub p 1#u64 = ok p1 := hp1
    unfold UScalar.sub at hs
    have hpos : 1 ≤ p.val := by rw [hpVal]; exact Nat.one_le_two_pow
    split at hs
    · rename_i hlt; change p.val < 1 at hlt; omega
    · cases Result.ok_injective hs
      change (p.val - 1) % 2 ^ 64 = 2 ^ i.val - 1
      have hpLt : p.val < 2 ^ 64 := by simpa [UScalarTy.U64_numBits_eq] using p.hBounds
      rw [Nat.mod_eq_of_lt (by omega), hpVal]
  have hbelowVal : below.val = mask.val &&& (2 ^ i.val - 1) := by
    rw [← hbelow, UScalar.val_and, hp1Val]
  rw [u64_count_ones_eq_maskIndices_len hcnt, maskIndices_length_eq_bitsBelow, hbelowVal]
  simp only [bitsBelow]
  have hsplit : List.range 64 = List.range i.val ++ (List.range (64 - i.val)).map (i.val + ·) :=
    (congrArg List.range (show (64 : Nat) = i.val + (64 - i.val) by omega)).trans
      (@List.range_add i.val (64 - i.val))
  rw [hsplit, List.filter_append, List.length_append]
  have hleft : (List.range i.val).filter (fun x => (mask.val &&& (2 ^ i.val - 1)).testBit x) =
      (List.range i.val).filter (fun x => mask.val.testBit x) := by
    apply List.filter_congr
    intro x hx
    have hxi : x < i.val := List.mem_range.mp hx
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hxi, Bool.and_true]
  have hright : ((List.range (64 - i.val)).map (i.val + ·)).filter
      (fun x => (mask.val &&& (2 ^ i.val - 1)).testBit x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have hnot : ¬ (i.val + y < i.val) := by omega
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hnot, Bool.and_false]
    decide
  rw [hleft, hright, List.length_nil, Nat.add_zero]

theorem u64_testBit_not {x : U64} {j : Nat} (hj : j < 64) :
    (~~~x).val.testBit j = !(x.val.testBit j) := by
  have hbv : (~~~x).bv = ~~~x.bv := rfl
  change (~~~x).bv.getLsbD j = !(x.bv.getLsbD j)
  rw [hbv, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]

theorem u64_and_not_zero_subset {m p : U64} (h : (m &&& ~~~p) = 0#u64) :
    ∀ i, i < 64 → m.val.testBit i = true → p.val.testBit i = true := by
  intro i hi hmi
  have h0 : (m &&& ~~~p).val.testBit i = false := by rw [h]; simp
  rw [UScalar.val_and, Nat.testBit_and, u64_testBit_not hi, hmi, Bool.true_and, Bool.not_eq_false'] at h0
  exact h0

theorem u64_shiftRight_u32_val {m r : U64} {k : U32}
    (h : (m >>> k : Result U64) = ok r) :
    k.val < 64 ∧ r.val = m.val >>> k.val := by
  change UScalar.shiftRight m k = ok r at h
  unfold UScalar.shiftRight at h
  split at h
  · rename_i hlt
    cases Result.ok_injective h
    exact ⟨hlt, rfl⟩
  · simp at h

theorem u64_shiftRight_i32_one_val {m r : U64}
    (h : (m >>> 1#i32 : Result U64) = ok r) :
    r.val = m.val >>> 1 := by
  change UScalar.shiftRight_IScalar m 1#i32 = ok r at h
  unfold UScalar.shiftRight_IScalar at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

theorem u64_and_one_val (m : U64) :
    ((m &&& 1#u64) != 0#u64) = true ↔ m.val % 2 = 1 := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    have hval : (m &&& 1#u64).val ≠ 0 := fun h0 => hne (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hval
    change m.val &&& 1 ≠ 0 at hval
    rw [Nat.and_one_is_mod] at hval
    omega
  · intro hodd h0
    have := congrArg UScalar.val h0
    rw [UScalar.val_and] at this
    change m.val &&& 1 = 0 at this
    rw [Nat.and_one_is_mod] at this
    omega

/-! ### 2. `CEnv.sparseWindow` and `sparse_window_frame` -/

/-- A pruned slice of `σ` over `[base, base + width)`, keeping only indices in `indices`. -/
def _root_.Layered.Nbe.CEnv.sparseWindow (σ : CEnv) (indices : List Nat) (base width : Nat) : CEnv :=
  .mk σ.substOpt ((List.range width).map fun i => if base + i ∈ indices then σ.cell (base + i) else none)

theorem _root_.Layered.Nbe.CEnv.sparseWindow_length (σ : CEnv) (indices : List Nat) (base width : Nat) :
    (σ.sparseWindow indices base width).cells.length = width := by
  simp [CEnv.sparseWindow, CEnv.cells]

theorem _root_.Layered.Nbe.CEnv.sparseWindow_get {σ : CEnv} {indices : List Nat} {base width i : Nat} (hi : i < width) :
    (σ.sparseWindow indices base width).cells[i]? =
      some (if base + i ∈ indices then σ.cell (base + i) else none) := by
  simp [CEnv.sparseWindow, CEnv.cells, hi]

theorem _root_.Layered.Nbe.CEnv.sparseWindow_cell {σ : CEnv} {indices : List Nat} {base width i : Nat} :
    (σ.sparseWindow indices base width).cell i =
      if i < width ∧ base + i ∈ indices then σ.cell (base + i) else none := by
  by_cases hi : i < width
  · simp only [CEnv.cell, CEnv.sparseWindow_get hi, Option.join_some, hi, true_and]
  · have hnone : (σ.sparseWindow indices base width).cells[i]? = none :=
      List.getElem?_eq_none (by rw [CEnv.sparseWindow_length]; omega)
    simp [CEnv.cell, hnone, hi]

theorem _root_.Layered.Nbe.CEnv.sparseWindow_append (σ : CEnv) (indices : List Nat) (base left right : Nat) :
    (σ.sparseWindow indices base left).cells ++ (σ.sparseWindow indices (base + left) right).cells =
      (σ.sparseWindow indices base (left + right)).cells := by
  apply List.ext_getElem
  · simp [CEnv.sparseWindow_length]
  · intro i hi1 hi2
    have hi : i < left + right := by simpa [CEnv.sparseWindow_length] using hi2
    by_cases hlt : i < left
    · have h1 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base) (width := left) hlt
      have h2 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base) (width := left + right) hi
      have hL : ((σ.sparseWindow indices base left).cells ++
          (σ.sparseWindow indices (base + left) right).cells)[i]? =
          (σ.sparseWindow indices base (left + right)).cells[i]? := by
        rw [List.getElem?_append_left (by rw [CEnv.sparseWindow_length]; exact hlt), h1, h2]
      exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hL)
    · have hr : i - left < right := by omega
      have h1 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base + left) (width := right) hr
      have h2 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base) (width := left + right) hi
      have hR : ((σ.sparseWindow indices base left).cells ++
          (σ.sparseWindow indices (base + left) right).cells)[i]? =
          (σ.sparseWindow indices base (left + right)).cells[i]? := by
        rw [List.getElem?_append_right (by rw [CEnv.sparseWindow_length]; omega),
          CEnv.sparseWindow_length, h1, h2, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
      exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hR)

/-- A packed non-dense frame node represents `σ.sparseWindow indices base (width + tail)`. -/
theorem sparse_window_frame {R R' : Rd} {source target : nbe.EnvId} {σ : CEnv}
    {indices : List Nat} {base width tail : Nat} {node : Rd.EnvCore} {fr : FrameRegion}
    (hsrc : EnvRep R source σ) (hx : StoreExtends R R')
    (hnd : R'.envAt target = some node)
    (hframed : node.frame_start ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord node.frame_start = false)
    (hreg : node.region = fr)
    (hsub : R'.SubstOptReads node.subst σ.substOpt)
    (hlen : node.len.val = width + tail)
    (hbits : ∀ i, i < width → (fr.mask.val.testBit i = true ↔ base + i ∈ indices))
    (hcap : ∀ i, i < width → fr.mask.val.testBit i = true →
      ∃ v, frameValue R'.s fr i = some v ∧ EnvHasCell R source (base + i) v)
    (hlast : tail = 0 → width ≤ 64 ∧ fr.mask.val < 2 ^ width)
    (hcont : 0 < tail → 64 ≤ width ∧ EnvRep R' node.parent (σ.sparseWindow indices (base + width) tail)) :
    EnvRep R' target (σ.sparseWindow indices base (width + tail)) := by
  let cells := (σ.sparseWindow indices base width).cells
  have hclen : cells.length = width := CEnv.sparseWindow_length _ _ _ _
  have hholes : ∀ i, i < cells.length → (cells[i]? = some none ↔ fr.mask.val.testBit i = false) := by
    intro i hi
    rw [hclen] at hi
    rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi]
    by_cases hsel : base + i ∈ indices
    · have hbit := (hbits i hi).mpr hsel
      obtain ⟨v, _, hcell⟩ := hcap i hi hbit
      obtain ⟨a, hσc, _⟩ := hcell.reads hsrc
      simp only [hsel, ↓reduceIte, hσc, Option.some.injEq, reduceCtorEq, hbit, Bool.true_eq_false]
    · have hbit : fr.mask.val.testBit i = false :=
        Bool.eq_false_iff.mpr (fun ht => hsel ((hbits i hi).mp ht))
      simp only [hsel, ↓reduceIte, hbit]
  have havail : ∀ i a, cells[i]? = some (some a) → (frameValue R'.s fr i).isSome := by
    intro i a hp
    have hi : i < width := by rw [← hclen]; exact (List.getElem?_eq_some_iff.mp hp).1
    have hsel : base + i ∈ indices := by
      rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi] at hp
      split at hp
      · assumption
      · cases hp
    obtain ⟨v, hst, _⟩ := hcap i hi ((hbits i hi).mpr hsel)
    exact Option.isSome_iff_exists.mpr ⟨v, hst⟩
  have hvals : ∀ i a, cells[i]? = some (some a) → ∀ v, frameValue R'.s fr i = some v → ReadsVal R' v a := by
    intro i a hp v hst
    have hi : i < width := by rw [← hclen]; exact (List.getElem?_eq_some_iff.mp hp).1
    rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi] at hp
    split at hp
    · rename_i hsel
      obtain ⟨v0, hst0, hcell⟩ := hcap i hi ((hbits i hi).mpr hsel)
      cases hst.symm.trans hst0
      obtain ⟨b, hσc, hrb⟩ := hcell.reads hsrc
      cases (Option.some.inj hp).symm.trans hσc
      exact hrb.mono hx
    · cases hp
  by_cases hempty : tail = 0
  · subst hempty
    simp only [Nat.add_zero]
    change EnvRep R' target (.mk σ.substOpt cells)
    have hterm := hlast rfl
    exact Reads.frame hnd hframed hnotDense hreg (by simpa only [hlen, Nat.add_zero] using hterm.2)
      hsub (by simpa only [hlen, Nat.add_zero] using hclen) hholes havail hvals
      (by simpa only [hlen, Nat.add_zero] using hterm.1)
  · have hpos : 0 < tail := by omega
    obtain ⟨hwide, hpar⟩ := hcont hpos
    have hch := Reads.chain hnd hframed hnotDense hreg hwide hsub hpar
      (by simp; exact hpos) hclen
      (by simp; exact hlen) hholes havail hvals
    change EnvRep R' target (.mk σ.substOpt
      ((σ.sparseWindow indices base width).cells ++ (σ.sparseWindow indices (base + width) tail).cells)) at hch
    rw [CEnv.sparseWindow_append] at hch
    exact hch

/-! ### 3. `intern_frame_spec` -/

private theorem vec_index_usize_eq_k {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

private theorem vec_index_range_eq_k {α : Type} {v : alloc.vec.Vec α} {s e : Usize} {sl : Slice α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v { start := s, «end» := e } = ok sl) :
    s.val ≤ e.val ∧ e.val ≤ v.val.length ∧
    sl.val.length = e.val - s.val ∧
    ∀ (k : Nat) (hk : k < sl.val.length), v.val[s.val + k]? = some (sl.val[k]'hk) := by
  obtain ⟨hle1, hle2, hsl⟩ := vec_index_range_spec h
  have hlen : sl.val.length = e.val - s.val := by
    rw [hsl, List.length_take, List.length_drop]; omega
  refine ⟨hle1, hle2, hlen, fun k hk => ?_⟩
  have hlt : s.val + k < v.val.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  have hk' : k < ((v.val.drop s.val).take (e.val - s.val)).length := by rw [← hsl]; exact hk
  have heq : sl.val[k]'hk = ((v.val.drop s.val).take (e.val - s.val))[k]'hk' := by
    congr 1
  rw [heq, List.getElem_take, List.getElem_drop]

private theorem intern_frame_match {envs : alloc.vec.Vec nbe.EnvNode} {subst : U32} {m : U64}
    {fv : alloc.vec.Vec nbe.V} {captured : Slice nbe.V} {f : nbe.EnvId}
    (h : nbe.Engine.intern_frame.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (envs, subst, m, fv, captured) f = ok true) :
    ∃ fnd, envs.val[f.val]? = some fnd ∧ fnd.subst = subst ∧ fnd.presence = m ∧
      ∀ (k : Nat) (hk : k < captured.val.length),
        fv.val[fnd.frame_start.val + k]? = some (captured.val[k]'hk) := by
  unfold nbe.Engine.intern_frame.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call at h
  simp only [lift, bind_ok] at h
  obtain ⟨fnd, hfnd, h⟩ := bind_eq_ok h
  have hget := vec_index_usize_eq_k hfnd
  rw [cast_u32_usize_val] at hget
  split at h
  · rename_i hsubEq
    split at h
    · rename_i hmEq
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hs1Eq : s1.val = captured.val := slice_v_eq_true h
      obtain ⟨_, _, _, hsliceAt⟩ := vec_index_range_eq_k hs1
      refine ⟨fnd, hget, hsubEq, hmEq, fun k hk => ?_⟩
      have hk1 : k < s1.val.length := hs1Eq ▸ hk
      have hat := hsliceAt k hk1
      rw [cast_u32_usize_val] at hat
      simpa [hs1Eq] using hat
    · cases Result.ok_injective h
  · cases Result.ok_injective h

private theorem nbe_id_spec_k {n : Usize} {r : U32} (h : nbe.id n = ok r) :
    r.val = n.val ∧ r ≠ nbe.NONE := by
  obtain ⟨hval, hlt⟩ := nbe_id_spec h
  have hmax : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hnoneVal : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
  exact ⟨hval, fun heq => by have := congrArg UScalar.val heq; omega⟩

private theorem vec_push_val_k {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

theorem frame_id_not_dense {n : Usize} {start : U32} (h : nbe.frame_id n = ok start) :
    start.val = n.val ∧ start ≠ nbe.NONE ∧ isDenseFrameWord start = false := by
  obtain ⟨hval, hlt⟩ := frame_id_spec h
  have hdm : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  have hnone : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
  have hne : start ≠ nbe.NONE := fun heq => by
    have := congrArg UScalar.val heq; omega
  have hand0 : (start &&& DENSE_FRAME_MASK) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro k
    rw [UScalar.val_and, Nat.testBit_and]
    change (start.val.testBit k && DENSE_FRAME_MASK.val.testBit k) = (0 : Nat).testBit k
    rw [Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk
      rw [Nat.testBit_lt_two_pow (by omega : start.val < 2 ^ 31), Bool.false_and]
    · have hd : DENSE_FRAME_MASK.val.testBit k = false := by
        rw [hdm, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
      rw [hd, Bool.and_false]
  refine ⟨hval, hne, ?_⟩
  simp [isDenseFrameWord, hand0]

/-- `nbe.Engine.intern_frame` interns a pruned sparse frame representing `σ` masked by `m`,
preserving `Inv`, `FrameIdsOK`, `EnvOriginOK`, and returning a handle usable wherever `env1` is. -/
theorem intern_frame_spec {W G Δ} {en en' : nbe.Engine} {env1 f : nbe.EnvId}
    {subst : U32} {m : U64} {captured : Slice nbe.V} {σ : CEnv}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hlen : captured.val.length = (maskIndices 64 m.val).length)
    (hcells : ∀ (k : Nat) (hk : k < captured.val.length),
      EnvHasCell (EngineRd en) env1 ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) (captured.val[k]'hk))
    (h : nbe.Engine.intern_frame en subst m captured = ok (f, en')) :
    ∃ G' σ' fnd,
      EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') f σ' ∧
      en'.s.envs.val[f.val]? = some fnd ∧
      fnd.frame_start ≠ nbe.NONE ∧ isDenseFrameWord fnd.frame_start = false ∧
      fnd.len.val ≤ 64 ∧ fnd.presence = m ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
      UsableBy (G.handles.env env1) (G'.handles.env f) := by
  have hcapUs : ∀ v ∈ captured.val, UsableBy (G.handles.env env1) (G.handles.val v) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    exact hinv.envOrigin env1 σ _ _ hrep (hcells k hk)
  have hcapAllow : ∀ v ∈ captured.val, (G.handles.val v).Allows Δ :=
    fun v hv => hcapUs v hv Δ hallow
  have hcapRef : (LocalOrigin.joinList (captured.val.map G.handles.val)).Refines (G.handles.env env1) := by
    apply origin_joinList_refines
    intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
    exact hcapUs v hv
  unfold nbe.Engine.intern_frame at h
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨p, ei⟩, hprobe, h⟩ := bind_eq_ok h
  obtain ⟨hready1, hsub1, hres⟩ := env_index_probe_spec _ _ hinv.clearable.frame_ids hprobe
  cases p with
  | Found foundId =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨fnd, hfndGet, hsubEq, hmEq, hfvMatch⟩ := intern_frame_match hres.2
    obtain ⟨node, σf, vs, hndAt, hfRep, hfsNe, hnotDense, hlen64, hltPow, hvsLen, hfvVs, hfu⟩ :=
      hinv.cache.keyEnv.frameIds foundId (hsub1 foundId hres.1)
    have hndEq : node = Rd.EnvCore.ofNode fnd := by
      have : (EngineRd en).envAt foundId = some (Rd.EnvCore.ofNode fnd) := by simp [Rd.envAt, hfndGet]
      rw [this] at hndAt; exact Option.some.inj hndAt.symm
    subst hndEq
    have hvsEq : vs = captured.val := by
      apply List.ext_getElem
      · have hlenF : vs.length = (maskIndices 64 fnd.presence.val).length := hvsLen
        rw [hlenF, hmEq]; exact hlen.symm
      · intro k hk1 hk2
        have h1 : en.s.frame_values.val[fnd.frame_start.val + k]? = some (vs[k]'hk1) := (hfvVs k hk1).1
        have h2 := hfvMatch k hk2
        rw [h1] at h2
        exact Option.some.inj h2
    subst hvsEq
    have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with frame_ids := ei } }) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hσfWin : EnvRep (EngineRd en) foundId (σ.sparseWindow (maskIndices 64 m.val) 0 fnd.len.val) := by
      have hsubF : (EngineRd en).SubstOptReads (Rd.EnvCore.ofNode fnd).subst σ.substOpt := by
        change (EngineRd en).SubstOptReads fnd.subst σ.substOpt
        rw [hsubEq]; exact hsub
      have hlen64' : fnd.len.val ≤ 64 := hlen64
      have hltPowF : (Rd.EnvCore.ofNode fnd).region.mask.val < 2 ^ fnd.len.val := by
        change fnd.presence.val < 2 ^ fnd.len.val
        exact hltPow
      refine sparse_window_frame (tail := 0) hrep (.refl _) hndAt hfsNe hnotDense rfl
        hsubF (by simp [Rd.EnvCore.ofNode]) ?_ ?_ (fun _ => ⟨hlen64', hltPowF⟩) (fun h0 => by omega)
      · intro i hi
        change i < fnd.len.val at hi
        change fnd.presence.val.testBit i = true ↔ 0 + i ∈ maskIndices 64 m.val
        rw [hmEq, Nat.zero_add, maskIndices_mem]
        exact ⟨fun ht => ⟨by omega, ht⟩, fun ⟨_, ht⟩ => ht⟩
      · intro i hi hbit
        change i < fnd.len.val at hi
        change fnd.presence.val.testBit i = true at hbit
        rw [hmEq] at hbit
        have hbi : bitsBelow m.val i < captured.val.length := by
          rw [hlen]
          exact (List.getElem?_eq_some_iff.mp (maskIndices_at (by omega : i < 64) hbit)).1
        refine ⟨captured.val[bitsBelow m.val i]'hbi, ?_, ?_⟩
        · change en.s.frame_values.val[fnd.frame_start.val + bitsBelow fnd.presence.val i]? = _
          rw [hmEq]; exact hfvMatch _ hbi
        · have hidx := maskIndices_at (by omega : i < 64) hbit
          have hcell := hcells (bitsBelow m.val i) hbi
          have hgetIdx : (maskIndices 64 m.val)[bitsBelow m.val i]'(hlen ▸ hbi) = i := by
            have h1 := List.getElem?_eq_getElem (hlen ▸ hbi)
            rw [h1] at hidx; exact Option.some.inj hidx
          rw [hgetIdx] at hcell
          simpa using hcell
    have hσfEq : σf = σ.sparseWindow (maskIndices 64 m.val) 0 fnd.len.val :=
      Reads.functional hfRep hσfWin
    subst hσfEq
    have hcl' : StoreClearable { en.s with frame_ids := ei } := by
      have h0 := hinv.clearable; cases h0; constructor <;> assumption
    have hc' : CacheOK W G (EngineRd { en with s := { en.s with frame_ids := ei } }) :=
      hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
        (hinv.cache.keyEnv.mono hx (.refl _ _) (fun _ _ h => h) hsub1 (fun _ _ h => .inl h) (fun _ _ _ h => h) (fun _ _ h => h))
        (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
        (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
        (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
          ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
        (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
          ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
    have hinv' : Inv W G Δ { en with s := { en.s with frame_ids := ei } } :=
      { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
        levels := hinv.levels
        clearable := hcl'
        localEvalClearable := hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_same_vals hinv.valsRead hx rfl
        envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩, hinv.envsRead.2⟩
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
    refine ⟨G, σ.sparseWindow (maskIndices 64 m.val) 0 fnd.len.val, fnd,
      ⟨hinv', hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hfRep.mono hx, hfndGet, hfsNe, hnotDense, hlen64, hmEq, rfl, ?_, ?_, hfu.trans hcapRef⟩
    · refine ⟨rfl, fun i a hc => ?_⟩
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · simpa using hc
      · cases hc
    · intro i hi hbit
      have hltLen : i < fnd.len.val := by
        by_contra hge
        have hltPowM : m.val < 2 ^ fnd.len.val := by rw [← hmEq]; exact hltPow
        have hfalse := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hltPowM (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [hbit] at hfalse; cases hfalse
      rw [CEnv.sparseWindow_cell]
      simp [hltLen, maskIndices_mem, hi, hbit]
  | Vacant slot =>
    obtain ⟨start, hstart, h⟩ := bind_eq_ok h
    obtain ⟨values, hvalues, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
    obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hstartVal, hstartNe, hstartNotDense⟩ := frame_id_not_dense hstart
    have hfvVal : values.val = en.s.frame_values.val ++ captured.val :=
      vec_extend_from_slice_v hvalues
    obtain ⟨hi2Val, hi2NeNone⟩ := nbe_id_spec_k hi2
    obtain ⟨hi4Le64, hmLtPow⟩ := u64_leading_zeros_bound hi4
    let newNode : nbe.EnvNode :=
      { parent := nbe.ROOT, value := 0#u32, len := i4, subst := subst,
        frame_start := start, base := i2, presence := m,
        pruned := nbe.ROOT, pruned_before := nbe.ROOT }
    have henvs1Val : envs1.val = en.s.envs.val ++ [newNode] := vec_push_val_k henvs1
    obtain ⟨hready2, hentries⟩ := env_index_insert_spec hready1 hres hei1
    let en1 : nbe.Engine := { en with s := { en.s with envs := envs1, frame_values := values, frame_ids := ei1 } }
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
        frame_values := fun j x hj => by
          have hlt := (List.getElem?_eq_some_iff.mp hj).1
          change values.val[j]? = some x
          rw [hfvVal, List.getElem?_append_left hlt]; exact hj
        lists := fun _ _ h => h
        nats := fun _ _ h => h
        substs := fun _ _ h => h
        locals := fun _ _ h => h }
    have hi2Len : i2.val = en.s.envs.val.length := by
      simpa [alloc.vec.Vec.len] using hi2Val
    have hstartLen : start.val = en.s.frame_values.val.length := by
      simpa [alloc.vec.Vec.len] using hstartVal
    have hnewGet : en1.s.envs.val[i2.val]? = some newNode := by
      change envs1.val[i2.val]? = some newNode
      rw [henvs1Val, hi2Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hnewAt : (EngineRd en1).envAt i2 = some (Rd.EnvCore.ofNode newNode) := by
      simp [Rd.envAt, hnewGet]
    have hfvAt : ∀ (k : Nat) (hk : k < captured.val.length),
        en1.s.frame_values.val[start.val + k]? = some (captured.val[k]'hk) := by
      intro k hk
      change values.val[start.val + k]? = some (captured.val[k]'hk)
      rw [hfvVal, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
    have hrepNew : EnvRep (EngineRd en1) i2 (σ.sparseWindow (maskIndices 64 m.val) 0 i4.val) := by
      refine sparse_window_frame (tail := 0) hrep hx hnewAt hstartNe hstartNotDense rfl
        (hx.substOpt hsub) (by simp [newNode, Rd.EnvCore.ofNode]) ?_ ?_
        (fun _ => ⟨hi4Le64, hmLtPow⟩) (fun h0 => by omega)
      · intro i hi
        change i < i4.val at hi
        change m.val.testBit i = true ↔ 0 + i ∈ maskIndices 64 m.val
        rw [Nat.zero_add, maskIndices_mem]
        exact ⟨fun ht => ⟨by omega, ht⟩, fun ⟨_, ht⟩ => ht⟩
      · intro i hi hbit
        change i < i4.val at hi
        change m.val.testBit i = true at hbit
        have hbi : bitsBelow m.val i < captured.val.length := by
          rw [hlen]
          exact (List.getElem?_eq_some_iff.mp (maskIndices_at (by omega : i < 64) hbit)).1
        refine ⟨captured.val[bitsBelow m.val i]'hbi, ?_, ?_⟩
        · change en1.s.frame_values.val[start.val + bitsBelow m.val i]? = _
          exact hfvAt _ hbi
        · have hidx := maskIndices_at (by omega : i < 64) hbit
          have hcell := hcells (bitsBelow m.val i) hbi
          have hgetIdx : (maskIndices 64 m.val)[bitsBelow m.val i]'(hlen ▸ hbi) = i := by
            have h1 := List.getElem?_eq_getElem (hlen ▸ hbi)
            rw [h1] at hidx; exact Option.some.inj hidx
          rw [hgetIdx] at hcell
          simpa using hcell
    have hfresh : (EngineRd en).envAt i2 = none := by
      simp only [Rd.envAt, Option.map_eq_none_iff]
      exact List.getElem?_eq_none (by omega)
    let oNew := LocalOrigin.joinList (captured.val.map G.handles.val)
    let G' := G.withEnv i2 oNew
    have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hfresh
    have hGi2 : G'.handles.env i2 = oNew := by simp [G', Ghost.withEnv]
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
    have hcl1 : StoreClearable en1.s := by
      have h0 := hinv.clearable; cases h0; constructor <;> assumption
    have hch1 : EnvChainOK (EngineRd en1) := by
      intro e0 nd he0 hfs hlen0
      simp only [Rd.envAt, Option.map_eq_some_iff] at he0
      obtain ⟨raw, hraw, rfl⟩ := he0
      change envs1.val[e0.val]? = some raw at hraw
      rw [henvs1Val] at hraw
      by_cases hlt : e0.val < en.s.envs.val.length
      · rw [List.getElem?_append_left hlt] at hraw
        have he0Old : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
        obtain ⟨bn, hbn, hltB, hbf, hpar⟩ := hinv.cache.envChain e0 _ he0Old hfs hlen0
        refine ⟨bn, hx.envs _ _ hbn, hltB, hbf, ?_⟩
        rcases hpar with ⟨h1, h2⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨pn, hx.envs _ _ hpn, hpf, hltp, hpl, hpb⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
        have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_singleton] at hlenR
        have h0 : e0.val - en.s.envs.val.length = 0 := by omega
        rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
        subst hraw
        exact absurd hfs hstartNe
    have hkey1 : KeyEnvCacheOK W G' (EngineRd en1) :=
      { exactVars := hinv.cache.keyEnv.exactVars
        frameIds := fun f0 hf0 => by
          rcases hentries f0 hf0 with hold | rfl
          · obtain ⟨nd0, σ0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
              hinv.cache.keyEnv.frameIds f0 (hsub1 f0 hold)
            have hmapEq : vs.map G'.handles.val = vs.map G.handles.val := rfl
            refine ⟨nd0, σ0, vs, hx.envs _ _ h1, h2.mono hx, h3, h4, h5, h6, h7, ?_, ?_⟩
            · intro k hk
              obtain ⟨hfv, his⟩ := h8 k hk
              exact ⟨hx.frame_values _ _ hfv, his⟩
            · rw [hmapEq, hg.envOrigin h2]; exact h9
          · refine ⟨Rd.EnvCore.ofNode newNode, σ.sparseWindow (maskIndices 64 m.val) 0 i4.val, captured.val,
              hnewAt, hrepNew, hstartNe, hstartNotDense, hi4Le64, hmLtPow, hlen, ?_, ?_⟩
            · intro k hk
              refine ⟨hfvAt k hk, ?_⟩
              obtain ⟨a, _, ha⟩ := (hcells k hk).reads hrep
              exact ReadsVal.isSome (ha.mono hx)
            · rw [hGi2]
              have hmapEq : captured.val.map G'.handles.val = captured.val.map G.handles.val := rfl
              rw [hmapEq]
              exact .refl _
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
            obtain ⟨rn, hrn, _, hrnLen, _⟩ := hinv.cache.substRoots.1
            exact ⟨rn, hx.envs _ _ hrn, hrnLen⟩ }
    have hc' : CacheOK W G' (EngineRd en1) :=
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
          have heq : e0 = i2 := UScalar.eq_of_val_eq (by omega)
          subst heq; exact ⟨_, hrepNew⟩
      · change envs1.val[nbe.NONE.val]? = none
        rw [henvs1Val]
        have hge : en.s.envs.val.length ≤ nbe.NONE.val :=
          List.getElem?_eq_none_iff.mp hinv.envsRead.2
        have hltNone : en.s.envs.val.length < nbe.NONE.val := by
          have : i2.val ≠ nbe.NONE.val := fun h => hi2NeNone (UScalar.eq_of_val_eq h)
          omega
        exact List.getElem?_eq_none (by simp; omega)
    have henvOrigin1 : EnvOriginOK G' (EngineRd en1) := by
      intro e0 σ0 j v hrep0 hcell0
      obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
      by_cases heq : e0 = i2
      · subst heq
        rw [hGi2]
        have hmemV : v ∈ captured.val := by
          cases hcell0 with
          | consZero he hf _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
          | consSucc he hf _ _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
          | dense he _ hd _ _ =>
            rw [hnewAt] at he; cases he
            change isDenseFrameWord start = true at hd
            rw [hstartNotDense] at hd; cases hd
          | frame he _ _ hj64 hjLen htb hfv =>
            rw [hnewAt] at he; cases he
            have hbi : bitsBelow m.val j < captured.val.length := by
              rw [hlen]; exact (List.getElem?_eq_some_iff.mp (maskIndices_at hj64 htb)).1
            have hat := hfvAt (bitsBelow m.val j) hbi
            change en1.s.frame_values.val[start.val + bitsBelow m.val j]? = some v at hfv
            rw [hat] at hfv; cases hfv
            exact List.getElem_mem hbi
          | chain he _ _ _ _ hge _ =>
            rw [hnewAt] at he; cases he
            change 64 + _ ≤ i4.val at hge; omega
        change (G.handles.val v).Refines (LocalOrigin.joinList (captured.val.map G.handles.val))
        exact origin_mem_joinList_refines (List.mem_map.mpr ⟨v, hmemV, rfl⟩)
          (fun o ho => let ⟨u, hu, huEq⟩ := List.mem_map.mp ho; huEq ▸ hcapAllow u hu)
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
        have hOrigE : G'.handles.env e0 = G.handles.env e0 := hg.envOrigin hσOld
        rw [hOrigE]
        exact hinv.envOrigin e0 σOld j v hσOld hcellOld
    have hinv1 : Inv W G' Δ en1 :=
      { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
        levels := hinv.levels
        clearable := hcl1
        localEvalClearable := hinv.localEvalClearable
        cache := hc'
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
    refine ⟨G', σ.sparseWindow (maskIndices 64 m.val) 0 i4.val, newNode,
      ⟨hinv1, hx, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hrepNew, hnewGet, hstartNe, hstartNotDense, hi4Le64, rfl, rfl, ?_, ?_, hGi2 ▸ hcapRef⟩
    · refine ⟨rfl, fun i a hc => ?_⟩
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · simpa using hc
      · cases hc
    · intro i hi hbit
      have hltLen : i < i4.val := by
        by_contra hge
        have hfalse := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hmLtPow (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [hbit] at hfalse; cases hfalse
      rw [CEnv.sparseWindow_cell]
      simp [hltLen, maskIndices_mem, hi, hbit]

/-! ### 4. `collect_values_slice_spec` -/

private theorem array_update_spec_k {α : Type} {n : Usize} {a a' : Array α n} {i : Usize} {x : α}
    (h : Array.update a i x = ok a') :
    i.val < n.val ∧ a'.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp at h
  · rename_i hsome
    cases Result.ok_injective h
    have hlt : i.val < n.val := by
      have h1 : i.val < a.val.length := (List.getElem?_eq_some_iff.mp hsome).1
      have h2 := a.property
      omega
    exact ⟨hlt, by simp [Array.from_val]⟩

private theorem usize_add_val_k {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have h1 := UScalar.add_equiv a b
  rw [h] at h1; exact h1.2.1

private theorem u32_sub_val_k {a b c : U32} (h : a - b = ok c) : b.val ≤ a.val ∧ c.val = a.val - b.val := by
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

private theorem envHasCell_lift_to_base {R : Rd} (hch : EnvChainOK R) :
    ∀ (fuel : Nat) (e : nbe.EnvId) (nd bn : Rd.EnvCore),
      nd.len.val ≤ fuel →
      R.envAt e = some nd → nd.frame_start = nbe.NONE → nd.len ≠ 0#u32 →
      R.envAt nd.base = some bn →
      bn.len.val < nd.len.val ∧
      ∀ j v, EnvHasCell R nd.base j v → EnvHasCell R e (j + (nd.len.val - bn.len.val)) v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e nd bn hle _ _ hne _
    have : nd.len.val = 0 := by omega
    exact absurd (UScalar.eq_of_val_eq this) hne
  | succ fuel ih =>
    intro e nd bn hle he hfs hne hbn
    obtain ⟨bn0, hbn0, hlt0, _, hpar⟩ := hch e nd he hfs hne
    rw [hbn] at hbn0; cases hbn0
    refine ⟨hlt0, fun j v hcell => ?_⟩
    rcases hpar with ⟨hparEq, hlenEq⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
    · have h1 : nd.len.val - bn.len.val = 1 := by omega
      rw [h1]
      exact .consSucc he hfs hne (hparEq ▸ hcell)
    · have hpnNe : pn.len ≠ 0#u32 := fun h0 => by
        have := congrArg UScalar.val h0; change pn.len.val = 0 at this; omega
      have hrec := (ih nd.parent pn bn (by omega) hpn hpf hpnNe (hpb ▸ hbn)).2 j v (hpb ▸ hcell)
      have hstep : EnvHasCell R e ((j + (pn.len.val - bn.len.val)) + 1) v :=
        .consSucc he hfs hne hrec
      have heq : (j + (pn.len.val - bn.len.val)) + 1 = j + (nd.len.val - bn.len.val) := by omega
      rwa [heq] at hstep

private theorem collect_loop0_loop0_spec {en : nbe.Engine} {cur : nbe.EnvId} {node : nbe.EnvNode}
    (hcur : en.s.envs.val[cur.val]? = some node)
    (hfs : node.frame_start ≠ nbe.NONE)
    (hdense : isDenseFrameWord node.frame_start = true)
    (start : Usize) (hstartVal : start.val = node.frame_start.val - DENSE_FRAME_MASK.val) :
      ∀ (m : U64) (out out' : Array nbe.V 64#usize) (count count' : Usize),
        count.val + (maskIndices 64 m.val).length ≤ 64 →
        nbe.Engine.collect_values_slice_loop0_loop0 en out m node count start = ok (.inr (out', count')) →
        count'.val = count.val + (maskIndices 64 m.val).length ∧
        (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
        ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
          ∃ v, out'.val[count.val + k]? = some v ∧
            EnvHasCell (EngineRd en) cur ((maskIndices 64 m.val)[k]'hk) v := by
  partial_induct nbe.Engine.collect_values_slice_loop0_loop0
  intro rec ih m out out' count count' hbound h
  dsimp only at h
  by_cases hm0 : m = 0#u64
  · subst hm0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    refine ⟨by simp [hemp], fun _ _ => rfl, fun k hk => by simp [hemp] at hk⟩
  · have hmt : ((m != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hm0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    have hidxVal := u64_trailing_zeros_val hidx
    have hmPos : 0 < m.val := by
      by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
    have hclear := maskIndices_clear (width := 64) (by simpa [UScalarTy.U64_numBits_eq] using m.hBounds) hmPos
    by_cases hge : idx >= node.len
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · simp only [hge, ↓reduceIte] at h
      have hidxLt : idx.val < node.len.val := by have : ¬ (node.len.val ≤ idx.val) := hge; omega
      simp only [lift, bind_ok] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨count1, hcnt1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hbitsVal := u64_sub_one_and_val hm0 hi2 rfl
      have hcnt1Val : count1.val = count.val + 1 := usize_add_val_k hcnt1
      obtain ⟨hlt64, haVal⟩ := array_update_spec_k ha
      have hbound1 : count1.val + (maskIndices 64 (m &&& i2).val).length ≤ 64 := by
        rw [hcnt1Val, hbitsVal]
        have hlenC : (maskIndices 64 m.val).length = 1 + (maskIndices 64 (m.val &&& (m.val - 1))).length := by
          rw [hclear, List.length_cons]; omega
        omega
      obtain ⟨hcnt', hpre', htail'⟩ := ih (m &&& i2) a out' count1 count' hbound1 h
      have hfv : denseFrameValue en.s node.frame_start idx.val = some v := by
        have hvGet := vec_index_usize_eq_k hv
        have hi1Val : i1.val = start.val + idx.val := by
          rw [usize_add_val_k hi1, cast_u32_usize_val]
        rw [hi1Val, hstartVal] at hvGet
        exact hvGet
      have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
      have hcell0 : EnvHasCell (EngineRd en) cur idx.val v :=
        .dense hcurAt hfs hdense hidxLt hfv
      refine ⟨?_, ?_, ?_⟩
      · rw [hcnt', hcnt1Val, hbitsVal, hclear, List.length_cons]; omega
      · intro j hj
        rw [hpre' j (by omega), haVal, List.getElem?_set_ne (by omega)]
      · intro k hk
        cases k with
        | zero =>
          have h0Eq : (maskIndices 64 m.val)[0]'hk = idx.val := by
            have h1 := List.getElem?_eq_getElem hk
            conv at h1 => lhs; rw [hclear]
            simp at h1; exact h1.symm.trans hidxVal.symm
          rw [Nat.add_zero, h0Eq]
          refine ⟨v, ?_, hcell0⟩
          rw [hpre' count.val (by omega), haVal, List.getElem?_set_self (by rw [out.property]; exact hlt64)]
        | succ k =>
          have hk' : k < (maskIndices 64 (m &&& i2).val).length := by
            rw [hbitsVal]; rw [hclear, List.length_cons] at hk; omega
          obtain ⟨v', hv', hcell'⟩ := htail' k hk'
          have hEqIdx : (maskIndices 64 m.val)[k + 1]'hk = (maskIndices 64 (m &&& i2).val)[k]'hk' := by
            have h1 := List.getElem?_eq_getElem hk
            have h2 := List.getElem?_eq_getElem hk'
            conv at h1 => lhs; rw [hclear]
            rw [List.getElem?_cons_succ, ← hbitsVal, h2] at h1
            exact Option.some.inj h1.symm
          rw [hEqIdx, show count.val + (k + 1) = count1.val + k by omega]
          exact ⟨v', hv', hcell'⟩

private theorem collect_loop0_loop1_spec {en : nbe.Engine} {cur : nbe.EnvId} {node : nbe.EnvNode}
    (hcur : en.s.envs.val[cur.val]? = some node)
    (hfs : node.frame_start ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord node.frame_start = false)
    (hboundIdx : ∀ i, i < 64 → node.presence.val.testBit i = true → i < node.len.val)
    (start : Usize) (hstartVal : start.val = node.frame_start.val) :
    ∀ (m : U64) (out out' : Array nbe.V 64#usize) (count count' : Usize),
      count.val + (maskIndices 64 m.val).length ≤ 64 →
      (∀ i, i < 64 → m.val.testBit i = true → node.presence.val.testBit i = true) →
      nbe.Engine.collect_values_slice_loop0_loop1 en out m count start node.presence = ok (out', count') →
      count'.val = count.val + (maskIndices 64 m.val).length ∧
      (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
      ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
        ∃ v, out'.val[count.val + k]? = some v ∧
          EnvHasCell (EngineRd en) cur ((maskIndices 64 m.val)[k]'hk) v := by
  partial_induct nbe.Engine.collect_values_slice_loop0_loop1
  intro rec ih m out out' count count' hbound hsub h
  dsimp only at h
  by_cases hm0 : m = 0#u64
  · subst hm0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    refine ⟨by simp [hemp], fun _ _ => rfl, fun k hk => by simp [hemp] at hk⟩
  · have hmt : ((m != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hm0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨cnt, hcnt, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨count1, hcnt1, h⟩ := bind_eq_ok h
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    have hmPos : 0 < m.val := by
      by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
    have hidxVal := u64_trailing_zeros_val hidx
    have hclear := maskIndices_clear (width := 64) (by simpa [UScalarTy.U64_numBits_eq] using m.hBounds) hmPos
    have hidxMem : idx.val ∈ maskIndices 64 m.val := by
      rw [hidxVal, hclear]; exact List.mem_cons_self
    obtain ⟨hidx64, hidxBitM⟩ := maskIndices_mem.mp hidxMem
    have hidxBitP := hsub idx.val hidx64 hidxBitM
    have hcntVal := u64_bit_below_count_ones hidx64 hp hp1 rfl hcnt
    have hfv : frameValue en.s (Rd.EnvCore.ofNode node).region idx.val = some v := by
      have hvGet := vec_index_usize_eq_k hv
      have hi5Val : i5.val = start.val + cnt.val := by
        rw [usize_add_val_k hi5, cast_u32_usize_val]
      rw [hi5Val, hstartVal, hcntVal] at hvGet
      exact hvGet
    have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
    have hcell0 : EnvHasCell (EngineRd en) cur idx.val v :=
      .frame hcurAt hfs hnotDense hidx64 (hboundIdx idx.val hidx64 hidxBitP) hidxBitP hfv
    have hbitsVal := u64_sub_one_and_val hm0 hi6 rfl
    have hcnt1Val : count1.val = count.val + 1 := usize_add_val_k hcnt1
    obtain ⟨hlt64, haVal⟩ := array_update_spec_k ha
    have hbound1 : count1.val + (maskIndices 64 (m &&& i6).val).length ≤ 64 := by
      rw [hcnt1Val, hbitsVal]
      have hlenC : (maskIndices 64 m.val).length = 1 + (maskIndices 64 (m.val &&& (m.val - 1))).length := by
        rw [hclear, List.length_cons]; omega
      omega
    have hsub1 : ∀ i, i < 64 → (m &&& i6).val.testBit i = true → node.presence.val.testBit i = true := by
      intro i hi hbi
      have hmem : i ∈ maskIndices 64 (m &&& i6).val := maskIndices_mem.mpr ⟨hi, hbi⟩
      rw [hbitsVal] at hmem
      have hmemM : i ∈ maskIndices 64 m.val := by rw [hclear]; exact List.mem_cons_of_mem _ hmem
      exact hsub i hi (maskIndices_mem.mp hmemM).2
    obtain ⟨hcnt', hpre', htail'⟩ := ih (m &&& i6) a out' count1 count' hbound1 hsub1 h
    refine ⟨?_, ?_, ?_⟩
    · rw [hcnt', hcnt1Val, hbitsVal, hclear, List.length_cons]; omega
    · intro j hj
      rw [hpre' j (by omega), haVal, List.getElem?_set_ne (by omega)]
    · intro k hk
      cases k with
      | zero =>
        have h0Eq : (maskIndices 64 m.val)[0]'hk = idx.val := by
          have h1 := List.getElem?_eq_getElem hk
          conv at h1 => lhs; rw [hclear]
          simp at h1; exact h1.symm.trans hidxVal.symm
        rw [Nat.add_zero, h0Eq]
        refine ⟨v, ?_, hcell0⟩
        rw [hpre' count.val (by omega), haVal, List.getElem?_set_self (by rw [out.property]; exact hlt64)]
      | succ k =>
        have hk' : k < (maskIndices 64 (m &&& i6).val).length := by
          rw [hbitsVal]; rw [hclear, List.length_cons] at hk; omega
        obtain ⟨v', hv', hcell'⟩ := htail' k hk'
        have hEqIdx : (maskIndices 64 m.val)[k + 1]'hk = (maskIndices 64 (m &&& i6).val)[k]'hk' := by
          have h1 := List.getElem?_eq_getElem hk
          have h2 := List.getElem?_eq_getElem hk'
          conv at h1 => lhs; rw [hclear]
          rw [List.getElem?_cons_succ, ← hbitsVal, h2] at h1
          exact Option.some.inj h1.symm
        rw [hEqIdx, show count.val + (k + 1) = count1.val + k by omega]
        exact ⟨v', hv', hcell'⟩

private theorem array_index_mut_copy_spec {n : Usize} {out out1 : Array nbe.V n}
    {s e : Usize} {sl sl1 sl2 : Slice nbe.V}
    {back : Slice nbe.V → Array nbe.V n}
    (hmut : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice nbe.V))
      out { start := s, «end» := e } = ok (sl, back))
    (hcopy : core.slice.Slice.copy_from_slice nbe.V.Insts.CoreMarkerCopy sl sl1 = ok sl2)
    (hout1 : back sl2 = out1) :
    s.val ≤ e.val ∧ e.val ≤ n.val ∧ sl1.val.length = e.val - s.val ∧
    (∀ j, j < s.val → out1.val[j]? = out.val[j]?) ∧
    ∀ (k : Nat) (hk : k < sl1.val.length), out1.val[s.val + k]? = some (sl1.val[k]'hk) := by
  unfold core.slice.Slice.copy_from_slice at hcopy
  split at hcopy
  · rename_i hlenEq
    cases Result.ok_injective hcopy
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice at hmut
    dsimp only at hmut
    unfold core.slice.index.Slice.index_mut at hmut
    dsimp only [core.slice.index.SliceIndexRangeUsizeSlice] at hmut
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at hmut
    split at hmut
    · rename_i hcond
      obtain ⟨x, hx, hmut⟩ := bind_eq_ok hmut
      cases Result.ok_injective hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmut)
      subst hout1
      have hlenOut : out.val.length = n.val := out.property
      have hle1 : s.val ≤ e.val := hcond.1
      have hle2 : e.val ≤ n.val := by
        have h2 := hcond.2
        simp only [Array.to_slice, Slice.length, Slice.from_val, hlenOut] at h2
        exact h2
      have hlen1 : sl1.val.length = e.val - s.val := by
        have hlenEqV := congrArg UScalar.val hlenEq
        dsimp only at hlenEqV
        simp [Slice.len, Slice.from_val, List.slice, Array.to_slice, List.length_take,
          List.length_drop, hlenOut] at hlenEqV
        omega
      have hset : (out.val.setSlice! s.val sl1.val) =
          out.val.take s.val ++ sl1.val ++ out.val.drop e.val := by
        simp only [List.setSlice!, hlenOut, hlen1, Nat.min_eq_left (by omega : e.val - s.val ≤ n.val - s.val),
          List.take_of_length_le (by omega : sl1.val.length ≤ e.val - s.val),
          show s.val + (e.val - s.val) = e.val by omega, List.append_assoc]
      have hsetLen : (out.val.setSlice! s.val sl1.val).length = n.val := by
        rw [hset]; simp [hlenOut, hlen1]; omega
      refine ⟨hle1, hle2, hlen1, ?_, ?_⟩
      · intro j hj
        dsimp only
        simp only [Array.from_slice, Slice.from_val, Array.to_slice, hsetLen, ↓reduceDIte, Array.from_val]
        rw [hset, List.append_assoc, List.getElem?_append_left (by simp [hlenOut]; omega),
          List.getElem?_take_of_lt hj]
      · intro k hk
        dsimp only
        simp only [Array.from_slice, Slice.from_val, Array.to_slice, hsetLen, ↓reduceDIte, Array.from_val]
        rw [hset, List.append_assoc,
          List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]; omega),
          List.length_take_of_le (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    · simp at hmut
  · simp at hcopy

theorem dense_word_ge_mask_k {fs : U32} (h : isDenseFrameWord fs = true) :
    DENSE_FRAME_MASK.val ≤ fs.val := by
  unfold isDenseFrameWord at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hne : (fs &&& DENSE_FRAME_MASK).val ≠ 0 := fun hz => h.2 (UScalar.eq_of_val_eq hz)
  have htb : (fs &&& DENSE_FRAME_MASK).val.testBit 31 = true := by
    by_contra hf
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk; exact Bool.eq_false_iff.mpr hf
    · change (fs.val &&& (2147483648 : Nat)).testBit k = false
      rw [Nat.testBit_and]
      have hdm : (2147483648 : Nat).testBit k = false := by
        rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
      rw [hdm, Bool.and_false]
  change (fs.val &&& (2147483648 : Nat)).testBit 31 = true at htb
  rw [Nat.testBit_and, Bool.and_eq_true] at htb
  have h1 := htb.1
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h1
  have hdiv : (fs.val / 2 ^ 31) % 2 = 1 := by simpa [Nat.and_one_is_mod] using h1
  by_contra hlt
  have h0 : fs.val / 2 ^ 31 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
  rw [h0] at hdiv; simp at hdiv

private theorem frame_bit_lt_len {R : Rd} {e : nbe.EnvId} {node : Rd.EnvCore} {σ : CEnv}
    (hrep : EnvRep R e σ) (he : R.envAt e = some node)
    (hfs : node.frame_start ≠ nbe.NONE) (hnotDense : isDenseFrameWord node.frame_start = false) :
    ∀ i, i < 64 → node.presence.val.testBit i = true → i < node.len.val := by
  cases hrep with
  | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hfs
  | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hfs
  | dense he0 _ hd0 _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hnotDense] at hd0; cases hd0
  | frame he0 _ _ hreg hltPow _ _ _ _ _ _ =>
    rw [he] at he0; cases he0; subst hreg
    intro i _ hbit
    by_contra hge
    have hfalse := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hltPow (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    change node.presence.val.testBit i = false at hfalse
    rw [hbit] at hfalse; cases hfalse
  | chain he0 _ _ _ h64 _ _ _ _ hlen _ _ _ =>
    rw [he] at he0; cases he0
    intro i hi _
    omega

/-- `collect_values_slice_loop0` populates `out[count .. count + popcount(m))` with the exact
value handles at `offset + idx` in `env1` for each `idx ∈ maskIndices 64 m.val`. -/
theorem collect_values_slice_loop0_spec {en : nbe.Engine}
    (hch : EnvChainOK (EngineRd en)) (her : EnvsReadOK (EngineRd en)) :
    ∀ (out out' : Array nbe.V 64#usize) (m : U64) (node : nbe.EnvNode) (count count' : Usize)
      (env1 cur : nbe.EnvId) (offset : Nat),
      en.s.envs.val[cur.val]? = some node →
      m.val < 2 ^ node.len.val →
      count.val + (maskIndices 64 m.val).length ≤ 64 →
      (∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset + j) v) →
      nbe.Engine.collect_values_slice_loop0 en out m node count = ok (.Ok count', out') →
      count'.val = count.val + (maskIndices 64 m.val).length ∧
      (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
      ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
        ∃ v, out'.val[count.val + k]? = some v ∧
          EnvHasCell (EngineRd en) env1 (offset + (maskIndices 64 m.val)[k]'hk) v := by
  partial_induct nbe.Engine.collect_values_slice_loop0
  intro rec ih out out' m node count count' env1 cur offset hcur hmlt hbound hlift h
  dsimp only at h
  by_cases hm0 : m = 0#u64
  · subst hm0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hOk
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    refine ⟨by simp [hemp], fun _ _ => rfl, fun k hk => by simp [hemp] at hk⟩
  · have hmt : ((m != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hm0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    have hmPos : 0 < m.val := by
      by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
    have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
    obtain ⟨σcur, hσcur⟩ := her.1 cur _ hcurAt
    by_cases hfs : node.frame_start = nbe.NONE
    · have hfsF : ((node.frame_start != nbe.NONE) = true) = False := by simp [hfs]
      rw [ite_eq_right_of_eq_false _ _ hfsF] at h
      simp only [lift, bind_ok] at h
      have hlenPos : 0 < node.len.val := by
        by_contra h0
        have : node.len.val = 0 := by omega
        rw [this] at hmlt; simp at hmlt; omega
      have hlenNe0 : node.len ≠ 0#u32 := fun h0 => by
        have := congrArg UScalar.val h0; change node.len.val = 0 at this; omega
      have hparLen : ∀ pnode, en.s.envs.val[node.parent.val]? = some pnode →
          pnode.len.val + 1 = node.len.val := by
        intro pnode hpnode
        cases hσcur with
        | root he0 _ hl0 _ => rw [hcurAt] at he0; cases he0; exact absurd hl0 hlenNe0
        | cons he0 _ hclen _ _ hpar =>
          rw [hcurAt] at he0; cases he0
          obtain ⟨pn0, hpn0, _, hplen⟩ := EnvRep.node hpar
          change (EngineRd en).envAt node.parent = some pn0 at hpn0
          have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode pnode) := by
            simp [Rd.envAt, hpnode]
          rw [hpAt] at hpn0; cases hpn0
          change node.len.val = _ + 1 at hclen
          change pnode.len.val = _ at hplen
          simp only [CEnv.cells] at hplen
          omega
        | dense he0 hf0 _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
        | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
        | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
      by_cases hlow : ((m &&& 1#u64) != 0#u64) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlow)] at h
        have hodd : m.val % 2 = 1 := (u64_and_one_val m).mp hlow
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨count1, hcnt1, h⟩ := bind_eq_ok h
        obtain ⟨bits, hbits, h⟩ := bind_eq_ok h
        obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
        have hnode1Get := vec_index_usize_eq_k hnode1
        rw [cast_u32_usize_val] at hnode1Get
        have hbitsVal : bits.val = m.val / 2 := by
          rw [u64_shiftRight_i32_one_val hbits, Nat.shiftRight_eq_div_pow]
        have hcnt1Val : count1.val = count.val + 1 := usize_add_val_k hcnt1
        obtain ⟨hlt64, haVal⟩ := array_update_spec_k ha
        have hmsplit : maskIndices 64 m.val = 0 :: (maskIndices 64 bits.val).map Nat.succ := by
          have h1 := maskIndices_succ 63 m.val
          have htrunc : maskIndices 64 (m.val / 2) = maskIndices 63 (m.val / 2) := by
            apply maskIndices_truncate (by omega)
            intro i hi
            apply Nat.testBit_lt_two_pow
            have hm64 : m.val < 2 ^ 64 := m.hBounds
            exact Nat.lt_of_lt_of_le (by omega : m.val / 2 < 2 ^ 63) (Nat.pow_le_pow_right (by omega) hi)
          rw [hbitsVal, htrunc, show (64 : Nat) = 63 + 1 by rfl, h1]
          simp [hodd]
        have hmlt1 : bits.val < 2 ^ node1.len.val := by
          have hp := hparLen node1 hnode1Get
          rw [← hp, Nat.pow_succ] at hmlt
          rw [hbitsVal]; omega
        have hbound1 : count1.val + (maskIndices 64 bits.val).length ≤ 64 := by
          have hlenM : (maskIndices 64 m.val).length = 1 + (maskIndices 64 bits.val).length := by
            rw [hmsplit, List.length_cons, List.length_map]; omega
          omega
        have hlift1 : ∀ j v, EnvHasCell (EngineRd en) node.parent j v →
            EnvHasCell (EngineRd en) env1 ((offset + 1) + j) v := by
          intro j v hc
          have hstep := hlift (j + 1) v (.consSucc hcurAt hfs hlenNe0 hc)
          rwa [show offset + (j + 1) = (offset + 1) + j by omega] at hstep
        obtain ⟨hcnt', hpre', htail'⟩ := ih a out' bits node1 count1 count' env1 node.parent (offset + 1)
          hnode1Get hmlt1 hbound1 hlift1 h
        have hcell0 : EnvHasCell (EngineRd en) env1 (offset + 0) node.value :=
          hlift 0 node.value (.consZero hcurAt hfs hlenNe0)
        refine ⟨?_, ?_, ?_⟩
        · rw [hcnt', hcnt1Val, hmsplit, List.length_cons, List.length_map]; omega
        · intro j hj
          rw [hpre' j (by omega), haVal, List.getElem?_set_ne (by omega)]
        · intro k hk
          cases k with
          | zero =>
            have h0Eq : (maskIndices 64 m.val)[0]'hk = 0 := by
              have h1 := List.getElem?_eq_getElem hk
              conv at h1 => lhs; rw [hmsplit]
              simp at h1; exact h1
            rw [Nat.add_zero, h0Eq]
            refine ⟨node.value, ?_, hcell0⟩
            rw [hpre' count.val (by omega), haVal, List.getElem?_set_self (by rw [out.property]; exact hlt64)]
          | succ k =>
            have hk' : k < (maskIndices 64 bits.val).length := by
              rw [hmsplit, List.length_cons, List.length_map] at hk; omega
            obtain ⟨v', hv', hcell'⟩ := htail' k hk'
            have hEqIdx : (maskIndices 64 m.val)[k + 1]'hk = (maskIndices 64 bits.val)[k]'hk' + 1 := by
              have h1 := List.getElem?_eq_getElem hk
              have h2 := List.getElem?_eq_getElem hk'
              conv at h1 => lhs; rw [hmsplit]
              rw [List.getElem?_cons_succ, List.getElem?_map, h2] at h1
              simp at h1; exact h1.symm
            rw [hEqIdx, show count.val + (k + 1) = count1.val + k by omega,
              show offset + ((maskIndices 64 bits.val)[k]'hk' + 1) = (offset + 1) + (maskIndices 64 bits.val)[k]'hk' by omega]
            exact ⟨v', hv', hcell'⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlow)] at h
        have heven : m.val % 2 = 0 := by
          have hnot := (u64_and_one_val m).not.mp (by simp [hlow])
          omega
        obtain ⟨enB, henB, h⟩ := bind_eq_ok h
        obtain ⟨run, hrun, h⟩ := bind_eq_ok h
        obtain ⟨tz, htz, h⟩ := bind_eq_ok h
        have henBGet := vec_index_usize_eq_k henB
        rw [cast_u32_usize_val] at henBGet
        have henBAt : (EngineRd en).envAt node.base = some (Rd.EnvCore.ofNode enB) := by
          simp [Rd.envAt, henBGet]
        obtain ⟨hrunLe, hrunVal⟩ := u32_sub_val_k hrun
        have htzVal := u64_trailing_zeros_val htz
        by_cases hgeRun : tz >= run
        · simp only [hgeRun, ↓reduceIte] at h
          obtain ⟨bits, hbits, h⟩ := bind_eq_ok h
          obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
          have hnode1Get := vec_index_usize_eq_k hnode1
          rw [cast_u32_usize_val] at hnode1Get
          rw [henBGet] at hnode1Get; cases hnode1Get
          obtain ⟨hrun64, hbitsVal⟩ := u64_shiftRight_u32_val hbits
          have hlo : ∀ i ∈ maskIndices 64 m.val, run.val ≤ i := by
            intro i hi
            obtain ⟨hi64, hbit⟩ := maskIndices_mem.mp hi
            have hle := trailingZeros_le hi64 hbit
            have htzGe : run.val ≤ tz.val := hgeRun
            omega
          have hshift := maskIndices_shift (width := 64) (offset := run.val) (mask := m.val)
            (by omega) m.hBounds hlo
          rw [← hbitsVal] at hshift
          have hmlt1 : bits.val < 2 ^ enB.len.val := by
            rw [hbitsVal, Nat.shiftRight_eq_div_pow]
            have hle2 : 2 ^ node.len.val = 2 ^ enB.len.val * 2 ^ run.val := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hle2] at hmlt
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmlt)
          have hbound1 : count.val + (maskIndices 64 bits.val).length ≤ 64 := by
            have hlenEq : (maskIndices 64 m.val).length = (maskIndices 64 bits.val).length := by
              rw [hshift, List.length_map]
            omega
          have hbaseLift := (envHasCell_lift_to_base hch node.len.val cur (Rd.EnvCore.ofNode node)
            (Rd.EnvCore.ofNode enB) (Nat.le_refl _) hcurAt hfs hlenNe0 henBAt).2
          have hlift1 : ∀ j v, EnvHasCell (EngineRd en) node.base j v →
              EnvHasCell (EngineRd en) env1 ((offset + run.val) + j) v := by
            intro j v hc
            have hstep := hlift (j + (node.len.val - enB.len.val)) v (hbaseLift j v hc)
            rwa [show offset + (j + (node.len.val - enB.len.val)) = (offset + run.val) + j by omega] at hstep
          obtain ⟨hcnt', hpre', htail'⟩ := ih out out' bits enB count count' env1 node.base (offset + run.val)
            henBGet hmlt1 hbound1 hlift1 h
          refine ⟨by rw [hcnt', hshift, List.length_map], hpre', ?_⟩
          intro k hk
          have hk' : k < (maskIndices 64 bits.val).length := by rw [hshift, List.length_map] at hk; exact hk
          obtain ⟨v', hv', hcell'⟩ := htail' k hk'
          have hEqIdx : (maskIndices 64 m.val)[k]'hk = run.val + (maskIndices 64 bits.val)[k]'hk' := by
            have h1 := List.getElem?_eq_getElem hk
            have h2 := List.getElem?_eq_getElem hk'
            conv at h1 => lhs; rw [hshift]
            rw [List.getElem?_map, h2] at h1
            simp at h1; exact h1.symm
          rw [hEqIdx, ← Nat.add_assoc]
          exact ⟨v', hv', hcell'⟩
        · simp only [hgeRun, ↓reduceIte] at h
          obtain ⟨bits, hbits, h⟩ := bind_eq_ok h
          obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
          have hnode1Get := vec_index_usize_eq_k hnode1
          rw [cast_u32_usize_val] at hnode1Get
          have hbitsVal : bits.val = m.val / 2 := by
            rw [u64_shiftRight_i32_one_val hbits, Nat.shiftRight_eq_div_pow]
          have hmsplit : maskIndices 64 m.val = (maskIndices 64 bits.val).map Nat.succ := by
            have h1 := maskIndices_succ 63 m.val
            have htrunc : maskIndices 64 (m.val / 2) = maskIndices 63 (m.val / 2) := by
              apply maskIndices_truncate (by omega)
              intro i hi
              apply Nat.testBit_lt_two_pow
              have hm64 : m.val < 2 ^ 64 := m.hBounds
              exact Nat.lt_of_lt_of_le (by omega : m.val / 2 < 2 ^ 63) (Nat.pow_le_pow_right (by omega) hi)
            rw [hbitsVal, htrunc, show (64 : Nat) = 63 + 1 by rfl, h1]
            simp [show m.val % 2 ≠ 1 by omega]
          have hmlt1 : bits.val < 2 ^ node1.len.val := by
            have hp := hparLen node1 hnode1Get
            rw [← hp, Nat.pow_succ] at hmlt
            rw [hbitsVal]; omega
          have hbound1 : count.val + (maskIndices 64 bits.val).length ≤ 64 := by
            have hlenEq : (maskIndices 64 m.val).length = (maskIndices 64 bits.val).length := by
              rw [hmsplit, List.length_map]
            omega
          have hlift1 : ∀ j v, EnvHasCell (EngineRd en) node.parent j v →
              EnvHasCell (EngineRd en) env1 ((offset + 1) + j) v := by
            intro j v hc
            have hstep := hlift (j + 1) v (.consSucc hcurAt hfs hlenNe0 hc)
            rwa [show offset + (j + 1) = (offset + 1) + j by omega] at hstep
          obtain ⟨hcnt', hpre', htail'⟩ := ih out out' bits node1 count count' env1 node.parent (offset + 1)
            hnode1Get hmlt1 hbound1 hlift1 h
          refine ⟨by rw [hcnt', hmsplit, List.length_map], hpre', ?_⟩
          intro k hk
          have hk' : k < (maskIndices 64 bits.val).length := by rw [hmsplit, List.length_map] at hk; exact hk
          obtain ⟨v', hv', hcell'⟩ := htail' k hk'
          have hEqIdx : (maskIndices 64 m.val)[k]'hk = (maskIndices 64 bits.val)[k]'hk' + 1 := by
            have h1 := List.getElem?_eq_getElem hk
            have h2 := List.getElem?_eq_getElem hk'
            conv at h1 => lhs; rw [hmsplit]
            rw [List.getElem?_map, h2] at h1
            simp at h1; exact h1.symm
          rw [hEqIdx, show offset + ((maskIndices 64 bits.val)[k]'hk' + 1) = (offset + 1) + (maskIndices 64 bits.val)[k]'hk' by omega]
          exact ⟨v', hv', hcell'⟩
    · -- `node.frame_start ≠ nbe.NONE`
      have hfsT : ((node.frame_start != nbe.NONE) = true) = True := eq_true (bne_iff_ne.mpr hfs)
      rw [ite_eq_left_of_eq_true _ _ hfsT] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hbEq : b = isDenseFrameWord node.frame_start := is_dense_frame_spec hb
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        have hdense : isDenseFrameWord node.frame_start = true := hbEq.symm
        obtain ⟨df, hdf, h⟩ := bind_eq_ok h
        have hdfEq : df = DENSE_FRAME_MASK := Result.ok_injective (hdf.symm.trans dense_frame_val)
        subst hdfEq
        simp only [lift, bind_ok] at h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        cases s with
        | inl p =>
          cases Result.ok_injective h
        | inr p =>
          obtain ⟨out1, cnt1⟩ := p
          obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          cases hOk
          have hstartVal : (UScalar.cast .Usize (node.frame_start &&& ~~~DENSE_FRAME_MASK)).val =
              node.frame_start.val - DENSE_FRAME_MASK.val := by
            rw [cast_u32_usize_val, dense_word_clear_mask (dense_word_ge_mask_k hdense)]
          obtain ⟨hcnt', hpre', htail'⟩ :=
            collect_loop0_loop0_spec hcur hfs hdense _ hstartVal m out out1 count count' hbound hs
          refine ⟨hcnt', hpre', fun k hk => ?_⟩
          obtain ⟨v, hv, hcell⟩ := htail' k hk
          exact ⟨v, hv, hlift _ v hcell⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        have hnotDense : isDenseFrameWord node.frame_start = false := hbEq.symm
        by_cases hbad : ((m &&& ~~~node.presence) != 0#u64) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at h
          have hand0 : m &&& ~~~node.presence = 0#u64 := by
            by_contra hne
            exact hbad (bne_iff_ne.mpr hne)
          have hsub := u64_and_not_zero_subset hand0
          have hboundIdx := frame_bit_lt_len hσcur hcurAt hfs hnotDense
          by_cases hmeq : m = node.presence
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmeq)] at h
            obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
            obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
            obtain ⟨⟨sl, back⟩, hmut, h⟩ := bind_eq_ok h
            obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
            obtain ⟨sl1, hsl1, h⟩ := bind_eq_ok h
            obtain ⟨sl2, hcopy, h⟩ := bind_eq_ok h
            obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hOk
            have hi2Val := u64_count_ones_eq_maskIndices_len hi2
            have hi3Val : count'.val = count.val + i2.val := by
              rw [usize_add_val_k hi3, cast_u32_usize_val]
            have hi4Val : i4.val = node.frame_start.val + i2.val := by
              rw [usize_add_val_k hi4, cast_u32_usize_val, cast_u32_usize_val]
            obtain ⟨_, _, hsl1Len, hsl1At⟩ := vec_index_range_eq_k hsl1
            obtain ⟨_, _, _, hpre', hcopyAt⟩ := array_index_mut_copy_spec hmut hcopy rfl
            rw [cast_u32_usize_val] at hsl1At hsl1Len
            have hsl1LenEq : sl1.val.length = (maskIndices 64 m.val).length := by
              rw [hsl1Len, hi4Val, hi2Val, hmeq]; omega
            refine ⟨by rw [hi3Val, hi2Val, hmeq], hpre', fun k hk => ?_⟩
            have hkSl : k < sl1.val.length := hsl1LenEq.symm ▸ hk
            have hatOut := hcopyAt k hkSl
            have hatFv := hsl1At k hkSl
            have hmemI := List.getElem_mem hk
            obtain ⟨hi64, hbitM⟩ := maskIndices_mem.mp hmemI
            have hbitP : node.presence.val.testBit ((maskIndices 64 m.val)[k]'hk) = true := hmeq ▸ hbitM
            have hbi : bitsBelow node.presence.val ((maskIndices 64 m.val)[k]'hk) = k := by
              rw [← hmeq]
              exact bitsBelow_maskIndices (List.getElem?_eq_getElem hk)
            have hfv : frameValue en.s (Rd.EnvCore.ofNode node).region ((maskIndices 64 m.val)[k]'hk) =
                some (sl1.val[k]'hkSl) := by
              change en.s.frame_values.val[node.frame_start.val + bitsBelow node.presence.val _]? = _
              rw [hbi]; exact hatFv
            have hcell : EnvHasCell (EngineRd en) cur ((maskIndices 64 m.val)[k]'hk) (sl1.val[k]'hkSl) :=
              .frame hcurAt hfs hnotDense hi64 (hboundIdx _ hi64 hbitP) hbitP hfv
            exact ⟨sl1.val[k]'hkSl, hatOut, hlift _ _ hcell⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmeq)] at h
            obtain ⟨⟨out1, cnt1⟩, hloop1, h⟩ := bind_eq_ok h
            obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hOk
            obtain ⟨hcnt', hpre', htail'⟩ := collect_loop0_loop1_spec hcur hfs hnotDense hboundIdx
              (UScalar.cast .Usize node.frame_start) (cast_u32_usize_val _) m out out1 count count'
              hbound hsub hloop1
            refine ⟨hcnt', hpre', fun k hk => ?_⟩
            obtain ⟨v, hv, hcell⟩ := htail' k hk
            exact ⟨v, hv, hlift _ v hcell⟩

/-- Specification for `nbe.Engine.collect_values_slice`: populates `out'[0 .. count)` with
the exact handles of `env1` at the set bits of `m`. -/
theorem collect_values_slice_spec {en : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {out out' : Array nbe.V 64#usize} {count : Usize} {node : nbe.EnvNode}
    (hch : EnvChainOK (EngineRd en)) (her : EnvsReadOK (EngineRd en))
    (hget : en.s.envs.val[env1.val]? = some node)
    (hmlt : m.val < 2 ^ node.len.val)
    (h : nbe.Engine.collect_values_slice en env1 m out = ok (.Ok count, out')) :
    count.val = (maskIndices 64 m.val).length ∧
    ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
      ∃ v, out'.val[k]? = some v ∧
        EnvHasCell (EngineRd en) env1 ((maskIndices 64 m.val)[k]'hk) v := by
  unfold nbe.Engine.collect_values_slice at h
  simp only [lift, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hndGet := vec_index_usize_eq_k hnd
  rw [cast_u32_usize_val, hget] at hndGet
  cases hndGet
  have hbound : (0#usize).val + (maskIndices 64 m.val).length ≤ 64 := by
    have : (maskIndices 64 m.val).length ≤ 64 := by
      simpa [maskIndices] using List.length_filter_le (m.val.testBit ·) (List.range 64)
    change 0 + (maskIndices 64 m.val).length ≤ 64
    omega
  obtain ⟨hcnt, _, htail⟩ := collect_values_slice_loop0_spec hch her out out' m node 0#usize count
    env1 env1 0 hget hmlt hbound (fun j v hc => by simpa using hc) h
  refine ⟨by simpa using hcnt, fun k hk => ?_⟩
  simpa using htail k hk

/-! ### 5. `Inv.setPruned`, `prune_spec`, and `masked_key_spec` -/

private theorem vec_index_mut_usize_eq_k {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x y : α} {back : α → alloc.vec.Vec α}
    (hget : v.val[i.val]? = some x)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (y, back)) :
    y = x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hlt : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [hz, WP.spec_ok] at hsp
  have hget' : v.val[i.val]? = some z := by rw [List.getElem?_eq_getElem hlt, ← hsp]
  exact ⟨Option.some.inj (hget'.symm.trans hget), rfl⟩

/-- Updating only `pruned` and `pruned_before` on `en.s.envs[env1]` leaves `EngineRd` unchanged
(`StoreExtends.refl`) and preserves `Inv` and `PrunedCacheOK`. -/
theorem Inv.setPruned {W G Δ} {en : nbe.Engine} {env1 f : nbe.EnvId}
    {node1 : nbe.EnvNode} {σ σ' : CEnv} {fnd : nbe.EnvNode}
    (hinv : Inv W G Δ en)
    (hget : en.s.envs.val[env1.val]? = some node1)
    (hrep1 : EnvRep (EngineRd en) env1 σ)
    (hrepF : EnvRep (EngineRd en) f σ')
    (hfGet : en.s.envs.val[f.val]? = some fnd)
    (hfsNe : fnd.frame_start ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord fnd.frame_start = false)
    (hlen64 : fnd.len.val ≤ 64)
    (hsubEq : σ'.substOpt = σ.substOpt)
    (hres : σ'.Restricts σ)
    (hagree : ∀ i, i < 64 → fnd.presence.val.testBit i = true → σ'.cell i = σ.cell i)
    (hu : UsableBy (G.handles.env env1) (G.handles.env f)) :
    let envs' := en.s.envs.set (UScalar.cast .Usize env1)
      { node1 with pruned := f, pruned_before := node1.pruned }
    EnginePost W G Δ en { en with s := { en.s with envs := envs' } } G := by
  intro envs'
  have hlt : env1.val < en.s.envs.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have henvs'Val : envs'.val = en.s.envs.val.set env1.val
      { node1 with pruned := f, pruned_before := node1.pruned } := by
    simp [envs', alloc.vec.Vec.set_val_eq]
  let en' : nbe.Engine := { en with s := { en.s with envs := envs' } }
  have henvAtEq : ∀ e0, (EngineRd en').envAt e0 = (EngineRd en).envAt e0 := by
    intro e0
    simp only [Rd.envAt, en', henvs'Val]
    by_cases heq : e0.val = env1.val
    · rw [heq, List.getElem?_set_self hlt, hget]; rfl
    · rw [List.getElem?_set_ne (Ne.symm heq)]
  have hx : StoreExtends (EngineRd en) (EngineRd en') :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun e0 x h => by rw [henvAtEq e0]; exact h
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun _ _ h => h
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hpruned' : PrunedCacheOK G (EngineRd en') := by
    intro e0 nd p hndGet hp hne
    change envs'.val[e0.val]? = some nd at hndGet
    rw [henvs'Val] at hndGet
    by_cases heq : e0.val = env1.val
    · have he0Eq : e0 = env1 := UScalar.eq_of_val_eq heq
      subst e0
      rw [List.getElem?_set_self hlt] at hndGet
      cases hndGet
      rcases hp with rfl | rfl
      · exact ⟨σ, σ', Rd.EnvCore.ofNode fnd, hrep1.mono hx, hrepF.mono hx,
          by rw [henvAtEq]; simp [Rd.envAt, hfGet], hfsNe, hnotDense, hlen64, hsubEq, hres, hagree, hu⟩
      · obtain ⟨σ0, σ0', pnd0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hinv.cache.keyEnv.pruned env1 node1 node1.pruned hget (.inl rfl) hne
        exact ⟨σ0, σ0', pnd0, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hndGet
      obtain ⟨σ0, σ0', pnd0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        hinv.cache.keyEnv.pruned e0 nd p hndGet hp hne
      exact ⟨σ0, σ0', pnd0, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hkey' : KeyEnvCacheOK W G (EngineRd en') :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f0 hf0 => by
        obtain ⟨nd0, σ0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinv.cache.keyEnv.frameIds f0 hf0
        exact ⟨nd0, σ0, vs, hx.envs _ _ h1, h2.mono hx, h3, h4, h5, h6, h7, h8, h9⟩
      pruned := hpruned'
      sparseEnvs := fun s0 vs0 c0 hm0 => by
        obtain ⟨fo, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm0
        exact ⟨fo, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩, h6⟩
      sparseKeys := fun k0 e0 htab0 => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k0 e0 htab0
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      sparseFrameParent := fun e0 nd hnd hfs hnotDense hle64 => by
        rw [henvAtEq] at hnd
        obtain ⟨pn, hpn, hlen0⟩ := hinv.cache.keyEnv.sparseFrameParent e0 nd hnd hfs hnotDense hle64
        exact ⟨pn, (henvAtEq _).symm ▸ hpn, hlen0⟩ }
  have hch' : EnvChainOK (EngineRd en') := by
    intro e0 nd he0 hfs hlen0
    rw [henvAtEq] at he0
    obtain ⟨bn, hbn, h1, h2, hpar⟩ := hinv.cache.envChain e0 nd he0 hfs hlen0
    refine ⟨bn, (henvAtEq _).symm ▸ hbn, h1, h2, ?_⟩
    rcases hpar with ⟨h3, h4⟩ | ⟨pn, hpn, h3, h4, h5, h6⟩
    · exact .inl ⟨h3, h4⟩
    · exact .inr ⟨pn, (henvAtEq _).symm ▸ hpn, h3, h4, h5, h6⟩
  have hc' : CacheOK W G (EngineRd en') :=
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
      hch' (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl hkey' rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have henvsRead' : EnvsReadOK (EngineRd en') := by
    refine ⟨fun e0 nd he0 => ?_, ?_⟩
    · rw [henvAtEq] at he0
      obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0
      exact ⟨σ0, hσ0.mono hx⟩
    · change envs'.val[nbe.NONE.val]? = none
      rw [henvs'Val]
      have hne : env1.val ≠ nbe.NONE.val := by
        intro heq; have := hinv.envsRead.2; rw [← heq, hget] at this; cases this
      rw [List.getElem?_set_ne hne]; exact hinv.envsRead.2
  have henvOrigin' : EnvOriginOK G (EngineRd en') := by
    intro e0 σ0 j v hrep0 hcell0
    obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
    rw [henvAtEq] at hnd0
    obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
    exact hinv.envOrigin e0 σOld j v hσOld (hcell0.back_of_envRep hx hσOld)
  have hcl' : StoreClearable en'.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hinv' : Inv W G Δ en' :=
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl'
      localEvalClearable := hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := henvsRead'
      envOrigin := henvOrigin'
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv', hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem array_index_range_to_val_k {α : Type} {n : Usize} {a : Array α n} {e : Usize} {sl : Slice α}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } = ok sl) :
    e.val ≤ n.val ∧ sl.val = a.val.take e.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    have hle' : e.val ≤ a.val.length := by simpa [Array.to_slice, Slice.len] using hle
    exact ⟨a.property ▸ hle', by simp [Array.to_slice, List.slice]⟩
  · simp at h

/-- Postcondition for `prune` and `masked_key` (non-inline to avoid dependent `match` capture). -/
def PrunedKeyOk (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (env1 : nbe.EnvId)
    (m : U64) (σ : CEnv) (r : core.result.Result nbe.EnvId nbe.Failure) (en' : nbe.Engine) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok f =>
      ∃ σ', EnvRep (EngineRd en') f σ' ∧
        σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
        (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
        UsableBy (G.handles.env env1) (G'.handles.env f)

/-- Specification for `nbe.Engine.prune`: produces a pruned frame `f` representing `σ`
masked by `m`, preserving `EnginePost` on both `Ok` and `Err`. -/
theorem prune_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Failure}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.prune en env1 m = ok (r, en')) :
    PrunedKeyOk W G Δ en env1 m σ r en' := by
  unfold nbe.Engine.prune at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hnodeGet := vec_index_usize_eq_k hnode
  rw [cast_u32_usize_val] at hnodeGet
  have hnodeAt : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hnodeGet]
  have hsubR : (EngineRd en).SubstOptReads node.subst σ.substOpt := by
    obtain ⟨nd, hnd, hsr, _⟩ := hrep.nodeOpt
    rw [hnodeAt] at hnd; cases hnd; exact hsr
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨hi2Le64, hmLtPow⟩ := u64_leading_zeros_bound hi2
  by_cases hgt : i2 > node.len
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  · simp only [hgt, ↓reduceIte] at h
    have hi2LeNode : i2.val ≤ node.len.val := by have : ¬ (node.len.val < i2.val) := hgt; omega
    have hmLtNode : m.val < 2 ^ node.len.val :=
      Nat.lt_of_lt_of_le hmLtPow (Nat.pow_le_pow_right (by omega) hi2LeNode)
    -- Common helper to finish any branch after `intern_frame` + `index_mut` update of `pruned`:
    have hfinish : ∀ (m0 : U64) (hm0Eq : m0 = m) (s : Slice nbe.V)
        (hlen : s.val.length = (maskIndices 64 m.val).length)
        (hcells : ∀ (k : Nat) (hk : k < s.val.length),
          EnvHasCell (EngineRd en) env1 ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) (s.val[k]'hk)),
        (do
          let (f, self1) ← nbe.Engine.intern_frame en node.subst m0 s
          let (node1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode) self1.s.envs
              (UScalar.cast .Usize env1)
          let v := index_mut_back { node1 with pruned := f, pruned_before := node1.pruned }
          ok (core.result.Result.Ok f, { self1 with s := { self1.s with envs := v } })) = ok (r, en') →
        PrunedKeyOk W G Δ en env1 m σ r en' := by
      intro m0 hm0Eq s hlen hcells hfin
      subst hm0Eq
      obtain ⟨⟨f, self1⟩, hintern, hfin⟩ := bind_eq_ok hfin
      obtain ⟨⟨node1, back⟩, hmut, hfin⟩ := bind_eq_ok hfin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
      obtain ⟨G1, σ', fnd, hp1, hfRep, hfGet, hfsNe, hnotDense, hlen64, hpresEq, hsubEq, hres, hag, hfu⟩ :=
        intern_frame_spec hinv hrep hallow hsubR hlen hcells hintern
      have hget1 : ∃ raw1, self1.s.envs.val[env1.val]? = some raw1 := by
        have hat := hp1.ext.envs _ _ hnodeAt
        simp only [Rd.envAt, Option.map_eq_some_iff] at hat
        obtain ⟨raw1, hraw1, _⟩ := hat
        exact ⟨raw1, hraw1⟩
      obtain ⟨raw1, hraw1⟩ := hget1
      have hraw1I : self1.s.envs.val[(UScalar.cast .Usize env1).val]? = some raw1 := by
        rw [cast_u32_usize_val]; exact hraw1
      obtain ⟨rfl, rfl⟩ := vec_index_mut_usize_eq_k hraw1I hmut
      have hfu1 : UsableBy (G1.handles.env env1) (G1.handles.env f) := by
        rw [hp1.ghost.envOrigin hrep]; exact hfu
      have hp2 := hp1.inv.setPruned hraw1 (hrep.mono hp1.ext) hfRep hfGet hfsNe hnotDense hlen64
        hsubEq hres (hpresEq ▸ hag) hfu1
      exact ⟨G1, hp1.trans hp2, σ', hfRep.mono hp2.ext, hsubEq, hres, hag, hfu⟩
    by_cases hm0 : m = 0#u64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm0)] at h
      have hemp : maskIndices 64 m.val = [] := by rw [hm0]; simp [maskIndices]
      exact hfinish 0#u64 hm0.symm (Array.to_slice (Std.Array.empty nbe.V))
        (by simp [hemp, Array.to_slice, Std.Array.empty])
        (fun k hk => by simp [Array.to_slice, Std.Array.empty] at hk) h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm0)] at h
      have hmPos : 0 < m.val := by by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hm1Val : (m &&& i3).val = m.val &&& (m.val - 1) := u64_sub_one_and_val hm0 hi3 rfl
      have hclear1 := maskIndices_clear (width := 64) (by simpa [UScalarTy.U64_numBits_eq] using m.hBounds) hmPos
      by_cases hm1z : (m &&& i3) = 0#u64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm1z)] at h
        obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
        cases r0 with
        | Err e0 =>
          dsimp only at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | Ok val =>
          dsimp only at h
          have hi4Val := u64_trailing_zeros_val hi4
          have hcell0 := (view_lookup_spec hvw hinv.cache.envChain hrep hr0).1
          have hlistEq : maskIndices 64 m.val = [i4.val] := by
            have h0 : m.val &&& (m.val - 1) = 0 := by rw [← hm1Val, hm1z]; rfl
            rw [hclear1, h0, show maskIndices 64 0 = [] by simp [maskIndices], hi4Val]
          exact hfinish m rfl (Array.to_slice (Array.make 1#usize [val]))
            (by simp [hlistEq, Array.to_slice, Array.make])
            (fun k hk => by
              have hk0 : k = 0 := by simp [Array.to_slice, Array.make] at hk; omega
              subst hk0
              simpa [hlistEq, Array.to_slice, Array.make] using hcell0) h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm1z)] at h
        have hm1Pos : 0 < (m &&& i3).val := by
          by_contra hle; exact hm1z (UScalar.eq_of_val_eq (by change (m &&& i3).val = 0; omega))
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        have hm2Val : ((m &&& i3) &&& i4).val = (m &&& i3).val &&& ((m &&& i3).val - 1) :=
          u64_sub_one_and_val hm1z hi4 rfl
        have hclear2 := maskIndices_clear (width := 64)
          (by simpa [UScalarTy.U64_numBits_eq] using (m &&& i3).hBounds) hm1Pos
        by_cases hm2z : ((m &&& i3) &&& i4) = 0#u64
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hm2z)] at h
          obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
          obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
          cases r0 with
          | Err e0 =>
            dsimp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | Ok val =>
            dsimp only at h
            obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
            cases r1 with
            | Err e0 =>
              dsimp only at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            | Ok val1 =>
              dsimp only at h
              have hi6Val := u64_trailing_zeros_val hi6
              have hi7Val := u64_trailing_zeros_val hi7
              have hcell0 := (view_lookup_spec hvw hinv.cache.envChain hrep hr0).1
              have hcell1 := (view_lookup_spec hvw hinv.cache.envChain hrep hr1).1
              have hlistEq : maskIndices 64 m.val = [i6.val, i7.val] := by
                have h0 : (m &&& i3).val &&& ((m &&& i3).val - 1) = 0 := by rw [← hm2Val, hm2z]; rfl
                rw [hclear1, ← hm1Val, hclear2, h0, show maskIndices 64 0 = [] by simp [maskIndices], hi6Val, hi7Val]
              exact hfinish m rfl (Array.to_slice (Array.make 2#usize [val, val1]))
                (by simp [hlistEq, Array.to_slice, Array.make])
                (fun k hk => by
                  have hkLt : k < 2 := by simpa [Array.to_slice, Array.make] using hk
                  match k with
                  | 0 => simpa [hlistEq, Array.to_slice, Array.make] using hcell0
                  | 1 => simpa [hlistEq, Array.to_slice, Array.make] using hcell1) h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hm2z)] at h
          obtain ⟨⟨r0, stack1⟩, hcoll, h⟩ := bind_eq_ok h
          cases r0 with
          | Err e0 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | Ok cnt =>
            obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
            obtain ⟨hcntEq, hstackAt⟩ :=
              collect_values_slice_spec hinv.cache.envChain hinv.envsRead hnodeGet hmLtNode hcoll
            obtain ⟨_, hslVal⟩ := array_index_range_to_val_k hsl
            have hslLen : sl.val.length = (maskIndices 64 m.val).length := by
              rw [hslVal, List.length_take, stack1.property, hcntEq]
              have : (maskIndices 64 m.val).length ≤ 64 := by
                simpa [maskIndices] using List.length_filter_le (m.val.testBit ·) (List.range 64)
              omega
            refine hfinish m rfl sl hslLen (fun k hk => ?_) h
            have hkMask : k < (maskIndices 64 m.val).length := hslLen ▸ hk
            have hkCnt : k < cnt.val := by omega
            obtain ⟨v, hv, hcell⟩ := hstackAt k hkMask
            have hvSl : sl.val[k]'hk = v := by
              have h1 : sl.val[k]? = some v := by
                rw [hslVal, List.getElem?_take_of_lt hkCnt]; exact hv
              rw [List.getElem?_eq_getElem hk] at h1
              exact Option.some.inj h1
            rw [hvSl]
            exact hcell

private theorem envId_ne_true {a b : nbe.EnvId}
    (h : core.cmp.PartialEq.ne.trait_default nbe.EnvId.Insts.CoreCmpPartialEqEnvId a b = ok true) :
    a ≠ b := by
  intro heq; subst heq
  unfold core.cmp.PartialEq.ne.trait_default nbe.EnvId.Insts.CoreCmpPartialEqEnvId
    nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  have hb0Eq : b0 = true := by simpa using Result.ok_injective hb0
  subst hb0Eq
  cases Result.ok_injective h

/-- Specification for `nbe.Engine.masked_key`: returns a pruned key environment representing `σ`
masked by `m`, hitting `env1` itself, `node.pruned`, `node.pruned_before`, or calling `prune`. -/
theorem masked_key_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Failure}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.masked_key en env1 m = ok (r, en')) :
    PrunedKeyOk W G Δ en env1 m σ r en' := by
  unfold nbe.Engine.masked_key at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hnodeGet := vec_index_usize_eq_k hnode
  rw [cast_u32_usize_val] at hnodeGet
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    obtain ⟨r0, en0⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    by_cases hmp : m = node.presence
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmp)] at hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hsEq : s1 = .inr (r0, en0) := by
        cases s1
        · cases Result.ok_injective hs
        · exact Result.ok_injective hs
      subst hsEq
      by_cases hle64 : node.len <= 64#u32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle64)] at hs1
        obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
        cases b with
        | true => cases Result.ok_injective hs1
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          exact ⟨G, EnginePost.refl hinv, σ, hrep, rfl, ⟨rfl, fun _ _ hc => hc⟩, fun _ _ _ => rfl, .refl _⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle64)] at hs1; cases Result.ok_injective hs1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hmp)] at hs; cases Result.ok_injective hs
  | inl _ =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      obtain ⟨r0, en0⟩ := p
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases b with
      | false => cases Result.ok_injective hs1
      | true =>
        simp only [↓reduceIte] at hs1
        obtain ⟨enP, henP, hs1⟩ := bind_eq_ok hs1
        have henPGet := vec_index_usize_eq_k henP
        rw [cast_u32_usize_val] at henPGet
        by_cases hpeq : enP.presence = m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          obtain ⟨σ0, σ', pnd, hrep0, hrepP, hpndAt, _, _, _, hsubEq, hres, hag, hu⟩ :=
            hinv.cache.keyEnv.pruned env1 node node.pruned hnodeGet (.inl rfl) (envId_ne_true hb)
          have hσEq : σ0 = σ := Reads.functional hrep0 hrep
          subst hσEq
          have hpndEq : pnd = Rd.EnvCore.ofNode enP := by
            have : (EngineRd en).envAt node.pruned = some (Rd.EnvCore.ofNode enP) := by simp [Rd.envAt, henPGet]
            rw [this] at hpndAt; exact Option.some.inj hpndAt.symm
          subst hpndEq
          exact ⟨G, EnginePost.refl hinv, σ', hrepP, hsubEq, hres, hpeq ▸ hag, hu⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at hs1; cases Result.ok_injective hs1
    | inl _ =>
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact prune_spec hinv hrep hallow h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨enP, henP, h⟩ := bind_eq_ok h
        have henPGet := vec_index_usize_eq_k henP
        rw [cast_u32_usize_val] at henPGet
        by_cases hpeq : enP.presence = m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨σ0, σ', pnd, hrep0, hrepP, hpndAt, _, _, _, hsubEq, hres, hag, hu⟩ :=
            hinv.cache.keyEnv.pruned env1 node node.pruned_before hnodeGet (.inr rfl) (envId_ne_true hb1)
          have hσEq : σ0 = σ := Reads.functional hrep0 hrep
          subst hσEq
          have hpndEq : pnd = Rd.EnvCore.ofNode enP := by
            have : (EngineRd en).envAt node.pruned_before = some (Rd.EnvCore.ofNode enP) := by simp [Rd.envAt, henPGet]
            rw [this] at hpndAt; exact Option.some.inj hpndAt.symm
          subst hpndEq
          exact ⟨G, EnginePost.refl hinv, σ', hrepP, hsubEq, hres, hpeq ▸ hag, hu⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
          exact prune_spec hinv hrep hallow h

end Layered.Nbe.Physical
