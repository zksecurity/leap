import Layered.Check.Fingerprints

/-!
# The fingerprint fold against its independent specification

`declaration::identical` folds words into a 128-bit state with `absorb`, `absorb_wide`, `absorb_bytes` and
`absorb_nat`. Each equals the corresponding fold of the end statement's specification (`specFpAbsorb`,
`specFpAbsorbWide`, `specFpAbsorbBytes`, `specFpAbsorbNat`) on the state's value.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint
open Leap.EndStatement (specFpMix specFpRotL29 specFpAbsorb specFpAbsorbWide specFpSeed specFpPackLe
  specFpBytesLoop specFpAbsorbBytes specFpNatToWords specFpAbsorbNat)

namespace Layered.Check

/-! ### Words -/

theorem storage_mix_eq (h w : U64) : storage.mix h w = Result.ok ⟨(specFpMix ⟨h.bv⟩ ⟨w.bv⟩).toBitVec⟩ := by
  unfold storage.mix specFpMix
  simp only [lift, bind_ok]
  rfl

theorem cast_shr64 (h : U128) :
    (UScalar.cast .U64 (UScalar.wrapping_shr_IScalar h 64#i32)).bv = (UInt64.ofNat (h.val >>> 64)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.cast, UScalar.wrapping_shr_IScalar, BitVec.toNat_setWidth]
  rfl

theorem cast_low64 (h : U128) : (UScalar.cast .U64 h).bv = (UInt64.ofNat (h.val % 2 ^ 64)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.cast, BitVec.toNat_setWidth]
  simp [UScalarTy.numBits]

theorem specFpAbsorb_lt (h : Nat) (w : UInt64) : specFpAbsorb h w < 2 ^ 128 := by
  unfold specFpAbsorb
  dsimp only
  generalize specFpMix _ _ = a
  generalize specFpMix _ _ = b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftLeft_eq]
    calc a.toNat * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2 ^ 128 := by norm_num
  · omega

theorem absorb_eq (h : U128) (w : U64) :
    declaration.identical.absorb h w = Result.ok ⟨BitVec.ofNat 128 (specFpAbsorb h.val ⟨w.bv⟩)⟩ := by
  have e3 : (core.num.U64.rotate_left w 29#u32 ^^^ 11820040416388919760#u64).bv =
      ((({ toBitVec := w.bv } : UInt64) <<< 29 ||| ({ toBitVec := w.bv } : UInt64) >>> 35) ^^^
        11820040416388919760).toBitVec := by
    simp only [core.num.U64.rotate_left, UScalar.rotate_left, BitVec.rotateLeft_def]
    rfl
  have e4 : ∀ a b : UInt64, ((UScalar.cast .U128 (a.toBitVec#uscalar : U64)).wrapping_shl_IScalar 64#i32 |||
      UScalar.cast .U128 (b.toBitVec#uscalar : U64)) =
      ((BitVec.ofNat 128 (a.toNat <<< 64 ||| b.toNat))#uscalar : U128) := by
    intro a b
    apply UScalar.eq_of_val_eq
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp only [UScalar.val, UScalar.cast, UScalar.wrapping_shl_IScalar]
    simp [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (show a.toNat < 340282366920938463463374607431768211456 by omega),
      Nat.mod_eq_of_lt (show b.toNat < 340282366920938463463374607431768211456 by omega)]
  unfold declaration.identical.absorb
  simp only [lift, bind_ok, storage_mix_eq]
  have q1 : ({ toBitVec := U64.bv (UScalar.cast UScalarTy.U64 (UScalar.wrapping_shr_IScalar h 64#i32)) } : UInt64) =
      UInt64.ofNat (h.val >>> 64) := UInt64.toBitVec_inj.mp (cast_shr64 h)
  have q2 : ({ toBitVec := U64.bv (UScalar.cast UScalarTy.U64 h) } : UInt64) = UInt64.ofNat (h.val % 2 ^ 64) :=
    UInt64.toBitVec_inj.mp (cast_low64 h)
  have q3 : ({ toBitVec := U64.bv (core.num.U64.rotate_left w 29#u32 ^^^ 11820040416388919760#u64) } : UInt64) =
      ((({ toBitVec := w.bv } : UInt64) <<< 29 ||| ({ toBitVec := w.bv } : UInt64) >>> 35) ^^^
        11820040416388919760) := UInt64.toBitVec_inj.mp e3
  rw [q1, q2, q3, e4]
  rfl

theorem ofNat128_val {x : Nat} (hx : x < 2 ^ 128) : (⟨BitVec.ofNat 128 x⟩ : U128).val = x := by
  change (BitVec.ofNat 128 x).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-- `absorb` folds a word into the state as `specFpAbsorb` does. -/
theorem absorb_val (h : U128) (w : U64) :
    ∃ r, declaration.identical.absorb h w = Result.ok r ∧ r.val = specFpAbsorb h.val ⟨w.bv⟩ :=
  ⟨_, absorb_eq h w, ofNat128_val (specFpAbsorb_lt _ _)⟩

/-- `absorb_wide` folds a 128-bit word into the state as `specFpAbsorbWide` does. -/
theorem absorb_wide_val (h word : U128) :
    ∃ r, declaration.identical.absorb_wide h word = Result.ok r ∧ r.val = specFpAbsorbWide h.val word.val := by
  unfold declaration.identical.absorb_wide
  simp only [lift, bind_ok, absorb_eq]
  refine ⟨_, rfl, ?_⟩
  rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorb_lt _ _)]
  unfold specFpAbsorbWide
  rw [show ({ toBitVec := (UScalar.cast UScalarTy.U64 (UScalar.wrapping_shr_IScalar word 64#i32)).bv } : UInt64) =
      UInt64.ofNat (word.val >>> 64) from UInt64.toBitVec_inj.mp (cast_shr64 word),
    show ({ toBitVec := (UScalar.cast UScalarTy.U64 word).bv } : UInt64) = UInt64.ofNat (word.val % 2 ^ 64) from
      UInt64.toBitVec_inj.mp (cast_low64 word)]

theorem seed_val : declaration.identical.SEED.val = specFpSeed := by
  delta declaration.identical.SEED
  rfl

/-! ### Bytes -/

/-- The little-endian value of a byte list. -/
def packNat : List U8 → Nat
  | [] => 0
  | b :: r => b.val + 256 * packNat r

theorem packNat_lt : ∀ (L : List U8), packNat L < 2 ^ (8 * L.length)
  | [] => by simp [packNat]
  | b :: r => by
    have := packNat_lt r
    have hb : b.val < 256 := b.hBounds
    simp only [packNat, List.length_cons]
    rw [show 8 * (r.length + 1) = 8 + 8 * r.length by ring, Nat.pow_add]
    nlinarith
theorem fromLE_toNat : ∀ (L : List U8), (BitVec.fromLEBytes (L.map U8.bv)).toNat = packNat L
  | [] => rfl
  | b :: r => by
    have ih := fromLE_toNat r
    have hr := packNat_lt r
    have hb : b.bv.toNat < 256 := b.hBounds
    rw [List.map_cons, BitVec.fromLEBytes.eq_2]
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih, List.length_cons, List.length_map]
    have hw : 2 ^ (8 * r.length) * 256 = 2 ^ (8 * (r.length + 1)) := by
      rw [show 8 * (r.length + 1) = 8 * r.length + 8 by ring, Nat.pow_add]
    rw [Nat.mod_eq_of_lt (show b.bv.toNat < 2 ^ (8 * (r.length + 1)) by omega),
      Nat.mod_eq_of_lt (show packNat r < 2 ^ (8 * (r.length + 1)) by omega),
      Nat.mod_eq_of_lt (show packNat r <<< 8 < 2 ^ (8 * (r.length + 1)) by rw [Nat.shiftLeft_eq]; omega)]
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show b.bv.toNat < 2 ^ 8 by omega), Nat.shiftLeft_eq]
    simp only [packNat, UScalar.val]
    ring

theorem packLe_toNat : ∀ (L : List U8) (s : Nat), s + 8 * L.length ≤ 64 →
    (specFpPackLe s (L.map fun b => b.val.toUInt8)).toNat = packNat L <<< s
  | [], s, _ => by simp [specFpPackLe, packNat]
  | b :: r, s, h => by
    have hb : b.val < 256 := b.hBounds
    have ih := packLe_toNat r (s + 8) (by simp at h; omega)
    have hs : s + 8 ≤ 64 := by simp at h; omega
    simp only [List.map_cons, specFpPackLe, UInt64.toNat_or, ih, UInt64.toNat_shiftLeft]
    have hbs : (b.val.toUInt8.toUInt64).toNat = b.val := by simp [Nat.toUInt8]
    have hso : (UInt64.ofNat s).toNat = s := by simp; omega
    rw [hbs, hso, Nat.mod_eq_of_lt (show s < 64 by omega)]
    have hlt : b.val <<< s < 2 ^ (s + 8) := by
      rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity) |>.trans_le (by rw [Nat.mul_comm])
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hs)), Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hlt]
    simp only [packNat, Nat.shiftLeft_eq, Nat.pow_add]
    ring

theorem packNat_append_zeros : ∀ (L : List U8) (k : Nat), packNat (L ++ List.replicate k 0#u8) = packNat L
  | [], k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, packNat] at ih ⊢; simp [ih]
  | b :: r, k => by simp [packNat, packNat_append_zeros r k]

/-- The loop of `absorb_bytes` folds each eight-byte chunk, zero-padded, as `specFpBytesLoop` does. -/
theorem absorb_bytes_loop_val (bytes : Slice U8) :
    ∀ (h : U128) (start : Usize) (r : U128), declaration.identical.absorb_bytes_loop bytes h start = Result.ok r →
      r.val = specFpBytesLoop h.val ((bytes.val.drop start.val).map fun b => b.val.toUInt8) := by
  partial_induct declaration.identical.absorb_bytes_loop
  intro loop ih h start r run
  by_cases hlt : start < Slice.len bytes
  · simp only [hlt, ↓reduceIte, lift, bind_ok] at run
    have hn : start.val < bytes.val.length := by
      have := Slice.len_val bytes; simp only [Slice.length] at this; scalar_tac
    have hS : bytes.val.length < UScalar.size UScalarTy.Usize := by
      have := bytes.property; simp at this ⊢; scalar_tac
    have hsub : (bytes.len.wrapping_sub start).val = bytes.val.length - start.val := by
      rw [Usize.wrapping_sub_val_eq, Slice.len_val]
      simp only [Slice.length]
      rw [show bytes.val.length + (UScalar.size UScalarTy.Usize - start.val) =
        (bytes.val.length - start.val) + UScalar.size UScalarTy.Usize by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    generalize hw : core.cmp.impls.OrdUsize.min (bytes.len.wrapping_sub start) 8#usize = w at run
    have hwv : w.val = min (bytes.val.length - start.val) 8 := by
      rw [← hw]; unfold core.cmp.impls.OrdUsize.min
      split <;> rename_i hc <;> simp only [UScalar.lt_equiv, hsub] at hc ⊢ <;> scalar_tac
    have hend : (start.wrapping_add w).val = start.val + w.val := by
      rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨⟨s, back⟩, hidx, run⟩ := bind_eq_ok run
    have hspec := Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 8#usize 0#u8) { «end» := w }
      (by simp only; scalar_tac)
    rw [hidx, WP.spec_ok] at hspec
    obtain ⟨hs, hslen, hback⟩ := hspec
    obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
    obtain ⟨s2, hs2, run⟩ := bind_eq_ok run
    obtain ⟨h1, hh1, hloop⟩ := bind_eq_ok run
    have hdl : (bytes.val.drop start.val).length = bytes.val.length - start.val := List.length_drop
    have hs1v : s1.val = (bytes.val.drop start.val).take w.val := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index at hs1
      dsimp only at hs1
      split at hs1
      · cases Result.ok_injective hs1
        simp only [List.slice, hend, Nat.add_sub_cancel_left]
        exact Slice.from_val _ _
      · simp at hs1
    have hs2v : s2 = s1 := by
      unfold core.slice.Slice.copy_from_slice at hs2
      split at hs2
      · exact (Result.ok_injective hs2).symm
      · simp at hs2
    subst hs2v
    have hlen2 : s2.val.length = w.val := by rw [hs1v, List.length_take, hdl]; omega
    have hwordv : (back s2).val = s2.val ++ List.replicate (8 - w.val) 0#u8 := by
      rw [hback]
      simp only [List.setSlice!, Array.repeat_val, List.take_zero, List.nil_append, List.length_replicate,
        Nat.sub_zero, Nat.zero_add, List.drop_replicate, hlen2]
      have hw8 : w.val ≤ 8 := by omega
      simp only [show min w.val (8#usize).val = w.val by simp; omega, List.take_of_length_le (le_of_eq hlen2)]
      rfl
    have htake : ∀ (X : List U8), (X.take (min X.length 8)) = X.take 8 := by
      intro X
      by_cases hX : X.length ≤ 8
      · rw [List.take_of_length_le (by omega), List.take_of_length_le hX]
      · rw [show min X.length 8 = 8 by omega]
    have hdrop : ∀ (X : List U8), (X.drop (min X.length 8)) = X.drop 8 := by
      intro X
      by_cases hX : X.length ≤ 8
      · rw [List.drop_of_length_le (by omega), List.drop_of_length_le hX]
      · rw [show min X.length 8 = 8 by omega]
    have hword : ({ toBitVec := (core.num.U64.from_le_bytes (back s2)).bv } : UInt64) =
        specFpPackLe 0 (((bytes.val.drop start.val).map fun b => b.val.toUInt8).take 8) := by
      apply UInt64.toNat_inj.mp
      change (BitVec.fromLEBytes ((back s2).val.map U8.bv)).toNat = _
      rw [fromLE_toNat, hwordv, packNat_append_zeros,
        hs1v, ← List.map_take, packLe_toNat _ 0 (by rw [List.length_take]; omega), Nat.shiftLeft_zero,
        hwv, ← hdl, htake]
    have hh1v : h1.val = specFpAbsorb h.val
        ⟨(core.num.U64.from_le_bytes (back s2)).bv⟩ := by
      rw [absorb_eq] at hh1
      cases Result.ok_injective hh1
      exact ofNat128_val (specFpAbsorb_lt _ _)
    rw [ih _ _ _ hloop, hh1v, hword, hend]
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, bytes.val.drop start.val = b :: rest := by
      cases hX : bytes.val.drop start.val with
      | nil => rw [hX] at hdl; simp at hdl; omega
      | cons b rest => exact ⟨b, rest, rfl⟩
    rw [hbr, List.map_cons, Leap.EndStatement.specFpBytesLoop.eq_2]
    congr 1
    rw [show (b.val.toUInt8 :: List.map (fun b : U8 => b.val.toUInt8) rest) =
      List.map (fun b : U8 => b.val.toUInt8) (b :: rest) from rfl, ← hbr, ← List.map_drop]
    congr 1
    rw [← List.drop_drop, hwv, ← hdl, hdrop]
  · simp only [hlt, ↓reduceIte] at run
    cases Result.ok_injective run
    have : bytes.val.length ≤ start.val := by
      simp [Slice.len] at hlt; scalar_tac
    rw [List.drop_eq_nil_of_le this]
    simp [specFpBytesLoop]

/-- `absorb_bytes` folds a byte slice into the state as `specFpAbsorbBytes` does. -/
theorem absorb_bytes_val {h r : U128} {bytes : Slice U8} (run : declaration.identical.absorb_bytes h bytes = Result.ok r) :
    r.val = specFpAbsorbBytes h.val (bytes.val.map fun b => b.val.toUInt8) := by
  unfold declaration.identical.absorb_bytes at run
  simp only [lift, bind_ok, absorb_eq] at run
  rw [absorb_bytes_loop_val bytes _ _ r run, ofNat128_val (specFpAbsorb_lt _ _)]
  unfold specFpAbsorbBytes
  congr 2
  apply UInt64.toNat_inj.mp
  change (UScalar.cast UScalarTy.U64 bytes.len).bv.toNat = _
  simp only [UScalar.cast, BitVec.toNat_setWidth, List.length_map]
  rw [show bytes.len.bv.toNat = bytes.val.length from Slice.len_val bytes]
  simp [UScalarTy.numBits]

/-! ### Natural numbers -/

/-- Pairs of little-endian base-`2^32` digits as base-`2^64` words. -/
def pairWords : List U32 → List Nat
  | [] => []
  | [a] => [a.val]
  | a :: b :: r => (a.val + 2 ^ 32 * b.val) :: pairWords r

theorem pairWords_length : ∀ (L : List U32), (pairWords L).length = L.length / 2 + L.length % 2
  | [] => rfl
  | [_] => by simp [pairWords]
  | _ :: _ :: r => by simp only [pairWords, List.length_cons, pairWords_length r]; omega

theorem u64_ofNat_toNat (k : Nat) : (UInt64.ofNat k).toNat = k % 2 ^ 64 := by simp
theorem u32_ofNatCore_val (k : Nat) (h : k < 2 ^ UScalarTy.U32.numBits) : (U32.ofNatCore k h).val = k := by
  exact UScalar.ofNatCore_val_eq h

theorem natToWords_digits (n : Nat) :
    (specFpNatToWords n).map UInt64.toNat = pairWords (num_bigint.biguint.BigUint.digits n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [specFpNatToWords, pairWords]
    · rw [specFpNatToWords, num_bigint.biguint.BigUint.digits]
      simp only [h0, ↓reduceDIte, List.map_cons]
      by_cases hm : n / 4294967296 = 0
      · have hlt : n < 4294967296 := by omega
        rw [num_bigint.biguint.BigUint.digits]
        simp only [hm, ↓reduceDIte]
        rw [show n / 2 ^ 64 = 0 by omega, specFpNatToWords]
        simp only [↓reduceDIte, List.map_nil, pairWords, u64_ofNat_toNat, u32_ofNatCore_val]
        congr 1
        omega
      · rw [num_bigint.biguint.BigUint.digits]
        simp only [hm, ↓reduceDIte, pairWords]
        have hq : n / 4294967296 / 4294967296 = n / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul]; norm_num
        rw [hq, ← ih (n / 2 ^ 64) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num))]
        congr 1
        simp only [u64_ofNat_toNat, u32_ofNatCore_val]
        omega

theorem cast64_u32 (a : U32) : (UScalar.cast .U64 a).bv = (UInt64.ofNat a.val).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.cast, BitVec.toNat_setWidth]
  rfl

theorem pair64 (a b : U32) :
    (UScalar.cast .U64 a ||| UScalar.wrapping_shl_IScalar (UScalar.cast .U64 b) 32#i32).bv =
      (UInt64.ofNat (a.val + 2 ^ 32 * b.val)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.bv.toNat < 2 ^ 32 := a.bv.isLt
  have hb : b.bv.toNat < 2 ^ 32 := b.bv.isLt
  change (BitVec.setWidth 64 a.bv ||| (BitVec.setWidth 64 b.bv) <<< 32).toNat =
    (BitVec.ofNat 64 (a.bv.toNat + 2 ^ 32 * b.bv.toNat)).toNat
  simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.bv.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.bv.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.bv.toNat <<< 32 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show a.bv.toNat + 2 ^ 32 * b.bv.toNat < 2 ^ 64 by omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  ring

private theorem vec_index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

theorem usize_one_val : (1#usize).val = 1 := by scalar_tac

theorem usize_zero_val : (0#usize).val = 0 := by scalar_tac

theorem absorb_nat_loop_val (digits : alloc.vec.Vec U32) (len : Usize) (hlen : len.val = digits.val.length) :
    ∀ (h : U128) (i : Usize) (r : U128), declaration.identical.absorb_nat_loop digits len h i = Result.ok r →
      r.val = ((pairWords (digits.val.drop i.val)).map UInt64.ofNat).foldl specFpAbsorb h.val := by
  partial_induct declaration.identical.absorb_nat_loop
  intro loop ih h i r run
  by_cases hlt : i < len
  · simp only [hlt, ↓reduceIte, lift, bind_ok] at run
    have hiv : i.val < digits.val.length := by scalar_tac
    have hS : digits.val.length < UScalar.size UScalarTy.Usize := by
      have := digits.property; simp at this ⊢; scalar_tac
    have hi1 : (i.wrapping_add 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, usize_one_val, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨d0, hd0, run⟩ := bind_eq_ok run
    have hd0v := vec_index_some hd0
    obtain ⟨⟨i3, word1⟩, hpair, run⟩ := bind_eq_ok run
    obtain ⟨h1, hh1, hloop⟩ := bind_eq_ok run
    rw [absorb_eq] at hh1
    cases Result.ok_injective hh1
    rw [ih _ _ _ hloop, ofNat128_val (specFpAbsorb_lt _ _), List.drop_eq_getElem_cons hiv]
    have hd0e : digits.val[i.val] = d0 := by
      have := hd0v; rw [List.getElem?_eq_getElem hiv] at this; exact Option.some.inj this
    rw [hd0e]
    split at hpair
    · rename_i hlt2
      have hi1l : i.val + 1 < digits.val.length := by scalar_tac
      obtain ⟨d1, hd1, hpair⟩ := bind_eq_ok hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      have hd1e : digits.val[i.val + 1] = d1 := by
        have := vec_index_some hd1; rw [hi1, List.getElem?_eq_getElem hi1l] at this; exact Option.some.inj this
      rw [List.drop_eq_getElem_cons hi1l, hd1e]
      have hi2 : ((i.wrapping_add 1#usize).wrapping_add 1#usize).val = i.val + 2 := by
        rw [Usize.wrapping_add_val_eq, hi1, usize_one_val, Nat.mod_eq_of_lt (by omega)]
      simp only [pairWords, List.map_cons, List.foldl_cons, hi2]
      rw [show ({ toBitVec := (UScalar.cast UScalarTy.U64 d0 |||
          UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U64 d1) 32#i32).bv } : UInt64) =
          UInt64.ofNat (d0.val + 2 ^ 32 * d1.val) from UInt64.toBitVec_inj.mp (pair64 d0 d1)]
    · rename_i hge
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      have hge' : len.val ≤ (i.wrapping_add 1#usize).val := Nat.le_of_not_lt hge
      have hnil : digits.val.drop (i.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hi1, hnil, show ({ toBitVec := (UScalar.cast UScalarTy.U64 d0).bv } : UInt64) = UInt64.ofNat d0.val from
        UInt64.toBitVec_inj.mp (cast64_u32 d0)]
      rfl
  · simp only [hlt, ↓reduceIte] at run
    cases Result.ok_injective run
    have : digits.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le this]
    rfl

theorem natToWords_eq (n : Nat) :
    specFpNatToWords n = (pairWords (num_bigint.biguint.BigUint.digits n)).map UInt64.ofNat := by
  rw [← natToWords_digits, List.map_map]
  conv_lhs => rw [← List.map_id (specFpNatToWords n)]
  congr 1
  funext x
  simp

/-- `absorb_nat` folds a natural number's base-`2^64` words into the state as `specFpAbsorbNat` does. -/
theorem absorb_nat_val {h r : U128} {value : num_bigint.biguint.BigUint}
    (run : declaration.identical.absorb_nat h value = Result.ok r) :
    r.val = specFpAbsorbNat h.val value.val := by
  unfold declaration.identical.absorb_nat at run
  obtain ⟨digits, hd, run⟩ := bind_eq_ok run
  have hdv := (num_bigint.biguint.BigUint.to_u32_digits_value _ _ hd).1
  obtain ⟨q, hq, run⟩ := bind_eq_ok run
  obtain ⟨m, hm, run⟩ := bind_eq_ok run
  have hqv : q.val = digits.val.length / 2 := by
    have := Usize.div_spec (alloc.vec.Vec.len digits) (y := 2#usize) (by simp)
    rw [hq, WP.spec_ok] at this
    rw [this, alloc.vec.Vec.len_val]; rfl
  have hmv : m.val = digits.val.length % 2 := by
    have := Usize.rem_spec (alloc.vec.Vec.len digits) (y := 2#usize) (by simp)
    rw [hm, WP.spec_ok] at this
    rw [this, alloc.vec.Vec.len_val]; rfl
  simp only [lift, bind_ok, absorb_eq] at run
  rw [absorb_nat_loop_val digits _ (alloc.vec.Vec.len_val digits) _ _ r run, ofNat128_val (specFpAbsorb_lt _ _)]
  unfold specFpAbsorbNat
  rw [natToWords_eq, ← hdv, usize_zero_val, List.drop_zero]
  congr 2
  apply UInt64.toNat_inj.mp
  have hS : digits.val.length < UScalar.size UScalarTy.Usize := by
    have := digits.property; simp at this ⊢; scalar_tac
  have hadd : (q.wrapping_add m).val = digits.val.length / 2 + digits.val.length % 2 := by
    rw [UScalar.wrapping_add_val_eq, hqv, hmv, Nat.mod_eq_of_lt (by omega)]
  change (UScalar.cast UScalarTy.U64 (q.wrapping_add m)).bv.toNat = _
  simp only [UScalar.cast, BitVec.toNat_setWidth, List.length_map, pairWords_length]
  rw [show (q.wrapping_add m).bv.toNat = (q.wrapping_add m).val from rfl, hadd]
  simp [UScalarTy.numBits]

end Layered.Check
