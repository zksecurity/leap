module

public import KernelModel.Std
import Init.Data.String.Defs
import all Init.Data.String.Decode

/-! # Exact UTF-8 reads of section text -/

@[expose] public section

set_option autoImplicit false

open Aeneas Aeneas.Std
open ByteArray.utf8DecodeChar?

namespace Layered.Check.ModuleCodec

private theorem utf8_one {a : UInt8} (ha : a.toNat < 128) :
    ∃ c, String.utf8EncodeChar c = [a] := by
  have first : parseFirstByte a = .done := by
    rw [parseFirstByte_eq_done_iff_toBitVec, ← BitVec.toNat_inj]
    simp only [BitVec.extractLsb'_toNat, UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod]
    omega
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (show (assemble₁ a first).isSome from by simp [assemble₁])
  exact ⟨c, assemble₁_eq_some_iff_utf8EncodeChar_eq.mp ⟨first, hc⟩⟩

private theorem utf8_cont {a : UInt8} (ha : 128 ≤ a.toNat ∧ a.toNat ≤ 191) :
    a.isUTF8ContinuationByte := by
  simpa only [UInt8.isUTF8ContinuationByte_iff_le_and_lt, UInt8.le_iff_toNat_le,
    UInt8.lt_iff_toNat_lt, UInt8.reduceToNat, Nat.lt_succ_iff] using ha

private theorem append_low_six (a b : Nat) : (a <<< 6 ||| b % 64) = a * 64 + b % 64 := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

private theorem utf8_two {a b : UInt8} (ha : 194 ≤ a.toNat ∧ a.toNat ≤ 223)
    (hb : 128 ≤ b.toNat ∧ b.toNat ≤ 191) : ∃ c, String.utf8EncodeChar c = [a, b] := by
  have first : parseFirstByte a = .oneMore := by
    rw [parseFirstByte_eq_oneMore_iff_toBitVec, ← BitVec.toNat_inj]
    simp only [BitVec.extractLsb'_toNat, UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod]
    omega
  have hVerify : verify₂ a b = true := by
    simp only [verify₂, utf8_cont hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      UInt32.le_iff_toBitVec_le, UInt32.toBitVec_ofNat, toBitVec_assemble₂Unchecked,
      BitVec.le_def, BitVec.toNat_setWidth, BitVec.toNat_append, UInt8.toNat_toBitVec,
      Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod]
    simp only [append_low_six]
    omega
  rw [verify₂_eq_isSome_assemble₂] at hVerify
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hVerify
  exact ⟨c, assemble₂_eq_some_iff_utf8EncodeChar_eq.mp ⟨first, hc⟩⟩

private theorem utf8_three {a b c : UInt8} (ha : 224 ≤ a.toNat ∧ a.toNat ≤ 239)
    (hb : 128 ≤ b.toNat ∧ b.toNat ≤ 191)
    (haLower : a.toNat = 224 → 160 ≤ b.toNat)
    (haSurrogate : a.toNat = 237 → b.toNat ≤ 159)
    (hc : 128 ≤ c.toNat ∧ c.toNat ≤ 191) : ∃ cp, String.utf8EncodeChar cp = [a, b, c] := by
  have first : parseFirstByte a = .twoMore := by
    rw [parseFirstByte_eq_twoMore_iff_toBitVec, ← BitVec.toNat_inj]
    simp only [BitVec.extractLsb'_toNat, UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod]
    omega
  have hVerify : verify₃ a b c = true := by
    simp only [verify₃, utf8_cont hb, utf8_cont hc, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq, UInt32.le_iff_toBitVec_le, UInt32.lt_iff_toBitVec_lt,
      UInt32.toBitVec_ofNat, toBitVec_assemble₃Unchecked, BitVec.le_def, BitVec.lt_def,
      BitVec.toNat_setWidth, BitVec.toNat_append, UInt8.toNat_toBitVec, Nat.reducePow,
      BitVec.toNat_ofNat, Nat.reduceMod]
    simp only [append_low_six]
    omega
  rw [verify₃_eq_isSome_assemble₃] at hVerify
  obtain ⟨cp, found⟩ := Option.isSome_iff_exists.mp hVerify
  exact ⟨cp, assemble₃_eq_some_iff_utf8EncodeChar_eq.mp ⟨first, found⟩⟩

private theorem utf8_four {a b c d : UInt8} (ha : 240 ≤ a.toNat ∧ a.toNat ≤ 244)
    (hb : 128 ≤ b.toNat ∧ b.toNat ≤ 191)
    (haLower : a.toNat = 240 → 144 ≤ b.toNat)
    (haUpper : a.toNat = 244 → b.toNat ≤ 143)
    (hc : 128 ≤ c.toNat ∧ c.toNat ≤ 191) (hd : 128 ≤ d.toNat ∧ d.toNat ≤ 191) :
    ∃ cp, String.utf8EncodeChar cp = [a, b, c, d] := by
  have first : parseFirstByte a = .threeMore := by
    rw [parseFirstByte_eq_threeMore_iff_toBitVec, ← BitVec.toNat_inj]
    simp only [BitVec.extractLsb'_toNat, UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod]
    omega
  have hVerify : verify₄ a b c d = true := by
    simp only [verify₄, utf8_cont hb, utf8_cont hc, utf8_cont hd, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, UInt32.le_iff_toBitVec_le,
      UInt32.toBitVec_ofNat, toBitVec_assemble₄Unchecked, BitVec.le_def, BitVec.toNat_setWidth,
      BitVec.toNat_append, UInt8.toNat_toBitVec, Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod]
    simp only [append_low_six]
    omega
  rw [verify₄_eq_isSome_assemble₄] at hVerify
  obtain ⟨cp, found⟩ := Option.isSome_iff_exists.mp hVerify
  exact ⟨cp, assemble₄_eq_some_iff_utf8EncodeChar_eq.mp ⟨first, found⟩⟩

@[simp] private theorem lean_byte_toNat (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  have bound : b.val < 256 := b.bv.isLt
  simp [Nat.mod_eq_of_lt bound]

private theorem valid_utf8_cons_char {head tail : List UInt8}
    (char : ∃ c, String.utf8EncodeChar c = head) (valid : tail.toByteArray.IsValidUTF8) :
    (head ++ tail).toByteArray.IsValidUTF8 := by
  obtain ⟨c, rfl⟩ := char
  rw [List.toByteArray_append]
  exact Char.isValidUTF8_toByteArray_utf8EncodeChar.append valid

private theorem accepted_utf8_prefix (a : U8) (rest : List U8) (offset : Nat)
    (accepted : StdModel.utf8Error (a :: rest) offset = none) :
    ∃ head tail : List U8, a :: rest = head ++ tail ∧ head ≠ [] ∧
      (∃ c, String.utf8EncodeChar c = head.map (fun b => UInt8.ofNat b.val)) ∧
      StdModel.utf8Error tail (offset + head.length) = none := by
  rw [StdModel.utf8Error.eq_def] at accepted
  dsimp only at accepted
  split at accepted
  · rename_i ha
    exact ⟨[a], rest, rfl, by simp, utf8_one (by simpa only [lean_byte_toNat] using ha), accepted⟩
  · split at accepted
    · rename_i ha
      cases rest with
      | nil => cases accepted
      | cons b tail =>
        dsimp only at accepted
        split at accepted
        · rename_i hb
          exact ⟨[a, b], tail, rfl, by simp, utf8_two (by simpa only [lean_byte_toNat] using ha)
            (by simpa only [lean_byte_toNat] using hb), accepted⟩
        · cases accepted
    · split at accepted
      · rename_i ha
        cases rest with
        | nil => cases accepted
        | cons b tail =>
          dsimp only at accepted
          by_cases hb : (if a.val = 224 then 160 ≤ b.val ∧ b.val ≤ 191
              else if a.val = 237 then 128 ≤ b.val ∧ b.val ≤ 159
              else 128 ≤ b.val ∧ b.val ≤ 191)
          · rw [ite_eq_left hb] at accepted
            have bound : 128 ≤ b.val ∧ b.val ≤ 191 := by split at hb <;> (try split at hb) <;> omega
            have lower : a.val = 224 → 160 ≤ b.val := by split at hb <;> (try split at hb) <;> omega
            have surrogate : a.val = 237 → b.val ≤ 159 := by split at hb <;> (try split at hb) <;> omega
            cases tail with
            | nil => cases accepted
            | cons c tail =>
              dsimp only at accepted
              split at accepted
              · rename_i hc
                exact ⟨[a, b, c], tail, rfl, by simp, utf8_three (by simpa only [lean_byte_toNat] using ha)
                  (by simpa only [lean_byte_toNat] using bound) (by simpa only [lean_byte_toNat] using lower)
                  (by simpa only [lean_byte_toNat] using surrogate) (by simpa only [lean_byte_toNat] using hc),
                  accepted⟩
              · cases accepted
          · rw [ite_eq_right hb] at accepted
            cases accepted
      · split at accepted
        · rename_i ha
          cases rest with
          | nil => cases accepted
          | cons b tail =>
            dsimp only at accepted
            by_cases hb : (if a.val = 240 then 144 ≤ b.val ∧ b.val ≤ 191
                else if a.val = 244 then 128 ≤ b.val ∧ b.val ≤ 143
                else 128 ≤ b.val ∧ b.val ≤ 191)
            · rw [ite_eq_left hb] at accepted
              have bound : 128 ≤ b.val ∧ b.val ≤ 191 := by split at hb <;> (try split at hb) <;> omega
              have lower : a.val = 240 → 144 ≤ b.val := by split at hb <;> (try split at hb) <;> omega
              have upper : a.val = 244 → b.val ≤ 143 := by split at hb <;> (try split at hb) <;> omega
              cases tail with
              | nil => cases accepted
              | cons c tail =>
                dsimp only at accepted
                split at accepted
                · rename_i hc
                  cases tail with
                  | nil => cases accepted
                  | cons d tail =>
                    dsimp only at accepted
                    split at accepted
                    · rename_i hd
                      exact ⟨[a, b, c, d], tail, rfl, by simp, utf8_four (by simpa only [lean_byte_toNat] using ha)
                        (by simpa only [lean_byte_toNat] using bound) (by simpa only [lean_byte_toNat] using lower)
                        (by simpa only [lean_byte_toNat] using upper) (by simpa only [lean_byte_toNat] using hc)
                        (by simpa only [lean_byte_toNat] using hd), accepted⟩
                    · cases accepted
                · cases accepted
            · rw [ite_eq_right hb] at accepted
              cases accepted
        · cases accepted

/-- A byte slice that passes the extracted UTF-8 check has a lossless Lean string reading. -/
theorem utf8Error_none_valid (bytes : List U8) (offset : Nat)
    (accepted : StdModel.utf8Error bytes offset = none) :
    (bytes.map (fun b => UInt8.ofNat b.val)).toByteArray.IsValidUTF8 := by
  cases bytes with
  | nil => simp
  | cons a rest =>
    obtain ⟨head, tail, split, nonempty, encoded, acceptedTail⟩ := accepted_utf8_prefix a rest offset accepted
    have shorter : tail.length < (a :: rest).length := by
      rw [split, List.length_append]
      have positive := List.length_pos_iff.mpr nonempty
      omega
    rw [split, List.map_append]
    exact valid_utf8_cons_char encoded (utf8Error_none_valid tail (offset + head.length) acceptedTail)
termination_by bytes.length

end Layered.Check.ModuleCodec
