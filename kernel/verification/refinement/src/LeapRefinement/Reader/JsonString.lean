module

public import Kernel
public import LeapRefinement.Export.Json
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.Hex
import all Init.Control.State
import all Init.Data.List.Control

/-!
# Extracted Record-Local JSON String & Plain-String Reader Proofs

Proves soundness, completeness, and suffix preservation against the existing Aeneas-extracted
bodies in `Kernel.Funs` (with concrete stdlib models in `KernelModel.Std` and `KernelModel.StdExtra`,
using no axioms for opaque reader paths):
- UTF-8 byte/character bridge (`bytesOfChars`, `StdModel.utf8Error`, `StdModel.stringOfStr`,
  `StdModel.charBoundary`, and `StdModel.strGet`).
- Record-layer `< U32.max` length guard on `Kernel.json.Document.parse` (including explicit
  rejection at equality `text.val.length = U32.max`), supplying the local `≤ U32.max` offset-safety
  bound for `Kernel.json.string`.
- Extracted `Kernel.json.unicode_escape_loop` / `Kernel.json.unicode_escape` matching
  `Leap.Export.hex4` (case-insensitive 4-hex-digit `\uXXXX`).
- Extracted `Kernel.json.string_loop` / `Kernel.json.string` and `Kernel.json.decode_loop` /
  `Kernel.json.decode` / `Kernel.json.Value.as_str` agreeing with `Leap.Export.string` across
  unescaped scalars, simple escapes, BMP `\uXXXX` (including embedded `\u0000` NUL), valid UTF-16
  surrogate pairs, rejection of raw control bytes `< 0x20` (including raw `0x00`) and unpaired
  surrogates, and exact suffix preservation.
- Extracted `Kernel.ingest.plain_end_loop` / `Kernel.ingest.plain_end` /
  `Kernel.ingest.Exact.plain_string` on arbitrary-length remaining slices (which may exceed
  `U32.max`), characterizing the unescaped fast subset (`PlainChar`), preserving the trailing
  suffix, agreeing with full JSON on that subset, and rejecting escapes/control bytes.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Export
open Leap.Refinement.Fixpoint

/-! ### UTF-8 byte-to-character bridge for `Str` and `Slice Std.U8` -/

/-- Convert a `Std.U8` scalar to a Lean `UInt8`. -/
def u8ToUInt8 (b : Std.U8) : UInt8 :=
  UInt8.ofNat b.val

/-- Convert a Lean `UInt8` to a `Std.U8` scalar. -/
def uint8ToU8 (b : UInt8) : Std.U8 :=
  U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)

@[simp] theorem uint8ToU8_val (b : UInt8) : (uint8ToU8 b).val = b.toNat := rfl

@[simp] theorem u8ToUInt8_uint8ToU8 (b : UInt8) : u8ToUInt8 (uint8ToU8 b) = b := by
  unfold u8ToUInt8 uint8ToU8
  exact UInt8.ofNat_toNat

@[simp] theorem uint8ToU8_u8ToUInt8 (b : Std.U8) : uint8ToU8 (u8ToUInt8 b) = b := by
  have hb : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
  apply UScalar.eq_of_val_eq
  simp [uint8ToU8, u8ToUInt8, UInt8.toNat, UInt8.ofNat]

theorem u8_val_lt_256 (b : Std.U8) : b.val < 256 := by
  have := b.hBounds
  simpa [UScalarTy.numBits] using this

/-- Encode a list of Lean `Char`s to UTF-8 `Std.U8` bytes. -/
def bytesOfChars (cs : List Char) : List Std.U8 :=
  (cs.flatMap String.utf8EncodeChar).map uint8ToU8

@[simp] theorem bytesOfChars_nil : bytesOfChars [] = [] := rfl

theorem bytesOfChars_cons (c : Char) (cs : List Char) :
    bytesOfChars (c :: cs) = bytesOfChars [c] ++ bytesOfChars cs := by
  simp [bytesOfChars, List.flatMap_cons, List.map_append]

theorem bytesOfChars_append (cs₁ cs₂ : List Char) :
    bytesOfChars (cs₁ ++ cs₂) = bytesOfChars cs₁ ++ bytesOfChars cs₂ := by
  simp [bytesOfChars, List.flatMap_append, List.map_append]

theorem bytesOfChars_map_u8ToUInt8 (cs : List Char) :
    (bytesOfChars cs).map u8ToUInt8 = cs.flatMap String.utf8EncodeChar := by
  simp [bytesOfChars, List.map_map, Function.comp_def]

theorem bytesOfChars_ascii {c : Char} (hc : c.toNat < 0x80) :
    bytesOfChars [c] = [U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)] := by
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold String.utf8EncodeChar
  have hle : c.val.toNat ≤ 0x7f := by change c.toNat ≤ 0x7f; omega
  simp only [hle, ↓reduceIte, List.map_cons, List.map_nil]
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [uint8ToU8_val, UInt8.toNat_ofNat']
  change c.toNat % 256 = c.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem bytesOfChars_nonAscii_mem {c : Char} (hc : 0x80 ≤ c.toNat) :
    ∀ b ∈ bytesOfChars [c], 0x80 ≤ b.val := by
  intro b hb
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
  unfold String.utf8EncodeChar at hb
  have hgt : ¬ c.val.toNat ≤ 0x7f := by change ¬ c.toNat ≤ 0x7f; omega
  simp only [hgt, ↓reduceIte] at hb
  by_cases h2 : c.val.toNat ≤ 0x7ff
  · simp only [h2, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    rcases hb with rfl | rfl <;>
      · simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega
  · simp only [h2, ↓reduceIte] at hb
    by_cases h3 : c.val.toNat ≤ 0xffff
    · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hb
      rcases hb with rfl | rfl | rfl <;>
        · simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega
    · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;>
        · simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega

theorem bytesOfChars_head_nonContinuation (c : Char) :
    ∃ b rest, bytesOfChars [c] = b :: rest ∧ (b.val < 0x80 ∨ 0xC0 ≤ b.val) := by
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold String.utf8EncodeChar
  by_cases h1 : c.val.toNat ≤ 0x7f
  · simp only [h1, ↓reduceIte, List.map_cons, List.map_nil]
    refine ⟨_, [], rfl, Or.inl ?_⟩
    simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c.val.toNat ≤ 0x7ff
    · simp only [h2, ↓reduceIte, List.map_cons, List.map_nil]
      refine ⟨_, _, rfl, Or.inr ?_⟩
      simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c.val.toNat ≤ 0xffff
      · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil]
        refine ⟨_, _, rfl, Or.inr ?_⟩
        simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega
      · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil]
        refine ⟨_, _, rfl, Or.inr ?_⟩
        simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega

theorem charBoundary_bytesOfChars_append (s : Str) (cs₁ cs₂ : List Char)
    (h : s.val = bytesOfChars (cs₁ ++ cs₂)) :
    StdModel.charBoundary s (bytesOfChars cs₁).length = true := by
  unfold StdModel.charBoundary
  rw [h, bytesOfChars_append]
  cases cs₂ with
  | nil => simp
  | cons c tl =>
    rw [bytesOfChars_cons]
    obtain ⟨b, rest, hc, hnc⟩ := bytesOfChars_head_nonContinuation c
    rw [hc]
    simp only [List.length_append, List.cons_append, List.length_cons]
    split
    · rfl
    · rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [hnc]

private theorem fromUTF8?_toByteArray_eq (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  simp [String.fromUTF8?, s.isValidUTF8]

theorem stringOfStr_bytesOfChars (s : Str) (cs : List Char) (h : s.val = bytesOfChars cs) :
    StdModel.stringOfStr s = .ok (String.ofList cs) := by
  unfold StdModel.stringOfStr
  have hmap : s.val.map (fun b => UInt8.ofNat b.val) = cs.flatMap String.utf8EncodeChar := by
    rw [h]; exact bytesOfChars_map_u8ToUInt8 cs
  have hba : ByteArray.mk (s.val.map (fun b => UInt8.ofNat b.val)).toArray =
      (String.ofList cs).toByteArray := by
    have henc : (String.ofList cs).toList.utf8Encode = (String.ofList cs).toByteArray :=
      String.utf8Encode_toList
    rw [String.toList_ofList] at henc
    rw [← henc]
    apply ByteArray.ext
    apply _root_.Array.ext'
    simp only [hmap, List.utf8Encode, List.toList_data_toByteArray]
  rw [hba, fromUTF8?_toByteArray_eq]

theorem bytesOfChars_inj {cs₁ cs₂ : List Char} (h : bytesOfChars cs₁ = bytesOfChars cs₂) :
    cs₁ = cs₂ := by
  have hmap : cs₁.flatMap String.utf8EncodeChar = cs₂.flatMap String.utf8EncodeChar := by
    rw [← bytesOfChars_map_u8ToUInt8, ← bytesOfChars_map_u8ToUInt8, h]
  have h1 : (String.ofList cs₁).toByteArray = (String.ofList cs₂).toByteArray := by
    have e1 : (String.ofList cs₁).toList.utf8Encode = (String.ofList cs₁).toByteArray :=
      String.utf8Encode_toList
    have e2 : (String.ofList cs₂).toList.utf8Encode = (String.ofList cs₂).toByteArray :=
      String.utf8Encode_toList
    rw [String.toList_ofList] at e1 e2
    rw [← e1, ← e2]
    unfold List.utf8Encode
    rw [hmap]
  have hstr : String.ofList cs₁ = String.ofList cs₂ := by
    have h2 := congrArg String.fromUTF8? h1
    rw [fromUTF8?_toByteArray_eq, fromUTF8?_toByteArray_eq] at h2
    exact Option.some.inj h2
  have h3 := congrArg String.toList hstr
  simpa [String.toList_ofList] using h3

/-- `StdModel.utf8Error` accepts every `bytesOfChars cs`. -/
theorem utf8Error_bytesOfChars (cs : List Char) (off : Nat) :
    StdModel.utf8Error (bytesOfChars cs) off = none := by
  induction cs generalizing off with
  | nil => rfl
  | cons c tl ih =>
    rw [bytesOfChars_cons]
    have hv := c.valid
    simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    conv_lhs =>
      arg 1
      arg 1
      arg 2
      unfold String.utf8EncodeChar
    by_cases h1 : c.val.toNat ≤ 0x7f
    · simp only [h1, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [StdModel.utf8Error.eq_def]
      simp only
      rw [ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)]
      exact ih (off + 1)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.val.toNat ≤ 0x7ff
      · simp only [h2, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [StdModel.utf8Error.eq_def]
        simp only
        rw [ite_eq_right (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
          ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
          ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)]
        exact ih (off + 2)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : c.val.toNat ≤ 0xffff
        · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          rw [StdModel.utf8Error.eq_def]
          simp only
          rw [ite_eq_right (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
            ite_eq_right (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
            ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)]
          have hmid : (if (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 16 + 224))).val = 224
              then 160 ≤ (uint8ToU8 (UInt8.ofNat (c.val.toNat / 64 % 64 + 128))).val ∧
                (uint8ToU8 (UInt8.ofNat (c.val.toNat / 64 % 64 + 128))).val ≤ 191
              else if (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 16 + 224))).val = 237
              then 128 ≤ (uint8ToU8 (UInt8.ofNat (c.val.toNat / 64 % 64 + 128))).val ∧
                (uint8ToU8 (UInt8.ofNat (c.val.toNat / 64 % 64 + 128))).val ≤ 159
              else 128 ≤ (uint8ToU8 (UInt8.ofNat (c.val.toNat / 64 % 64 + 128))).val ∧
                (uint8ToU8 (UInt8.ofNat (c.val.toNat / 64 % 64 + 128))).val ≤ 191) := by
            simp only [uint8ToU8_val, UInt8.toNat_ofNat']
            split_ifs <;> omega
          rw [ite_eq_left hmid,
            ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)]
          exact ih (off + 3)
        · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          rw [StdModel.utf8Error.eq_def]
          simp only
          rw [ite_eq_right (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
            ite_eq_right (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
            ite_eq_right (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
            ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)]
          have hmid : (if (uint8ToU8 (UInt8.ofNat (c.val.toNat / 262144 % 8 + 240))).val = 240
              then 144 ≤ (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128))).val ∧
                (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128))).val ≤ 191
              else if (uint8ToU8 (UInt8.ofNat (c.val.toNat / 262144 % 8 + 240))).val = 244
              then 128 ≤ (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128))).val ∧
                (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128))).val ≤ 143
              else 128 ≤ (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128))).val ∧
                (uint8ToU8 (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128))).val ≤ 191) := by
            simp only [uint8ToU8_val, UInt8.toNat_ofNat']
            split_ifs <;> omega
          rw [ite_eq_left hmid,
            ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega),
            ite_eq_left (by simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)]
          exact ih (off + 4)

private theorem char_val_ofNat_valid {k : Nat} (hk : k.isValidChar) :
    (Char.ofNat k).val.toNat = k := by
  simp only [Char.ofNat, hk, ↓reduceDIte, Char.ofNatAux, UInt32.toNat, BitVec.toNat_ofNatLT]

private theorem utf8_decode_2 {a b : Std.U8}
    (ha : 0xC2 ≤ a.val ∧ a.val ≤ 0xDF) (hb : 0x80 ≤ b.val ∧ b.val ≤ 0xBF) :
    let k := (a.val - 0xC0) * 64 + (b.val - 0x80)
    bytesOfChars [Char.ofNat k] = [a, b] := by
  intro k
  have hk_valid : k.isValidChar := Or.inl (by omega)
  have hval := char_val_ofNat_valid hk_valid
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold String.utf8EncodeChar
  simp only [hval]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor <;> (apply UScalar.eq_of_val_eq; simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)

private theorem utf8_decode_3 {a b c : Std.U8}
    (ha : 0xE0 ≤ a.val ∧ a.val ≤ 0xEF)
    (hb : if a.val = 0xE0 then 0xA0 ≤ b.val ∧ b.val ≤ 0xBF
          else if a.val = 0xED then 0x80 ≤ b.val ∧ b.val ≤ 0x9F
          else 0x80 ≤ b.val ∧ b.val ≤ 0xBF)
    (hc : 0x80 ≤ c.val ∧ c.val ≤ 0xBF) :
    let k := (a.val - 0xE0) * 4096 + (b.val - 0x80) * 64 + (c.val - 0x80)
    bytesOfChars [Char.ofNat k] = [a, b, c] := by
  intro k
  have hk_eq : k = (a.val - 0xE0) * 4096 + (b.val - 0x80) * 64 + (c.val - 0x80) := rfl
  have hk_range : 0x800 ≤ k ∧ k ≤ 0xFFFF ∧ (k < 0xD800 ∨ 0xE000 ≤ k) := by
    split_ifs at hb <;> omega
  have hb_range : 0x80 ≤ b.val ∧ b.val ≤ 0xBF := by split_ifs at hb <;> omega
  have hk_valid : k.isValidChar := by
    rcases hk_range.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩
  have hval := char_val_ofNat_valid hk_valid
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold String.utf8EncodeChar
  simp only [hval]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply UScalar.eq_of_val_eq; simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)

private theorem utf8_decode_4 {a b c d : Std.U8}
    (ha : 0xF0 ≤ a.val ∧ a.val ≤ 0xF4)
    (hb : if a.val = 0xF0 then 0x90 ≤ b.val ∧ b.val ≤ 0xBF
          else if a.val = 0xF4 then 0x80 ≤ b.val ∧ b.val ≤ 0x8F
          else 0x80 ≤ b.val ∧ b.val ≤ 0xBF)
    (hc : 0x80 ≤ c.val ∧ c.val ≤ 0xBF) (hd : 0x80 ≤ d.val ∧ d.val ≤ 0xBF) :
    let k := (a.val - 0xF0) * 262144 + (b.val - 0x80) * 4096 + (c.val - 0x80) * 64 + (d.val - 0x80)
    bytesOfChars [Char.ofNat k] = [a, b, c, d] := by
  intro k
  have hk_eq : k = (a.val - 0xF0) * 262144 + (b.val - 0x80) * 4096 + (c.val - 0x80) * 64 + (d.val - 0x80) := rfl
  have hk_range : 0x10000 ≤ k ∧ k < 0x110000 := by
    split_ifs at hb <;> omega
  have hb_range : 0x80 ≤ b.val ∧ b.val ≤ 0xBF := by split_ifs at hb <;> omega
  have hk_valid : k.isValidChar := Or.inr ⟨by omega, hk_range.2⟩
  have hval := char_val_ofNat_valid hk_valid
  simp only [bytesOfChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold String.utf8EncodeChar
  simp only [hval]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UScalar.eq_of_val_eq; simp only [uint8ToU8_val, UInt8.toNat_ofNat']; omega)

/-- Converse UTF-8 completeness: every byte list accepted by `StdModel.utf8Error` is
`bytesOfChars cs` for some list of valid Unicode scalars `cs`. -/
theorem utf8Error_none_exists_chars :
    ∀ (l : List Std.U8) (off : Nat),
      StdModel.utf8Error l off = none → ∃ cs : List Char, l = bytesOfChars cs := by
  intro l
  induction hlen : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro off h
    match l with
    | [] => exact ⟨[], rfl⟩
    | a :: rest =>
      rw [StdModel.utf8Error.eq_def] at h
      simp only at h
      by_cases h1 : a.val < 0x80
      · rw [ite_eq_left h1] at h
        obtain ⟨cs, rfl⟩ := ih rest.length (by simp [← hlen]) rest rfl (off + 1) h
        refine ⟨Char.ofNat a.val :: cs, ?_⟩
        have haval : (Char.ofNat a.val).toNat = a.val := by
          change (Char.ofNat a.val).val.toNat = a.val
          exact char_val_ofNat_valid (Or.inl (by omega))
        rw [bytesOfChars_cons, bytesOfChars_ascii (by omega)]
        congr 1
        apply UScalar.eq_of_val_eq
        exact haval.symm
      · rw [ite_eq_right h1] at h
        by_cases h2 : 0xC2 ≤ a.val ∧ a.val ≤ 0xDF
        · rw [ite_eq_left h2] at h
          match rest with
          | [] => cases h
          | b :: tail =>
            dsimp only at h
            by_cases hb : 0x80 ≤ b.val ∧ b.val ≤ 0xBF
            · rw [ite_eq_left hb] at h
              obtain ⟨cs, rfl⟩ := ih tail.length (by simp [← hlen]) tail rfl (off + 2) h
              refine ⟨Char.ofNat ((a.val - 0xC0) * 64 + (b.val - 0x80)) :: cs, ?_⟩
              rw [bytesOfChars_cons, utf8_decode_2 h2 hb]; rfl
            · rw [ite_eq_right hb] at h; cases h
        · rw [ite_eq_right h2] at h
          by_cases h3 : 0xE0 ≤ a.val ∧ a.val ≤ 0xEF
          · rw [ite_eq_left h3] at h
            match rest with
            | [] => cases h
            | b :: tail =>
              dsimp only at h
              by_cases hb : (if a.val = 0xE0 then 0xA0 ≤ b.val ∧ b.val ≤ 0xBF
                  else if a.val = 0xED then 0x80 ≤ b.val ∧ b.val ≤ 0x9F
                  else 0x80 ≤ b.val ∧ b.val ≤ 0xBF)
              · rw [ite_eq_left hb] at h
                match tail with
                | [] => cases h
                | c :: tail2 =>
                  dsimp only at h
                  by_cases hc : 0x80 ≤ c.val ∧ c.val ≤ 0xBF
                  · rw [ite_eq_left hc] at h
                    obtain ⟨cs, rfl⟩ := ih tail2.length (by simp [← hlen]; omega) tail2 rfl (off + 3) h
                    refine ⟨Char.ofNat ((a.val - 0xE0) * 4096 + (b.val - 0x80) * 64 + (c.val - 0x80)) :: cs, ?_⟩
                    rw [bytesOfChars_cons, utf8_decode_3 h3 hb hc]; rfl
                  · rw [ite_eq_right hc] at h; cases h
              · rw [ite_eq_right hb] at h; cases h
          · rw [ite_eq_right h3] at h
            by_cases h4 : 0xF0 ≤ a.val ∧ a.val ≤ 0xF4
            · rw [ite_eq_left h4] at h
              match rest with
              | [] => cases h
              | b :: tail =>
                dsimp only at h
                by_cases hb : (if a.val = 0xF0 then 0x90 ≤ b.val ∧ b.val ≤ 0xBF
                    else if a.val = 0xF4 then 0x80 ≤ b.val ∧ b.val ≤ 0x8F
                    else 0x80 ≤ b.val ∧ b.val ≤ 0xBF)
                · rw [ite_eq_left hb] at h
                  match tail with
                  | [] => cases h
                  | c :: tail2 =>
                    dsimp only at h
                    by_cases hc : 0x80 ≤ c.val ∧ c.val ≤ 0xBF
                    · rw [ite_eq_left hc] at h
                      match tail2 with
                      | [] => cases h
                      | d :: tail3 =>
                        dsimp only at h
                        by_cases hd : 0x80 ≤ d.val ∧ d.val ≤ 0xBF
                        · rw [ite_eq_left hd] at h
                          obtain ⟨cs, rfl⟩ := ih tail3.length (by simp [← hlen]; omega) tail3 rfl (off + 4) h
                          refine ⟨Char.ofNat ((a.val - 0xF0) * 262144 + (b.val - 0x80) * 4096 +
                              (c.val - 0x80) * 64 + (d.val - 0x80)) :: cs, ?_⟩
                          rw [bytesOfChars_cons, utf8_decode_4 h4 hb hc hd]; rfl
                        · rw [ite_eq_right hd] at h; cases h
                    · rw [ite_eq_right hc] at h; cases h
                · rw [ite_eq_right hb] at h; cases h
            · rw [ite_eq_right h4] at h; cases h

private theorem byteArray_toList_loop_eq (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [_root_.Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, _root_.Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by
      rw [_root_.Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

private theorem stringOfStr_toStr_ok (s : String) (hle : s.toByteArray.size ≤ U32.max) :
    StdModel.stringOfStr (toStr s) = .ok s := by
  rw [toStr_eq s hle]
  unfold StdModel.stringOfStr toStrOfLe
  have hba : ByteArray.mk ((((Slice.from (s.toByteArray.toList.map
      (fun x : UInt8 => (⟨x.toNat, by cases x; simp only [UInt8.toNat_ofBitVec, UScalarTy.U8_numBits_eq, Nat.reducePow]; omega⟩ : U8)))
      (by simp only [List.length_map, ByteArray.length_toList]; exact hle.trans (by
        have := System.Platform.numBits_eq
        rcases this with h | h <;> simp [U32.max, Usize.max, U32.numBits, Usize.numBits, h]))).val).map
      (fun b => UInt8.ofNat b.val)).toArray) = s.toByteArray := by
    apply ByteArray.ext
    apply _root_.Array.ext'
    simp only [Slice.from_val, List.map_map]
    have hlist : s.toByteArray.toList = s.toByteArray.data.toList := by
      simpa [ByteArray.toList] using byteArray_toList_loop_eq s.toByteArray 0 []
    rw [hlist]
    conv_rhs => rw [← List.map_id s.toByteArray.data.toList]
    apply List.map_congr_left
    intro b _
    change UInt8.ofNat b.toNat = b
    exact UInt8.ofNat_toNat
  rw [hba, fromUTF8?_toByteArray_eq]

private theorem error_from_toStr_ok (s : String) (hle : s.toByteArray.size ≤ U32.max) :
    ∃ e : Kernel.error_ast.Error Kernel.error.Diagnostic,
      core.convert.IntoFrom.into Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr s) = .ok e := by
  simp only [core.convert.IntoFrom.into,
    Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.from,
    Kernel.error.Diagnostic.Insts.CoreConvertFromShared0Str.from,
    Str.Insts.AllocBorrowToOwnedString.to_owned, stringOfStr_toStr_ok s hle,
    Kernel.error.Diagnostic.Insts.CoreConvertFromString.from,
    alloc.string.String.Insts.CoreCloneClone.clone, Kernel.error.Diagnostic.new,
    Std.bind_ok]
  exact ⟨_, rfl⟩

/-! ### Record-layer `< U32.max` guard (`Kernel.json.Document.parse`) -/

/-- `Kernel.json.Document.parse` rejects any record of length `≥ U32.max` (including exact equality
`text.val.length = U32.max`) before parsing any value. -/
theorem json_document_parse_rejects_ge_u32_max (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (text : Str) (hge : U32.max ≤ text.val.length) :
    ∃ (e : Kernel.error_ast.Error Kernel.error.Diagnostic) (doc' : Kernel.json.Document),
      Kernel.json.Document.parse doc text = .ok (.Err e, doc') := by
  unfold Kernel.json.Document.parse
  simp only [alloc.vec.Vec.clear, core.str.Str.as_bytes, lift, Std.bind_ok]
  erw [Std.bind_ok]
  have hcast : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    have hmax32 : core.num.U32.MAX.val = U32.max := by
      simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
    simp only [UScalar.cast_val_eq, hnum, hmax32]
    have : U32.max < 2 ^ 64 := by simp [U32.max, U32.numBits]
    exact Nat.mod_eq_of_lt this
  have hlen : (Slice.len text).val = text.val.length := rfl
  have hcmp : Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX := by
    change (UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val
    rw [hcast, hlen]; exact hge
  rw [ite_eq_left hcmp]
  obtain ⟨e, he⟩ := error_from_toStr_ok "JSON record too long" (by simp [U32.max, U32.numBits]; decide)
  rw [he, Std.bind_ok]
  exact ⟨e, _, rfl⟩

/-- Exact equality rejection at `text.val.length = U32.max`. -/
theorem json_document_parse_rejects_eq_u32_max (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (text : Str) (heq : text.val.length = U32.max) :
    ∃ (e : Kernel.error_ast.Error Kernel.error.Diagnostic) (doc' : Kernel.json.Document),
      Kernel.json.Document.parse doc text = .ok (.Err e, doc') :=
  json_document_parse_rejects_ge_u32_max w64 doc text (Nat.le_of_eq heq.symm)

/-- A record strictly below `U32.max` satisfies the local `≤ U32.max` offset-safety bound. -/
theorem u32_offset_bound_of_lt {n : Nat} (h : n < U32.max) : n ≤ U32.max :=
  Nat.le_of_lt h

/-! ### Extracted `Kernel.json.unicode_escape_loop` and `Kernel.json.unicode_escape` -/

/-- Case-insensitive ASCII hex digit value of a byte, matching `Kernel.json.unicode_escape_loop`. -/
def hexByteVal? (b : Std.U8) : Option Nat :=
  if 48 ≤ b.val ∧ b.val ≤ 57 then some (b.val - 48)
  else if 97 ≤ b.val ∧ b.val ≤ 102 then some (b.val - 97 + 10)
  else if 65 ≤ b.val ∧ b.val ≤ 70 then some (b.val - 65 + 10)
  else none

theorem hexByteVal?_lt {b : Std.U8} {v : Nat} (h : hexByteVal? b = some v) : v < 16 := by
  unfold hexByteVal? at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

theorem hexByteVal?_eq_hexValue_ascii {c : Char} (hc : c.toNat < 0x80) :
    hexByteVal? (U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)) =
      Leap.Export.hexValue c := by
  unfold hexByteVal? Leap.Export.hexValue
  have hval : (U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)).val = c.toNat := rfl
  rw [hval]
  by_cases h0 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · rw [ite_eq_left h0]
    have h0' : '0' ≤ c ∧ c ≤ '9' := h0
    rw [ite_eq_left h0']; rfl
  · rw [ite_eq_right h0]
    have h0' : ¬ ('0' ≤ c ∧ c ≤ '9') := h0
    rw [ite_eq_right h0']
    by_cases ha : 97 ≤ c.toNat ∧ c.toNat ≤ 102
    · rw [ite_eq_left ha]
      have ha' : 'a' ≤ c ∧ c ≤ 'f' := ha
      rw [ite_eq_left ha']; rfl
    · rw [ite_eq_right ha]
      have ha' : ¬ ('a' ≤ c ∧ c ≤ 'f') := ha
      rw [ite_eq_right ha']
      by_cases hA : 65 ≤ c.toNat ∧ c.toNat ≤ 70
      · rw [ite_eq_left hA]
        have hA' : 'A' ≤ c ∧ c ≤ 'F' := hA
        rw [ite_eq_left hA']; rfl
      · rw [ite_eq_right hA]
        have hA' : ¬ ('A' ≤ c ∧ c ≤ 'F') := hA
        rw [ite_eq_right hA']

theorem hexByteVal?_nonAscii_none {b : Std.U8} (hb : 0x80 ≤ b.val) : hexByteVal? b = none := by
  unfold hexByteVal?
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem hexValue_nonAscii_none {c : Char} (hc : 0x80 ≤ c.toNat) : Leap.Export.hexValue c = none := by
  unfold Leap.Export.hexValue
  rw [ite_eq_right (by change ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57); omega),
    ite_eq_right (by change ¬(97 ≤ c.toNat ∧ c.toNat ≤ 102); omega),
    ite_eq_right (by change ¬(65 ≤ c.toNat ∧ c.toNat ≤ 70); omega)]

/-- One-step evaluation of `Kernel.json.unicode_escape_loop` when a byte `b` is available. -/
private theorem json_unicode_escape_loop_step_some (iter : core.slice.iter.Iter Std.U8)
    (b : Std.U8) (iter1 : core.slice.iter.Iter Std.U8) (unit : Std.U32)
    (hnext : core.slice.iter.IteratorSliceIter.next iter = .ok (some b, iter1)) :
    Kernel.json.unicode_escape_loop iter unit =
      match hexByteVal? b with
      | some d =>
        let unit1 := Std.U32.wrapping_add (Std.U32.wrapping_mul unit 16#u32)
          (core.convert.num.FromU32U8.from (U8.ofNatCore (d % 256) (by
            simp only [UScalarTy.U8_numBits_eq]; omega)))
        Kernel.json.unicode_escape_loop iter1 unit1
      | none =>
        (do
          let e ← Kernel.json.unicode_escape.closure.Insts.CoreOpsFunctionFnTupleErrorDiagnostic.call () ()
          .ok (Sum.inr e)) := by
  have hb := u8_val_lt_256 b
  rw [Kernel.json.unicode_escape_loop.eq_def, hnext, Std.bind_ok]
  simp only [uncurry]
  unfold hexByteVal?
  by_cases h0 : 48 ≤ b.val ∧ b.val ≤ 57
  · rw [ite_eq_left h0]
    have hge : 48#u8 ≤ b := h0.1
    have hle : b ≤ 57#u8 := h0.2
    simp only [hge, hle, ↓reduceIte, lift, Std.bind_ok]
    have hdig : Std.U8.wrapping_sub b 48#u8 =
        U8.ofNatCore ((b.val - 48) % 256) (by simp only [UScalarTy.U8_numBits_eq]; omega) := by
      apply UScalar.eq_of_val_eq
      have h48 : (48#u8).val = 48 := rfl
      have hv : (U8.ofNatCore ((b.val - 48) % 256) (by simp only [UScalarTy.U8_numBits_eq]; omega)).val =
          (b.val - 48) % 256 := rfl
      rw [hv]
      simp only [Std.U8.wrapping_sub, UScalar.wrapping_sub_val_eq, UScalar.size,
        UScalarTy.U8_numBits_eq, h48]
      omega
    rw [hdig]
  · rw [ite_eq_right h0]
    have hnot0 : (if 48#u8 ≤ b then if b <= 57#u8 then
        (do let digit ← lift (Std.U8.wrapping_sub b 48#u8); Result.ok (Sum.inr (iter1, digit)))
      else Result.ok (Sum.inl iter1) else Result.ok (Sum.inl iter1)) = Result.ok (Sum.inl iter1) := by
      by_cases h1 : 48#u8 ≤ b
      · have h2 : ¬(b ≤ 57#u8) := by intro hle; exact h0 ⟨h1, hle⟩
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
    rw [hnot0, Std.bind_ok]
    dsimp only
    by_cases ha : 97 ≤ b.val ∧ b.val ≤ 102
    · rw [ite_eq_left ha]
      have hge : 97#u8 ≤ b := ha.1
      have hle : b ≤ 102#u8 := ha.2
      simp only [hge, hle, ↓reduceIte, lift, Std.bind_ok]
      have hdig : Std.U8.wrapping_add (Std.U8.wrapping_sub b 97#u8) 10#u8 =
          U8.ofNatCore ((b.val - 97 + 10) % 256) (by simp only [UScalarTy.U8_numBits_eq]; omega) := by
        apply UScalar.eq_of_val_eq
        have h97 : (97#u8).val = 97 := rfl
        have h10 : (10#u8).val = 10 := rfl
        have hv : (U8.ofNatCore ((b.val - 97 + 10) % 256) (by simp only [UScalarTy.U8_numBits_eq]; omega)).val =
            (b.val - 97 + 10) % 256 := rfl
        rw [hv]
        simp only [Std.U8.wrapping_add, Std.U8.wrapping_sub, UScalar.wrapping_add_val_eq,
          UScalar.wrapping_sub_val_eq, UScalar.size, UScalarTy.U8_numBits_eq, h97, h10]
        omega
      rw [hdig]
    · rw [ite_eq_right ha]
      have hnota : (if 97#u8 ≤ b then if b <= 102#u8 then
          (do let i1 ← lift (Std.U8.wrapping_sub b 97#u8)
              let digit ← lift (Std.U8.wrapping_add i1 10#u8)
              Result.ok (Sum.inr (iter1, digit)))
        else Result.ok (Sum.inl ()) else Result.ok (Sum.inl ())) = Result.ok (Sum.inl ()) := by
        by_cases h1 : 97#u8 ≤ b
        · have h2 : ¬(b ≤ 102#u8) := by intro hle; exact ha ⟨h1, hle⟩
          rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]
      rw [hnota, Std.bind_ok]
      dsimp only
      by_cases hA : 65 ≤ b.val ∧ b.val ≤ 70
      · rw [ite_eq_left hA]
        have hge : 65#u8 ≤ b := hA.1
        have hle : b ≤ 70#u8 := hA.2
        simp only [hge, hle, ↓reduceIte, lift, Std.bind_ok]
        have hdig : Std.U8.wrapping_add (Std.U8.wrapping_sub b 65#u8) 10#u8 =
            U8.ofNatCore ((b.val - 65 + 10) % 256) (by simp only [UScalarTy.U8_numBits_eq]; omega) := by
          apply UScalar.eq_of_val_eq
          have h65 : (65#u8).val = 65 := rfl
          have h10 : (10#u8).val = 10 := rfl
          have hv : (U8.ofNatCore ((b.val - 65 + 10) % 256) (by simp only [UScalarTy.U8_numBits_eq]; omega)).val =
              (b.val - 65 + 10) % 256 := rfl
          rw [hv]
          simp only [Std.U8.wrapping_add, Std.U8.wrapping_sub, UScalar.wrapping_add_val_eq,
            UScalar.wrapping_sub_val_eq, UScalar.size, UScalarTy.U8_numBits_eq, h65, h10]
          omega
        rw [hdig]
      · rw [ite_eq_right hA]
        have hnotA : (if 65#u8 ≤ b then if b <= 70#u8 then
            (do let i1 ← lift (Std.U8.wrapping_sub b 65#u8)
                let digit ← lift (Std.U8.wrapping_add i1 10#u8)
                Result.ok (Sum.inr (iter1, digit)))
          else Result.ok (Sum.inl ()) else Result.ok (Sum.inl ())) = Result.ok (Sum.inl ()) := by
          by_cases h1 : 65#u8 ≤ b
          · have h2 : ¬(b ≤ 70#u8) := by intro hle; exact hA ⟨h1, hle⟩
            rw [ite_eq_left h1, ite_eq_right h2]
          · rw [ite_eq_right h1]
        rw [hnotA, Std.bind_ok]
        dsimp only
        have hbind : (do
            let s1 ← (do
              let e ← Kernel.json.unicode_escape.closure.Insts.CoreOpsFunctionFnTupleErrorDiagnostic.call () ()
              Result.ok (Sum.inr e))
            match s1 with
            | Sum.inl p =>
              let (iter2, digit) := p
              let i ← lift (Std.U32.wrapping_mul unit 16#u32)
              let i1 ← lift (core.convert.num.FromU32U8.from digit)
              let unit1 ← lift (Std.U32.wrapping_add i i1)
              Kernel.json.unicode_escape_loop iter2 unit1
            | Sum.inr e => Result.ok (Sum.inr e)) =
            (do
              let e ← Kernel.json.unicode_escape.closure.Insts.CoreOpsFunctionFnTupleErrorDiagnostic.call () ()
              Result.ok (Sum.inr e)) := by
          simp only [_root_.Bind.bind, Aeneas.Std.bind_assoc, Std.bind_ok]
        exact hbind

private theorem u32_wrapping_mul_add_small {u d : Nat} (hu : u < 4096) (hd : d < 16) :
    (Std.U32.wrapping_add
      (Std.U32.wrapping_mul (U32.ofNatCore u (by simp [UScalarTy.U32_numBits_eq]; omega)) 16#u32)
      (core.convert.num.FromU32U8.from (U8.ofNatCore (d % 256) (by simp [UScalarTy.U8_numBits_eq]; omega)))).val =
    u * 16 + d := by
  have h16 : (16#u32).val = 16 := rfl
  have hm : (Std.U32.wrapping_mul (U32.ofNatCore u (by simp [UScalarTy.U32_numBits_eq]; omega)) 16#u32).val =
      u * 16 := by
    simp only [Std.U32.wrapping_mul, UScalar.wrapping_mul_val_eq, UScalar.size,
      UScalarTy.U32_numBits_eq, h16]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  have hc : (core.convert.num.FromU32U8.from
      (U8.ofNatCore (d % 256) (by simp [UScalarTy.U8_numBits_eq]; omega))).val = d := by
    have hd_val : (U8.ofNatCore (d % 256) (by simp [UScalarTy.U8_numBits_eq]; omega)).val = d % 256 := rfl
    have hval : (UScalar.cast .U32
        (U8.ofNatCore (d % 256) (by simp [UScalarTy.U8_numBits_eq]; omega))).val =
        (d % 256) % 2 ^ 32 := by
      simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hd_val]
    change (UScalar.cast .U32 _).val = d
    rw [hval]
    have h1 : d % 256 = d := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  simp only [Std.U32.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size,
    UScalarTy.U32_numBits_eq, hm, hc]
  exact Nat.mod_eq_of_lt (by norm_num; omega)

/-- Exact evaluation of `Kernel.json.unicode_escape_loop` over a 4-byte slice. -/
theorem json_unicode_escape_loop_four (s : Slice Std.U8) (b₀ b₁ b₂ b₃ : Std.U8)
    (hs : s.val = [b₀, b₁, b₂, b₃]) :
    match hexByteVal? b₀, hexByteVal? b₁, hexByteVal? b₂, hexByteVal? b₃ with
    | some d₀, some d₁, some d₂, some d₃ =>
      ∃ u : Std.U32, u.val = (((d₀ * 16 + d₁) * 16 + d₂) * 16 + d₃) ∧
        Kernel.json.unicode_escape_loop ⟨s, 0⟩ 0#u32 = .ok (Sum.inl u)
    | _, _, _, _ =>
      ∃ e : Kernel.error_ast.Error Kernel.error.Diagnostic,
        Kernel.json.unicode_escape_loop ⟨s, 0⟩ 0#u32 = .ok (Sum.inr e) := by
  have hlen : s.val.length = 4 := by rw [hs]; rfl
  have hn0 : core.slice.iter.IteratorSliceIter.next ⟨s, 0⟩ = .ok (some b₀, ⟨s, 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    have hlt : 0 < s.len.val := by simp [Slice.len, hlen]
    rw [dite_eq_left hlt]
    change Result.ok (some (s[0]'(by omega)), ({ slice := s, i := 1 } : core.slice.iter.Iter Std.U8)) =
      Result.ok (some b₀, ({ slice := s, i := 1 } : core.slice.iter.Iter Std.U8))
    rw [Slice.getElem_Nat_eq _ _ (by omega)]; simp [hs]
  have hn1 : core.slice.iter.IteratorSliceIter.next ⟨s, 1⟩ = .ok (some b₁, ⟨s, 2⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    have hlt : 1 < s.len.val := by simp [Slice.len, hlen]
    rw [dite_eq_left hlt]
    change Result.ok (some (s[1]'(by omega)), ({ slice := s, i := 2 } : core.slice.iter.Iter Std.U8)) =
      Result.ok (some b₁, ({ slice := s, i := 2 } : core.slice.iter.Iter Std.U8))
    rw [Slice.getElem_Nat_eq _ _ (by omega)]; simp [hs]
  have hn2 : core.slice.iter.IteratorSliceIter.next ⟨s, 2⟩ = .ok (some b₂, ⟨s, 3⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    have hlt : 2 < s.len.val := by simp [Slice.len, hlen]
    rw [dite_eq_left hlt]
    change Result.ok (some (s[2]'(by omega)), ({ slice := s, i := 3 } : core.slice.iter.Iter Std.U8)) =
      Result.ok (some b₂, ({ slice := s, i := 3 } : core.slice.iter.Iter Std.U8))
    rw [Slice.getElem_Nat_eq _ _ (by omega)]; simp [hs]
  have hn3 : core.slice.iter.IteratorSliceIter.next ⟨s, 3⟩ = .ok (some b₃, ⟨s, 4⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    have hlt : 3 < s.len.val := by simp [Slice.len, hlen]
    rw [dite_eq_left hlt]
    change Result.ok (some (s[3]'(by omega)), ({ slice := s, i := 4 } : core.slice.iter.Iter Std.U8)) =
      Result.ok (some b₃, ({ slice := s, i := 4 } : core.slice.iter.Iter Std.U8))
    rw [Slice.getElem_Nat_eq _ _ (by omega)]; simp [hs]
  have hn4 : core.slice.iter.IteratorSliceIter.next ⟨s, 4⟩ = .ok (none, ⟨s, 4⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, hlen]
  have herr_call : ∃ e, Kernel.json.unicode_escape.closure.Insts.CoreOpsFunctionFnTupleErrorDiagnostic.call () () = .ok e := by
    unfold Kernel.json.unicode_escape.closure.Insts.CoreOpsFunctionFnTupleErrorDiagnostic.call
    exact error_from_toStr_ok "invalid JSON unicode escape" (by simp [U32.max, U32.numBits]; decide)
  rw [json_unicode_escape_loop_step_some ⟨s, 0⟩ b₀ ⟨s, 1⟩ 0#u32 hn0]
  cases h0 : hexByteVal? b₀ with
  | none =>
    dsimp only
    obtain ⟨e, he⟩ := herr_call
    exact ⟨e, by simp [he]⟩
  | some d₀ =>
    dsimp only
    have hd₀ := hexByteVal?_lt h0
    have h0eq : (0#u32 : Std.U32) = U32.ofNatCore 0 (by simp [UScalarTy.U32_numBits_eq]) := rfl
    rw [h0eq]
    set u₁ := Std.U32.wrapping_add (Std.U32.wrapping_mul (U32.ofNatCore 0 (by simp [UScalarTy.U32_numBits_eq])) 16#u32)
      (core.convert.num.FromU32U8.from (U8.ofNatCore (d₀ % 256) (by simp [UScalarTy.U8_numBits_eq]; omega)))
    have hu₁ : u₁ = U32.ofNatCore d₀ (by simp [UScalarTy.U32_numBits_eq]; omega) := by
      apply UScalar.eq_of_val_eq
      have h := u32_wrapping_mul_add_small (u := 0) (d := d₀) (by omega) hd₀
      simpa [u₁] using h
    rw [hu₁, json_unicode_escape_loop_step_some ⟨s, 1⟩ b₁ ⟨s, 2⟩ _ hn1]
    cases h1 : hexByteVal? b₁ with
    | none =>
      dsimp only
      obtain ⟨e, he⟩ := herr_call
      exact ⟨e, by simp [he]⟩
    | some d₁ =>
      dsimp only
      have hd₁ := hexByteVal?_lt h1
      set u₂ := Std.U32.wrapping_add (Std.U32.wrapping_mul _ 16#u32)
        (core.convert.num.FromU32U8.from (U8.ofNatCore (d₁ % 256) (by simp [UScalarTy.U8_numBits_eq]; omega)))
      have hu₂ : u₂ = U32.ofNatCore (d₀ * 16 + d₁) (by simp [UScalarTy.U32_numBits_eq]; omega) := by
        apply UScalar.eq_of_val_eq
        have h := u32_wrapping_mul_add_small (u := d₀) (d := d₁) (by omega) hd₁
        simpa [u₂] using h
      rw [hu₂, json_unicode_escape_loop_step_some ⟨s, 2⟩ b₂ ⟨s, 3⟩ _ hn2]
      cases h2 : hexByteVal? b₂ with
      | none =>
        dsimp only
        obtain ⟨e, he⟩ := herr_call
        exact ⟨e, by simp [he]⟩
      | some d₂ =>
        dsimp only
        have hd₂ := hexByteVal?_lt h2
        set u₃ := Std.U32.wrapping_add (Std.U32.wrapping_mul _ 16#u32)
          (core.convert.num.FromU32U8.from (U8.ofNatCore (d₂ % 256) (by simp [UScalarTy.U8_numBits_eq]; omega)))
        have hu₃ : u₃ = U32.ofNatCore ((d₀ * 16 + d₁) * 16 + d₂)
            (by simp [UScalarTy.U32_numBits_eq]; omega) := by
          apply UScalar.eq_of_val_eq
          have h := u32_wrapping_mul_add_small (u := d₀ * 16 + d₁) (d := d₂) (by omega) hd₂
          simpa [u₃] using h
        rw [hu₃, json_unicode_escape_loop_step_some ⟨s, 3⟩ b₃ ⟨s, 4⟩ _ hn3]
        cases h3 : hexByteVal? b₃ with
        | none =>
          dsimp only
          obtain ⟨e, he⟩ := herr_call
          exact ⟨e, by simp [he]⟩
        | some d₃ =>
          dsimp only
          have hd₃ := hexByteVal?_lt h3
          set u₄ := Std.U32.wrapping_add (Std.U32.wrapping_mul _ 16#u32)
            (core.convert.num.FromU32U8.from (U8.ofNatCore (d₃ % 256) (by simp [UScalarTy.U8_numBits_eq]; omega)))
          have hu₄ : u₄.val = (((d₀ * 16 + d₁) * 16 + d₂) * 16 + d₃) :=
            u32_wrapping_mul_add_small (u := (d₀ * 16 + d₁) * 16 + d₂) (d := d₃) (by omega) hd₃
          refine ⟨u₄, hu₄, ?_⟩
          rw [Kernel.json.unicode_escape_loop.eq_def]
          simp [hn4]

private theorem usize_wrapping_add_eq (a k : Std.Usize) {n : Nat}
    (hkn : k.val = n := by rfl) (hk : a.val + n ≤ Usize.max) :
    (Std.Usize.wrapping_add a k).val = a.val + n := by
  have h1 : 1 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
  have hmax : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
    simp [Usize.max, Usize.numBits, UScalarTy.numBits]
  simp only [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size, hkn]
  exact Nat.mod_eq_of_lt (by omega)

private theorem slice_eq_of_val_eq {α : Type _} {s₁ s₂ : Slice α} (h : s₁.val = s₂.val) :
    s₁ = s₂ :=
  Slice.ext s₁ s₂ h

private theorem option_slice_u8_ne_eq (x y : Option (Slice Std.U8)) :
    core.cmp.PartialEq.ne.trait_default
      (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Kernel.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      x y = .ok (decide (x ≠ y)) := by
  have hEq : (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
      (core.cmp.PartialEqShared (Kernel.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))).eq x y
      ⦃ (b : Bool) => b ↔ x = y ⦄ := by
    cases x <;> cases y <;>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        Kernel.Slice.Insts.CoreCmpPartialEqSlice, WP.spec_ok, reduceCtorEq, Option.some.injEq]
    · exact core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 _ _ (fun a b => by
        simp [WP.spec_ok])
  have hsp := core.cmp.PartialEq.ne.trait_default.spec
    (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
      (core.cmp.PartialEqShared (Kernel.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
    x y hEq
  cases h : core.cmp.PartialEq.ne.trait_default
      (Kernel.core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Kernel.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      x y with
  | ret b =>
    change _ = Result.ok b at h
    rw [h] at hsp
    have hb := (WP.spec_ok b).mp hsp
    by_cases hne : x ≠ y
    · have ht : b = true := hb.mpr hne
      simp [ht, hne]
    · have hf : b = false := by cases b; rfl; exact absurd (hb.mp rfl) hne
      simp [hf, hne]
  | vis e k => rw [h] at hsp; exact False.elim ((WP.spec_vis e k).mp hsp)
  | div => rw [h] at hsp; exact False.elim (WP.spec_div.mp hsp)

private theorem slice_get_range_eq (bytes : Slice Std.U8) (s e : Std.Usize)
    (hle : s.val ≤ e.val) (hbound : e.val ≤ bytes.val.length) :
    ∃ sub : Slice Std.U8, sub.val = (bytes.val.take e.val).drop s.val ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
        { start := s, «end» := e } = .ok (some sub) := by
  refine ⟨Slice.from ((bytes.val.take e.val).drop s.val)
      (by have := bytes.property; simp; omega), Slice.from_val _ _, ?_⟩
  have hle' : s ≤ e := hle
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, hle', hbound,
    and_self, ↓reduceIte]
  have hsub : Slice.from (List.slice s.val e.val bytes.val)
      (by have := bytes.property; simp [List.slice]; omega) =
      Slice.from ((bytes.val.take e.val).drop s.val)
      (by have := bytes.property; simp; omega) :=
    slice_eq_of_val_eq (by rw [Slice.from_val, Slice.from_val, List.slice, List.drop_take])
  rw [hsub]

private theorem slice_get_range_none (bytes : Slice Std.U8) (s e : Std.Usize)
    (hbad : ¬ (s.val ≤ e.val ∧ e.val ≤ bytes.val.length)) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
      { start := s, «end» := e } = .ok none := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, hbad]

/-- Exact evaluation of `Kernel.json.unicode_escape` when `bytes` has `\u` followed by 4 bytes
`b₀ b₁ b₂ b₃` at offset `at`. -/
theorem json_unicode_escape_at_prefix (bytes : Slice Std.U8) («at» : Std.Usize)
    (b₀ b₁ b₂ b₃ : Std.U8) (tail : List Std.U8)
    (hdrop : bytes.val.drop «at».val = 92#u8 :: 117#u8 :: b₀ :: b₁ :: b₂ :: b₃ :: tail) :
    match hexByteVal? b₀, hexByteVal? b₁, hexByteVal? b₂, hexByteVal? b₃ with
    | some d₀, some d₁, some d₂, some d₃ =>
      ∃ u : Std.U32, u.val = (((d₀ * 16 + d₁) * 16 + d₂) * 16 + d₃) ∧
        Kernel.json.unicode_escape bytes «at» = .ok (.Ok u)
    | _, _, _, _ =>
      ∃ e : Kernel.error_ast.Error Kernel.error.Diagnostic,
        Kernel.json.unicode_escape bytes «at» = .ok (.Err e) := by
  have hlen : «at».val + 6 ≤ bytes.val.length := by
    have h1 := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at h1
    omega
  have hmax : bytes.val.length ≤ Usize.max := bytes.property
  have hi2 : (Std.Usize.wrapping_add «at» 2#usize).val = «at».val + 2 :=
    usize_wrapping_add_eq «at» 2#usize (n := 2) rfl (by omega)
  have hi6 : (Std.Usize.wrapping_add «at» 6#usize).val = «at».val + 6 :=
    usize_wrapping_add_eq «at» 6#usize (n := 6) rfl (by omega)
  have hslice2 : (bytes.val.take («at».val + 2)).drop «at».val = [92#u8, 117#u8] := by
    rw [List.drop_take, (by omega : «at».val + 2 - «at».val = 2), hdrop]; rfl
  have hslice4 : (bytes.val.take («at».val + 6)).drop («at».val + 2) = [b₀, b₁, b₂, b₃] := by
    rw [List.drop_take]
    have hdrop2 : bytes.val.drop («at».val + 2) = b₀ :: b₁ :: b₂ :: b₃ :: tail := by
      rw [← List.drop_drop, hdrop]; rfl
    have hsub : «at».val + 6 - («at».val + 2) = 4 := by omega
    rw [hsub, hdrop2]; rfl
  obtain ⟨sub2, hsub2, hget2⟩ := slice_get_range_eq bytes «at» (Std.Usize.wrapping_add «at» 2#usize)
    (by omega) (by omega)
  rw [hi2, hslice2] at hsub2
  obtain ⟨sub4, hsub4, hget4⟩ := slice_get_range_eq bytes (Std.Usize.wrapping_add «at» 2#usize)
    (Std.Usize.wrapping_add «at» 6#usize) (by omega) (by omega)
  rw [hi2, hi6, hslice4] at hsub4
  unfold Kernel.json.unicode_escape
  simp only [lift, Std.bind_ok, hget2]
  have heq_sub : sub2 = Array.to_slice (Array.make 2#usize [92#u8, 117#u8]) :=
    slice_eq_of_val_eq (by simpa using hsub2)
  rw [option_slice_u8_ne_eq, heq_sub]
  simp only [ne_eq, not_true_eq_false, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
    hget4, core.option.Option.ok_or_else,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have hloop := json_unicode_escape_loop_four sub4 b₀ b₁ b₂ b₃ hsub4
  cases h0 : hexByteVal? b₀ <;> cases h1 : hexByteVal? b₁ <;>
    cases h2 : hexByteVal? b₂ <;> cases h3 : hexByteVal? b₃ <;>
    simp only [h0, h1, h2, h3] at hloop ⊢
  all_goals first
    | (obtain ⟨u, hu, hres⟩ := hloop; exact ⟨u, hu, by simp [hres]⟩)
    | (obtain ⟨e, hres⟩ := hloop; exact ⟨e, by simp [hres]⟩)

/-- Soundness of `Kernel.json.unicode_escape`: returning `.ok (.Ok u)` forces `bytes` at `at` to
start with `\u` followed by 4 ASCII hex digit bytes whose value equals `u.val`. -/
theorem json_unicode_escape_sound (bytes : Slice Std.U8) («at» : Std.Usize) (u : Std.U32)
    (hok : Kernel.json.unicode_escape bytes «at» = .ok (.Ok u)) :
    ∃ (b₀ b₁ b₂ b₃ : Std.U8) (d₀ d₁ d₂ d₃ : Nat) (tail : List Std.U8),
      bytes.val.drop «at».val = 92#u8 :: 117#u8 :: b₀ :: b₁ :: b₂ :: b₃ :: tail ∧
      hexByteVal? b₀ = some d₀ ∧ hexByteVal? b₁ = some d₁ ∧
      hexByteVal? b₂ = some d₂ ∧ hexByteVal? b₃ = some d₃ ∧
      u.val = (((d₀ * 16 + d₁) * 16 + d₂) * 16 + d₃) := by
  have hmax : bytes.val.length ≤ Usize.max := bytes.property
  have hlen_at : «at».val + 6 ≤ bytes.val.length := by
    by_contra hlt
    have hlt' : bytes.val.length < «at».val + 6 := by omega
    unfold Kernel.json.unicode_escape at hok
    simp only [lift, Std.bind_ok] at hok
    obtain ⟨o2, hg2, hok⟩ := bind_eq_ok hok
    cases o2 with
    | none =>
      rw [option_slice_u8_ne_eq] at hok
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Std.bind_ok, ↓reduceIte] at hok
      obtain ⟨_, _, hcontra⟩ := bind_eq_ok hok
      cases Result.ok_injective hcontra
    | some sub2 =>
      have hmax_ge : 6 ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
      have h2ok : «at».val ≤ (Std.Usize.wrapping_add «at» 2#usize).val ∧
          (Std.Usize.wrapping_add «at» 2#usize).val ≤ bytes.val.length := by
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at hg2
        split at hg2
        · assumption
        · cases Result.ok_injective hg2
      have h2_le : «at».val + 2 ≤ bytes.val.length := by
        by_contra hlt2
        by_cases hov2 : «at».val + 2 ≤ Usize.max
        · have hi2 := usize_wrapping_add_eq «at» 2#usize (n := 2) rfl hov2
          omega
        · have h1 : 1 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
          have hmax_eq : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
            simp [Usize.max, Usize.numBits, UScalarTy.numBits]
          have hat_lt : «at».val < 2 ^ UScalarTy.Usize.numBits := «at».hBounds
          have h2v : (2#usize).val = 2 := rfl
          have hi2 : (Std.Usize.wrapping_add «at» 2#usize).val = «at».val + 2 - (Usize.max + 1) := by
            simp only [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size, h2v]
            rw [← hmax_eq]
            have hltw : «at».val + 2 - (Usize.max + 1) < Usize.max + 1 := by omega
            have hsum : «at».val + 2 = («at».val + 2 - (Usize.max + 1)) + (Usize.max + 1) := by omega
            conv_lhs => rw [hsum]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltw]
          omega
      have hi2 : (Std.Usize.wrapping_add «at» 2#usize).val = «at».val + 2 :=
        usize_wrapping_add_eq «at» 2#usize (n := 2) rfl (by omega)
      have hbad6 : ¬ ((Std.Usize.wrapping_add «at» 2#usize).val ≤
          (Std.Usize.wrapping_add «at» 6#usize).val ∧
          (Std.Usize.wrapping_add «at» 6#usize).val ≤ bytes.val.length) := by
        intro ⟨hlo, hhi⟩
        by_cases hov : «at».val + 6 ≤ Usize.max
        · have hi6 := usize_wrapping_add_eq «at» 6#usize (n := 6) rfl hov
          omega
        · have h1 : 1 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
          have hmax_eq : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
            simp [Usize.max, Usize.numBits, UScalarTy.numBits]
          have hat_lt : «at».val < 2 ^ UScalarTy.Usize.numBits := «at».hBounds
          have h6 : (6#usize).val = 6 := rfl
          have hi6 : (Std.Usize.wrapping_add «at» 6#usize).val = «at».val + 6 - (Usize.max + 1) := by
            simp only [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size, h6]
            rw [← hmax_eq]
            have hlt2 : «at».val + 6 - (Usize.max + 1) < Usize.max + 1 := by omega
            have hsum : «at».val + 6 = («at».val + 6 - (Usize.max + 1)) + (Usize.max + 1) := by omega
            conv_lhs => rw [hsum]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          omega
      have hg4 := slice_get_range_none bytes (Std.Usize.wrapping_add «at» 2#usize)
        (Std.Usize.wrapping_add «at» 6#usize) hbad6
      obtain ⟨b, _, hok⟩ := bind_eq_ok hok
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hg4,
          core.option.Option.ok_or_else] at hok
        obtain ⟨r, hr, hok⟩ := bind_eq_ok hok
        obtain ⟨e, _, heq⟩ := bind_eq_ok hr
        cases Result.ok_injective heq
        cases Result.ok_injective hok
      · rw [ite_eq_left rfl] at hok
        obtain ⟨_, _, hcontra⟩ := bind_eq_ok hok
        cases Result.ok_injective hcontra
  have hdrop_len : 6 ≤ (bytes.val.drop «at».val).length := by simp; omega
  match hdrop : bytes.val.drop «at».val with
  | p0 :: p1 :: b₀ :: b₁ :: b₂ :: b₃ :: tail =>
    have hi2 : (Std.Usize.wrapping_add «at» 2#usize).val = «at».val + 2 :=
      usize_wrapping_add_eq «at» 2#usize (n := 2) rfl (by omega)
    have hslice2 : (bytes.val.take («at».val + 2)).drop «at».val = [p0, p1] := by
      rw [List.drop_take, (by omega : «at».val + 2 - «at».val = 2), hdrop]; rfl
    obtain ⟨sub2, hsub2, hget2⟩ := slice_get_range_eq bytes «at» (Std.Usize.wrapping_add «at» 2#usize)
      (by omega) (by omega)
    rw [hi2, hslice2] at hsub2
    have hp : p0 = 92#u8 ∧ p1 = 117#u8 := by
      by_contra hne_p
      unfold Kernel.json.unicode_escape at hok
      simp only [lift, Std.bind_ok, hget2] at hok
      have hne_slice : some sub2 ≠ some (Array.to_slice (Array.make 2#usize [92#u8, 117#u8])) := by
        intro heq
        have hv := congrArg Slice.val (Option.some.inj heq)
        rw [hsub2] at hv
        have hmk : (Array.to_slice (Array.make 2#usize [92#u8, 117#u8])).val = [92#u8, 117#u8] := by
          simp
        rw [hmk] at hv
        simp only [List.cons.injEq] at hv
        exact hne_p ⟨hv.1, hv.2.1⟩
      have hne_val := option_slice_u8_ne_eq (some sub2)
        (some (Array.to_slice (Array.make 2#usize [92#u8, 117#u8])))
      rw [hne_val, Std.bind_ok] at hok
      rw [decide_eq_true hne_slice, ite_eq_left rfl] at hok
      obtain ⟨_, _, hcontra⟩ := bind_eq_ok hok
      cases Result.ok_injective hcontra
    obtain ⟨rfl, rfl⟩ := hp
    have heval := json_unicode_escape_at_prefix bytes «at» b₀ b₁ b₂ b₃ tail hdrop
    cases h0 : hexByteVal? b₀ with
    | none => simp only [h0] at heval; obtain ⟨e, hres⟩ := heval; rw [hres] at hok; cases Result.ok_injective hok
    | some d₀ =>
      cases h1 : hexByteVal? b₁ with
      | none => simp only [h0, h1] at heval; obtain ⟨e, hres⟩ := heval; rw [hres] at hok; cases Result.ok_injective hok
      | some d₁ =>
        cases h2 : hexByteVal? b₂ with
        | none => simp only [h0, h1, h2] at heval; obtain ⟨e, hres⟩ := heval; rw [hres] at hok; cases Result.ok_injective hok
        | some d₂ =>
          cases h3 : hexByteVal? b₃ with
          | none => simp only [h0, h1, h2, h3] at heval; obtain ⟨e, hres⟩ := heval; rw [hres] at hok; cases Result.ok_injective hok
          | some d₃ =>
            simp only [h0, h1, h2, h3] at heval
            obtain ⟨u', hu', hres⟩ := heval
            rw [hres] at hok
            have heq_u : u' = u := core.result.Result.Ok.inj (Result.ok_injective hok)
            subst heq_u
            exact ⟨b₀, b₁, b₂, b₃, d₀, d₁, d₂, d₃, tail, rfl, h0, h1, h2, h3, hu'⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
    simp [hdrop] at hdrop_len

/-! ### Unescaped fast subset (`PlainChar`) and full JSON string relation (`JsonStringBodyRel`) -/

/-- A character in the unescaped fast subset of JSON strings: scalar ≥ U+0020 and neither `"` nor
`\`. Every UTF-8 byte of a `PlainChar` satisfies `32 ≤ b.val ∧ b.val ≠ 34 ∧ b.val ≠ 92`. -/
def PlainChar (c : Char) : Prop :=
  0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\'

/-- A byte allowed inside an unescaped JSON string run. -/
def PlainByte (b : Std.U8) : Prop :=
  32 ≤ b.val ∧ b.val ≠ 34 ∧ b.val ≠ 92

private theorem char_eq_of_toNat_eq {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b
  simp only [Char.toNat] at h
  congr 1
  exact UInt32.toNat_inj.mp h

theorem plainByte_of_plainChar {c : Char} (hc : PlainChar c) :
    ∀ b ∈ bytesOfChars [c], PlainByte b := by
  intro b hb
  by_cases ha : c.toNat < 0x80
  · rw [bytesOfChars_ascii ha] at hb
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨by change 32 ≤ c.toNat; exact hc.1, ?_, ?_⟩
    · intro heq
      apply hc.2.1
      exact char_eq_of_toNat_eq (by change c.toNat = 34; exact heq)
    · intro heq
      apply hc.2.2
      exact char_eq_of_toNat_eq (by change c.toNat = 92; exact heq)
  · have hge := bytesOfChars_nonAscii_mem (by omega) b hb
    exact ⟨by omega, by omega, by omega⟩

theorem plainChar_of_plainBytes {c : Char} (hb : ∀ b ∈ bytesOfChars [c], PlainByte b) :
    PlainChar c := by
  by_cases ha : c.toNat < 0x80
  · have hmem : U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) ∈ bytesOfChars [c] := by
      rw [bytesOfChars_ascii ha]; simp
    have hp := hb _ hmem
    refine ⟨hp.1, ?_, ?_⟩
    · intro h; subst h; exact hp.2.1 rfl
    · intro h; subst h; exact hp.2.2 rfl
  · refine ⟨by omega, ?_, ?_⟩
    · intro h; subst h; exact ha (by decide)
    · intro h; subst h; exact ha (by decide)

theorem plainBytes_of_all_plainChar {cs : List Char} (h : ∀ c ∈ cs, PlainChar c) :
    ∀ b ∈ bytesOfChars cs, PlainByte b := by
  induction cs with
  | nil => intro b hb; cases hb
  | cons c tl ih =>
    intro b hb
    rw [bytesOfChars_cons, List.mem_append] at hb
    rcases hb with h1 | h2
    · exact plainByte_of_plainChar (h c (by simp)) b h1
    · exact ih (fun x hx => h x (by simp [hx])) b h2

theorem all_plainChar_of_plainBytes {cs : List Char} (h : ∀ b ∈ bytesOfChars cs, PlainByte b) :
    ∀ c ∈ cs, PlainChar c := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c tl ih =>
    intro x hx
    rw [bytesOfChars_cons] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact plainChar_of_plainBytes (fun b hb => h b (List.mem_append_left _ hb))
    · exact ih (fun b hb => h b (List.mem_append_right _ hb)) x htl

/-- Simple single-character JSON escapes after `\`. -/
def simpleEscapeChar? : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

/-- Inductive relation between the raw characters inside a JSON string's quotes (`raw`), its
decoded character list (`out`), and whether at least one escape sequence appeared (`escaped`). -/
inductive JsonStringBodyRel : List Char → List Char → Bool → Prop where
  | nil : JsonStringBodyRel [] [] false
  | plain {c : Char} {raw out : List Char} {esc : Bool}
      (hp : PlainChar c) (hrest : JsonStringBodyRel raw out esc) :
      JsonStringBodyRel (c :: raw) (c :: out) esc
  | simple {e c : Char} {raw out : List Char} {esc : Bool}
      (he : simpleEscapeChar? e = some c) (hrest : JsonStringBodyRel raw out esc) :
      JsonStringBodyRel ('\\' :: e :: raw) (c :: out) true
  | bmp {a b c d : Char} {va vb vc vd : Nat} {raw out : List Char} {esc : Bool}
      (ha : Leap.Export.hexValue a = some va) (hb : Leap.Export.hexValue b = some vb)
      (hc : Leap.Export.hexValue c = some vc) (hd : Leap.Export.hexValue d = some vd)
      (hns : ¬ (0xD800 ≤ (((va * 16 + vb) * 16 + vc) * 16 + vd) ∧
                (((va * 16 + vb) * 16 + vc) * 16 + vd) ≤ 0xDFFF))
      (hrest : JsonStringBodyRel raw out esc) :
      JsonStringBodyRel ('\\' :: 'u' :: a :: b :: c :: d :: raw)
        (Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd) :: out) true
  | surrogate {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Char} {va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ : Nat}
      {raw out : List Char} {esc : Bool}
      (ha₁ : Leap.Export.hexValue a₁ = some va₁) (hb₁ : Leap.Export.hexValue b₁ = some vb₁)
      (hc₁ : Leap.Export.hexValue c₁ = some vc₁) (hd₁ : Leap.Export.hexValue d₁ = some vd₁)
      (ha₂ : Leap.Export.hexValue a₂ = some va₂) (hb₂ : Leap.Export.hexValue b₂ = some vb₂)
      (hc₂ : Leap.Export.hexValue c₂ = some vc₂) (hd₂ : Leap.Export.hexValue d₂ = some vd₂)
      (hhi : 0xD800 ≤ (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ∧
             (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ≤ 0xDBFF)
      (hlo : 0xDC00 ≤ (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ∧
             (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ≤ 0xDFFF)
      (hrest : JsonStringBodyRel raw out esc) :
      JsonStringBodyRel
        ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ :: '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: raw)
        (Char.ofNat (0x10000 +
          ((((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) - 0xD800) * 0x400 +
          ((((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) - 0xDC00)) :: out) true

/-- The unescaped (`escaped = false`) fragment of `JsonStringBodyRel` is exactly the `PlainChar`
subset with identity decoding. -/
theorem jsonStringBodyRel_unescaped_iff (raw out : List Char) :
    JsonStringBodyRel raw out false ↔ raw = out ∧ ∀ c ∈ raw, PlainChar c := by
  constructor
  · intro h
    generalize hesc : false = b at h
    induction h with
    | nil => exact ⟨rfl, fun _ hc => by cases hc⟩
    | plain hp _ ih =>
      obtain ⟨rfl, hall⟩ := ih hesc
      refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact hp
      · exact hall x htl
    | simple => cases hesc
    | bmp => cases hesc
    | surrogate => cases hesc
  · rintro ⟨rfl, hall⟩
    induction raw with
    | nil => exact .nil
    | cons c tl ih =>
      exact .plain (hall c (by simp)) (ih (fun x hx => hall x (by simp [hx])))

private theorem hexValue_lt {c : Char} {v : Nat} (h : Leap.Export.hexValue c = some v) : v < 16 := by
  unfold Leap.Export.hexValue at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h
    have : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := h1
    change c.toNat - 48 = v at h; omega
  · simp only [Option.some.injEq] at h
    have : 97 ≤ c.toNat ∧ c.toNat ≤ 102 := h2
    change c.toNat - 97 + 10 = v at h; omega
  · simp only [Option.some.injEq] at h
    have : 65 ≤ c.toNat ∧ c.toNat ≤ 70 := h3
    change c.toNat - 65 + 10 = v at h; omega

private theorem hexValue_ascii {c : Char} {v : Nat} (h : Leap.Export.hexValue c = some v) :
    c.toNat < 0x80 := by
  by_contra hge
  have := hexValue_nonAscii_none (c := c) (by omega)
  rw [this] at h; cases h

private theorem parser_failure_eq {α : Type} (s : List Char) :
    (failure : Leap.Export.Parser α) s = none := rfl

private theorem stringChars_step_quote (f : Nat) (rest : List Char) :
    (Leap.Export.stringChars (f + 1)).run ('"' :: rest) = some ([], rest) := rfl

private theorem stringChars_step_plain (f : Nat) (c : Char) (tl : List Char)
    (hp : PlainChar c) :
    (Leap.Export.stringChars (f + 1)).run (c :: tl) =
      ((Leap.Export.stringChars f).run tl).map (fun p => (c :: p.1, p.2)) := by
  have hq := hp.2.1; have hbs := hp.2.2; have hctrl : ¬ c.toNat < 32 := by have := hp.1; omega
  rw [Leap.Export.stringChars.eq_2]
  simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure, Option.bind_some]
  rw [ite_eq_right hctrl]
  simp only [StateT.bind, StateT.pure]
  cases Leap.Export.stringChars f tl <;> rfl

private theorem stringChars_step_esc (f : Nat) (tl tl' : List Char) (c : Char)
    (hesc : Leap.Export.escape.run tl = some (c, tl')) :
    (Leap.Export.stringChars (f + 1)).run ('\\' :: tl) =
      ((Leap.Export.stringChars f).run tl').map (fun p => (c :: p.1, p.2)) := by
  rw [Leap.Export.stringChars.eq_2]
  simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure, StateT.pure,
    Option.bind_some]
  simp only [StateT.run] at hesc
  rw [hesc, Option.bind_some]
  cases Leap.Export.stringChars f tl' <;> rfl

private theorem escape_run_simple {e c : Char} (he : simpleEscapeChar? e = some c)
    (tl : List Char) :
    Leap.Export.escape.run (e :: tl) = some (c, tl) := by
  unfold simpleEscapeChar? at he
  split at he
  all_goals first
    | (simp only [Option.some.injEq] at he; subst he; rfl)
    | cases he

private theorem escape_run_bmp {a b c d : Char} {va vb vc vd : Nat}
    (ha : Leap.Export.hexValue a = some va) (hb : Leap.Export.hexValue b = some vb)
    (hc : Leap.Export.hexValue c = some vc) (hd : Leap.Export.hexValue d = some vd)
    (hns : ¬ (0xD800 ≤ (((va * 16 + vb) * 16 + vc) * 16 + vd) ∧
              (((va * 16 + vb) * 16 + vc) * 16 + vd) ≤ 0xDFFF))
    (tl : List Char) :
    Leap.Export.escape.run ('u' :: a :: b :: c :: d :: tl) =
      some (Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd), tl) := by
  have hva := hexValue_lt ha; have hvb := hexValue_lt hb
  have hvc := hexValue_lt hc; have hvd := hexValue_lt hd
  set u := (((va * 16 + vb) * 16 + vc) * 16 + vd)
  have hvalid : u.isValidChar := by
    by_cases hlo : u < 0xD800
    · exact Or.inl hlo
    · exact Or.inr ⟨by omega, by omega⟩
  unfold Leap.Export.escape Leap.Export.hex4 Leap.Export.charOf
  simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure, StateT.pure,
    Option.bind_some, ha, hb, hc, hd]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hvalid]
  rfl

private theorem escape_run_surrogate {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Char}
    {va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ : Nat}
    (ha₁ : Leap.Export.hexValue a₁ = some va₁) (hb₁ : Leap.Export.hexValue b₁ = some vb₁)
    (hc₁ : Leap.Export.hexValue c₁ = some vc₁) (hd₁ : Leap.Export.hexValue d₁ = some vd₁)
    (ha₂ : Leap.Export.hexValue a₂ = some va₂) (hb₂ : Leap.Export.hexValue b₂ = some vb₂)
    (hc₂ : Leap.Export.hexValue c₂ = some vc₂) (hd₂ : Leap.Export.hexValue d₂ = some vd₂)
    (hhi : 0xD800 ≤ (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ∧
           (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ≤ 0xDBFF)
    (hlo : 0xDC00 ≤ (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ∧
           (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ≤ 0xDFFF)
    (tl : List Char) :
    Leap.Export.escape.run ('u' :: a₁ :: b₁ :: c₁ :: d₁ :: '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: tl) =
      some (Char.ofNat (0x10000 +
        ((((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) - 0xD800) * 0x400 +
        ((((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) - 0xDC00)), tl) := by
  set u₁ := (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁)
  set u₂ := (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂)
  set cp := 0x10000 + (u₁ - 0xD800) * 0x400 + (u₂ - 0xDC00)
  have hvalid : cp.isValidChar := Or.inr ⟨by omega, by omega⟩
  unfold Leap.Export.escape Leap.Export.hex4 Leap.Export.literal Leap.Export.charOf
  simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure, StateT.pure,
    Option.bind_some, ha₁, hb₁, hc₁, hd₁]
  rw [ite_eq_left hhi]
  have hlit : (['\\', 'u'].isPrefixOf ('\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: tl)) = true := by
    simp [List.isPrefixOf]
  simp only [StateT.bind, StateT.pure, Pure.pure, hlit, ↓reduceIte, List.length_cons, List.length_nil,
    List.drop_succ_cons, List.drop_zero, _root_.Bind.bind, Option.bind_some, Leap.Export.next,
    ha₂, hb₂, hc₂, hd₂]
  rw [ite_eq_right (by omega), ite_eq_left hvalid]
  rfl

private theorem stringChars_of_bodyRel {raw out : List Char} {esc : Bool}
    (h : JsonStringBodyRel raw out esc) :
    ∀ (fuel : Nat) (rest : List Char), raw.length < fuel →
      (Leap.Export.stringChars fuel).run (raw ++ '"' :: rest) = some (out, rest) := by
  induction h with
  | nil =>
    intro fuel rest hfuel
    cases fuel with
    | zero => omega
    | succ f => exact stringChars_step_quote f rest
  | plain hp _ ih =>
    intro fuel rest hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.cons_append]
      rw [stringChars_step_plain f _ _ hp, ih f rest (by simp at hfuel; omega)]
      rfl
  | simple he _ ih =>
    intro fuel rest hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.cons_append]
      rw [stringChars_step_esc f _ _ _ (escape_run_simple he _), ih f rest (by simp at hfuel; omega)]
      rfl
  | bmp ha hb hc hd hns _ ih =>
    intro fuel rest hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.cons_append]
      rw [stringChars_step_esc f _ _ _ (escape_run_bmp ha hb hc hd hns _),
        ih f rest (by simp at hfuel; omega)]
      rfl
  | surrogate ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo _ ih =>
    intro fuel rest hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.cons_append]
      rw [stringChars_step_esc f _ _ _ (escape_run_surrogate ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo _),
        ih f rest (by simp at hfuel; omega)]
      rfl

private theorem hex4_sound (input : List Char) (n : Nat) (rest : List Char)
    (h : Leap.Export.hex4.run input = some (n, rest)) :
    ∃ a b c d va vb vc vd,
      input = a :: b :: c :: d :: rest ∧
      Leap.Export.hexValue a = some va ∧ Leap.Export.hexValue b = some vb ∧
      Leap.Export.hexValue c = some vc ∧ Leap.Export.hexValue d = some vd ∧
      n = (((va * 16 + vb) * 16 + vc) * 16 + vd) := by
  unfold Leap.Export.hex4 at h
  simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure] at h
  cases input with
  | nil => simp only [Option.bind_none] at h; cases h
  | cons a l1 =>
    simp only [Option.bind_some] at h
    cases l1 with
    | nil => simp only [Option.bind_none] at h; cases h
    | cons b l2 =>
      simp only [Option.bind_some] at h
      cases l2 with
      | nil => simp only [Option.bind_none] at h; cases h
      | cons c l3 =>
        simp only [Option.bind_some] at h
        cases l3 with
        | nil => simp only [Option.bind_none] at h; cases h
        | cons d tl =>
          simp only [Option.bind_some] at h
          cases ha : Leap.Export.hexValue a with
          | none => rw [ha] at h; dsimp only at h; rw [parser_failure_eq] at h; cases h
          | some va =>
          cases hb : Leap.Export.hexValue b with
          | none => rw [ha, hb] at h; dsimp only at h; rw [parser_failure_eq] at h; cases h
          | some vb =>
          cases hc : Leap.Export.hexValue c with
          | none => rw [ha, hb, hc] at h; dsimp only at h; rw [parser_failure_eq] at h; cases h
          | some vc =>
          cases hd : Leap.Export.hexValue d with
          | none => rw [ha, hb, hc, hd] at h; dsimp only at h; rw [parser_failure_eq] at h; cases h
          | some vd =>
            simp only [ha, hb, hc, hd, StateT.pure] at h
            cases h
            exact ⟨a, b, c, d, va, vb, vc, vd, rfl, ha, hb, hc, hd, rfl⟩

private theorem escape_sound {tl tl1 : List Char} {ch : Char}
    (hesc : Leap.Export.escape.run tl = some (ch, tl1))
    {raw out : List Char} {esc : Bool} (hrel : JsonStringBodyRel raw out esc) :
    ∃ raw', '\\' :: tl = raw' ++ tl1 ∧ JsonStringBodyRel (raw' ++ raw) (ch :: out) true := by
  cases tl with
  | nil => simp [Leap.Export.escape, Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind] at hesc
  | cons e tl0 =>
    unfold Leap.Export.escape at hesc
    simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure,
      Option.bind_some] at hesc
    by_cases hu : e = 'u'
    · subst hu
      simp only [StateT.bind] at hesc
      cases hh1 : Leap.Export.hex4.run tl0 with
      | none =>
        simp only [StateT.run] at hh1; rw [hh1] at hesc; cases hesc
      | some p1 =>
        obtain ⟨u1, tl_d⟩ := p1
        obtain ⟨a, b, c0, d, va, vb, vc, vd, rfl, ha, hb, hc, hd, rfl⟩ := hex4_sound tl0 u1 tl_d hh1
        simp only [StateT.run] at hh1
        rw [hh1] at hesc
        simp only [_root_.Bind.bind, Option.bind_some] at hesc
        set u1 := (((va * 16 + vb) * 16 + vc) * 16 + vd)
        by_cases hhi : 0xD800 ≤ u1 ∧ u1 ≤ 0xDBFF
        · rw [ite_eq_left hhi] at hesc
          cases tl_d with
          | nil =>
            simp only [StateT.bind, Leap.Export.literal, List.isPrefixOf, Bool.false_eq_true,
              ↓reduceIte, _root_.Bind.bind, Option.bind_none] at hesc
            cases hesc
          | cons s0 tl_s0 =>
          cases tl_s0 with
          | nil =>
            simp only [StateT.bind, Leap.Export.literal, List.isPrefixOf, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, _root_.Bind.bind, Option.bind_none] at hesc
            cases hesc
          | cons s1 tl_s1 =>
            by_cases hs : s0 = '\\' ∧ s1 = 'u'
            · obtain ⟨rfl, rfl⟩ := hs
              have hlit : (['\\', 'u'].isPrefixOf ('\\' :: 'u' :: tl_s1)) = true := by
                simp [List.isPrefixOf]
              simp only [StateT.bind, Leap.Export.literal, hlit, ↓reduceIte, List.length_cons,
                List.length_nil, List.drop_succ_cons, List.drop_zero,
                _root_.Bind.bind, Option.bind_some] at hesc
              cases hh2 : Leap.Export.hex4.run tl_s1 with
              | none =>
                simp only [StateT.run] at hh2; rw [hh2] at hesc; cases hesc
              | some p2 =>
                obtain ⟨u2, tl_d2⟩ := p2
                obtain ⟨a2, b2, c2, d2, va2, vb2, vc2, vd2, rfl, ha2, hb2, hc2, hd2, rfl⟩ :=
                  hex4_sound tl_s1 u2 tl_d2 hh2
                simp only [StateT.run] at hh2; rw [hh2, Option.bind_some] at hesc
                set u2 := (((va2 * 16 + vb2) * 16 + vc2) * 16 + vd2)
                by_cases hlo : 0xDC00 ≤ u2 ∧ u2 ≤ 0xDFFF
                · rw [ite_eq_right (by omega)] at hesc
                  unfold Leap.Export.charOf at hesc
                  split at hesc
                  · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hesc
                    obtain ⟨rfl, rfl⟩ := hesc
                    exact ⟨['\\', 'u', a, b, c0, d, '\\', 'u', a2, b2, c2, d2], rfl,
                      .surrogate ha hb hc hd ha2 hb2 hc2 hd2 hhi hlo hrel⟩
                  · rw [parser_failure_eq] at hesc; cases hesc
                · rw [ite_eq_left hlo] at hesc
                  simp only [StateT.bind, parser_failure_eq, _root_.Bind.bind, Option.bind_none] at hesc
                  cases hesc
            · have hnp : (['\\', 'u'].isPrefixOf (s0 :: s1 :: tl_s1)) = false := by
                simp only [List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_cases h1 : s0 = '\\'
                · right; left; intro h2; exact hs ⟨h1, h2.symm⟩
                · left; intro h1'; exact h1 h1'.symm
              simp only [StateT.bind, Leap.Export.literal, hnp, Bool.false_eq_true, ↓reduceIte,
                _root_.Bind.bind, Option.bind_none] at hesc
              cases hesc
        · rw [ite_eq_right hhi] at hesc
          by_cases hlo : 0xDC00 ≤ u1 ∧ u1 ≤ 0xDFFF
          · rw [ite_eq_left hlo] at hesc
            rw [parser_failure_eq] at hesc; cases hesc
          · rw [ite_eq_right hlo] at hesc
            unfold Leap.Export.charOf at hesc
            split at hesc
            · simp only [Pure.pure, StateT.pure] at hesc
              cases hesc
              exact ⟨['\\', 'u', a, b, c0, d], rfl, .bmp ha hb hc hd (by omega) hrel⟩
            · rw [parser_failure_eq] at hesc; cases hesc
    · have hsimp : simpleEscapeChar? e = some ch ∧ tl0 = tl1 := by
        split at hesc
        all_goals first
          | (exfalso; exact hu rfl)
          | (simp only [StateT.pure] at hesc
             cases hesc
             exact ⟨rfl, rfl⟩)
          | (rw [parser_failure_eq] at hesc; cases hesc)
      obtain ⟨hs, rfl⟩ := hsimp
      exact ⟨['\\', e], rfl, .simple hs hrel⟩

private theorem bodyRel_of_stringChars :
    ∀ (fuel : Nat) (input out rest : List Char),
      (Leap.Export.stringChars fuel).run input = some (out, rest) →
      ∃ raw esc, input = raw ++ '"' :: rest ∧ JsonStringBodyRel raw out esc
  | 0, input, _, _, h => by
    rw [Leap.Export.stringChars.eq_1] at h
    change (failure : Leap.Export.Parser (List Char)) input = some _ at h
    rw [parser_failure_eq] at h; cases h
  | fuel + 1, [], _, _, h => by
    rw [Leap.Export.stringChars.eq_2] at h
    simp [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind] at h
  | fuel + 1, c :: tl, out, rest, h => by
    by_cases hq : c = '"'
    · subst hq
      rw [stringChars_step_quote] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], false, rfl, .nil⟩
    · by_cases hbs : c = '\\'
      · subst hbs
        rw [Leap.Export.stringChars.eq_2] at h
        simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure, StateT.pure,
          Option.bind_some] at h
        cases hesc : Leap.Export.escape.run tl with
        | none =>
          simp only [StateT.run] at hesc; rw [hesc] at h; cases h
        | some p =>
          obtain ⟨ch, tl1⟩ := p
          simp only [StateT.run] at hesc; rw [hesc, Option.bind_some] at h
          cases hrec : (Leap.Export.stringChars fuel).run tl1 with
          | none =>
            simp only [StateT.run] at hrec; rw [hrec] at h; cases h
          | some p2 =>
            obtain ⟨out2, rest2⟩ := p2
            simp only [StateT.run] at hrec; rw [hrec, Option.bind_some] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨raw, esc, htl1, hrel⟩ := bodyRel_of_stringChars fuel tl1 out2 rest2 hrec
            obtain ⟨raw', hpre, hrel'⟩ := escape_sound hesc hrel
            exact ⟨raw' ++ raw, true, by rw [hpre, htl1, List.append_assoc], hrel'⟩
      · by_cases hctrl : c.toNat < 0x20
        · rw [Leap.Export.stringChars.eq_2] at h
          simp only [Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind, pure,
            Option.bind_some] at h
          rw [ite_eq_left hctrl] at h
          simp only [StateT.bind, parser_failure_eq] at h
          cases h
        · have hp : PlainChar c := ⟨by omega, hq, hbs⟩
          rw [stringChars_step_plain fuel c tl hp] at h
          cases hrec : (Leap.Export.stringChars fuel).run tl with
          | none => rw [hrec] at h; cases h
          | some p2 =>
            obtain ⟨out2, rest2⟩ := p2
            rw [hrec] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨raw, esc, rfl, hrel⟩ := bodyRel_of_stringChars fuel tl out2 rest2 hrec
            exact ⟨c :: raw, esc, rfl, .plain hp hrel⟩

/-- Exact equivalence between `Leap.Export.string` (with exact suffix preservation) and
`JsonStringBodyRel`. -/
theorem jsonStringBodyRel_iff_export_string (input : List Char) (s : String) (rest : List Char) :
    Leap.Export.string.run input = some (s, rest) ↔
      ∃ raw out esc, input = '"' :: raw ++ '"' :: rest ∧ s = String.ofList out ∧
        JsonStringBodyRel raw out esc := by
  constructor
  · intro h
    cases input with
    | nil =>
      simp [Leap.Export.string, Leap.Export.expect, Leap.Export.next, StateT.run,
        _root_.Bind.bind, StateT.bind] at h
    | cons c tl =>
      unfold Leap.Export.string at h
      simp only [Leap.Export.expect, Leap.Export.next, StateT.run, _root_.Bind.bind, StateT.bind,
        pure, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
        Option.bind_some] at h
      by_cases hq : c = '"'
      · subst hq
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, StateT.pure, Pure.pure,
          Option.bind_some] at h
        cases hsc : (Leap.Export.stringChars (tl.length + 1)).run tl with
        | none =>
          simp only [StateT.run] at hsc; rw [hsc] at h; cases h
        | some p =>
          obtain ⟨out, rest'⟩ := p
          simp only [StateT.run] at hsc; rw [hsc, Option.bind_some] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨raw, esc, rfl, hrel⟩ := bodyRel_of_stringChars (tl.length + 1) tl out rest' hsc
          exact ⟨raw, out, esc, rfl, rfl, hrel⟩
      · rw [ite_eq_left hq] at h
        simp only [parser_failure_eq, Option.bind_none] at h
        cases h
  · rintro ⟨raw, out, esc, rfl, rfl, hrel⟩
    unfold Leap.Export.string
    simp only [List.cons_append, Leap.Export.expect, Leap.Export.next, StateT.run,
      _root_.Bind.bind, StateT.bind, pure, StateT.pure, Pure.pure, get, MonadState.get, getThe,
      MonadStateOf.get, StateT.get, Option.bind_some, ne_eq, not_true_eq_false, ↓reduceIte]
    have hsc := stringChars_of_bodyRel hrel ((raw ++ '"' :: rest).length + 1) rest (by simp)
    simp only [StateT.run] at hsc
    rw [hsc]; rfl

/-! ### Extracted `Kernel.json.string_loop` and `Kernel.json.string` -/

private def charBytes (c : Char) : List Std.U8 := bytesOfChars [c]

private theorem bytesOfChars_cons_cb (c : Char) (cs : List Char) :
    bytesOfChars (c :: cs) = charBytes c ++ bytesOfChars cs := bytesOfChars_cons c cs

private theorem charBytes_ascii {c : Char} (hc : c.toNat < 0x80) :
    charBytes c = [U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)] :=
  bytesOfChars_ascii hc

private theorem charBytes_quote : charBytes '"' = [34#u8] := by
  rw [charBytes_ascii (by decide)]; rfl

private theorem charBytes_backslash : charBytes '\\' = [92#u8] := by
  rw [charBytes_ascii (by decide)]; rfl

private theorem charBytes_u : charBytes 'u' = [117#u8] := by
  rw [charBytes_ascii (by decide)]; rfl

private theorem charBytes_nul : charBytes '\x00' = [0#u8] := by
  rw [charBytes_ascii (by decide)]; rfl

private theorem u8_lit_34 : (34#u8 : Std.U8) = (34#8#uscalar : Std.U8) := rfl
private theorem u8_lit_92 : (92#u8 : Std.U8) = (92#8#uscalar : Std.U8) := rfl
private theorem u8_lit_47 : (47#u8 : Std.U8) = (47#8#uscalar : Std.U8) := rfl
private theorem u8_lit_98 : (98#u8 : Std.U8) = (98#8#uscalar : Std.U8) := rfl
private theorem u8_lit_102 : (102#u8 : Std.U8) = (102#8#uscalar : Std.U8) := rfl
private theorem u8_lit_110 : (110#u8 : Std.U8) = (110#8#uscalar : Std.U8) := rfl
private theorem u8_lit_114 : (114#u8 : Std.U8) = (114#8#uscalar : Std.U8) := rfl
private theorem u8_lit_116 : (116#u8 : Std.U8) = (116#8#uscalar : Std.U8) := rfl
private theorem u8_lit_117 : (117#u8 : Std.U8) = (117#8#uscalar : Std.U8) := rfl

private theorem slice_get_usize_eq (bytes : Slice Std.U8) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes i =
      .ok bytes.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get]

private theorem list_getElem?_of_drop_cons {α : Type _} {l : List α} {k : Nat} {a : α} {tl : List α}
    (h : l.drop k = a :: tl) : l[k]? = some a := by
  have h1 : (l.drop k)[0]? = l[k + 0]? := List.getElem?_drop
  rw [Nat.add_zero, h] at h1
  exact h1.symm

private theorem list_drop_succ_of_drop_cons {α : Type _} {l : List α} {k : Nat} {a : α} {tl : List α}
    (h : l.drop k = a :: tl) : l.drop (k + 1) = tl := by
  rw [← List.drop_drop, h]; rfl

private theorem list_drop_add_of_drop_append {α : Type _} {l bs tl : List α} {k : Nat}
    (h : l.drop k = bs ++ tl) : l.drop (k + bs.length) = tl := by
  rw [← List.drop_drop, h, List.drop_left]

private theorem u32_of_usize_cast_eq (x : Std.Usize) (hx : x.val ≤ U32.max) :
    (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt (by simp [U32.max, U32.numBits] at hx; omega)

private theorem simpleEscape_ascii {e ch : Char} (he : simpleEscapeChar? e = some ch) :
    e.toNat < 0x80 := by
  unfold simpleEscapeChar? at he
  split at he <;> first | decide | cases he

private theorem simpleEscape_byte_cases {e ch : Char} (he : simpleEscapeChar? e = some ch)
    (h : e.toNat < 2 ^ UScalarTy.U8.numBits) :
    U8.ofNatCore e.toNat h = 34#u8 ∨
    U8.ofNatCore e.toNat h = 92#u8 ∨
    U8.ofNatCore e.toNat h = 47#u8 ∨
    U8.ofNatCore e.toNat h = 98#u8 ∨
    U8.ofNatCore e.toNat h = 102#u8 ∨
    U8.ofNatCore e.toNat h = 110#u8 ∨
    U8.ofNatCore e.toNat h = 114#u8 ∨
    U8.ofNatCore e.toNat h = 116#u8 := by
  unfold simpleEscapeChar? at he
  split at he
  · exact Or.inl (UScalar.eq_of_val_eq rfl)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq rfl))
  · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq rfl)))))))
  · cases he

private theorem simpleEscape_decode_cases {e ch : Char} (he : simpleEscapeChar? e = some ch)
    (h : e.toNat < 2 ^ UScalarTy.U8.numBits) :
    let eb := U8.ofNatCore e.toNat h
    (eb = 98#u8 ∧ ch = Char.ofNat 8) ∨ (eb = 102#u8 ∧ ch = Char.ofNat 12) ∨
    (eb = 110#u8 ∧ ch = '\n') ∨ (eb = 114#u8 ∧ ch = '\r') ∨ (eb = 116#u8 ∧ ch = '\t') ∨
    ((eb = 34#u8 ∨ eb = 92#u8 ∨ eb = 47#u8) ∧ Char.ofNat eb.val = ch) := by
  unfold simpleEscapeChar? at he
  split at he
  · cases he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl (UScalar.eq_of_val_eq rfl), rfl⟩))))
  · cases he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl (UScalar.eq_of_val_eq rfl)), rfl⟩))))
  · cases he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (UScalar.eq_of_val_eq rfl)), rfl⟩))))
  · cases he; exact Or.inl ⟨UScalar.eq_of_val_eq rfl, rfl⟩
  · cases he; exact Or.inr (Or.inl ⟨UScalar.eq_of_val_eq rfl, rfl⟩)
  · cases he; exact Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq rfl, rfl⟩))
  · cases he; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq rfl, rfl⟩)))
  · cases he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq rfl, rfl⟩))))
  · cases he

private theorem json_string_loop_skip_plain_bytes (bytes : Slice Std.U8)
    (start : Std.Usize) (esc : Bool) :
    ∀ (bs tail : List Std.U8) (cursor : Std.Usize),
      bytes.val.drop cursor.val = bs ++ tail →
      (∀ b ∈ bs, PlainByte b) →
      ∃ cursor' : Std.Usize, cursor'.val = cursor.val + bs.length ∧
        Kernel.json.string_loop bytes cursor start esc =
          Kernel.json.string_loop bytes cursor' start esc
  | [], tail, cursor, _, _ => ⟨cursor, by simp, rfl⟩
  | b :: bs, tail, cursor, hdrop, hall => by
    have hp : PlainByte b := hall b (by simp)
    have hget : bytes.val[cursor.val]? = some b :=
      list_getElem?_of_drop_cons (by simpa using hdrop)
    have hlt_len : cursor.val + 1 ≤ bytes.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hmax := bytes.property
    have hstep_val : (Std.Usize.wrapping_add cursor 1#usize).val = cursor.val + 1 :=
      usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
    have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val = bs ++ tail := by
      rw [hstep_val]; exact list_drop_succ_of_drop_cons (by simpa using hdrop)
    obtain ⟨cursor', hc', heq⟩ := json_string_loop_skip_plain_bytes bytes start esc
      bs tail (Std.Usize.wrapping_add cursor 1#usize) hdrop1 (fun x hx => hall x (by simp [hx]))
    refine ⟨cursor', by rw [hc', hstep_val]; simp; omega, ?_⟩
    rw [Kernel.json.string_loop.eq_def]
    simp only [slice_get_usize_eq, hget, Std.bind_ok, lift]
    have hne34 : b ≠ 34#u8 := fun h => hp.2.1 (by rw [h]; rfl)
    have hne92 : b ≠ 92#u8 := fun h => hp.2.2 (by rw [h]; rfl)
    have hnotlt : ¬ (b < 32#u8) := by
      intro h; have hlt : b.val < 32 := h; have hge := hp.1; omega
    split
    · exfalso; exact hne34 rfl
    · exfalso; exact hne92 rfl
    · rw [ite_eq_right hnotlt]
      simp only [Std.bind_ok]
      exact heq

private theorem range_contains_u32 (lo hi x : Std.U32) :
    core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      core.cmp.PartialOrdU32 { start := lo, «end» := hi } x =
      .ok (decide (lo.val ≤ x.val ∧ x.val < hi.val)) := by
  unfold core.ops.range.Range.contains core.cmp.PartialOrdU32
  dsimp only
  unfold core.cmp.impls.PartialOrdU32.le core.cmp.impls.PartialOrdU32.lt liftFun2
  by_cases h1 : lo.val ≤ x.val <;> by_cases h2 : x.val < hi.val <;> simp [h1, h2]

private theorem json_string_loop_step_quote (bytes : Slice Std.U8)
    (start cursor : Std.Usize) (accEsc : Bool) (rest : List Std.U8)
    (hlocal : bytes.val.length ≤ U32.max)
    (hle : start.val ≤ cursor.val)
    (hdrop : bytes.val.drop cursor.val = 34#u8 :: rest) :
    ∃ (s_u32 e_u32 : Std.U32) (cursor' : Std.Usize),
      s_u32.val = start.val ∧
      e_u32.val = cursor.val ∧
      cursor'.val = cursor.val + 1 ∧
      bytes.val.drop cursor'.val = rest ∧
      Kernel.json.string_loop bytes cursor start accEsc =
        .ok (.Ok (s_u32, e_u32, accEsc), cursor') := by
  have hmax := bytes.property
  have hget := list_getElem?_of_drop_cons hdrop
  have hlt_len : cursor.val + 1 ≤ bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hstep := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hdrop_after : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val = rest := by
    rw [hstep]; exact list_drop_succ_of_drop_cons hdrop
  refine ⟨UScalar.cast .U32 start, UScalar.cast .U32 cursor,
    Std.Usize.wrapping_add cursor 1#usize,
    u32_of_usize_cast_eq start (by omega), u32_of_usize_cast_eq cursor (by omega),
    hstep, hdrop_after, ?_⟩
  rw [Kernel.json.string_loop.eq_def]
  simp only [slice_get_usize_eq, hget, Std.bind_ok, lift, u8_lit_34]

private theorem json_string_loop_step_simple (bytes : Slice Std.U8)
    (start cursor : Std.Usize) (accEsc : Bool) {e ch : Char}
    (he_esc : simpleEscapeChar? e = some ch) (tail : List Std.U8)
    (hdrop : bytes.val.drop cursor.val = 92#u8 ::
      U8.ofNatCore e.toNat (by
        have := simpleEscape_ascii he_esc; simp [UScalarTy.U8_numBits_eq]; omega) ::
      tail) :
    (Std.Usize.wrapping_add cursor 2#usize).val = cursor.val + 2 ∧
    bytes.val.drop (Std.Usize.wrapping_add cursor 2#usize).val = tail ∧
    Kernel.json.string_loop bytes cursor start accEsc =
      Kernel.json.string_loop bytes (Std.Usize.wrapping_add cursor 2#usize) start true := by
  have hmax := bytes.property
  set eb := U8.ofNatCore e.toNat (by
    have := simpleEscape_ascii he_esc; simp [UScalarTy.U8_numBits_eq]; omega)
  have heb_cases : eb = 34#u8 ∨ eb = 92#u8 ∨ eb = 47#u8 ∨ eb = 98#u8 ∨
      eb = 102#u8 ∨ eb = 110#u8 ∨ eb = 114#u8 ∨ eb = 116#u8 :=
    simpleEscape_byte_cases he_esc _
  have hlen2 : cursor.val + 2 ≤ bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hget0 := list_getElem?_of_drop_cons hdrop
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hstep2 := usize_wrapping_add_eq cursor 2#usize (n := 2) rfl (by omega)
  have hdrop1 := list_drop_succ_of_drop_cons hdrop
  have hget1 : bytes.val[(Std.Usize.wrapping_add cursor 1#usize).val]? = some eb := by
    rw [hstep1]; exact list_getElem?_of_drop_cons hdrop1
  have hdrop2 : bytes.val.drop (Std.Usize.wrapping_add cursor 2#usize).val = tail := by
    rw [hstep2]; exact list_drop_succ_of_drop_cons hdrop1
  refine ⟨hstep2, hdrop2, ?_⟩
  rw [Kernel.json.string_loop.eq_def]
  simp only [slice_get_usize_eq, hget0, hget1, Std.bind_ok, lift, u8_lit_92]
  rcases heb_cases with h | h | h | h | h | h | h | h
  · rw [h, u8_lit_34]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_92]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_47]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_98]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_102]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_110]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_114]; simp only [Std.bind_ok]; rfl
  · rw [h, u8_lit_116]; simp only [Std.bind_ok]; rfl

private theorem json_string_loop_step_bmp (bytes : Slice Std.U8)
    (start cursor : Std.Usize) (accEsc : Bool)
    {a b c d : Char} {va vb vc vd : Nat}
    (ha : Leap.Export.hexValue a = some va) (hb : Leap.Export.hexValue b = some vb)
    (hc : Leap.Export.hexValue c = some vc) (hd : Leap.Export.hexValue d = some vd)
    (hns : ¬ (0xD800 ≤ (((va * 16 + vb) * 16 + vc) * 16 + vd) ∧
              (((va * 16 + vb) * 16 + vc) * 16 + vd) ≤ 0xDFFF))
    (tail : List Std.U8)
    (hdrop : bytes.val.drop cursor.val =
      bytesOfChars ['\\', 'u', a, b, c, d] ++ tail) :
    (Std.Usize.wrapping_add cursor 6#usize).val = cursor.val + 6 ∧
    bytes.val.drop (Std.Usize.wrapping_add cursor 6#usize).val = tail ∧
    Kernel.json.string_loop bytes cursor start accEsc =
      Kernel.json.string_loop bytes (Std.Usize.wrapping_add cursor 6#usize) start true := by
  have hmax := bytes.property
  have hba := charBytes_ascii (hexValue_ascii ha)
  have hbb := charBytes_ascii (hexValue_ascii hb)
  have hbc := charBytes_ascii (hexValue_ascii hc)
  have hbd := charBytes_ascii (hexValue_ascii hd)
  set ba := U8.ofNatCore a.toNat (by have := hexValue_ascii ha; simp [UScalarTy.U8_numBits_eq]; omega)
  set bb := U8.ofNatCore b.toNat (by have := hexValue_ascii hb; simp [UScalarTy.U8_numBits_eq]; omega)
  set bc := U8.ofNatCore c.toNat (by have := hexValue_ascii hc; simp [UScalarTy.U8_numBits_eq]; omega)
  set bd := U8.ofNatCore d.toNat (by have := hexValue_ascii hd; simp [UScalarTy.U8_numBits_eq]; omega)
  have h6 : bytesOfChars ['\\', 'u', a, b, c, d] = [92#u8, 117#u8, ba, bb, bc, bd] := by
    simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
      hba, hbb, hbc, hbd, List.cons_append, List.nil_append]
  have hdrop' : bytes.val.drop cursor.val = 92#u8 :: 117#u8 :: ba :: bb :: bc :: bd :: tail := by
    simpa [h6] using hdrop
  have hlen6 : cursor.val + 6 ≤ bytes.val.length := by
    have := congrArg List.length hdrop'; simp at this; omega
  have hget0 := list_getElem?_of_drop_cons hdrop'
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hstep6 := usize_wrapping_add_eq cursor 6#usize (n := 6) rfl (by omega)
  have hget1 : bytes.val[(Std.Usize.wrapping_add cursor 1#usize).val]? = some 117#u8 := by
    rw [hstep1]; exact list_getElem?_of_drop_cons (list_drop_succ_of_drop_cons hdrop')
  have hdrop6 : bytes.val.drop (Std.Usize.wrapping_add cursor 6#usize).val = tail := by
    rw [hstep6]
    have h := list_drop_add_of_drop_append hdrop
    rw [h6] at h; simpa using h
  have heval := json_unicode_escape_at_prefix bytes cursor ba bb bc bd tail hdrop'
  rw [hexByteVal?_eq_hexValue_ascii (hexValue_ascii ha),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hb),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hc),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hd), ha, hb, hc, hd] at heval
  obtain ⟨u, hu, hesc_ok⟩ := heval
  refine ⟨hstep6, hdrop6, ?_⟩
  rw [Kernel.json.string_loop.eq_def]
  simp only [slice_get_usize_eq, hget0, hget1, u8_lit_92, u8_lit_117, hesc_ok, Std.bind_ok, lift,
    range_contains_u32]
  have hv1 : (56320#u32).val = 56320 := rfl
  have hv2 : (57344#u32).val = 57344 := rfl
  have hv3 : (55296#u32).val = 55296 := rfl
  have hnot_lo : ¬ ((56320#u32).val ≤ u.val ∧ u.val < (57344#u32).val) := by omega
  have hnot_hi : ¬ ((55296#u32).val ≤ u.val ∧ u.val < (56320#u32).val) := by omega
  simp only [hnot_lo, hnot_hi, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rfl

private theorem json_string_loop_step_surrogate (bytes : Slice Std.U8)
    (start cursor : Std.Usize) (accEsc : Bool)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Char} {va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ : Nat}
    (ha₁ : Leap.Export.hexValue a₁ = some va₁) (hb₁ : Leap.Export.hexValue b₁ = some vb₁)
    (hc₁ : Leap.Export.hexValue c₁ = some vc₁) (hd₁ : Leap.Export.hexValue d₁ = some vd₁)
    (ha₂ : Leap.Export.hexValue a₂ = some va₂) (hb₂ : Leap.Export.hexValue b₂ = some vb₂)
    (hc₂ : Leap.Export.hexValue c₂ = some vc₂) (hd₂ : Leap.Export.hexValue d₂ = some vd₂)
    (hhi : 0xD800 ≤ (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ∧
           (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ≤ 0xDBFF)
    (hlo : 0xDC00 ≤ (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ∧
           (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ≤ 0xDFFF)
    (tail : List Std.U8)
    (hdrop : bytes.val.drop cursor.val =
      bytesOfChars ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂] ++ tail) :
    let next := Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize
    next.val = cursor.val + 12 ∧
    bytes.val.drop next.val = tail ∧
    Kernel.json.string_loop bytes cursor start accEsc =
      Kernel.json.string_loop bytes next start true := by
  have hmax := bytes.property
  have hba₁ := charBytes_ascii (hexValue_ascii ha₁)
  have hbb₁ := charBytes_ascii (hexValue_ascii hb₁)
  have hbc₁ := charBytes_ascii (hexValue_ascii hc₁)
  have hbd₁ := charBytes_ascii (hexValue_ascii hd₁)
  have hba₂ := charBytes_ascii (hexValue_ascii ha₂)
  have hbb₂ := charBytes_ascii (hexValue_ascii hb₂)
  have hbc₂ := charBytes_ascii (hexValue_ascii hc₂)
  have hbd₂ := charBytes_ascii (hexValue_ascii hd₂)
  set ba₁ := U8.ofNatCore a₁.toNat (by have := hexValue_ascii ha₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set bb₁ := U8.ofNatCore b₁.toNat (by have := hexValue_ascii hb₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set bc₁ := U8.ofNatCore c₁.toNat (by have := hexValue_ascii hc₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set bd₁ := U8.ofNatCore d₁.toNat (by have := hexValue_ascii hd₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set ba₂ := U8.ofNatCore a₂.toNat (by have := hexValue_ascii ha₂; simp [UScalarTy.U8_numBits_eq]; omega)
  set bb₂ := U8.ofNatCore b₂.toNat (by have := hexValue_ascii hb₂; simp [UScalarTy.U8_numBits_eq]; omega)
  set bc₂ := U8.ofNatCore c₂.toNat (by have := hexValue_ascii hc₂; simp [UScalarTy.U8_numBits_eq]; omega)
  set bd₂ := U8.ofNatCore d₂.toNat (by have := hexValue_ascii hd₂; simp [UScalarTy.U8_numBits_eq]; omega)
  have h12 : bytesOfChars ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂] =
      [92#u8, 117#u8, ba₁, bb₁, bc₁, bd₁, 92#u8, 117#u8, ba₂, bb₂, bc₂, bd₂] := by
    simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
      hba₁, hbb₁, hbc₁, hbd₁, hba₂, hbb₂, hbc₂, hbd₂, List.cons_append, List.nil_append]
  have hdrop' : bytes.val.drop cursor.val =
      92#u8 :: 117#u8 :: ba₁ :: bb₁ :: bc₁ :: bd₁ ::
      92#u8 :: 117#u8 :: ba₂ :: bb₂ :: bc₂ :: bd₂ :: tail := by
    simpa [h12] using hdrop
  have hlen12 : cursor.val + 12 ≤ bytes.val.length := by
    have := congrArg List.length hdrop'; simp at this; omega
  have hget0 := list_getElem?_of_drop_cons hdrop'
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hstep6 := usize_wrapping_add_eq cursor 6#usize (n := 6) rfl (by omega)
  have hstep12 := usize_wrapping_add_eq (Std.Usize.wrapping_add cursor 6#usize) 6#usize (n := 6) rfl (by omega)
  have hget1 : bytes.val[(Std.Usize.wrapping_add cursor 1#usize).val]? = some 117#u8 := by
    rw [hstep1]; exact list_getElem?_of_drop_cons (list_drop_succ_of_drop_cons hdrop')
  have hdrop6 : bytes.val.drop (Std.Usize.wrapping_add cursor 6#usize).val =
      92#u8 :: 117#u8 :: ba₂ :: bb₂ :: bc₂ :: bd₂ :: tail := by
    rw [hstep6]
    have h := list_drop_add_of_drop_append (bs := [92#u8, 117#u8, ba₁, bb₁, bc₁, bd₁])
      (tl := 92#u8 :: 117#u8 :: ba₂ :: bb₂ :: bc₂ :: bd₂ :: tail) (by simpa using hdrop')
    simpa using h
  have hdrop12 : bytes.val.drop
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize).val = tail := by
    rw [hstep12, hstep6]
    have h := list_drop_add_of_drop_append hdrop
    rw [h12] at h; simpa [Nat.add_assoc] using h
  have heval1 := json_unicode_escape_at_prefix bytes cursor ba₁ bb₁ bc₁ bd₁ _ hdrop'
  rw [hexByteVal?_eq_hexValue_ascii (hexValue_ascii ha₁),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hb₁),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hc₁),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hd₁), ha₁, hb₁, hc₁, hd₁] at heval1
  obtain ⟨u₁, hu₁, hesc1_ok⟩ := heval1
  have heval2 := json_unicode_escape_at_prefix bytes (Std.Usize.wrapping_add cursor 6#usize)
    ba₂ bb₂ bc₂ bd₂ tail hdrop6
  rw [hexByteVal?_eq_hexValue_ascii (hexValue_ascii ha₂),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hb₂),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hc₂),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hd₂), ha₂, hb₂, hc₂, hd₂] at heval2
  obtain ⟨u₂, hu₂, hesc2_ok⟩ := heval2
  refine ⟨by omega, hdrop12, ?_⟩
  rw [Kernel.json.string_loop.eq_def]
  simp only [slice_get_usize_eq, hget0, hget1, u8_lit_92, u8_lit_117, hesc1_ok, hesc2_ok,
    Std.bind_ok, lift, range_contains_u32]
  have hv1 : (56320#u32).val = 56320 := rfl
  have hv2 : (57344#u32).val = 57344 := rfl
  have hv3 : (55296#u32).val = 55296 := rfl
  have hnot_lo1 : ¬ ((56320#u32).val ≤ u₁.val ∧ u₁.val < (57344#u32).val) := by omega
  have his_hi1 : (55296#u32).val ≤ u₁.val ∧ u₁.val < (56320#u32).val := by omega
  have his_lo2 : (56320#u32).val ≤ u₂.val ∧ u₂.val < (57344#u32).val := by omega
  simp only [hnot_lo1, decide_false, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true his_hi1, decide_eq_true his_lo2, Std.bind_ok]
  rfl

/-- Completeness of `Kernel.json.string_loop` under the local `bytes.val.length ≤ U32.max`
offset-safety bound, preserving the exact trailing suffix. -/
theorem json_string_loop_of_bodyRel (bytes : Slice Std.U8) (start : Std.Usize)
    (hlocal : bytes.val.length ≤ U32.max)
    {raw out : List Char} {esc : Bool} (hrel : JsonStringBodyRel raw out esc) :
    ∀ (accEsc : Bool) (cursor : Std.Usize) (rest : List Char),
      start.val ≤ cursor.val →
      bytes.val.drop cursor.val = bytesOfChars (raw ++ '"' :: rest) →
      ∃ (s_u32 e_u32 : Std.U32) (cursor' : Std.Usize),
        s_u32.val = start.val ∧
        e_u32.val = cursor.val + (bytesOfChars raw).length ∧
        cursor'.val = cursor.val + (bytesOfChars raw).length + 1 ∧
        bytes.val.drop cursor'.val = bytesOfChars rest ∧
        Kernel.json.string_loop bytes cursor start accEsc =
          .ok (.Ok (s_u32, e_u32, accEsc || esc), cursor') := by
  induction hrel with
  | nil =>
    intro accEsc cursor rest hle hdrop
    have hdrop' : bytes.val.drop cursor.val = 34#u8 :: bytesOfChars rest := by
      simpa [bytesOfChars_cons_cb, charBytes_quote] using hdrop
    obtain ⟨s_u32, e_u32, cursor', hs, he, hc, hsuf, hres⟩ :=
      json_string_loop_step_quote bytes start cursor accEsc (bytesOfChars rest) hlocal hle hdrop'
    exact ⟨s_u32, e_u32, cursor', hs, by simpa using he, by simpa using hc, hsuf,
      by simpa using hres⟩
  | plain hp hrest ih =>
    intro accEsc cursor rest hle hdrop
    rename_i c raw0 out0 esc0
    have hdrop' : bytes.val.drop cursor.val = bytesOfChars [c] ++ bytesOfChars (raw0 ++ '"' :: rest) := by
      rw [List.cons_append, bytesOfChars_cons] at hdrop; exact hdrop
    obtain ⟨cursor1, hc1, hskip⟩ := json_string_loop_skip_plain_bytes bytes start accEsc
      (bytesOfChars [c]) (bytesOfChars (raw0 ++ '"' :: rest)) cursor hdrop'
      (plainByte_of_plainChar hp)
    have hdrop1 : bytes.val.drop cursor1.val = bytesOfChars (raw0 ++ '"' :: rest) := by
      rw [hc1]; exact list_drop_add_of_drop_append hdrop'
    obtain ⟨s_u32, e_u32, cursor', hs, he, hca, hsuf, hres⟩ :=
      ih accEsc cursor1 rest (by omega) hdrop1
    have hlen_c : (bytesOfChars (c :: raw0)).length =
        (bytesOfChars [c]).length + (bytesOfChars raw0).length := by
      rw [bytesOfChars_cons, List.length_append]
    refine ⟨s_u32, e_u32, cursor', hs, by omega, by omega, hsuf, by rw [hskip]; exact hres⟩
  | simple he_esc hrest ih =>
    intro accEsc cursor rest hle hdrop
    rename_i e ch raw0 out0 esc0
    have he_ascii := simpleEscape_ascii he_esc
    have he_b := charBytes_ascii he_ascii
    have hdrop' : bytes.val.drop cursor.val =
        92#u8 :: U8.ofNatCore e.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) ::
          bytesOfChars (raw0 ++ '"' :: rest) := by
      simpa [List.cons_append, bytesOfChars_cons_cb, charBytes_backslash, he_b] using hdrop
    obtain ⟨hstep2, hdrop2, hloop⟩ :=
      json_string_loop_step_simple bytes start cursor accEsc he_esc _ hdrop'
    obtain ⟨s_u32, e_u32, cursor', hs, he, hca, hsuf, hres⟩ :=
      ih true (Std.Usize.wrapping_add cursor 2#usize) rest (by omega) hdrop2
    have hraw_len : (bytesOfChars ('\\' :: e :: raw0)).length = 2 + (bytesOfChars raw0).length := by
      simp only [bytesOfChars_cons_cb, charBytes_backslash, he_b, List.cons_append,
        List.nil_append, List.length_cons]
      omega
    refine ⟨s_u32, e_u32, cursor', hs, by rw [he, hstep2, hraw_len]; omega,
      by rw [hca, hstep2, hraw_len]; omega, hsuf, ?_⟩
    rw [hloop]; simpa [Bool.or_true, Bool.true_or] using hres
  | bmp ha hb hc hd hns hrest ih =>
    intro accEsc cursor rest hle hdrop
    rename_i a b c d va vb vc vd raw0 out0 esc0
    have hdrop' : bytes.val.drop cursor.val =
        bytesOfChars ['\\', 'u', a, b, c, d] ++ bytesOfChars (raw0 ++ '"' :: rest) := by
      have h : ('\\' :: 'u' :: a :: b :: c :: d :: raw0) ++ '"' :: rest =
          ['\\', 'u', a, b, c, d] ++ (raw0 ++ '"' :: rest) := rfl
      rw [h, bytesOfChars_append] at hdrop; exact hdrop
    obtain ⟨hstep6, hdrop6, hloop⟩ :=
      json_string_loop_step_bmp bytes start cursor accEsc ha hb hc hd hns _ hdrop'
    obtain ⟨s_u32, e_u32, cursor', hs, he, hca, hsuf, hres⟩ :=
      ih true (Std.Usize.wrapping_add cursor 6#usize) rest (by omega) hdrop6
    have h6_len : (bytesOfChars ['\\', 'u', a, b, c, d]).length = 6 := by
      simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
        charBytes_ascii (hexValue_ascii ha), charBytes_ascii (hexValue_ascii hb),
        charBytes_ascii (hexValue_ascii hc), charBytes_ascii (hexValue_ascii hd)]
      rfl
    have hraw_len : (bytesOfChars ('\\' :: 'u' :: a :: b :: c :: d :: raw0)).length =
        6 + (bytesOfChars raw0).length := by
      have h : ('\\' :: 'u' :: a :: b :: c :: d :: raw0) =
          ['\\', 'u', a, b, c, d] ++ raw0 := rfl
      rw [h, bytesOfChars_append, List.length_append, h6_len]
    refine ⟨s_u32, e_u32, cursor', hs, by rw [he, hstep6, hraw_len]; omega,
      by rw [hca, hstep6, hraw_len]; omega, hsuf, ?_⟩
    rw [hloop]; simpa [Bool.or_true, Bool.true_or] using hres
  | surrogate ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo hrest ih =>
    intro accEsc cursor rest hle hdrop
    rename_i a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ raw0 out0 esc0
    have hdrop' : bytes.val.drop cursor.val =
        bytesOfChars ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂] ++
          bytesOfChars (raw0 ++ '"' :: rest) := by
      have h : ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ :: '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: raw0) ++
          '"' :: rest =
          ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂] ++ (raw0 ++ '"' :: rest) := rfl
      rw [h, bytesOfChars_append] at hdrop; exact hdrop
    obtain ⟨hstep12, hdrop12, hloop⟩ :=
      json_string_loop_step_surrogate bytes start cursor accEsc
        ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo _ hdrop'
    obtain ⟨s_u32, e_u32, cursor', hs, he, hca, hsuf, hres⟩ :=
      ih true (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize)
        rest (by omega) hdrop12
    have h12_len : (bytesOfChars ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂]).length = 12 := by
      simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
        charBytes_ascii (hexValue_ascii ha₁), charBytes_ascii (hexValue_ascii hb₁),
        charBytes_ascii (hexValue_ascii hc₁), charBytes_ascii (hexValue_ascii hd₁),
        charBytes_ascii (hexValue_ascii ha₂), charBytes_ascii (hexValue_ascii hb₂),
        charBytes_ascii (hexValue_ascii hc₂), charBytes_ascii (hexValue_ascii hd₂)]
      rfl
    have hraw_len : (bytesOfChars ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ ::
        '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: raw0)).length = 12 + (bytesOfChars raw0).length := by
      have h : ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ ::
          '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: raw0) =
          ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂] ++ raw0 := rfl
      rw [h, bytesOfChars_append, List.length_append, h12_len]
    refine ⟨s_u32, e_u32, cursor', hs, by rw [he, hstep12, hraw_len]; omega,
      by rw [hca, hstep12, hraw_len]; omega, hsuf, ?_⟩
    rw [hloop]; simpa [Bool.or_true, Bool.true_or] using hres

/-- Completeness of `Kernel.json.string` with exact suffix preservation under the local
`bytes.val.length ≤ U32.max` offset-safety bound. -/
theorem json_string_of_bodyRel (bytes : Slice Std.U8) (cursor : Std.Usize)
    (hlocal : bytes.val.length ≤ U32.max)
    {raw out : List Char} {esc : Bool} (hrel : JsonStringBodyRel raw out esc)
    (rest : List Char)
    (hdrop : bytes.val.drop cursor.val = bytesOfChars ('"' :: raw ++ '"' :: rest)) :
    ∃ (s_u32 e_u32 : Std.U32) (cursor' : Std.Usize),
      s_u32.val = cursor.val + 1 ∧
      e_u32.val = cursor.val + 1 + (bytesOfChars raw).length ∧
      cursor'.val = cursor.val + 1 + (bytesOfChars raw).length + 1 ∧
      (bytes.val.take e_u32.val).drop s_u32.val = bytesOfChars raw ∧
      bytes.val.drop cursor'.val = bytesOfChars rest ∧
      Kernel.json.string bytes cursor = .ok (.Ok (s_u32, e_u32, esc), cursor') := by
  have hdrop' : bytes.val.drop cursor.val = 34#u8 :: bytesOfChars (raw ++ '"' :: rest) := by
    simpa [List.cons_append, bytesOfChars_cons_cb, charBytes_quote] using hdrop
  have hlen1 : cursor.val + 1 ≤ bytes.val.length := by
    have := congrArg List.length hdrop'; simp at this; omega
  have hmax := bytes.property
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val =
      bytesOfChars (raw ++ '"' :: rest) := by
    rw [hstep1]; exact list_drop_succ_of_drop_cons hdrop'
  obtain ⟨s_u32, e_u32, cursor', hs, he, hca, hsuf, hres⟩ :=
    json_string_loop_of_bodyRel bytes (Std.Usize.wrapping_add cursor 1#usize) hlocal hrel
      false (Std.Usize.wrapping_add cursor 1#usize) rest (Nat.le_refl _) hdrop1
  have hslice : (bytes.val.take e_u32.val).drop s_u32.val = bytesOfChars raw := by
    rw [List.drop_take, hs, he, hstep1]
    have hsub : cursor.val + 1 + (bytesOfChars raw).length - (cursor.val + 1) =
        (bytesOfChars raw).length := by omega
    rw [hsub, ← hstep1, hdrop1, bytesOfChars_append, List.take_left]
  refine ⟨s_u32, e_u32, cursor', by rw [hs, hstep1], by rw [he, hstep1], by rw [hca, hstep1],
    hslice, hsuf, ?_⟩
  unfold Kernel.json.string
  simpa [lift, Std.bind_ok] using hres

private theorem chars_of_ascii_byte_prefix {cs : List Char} {b : Std.U8} {tl : List Std.U8}
    (hb : b.val < 0x80) (h : bytesOfChars cs = b :: tl) :
    ∃ (c : Char) (cs' : List Char), cs = c :: cs' ∧ c.toNat = b.val ∧ bytesOfChars cs' = tl := by
  cases cs with
  | nil => cases h
  | cons c cs' =>
    rw [bytesOfChars_cons] at h
    by_cases ha : c.toNat < 0x80
    · rw [bytesOfChars_ascii ha] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hv : c.toNat = b.val := by
        have := congrArg UScalar.val h1; simpa using this
      exact ⟨c, cs', rfl, hv, h2⟩
    · obtain ⟨b0, rest0, h0, _⟩ := bytesOfChars_head_nonContinuation c
      have hge := bytesOfChars_nonAscii_mem (c := c) (by omega) b0 (by rw [h0]; simp)
      rw [h0] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hb0_eq : b0 = b := h.1
      rw [hb0_eq] at hge
      omega

private theorem json_unicode_escape_sound_chars (bytes : Slice Std.U8) («at» : Std.Usize)
    (u : Std.U32) (cs : List Char)
    (hdrop : bytes.val.drop «at».val = bytesOfChars cs)
    (hok : Kernel.json.unicode_escape bytes «at» = .ok (.Ok u)) :
    ∃ (a b c d : Char) (va vb vc vd : Nat) (cs' : List Char),
      cs = '\\' :: 'u' :: a :: b :: c :: d :: cs' ∧
      Leap.Export.hexValue a = some va ∧ Leap.Export.hexValue b = some vb ∧
      Leap.Export.hexValue c = some vc ∧ Leap.Export.hexValue d = some vd ∧
      u.val = (((va * 16 + vb) * 16 + vc) * 16 + vd) := by
  obtain ⟨b₀, b₁, b₂, b₃, d₀, d₁, d₂, d₃, tail, hd, h0, h1, h2, h3, hu⟩ :=
    json_unicode_escape_sound bytes «at» u hok
  rw [hdrop] at hd
  have hb0 : b₀.val < 0x80 := by by_contra hge; rw [hexByteVal?_nonAscii_none (by omega)] at h0; cases h0
  have hb1 : b₁.val < 0x80 := by by_contra hge; rw [hexByteVal?_nonAscii_none (by omega)] at h1; cases h1
  have hb2 : b₂.val < 0x80 := by by_contra hge; rw [hexByteVal?_nonAscii_none (by omega)] at h2; cases h2
  have hb3 : b₃.val < 0x80 := by by_contra hge; rw [hexByteVal?_nonAscii_none (by omega)] at h3; cases h3
  obtain ⟨c_bs, cs1, rfl, h_bs, htl1⟩ := chars_of_ascii_byte_prefix (by decide) hd
  obtain ⟨c_u, cs2, rfl, h_u, htl2⟩ := chars_of_ascii_byte_prefix (by decide) htl1
  obtain ⟨a, cs3, rfl, ha_v, htl3⟩ := chars_of_ascii_byte_prefix hb0 htl2
  obtain ⟨b, cs4, rfl, hb_v, htl4⟩ := chars_of_ascii_byte_prefix hb1 htl3
  obtain ⟨c, cs5, rfl, hc_v, htl5⟩ := chars_of_ascii_byte_prefix hb2 htl4
  obtain ⟨d, cs6, rfl, hd_v, _⟩ := chars_of_ascii_byte_prefix hb3 htl5
  have hbs_eq : c_bs = '\\' := char_eq_of_toNat_eq h_bs
  have hu_eq : c_u = 'u' := char_eq_of_toNat_eq h_u
  subst hbs_eq; subst hu_eq
  have ha_eq : Leap.Export.hexValue a = some d₀ := by
    rw [← hexByteVal?_eq_hexValue_ascii (by omega)]
    have : U8.ofNatCore a.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) = b₀ :=
      UScalar.eq_of_val_eq (by simpa using ha_v)
    rw [this]; exact h0
  have hb_eq : Leap.Export.hexValue b = some d₁ := by
    rw [← hexByteVal?_eq_hexValue_ascii (by omega)]
    have : U8.ofNatCore b.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) = b₁ :=
      UScalar.eq_of_val_eq (by simpa using hb_v)
    rw [this]; exact h1
  have hc_eq : Leap.Export.hexValue c = some d₂ := by
    rw [← hexByteVal?_eq_hexValue_ascii (by omega)]
    have : U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) = b₂ :=
      UScalar.eq_of_val_eq (by simpa using hc_v)
    rw [this]; exact h2
  have hd_eq : Leap.Export.hexValue d = some d₃ := by
    rw [← hexByteVal?_eq_hexValue_ascii (by omega)]
    have : U8.ofNatCore d.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) = b₃ :=
      UScalar.eq_of_val_eq (by simpa using hd_v)
    rw [this]; exact h3
  exact ⟨a, b, c, d, d₀, d₁, d₂, d₃, cs6, rfl, ha_eq, hb_eq, hc_eq, hd_eq, hu⟩

private theorem json_string_loop_rejects_bad_esc (bytes : Slice Std.U8)
    (start cursor : Std.Usize) (accEsc : Bool) (e : Char) (tail1 : List Char)
    (hnsimp : ¬ (simpleEscapeChar? e).isSome) (hnu : e ≠ 'u')
    (hdrop : bytes.val.drop cursor.val = bytesOfChars ('\\' :: e :: tail1))
    {s_u32 e_u32 : Std.U32} {esc : Bool} {cursor' : Std.Usize}
    (hok : Kernel.json.string_loop bytes cursor start accEsc =
      .ok (.Ok (s_u32, e_u32, esc), cursor')) : False := by
  have hmax := bytes.property
  have hdrop0 : bytes.val.drop cursor.val = 92#u8 :: bytesOfChars (e :: tail1) := by
    simpa [bytesOfChars_cons_cb, charBytes_backslash] using hdrop
  have hget0 := list_getElem?_of_drop_cons hdrop0
  have hlen1 : cursor.val + 1 ≤ bytes.val.length := by
    have := congrArg List.length hdrop0; simp at this; omega
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val = bytesOfChars (e :: tail1) := by
    rw [hstep1]; exact list_drop_succ_of_drop_cons hdrop0
  obtain ⟨b1, rest1, he1, _⟩ := bytesOfChars_head_nonContinuation e
  have hdrop1' : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val =
      b1 :: (rest1 ++ bytesOfChars tail1) := by
    rw [bytesOfChars_cons, he1] at hdrop1; simpa using hdrop1
  have hget1 := list_getElem?_of_drop_cons hdrop1'
  have hbad : b1 ≠ 34#u8 ∧ b1 ≠ 92#u8 ∧ b1 ≠ 47#u8 ∧ b1 ≠ 98#u8 ∧
      b1 ≠ 102#u8 ∧ b1 ≠ 110#u8 ∧ b1 ≠ 114#u8 ∧ b1 ≠ 116#u8 ∧ b1 ≠ 117#u8 := by
    by_cases ha : e.toNat < 0x80
    · rw [bytesOfChars_ascii ha] at he1
      simp only [List.cons.injEq] at he1
      have hb1_val : b1.val = e.toNat := by
        have := congrArg UScalar.val he1.1; simpa using this.symm
      have hnot_simp : e ≠ '"' ∧ e ≠ '\\' ∧ e ≠ '/' ∧ e ≠ 'b' ∧
          e ≠ 'f' ∧ e ≠ 'n' ∧ e ≠ 'r' ∧ e ≠ 't' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro h; subst h; simp [simpleEscapeChar?] at hnsimp)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; have hv := congrArg UScalar.val h; rw [hb1_val] at hv
         first
         | exact hnot_simp.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.2.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.2.2.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.2.2.2.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.2.2.2.2.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.2.2.2.2.2.1 (char_eq_of_toNat_eq hv)
         | exact hnot_simp.2.2.2.2.2.2.2 (char_eq_of_toNat_eq hv)
         | exact hnu (char_eq_of_toNat_eq hv))
    · have hge := bytesOfChars_nonAscii_mem (c := e) (by omega) b1 (by rw [he1]; simp)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rw [h] at hge; simp at hge)
  rw [Kernel.json.string_loop.eq_def] at hok
  simp only [slice_get_usize_eq, hget0, hget1, u8_lit_92, Std.bind_ok, lift] at hok
  split at hok
  all_goals first
    | (exfalso; first
        | exact hbad.1 rfl
        | exact hbad.2.1 rfl
        | exact hbad.2.2.1 rfl
        | exact hbad.2.2.2.1 rfl
        | exact hbad.2.2.2.2.1 rfl
        | exact hbad.2.2.2.2.2.1 rfl
        | exact hbad.2.2.2.2.2.2.1 rfl
        | exact hbad.2.2.2.2.2.2.2.1 rfl
        | exact hbad.2.2.2.2.2.2.2.2 rfl)
    | (obtain ⟨e0, he0⟩ := error_from_toStr_ok "invalid JSON escape" (by simp [U32.max, U32.numBits]; decide)
       rw [he0] at hok
       simp only [Std.bind_ok] at hok
       exact absurd (Result.ok_injective hok) (by simp))

private theorem json_string_loop_sound_u (bytes : Slice Std.U8)
    (start cursor : Std.Usize) (accEsc : Bool) (tail1 : List Char)
    (hdrop : bytes.val.drop cursor.val = bytesOfChars ('\\' :: 'u' :: tail1))
    {s_u32 e_u32 : Std.U32} {esc : Bool} {cursor' : Std.Usize}
    (hok : Kernel.json.string_loop bytes cursor start accEsc =
      .ok (.Ok (s_u32, e_u32, esc), cursor')) :
    (∃ (a b c d : Char) (va vb vc vd : Nat) (tail2 : List Char),
      tail1 = a :: b :: c :: d :: tail2 ∧
      Leap.Export.hexValue a = some va ∧ Leap.Export.hexValue b = some vb ∧
      Leap.Export.hexValue c = some vc ∧ Leap.Export.hexValue d = some vd ∧
      ¬ (0xD800 ≤ (((va * 16 + vb) * 16 + vc) * 16 + vd) ∧
         (((va * 16 + vb) * 16 + vc) * 16 + vd) ≤ 0xDFFF) ∧
      (Std.Usize.wrapping_add cursor 6#usize).val = cursor.val + 6 ∧
      bytes.val.drop (Std.Usize.wrapping_add cursor 6#usize).val = bytesOfChars tail2 ∧
      Kernel.json.string_loop bytes (Std.Usize.wrapping_add cursor 6#usize) start true =
        .ok (.Ok (s_u32, e_u32, esc), cursor')) ∨
    (∃ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Char) (va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ : Nat)
      (tail3 : List Char),
      tail1 = a₁ :: b₁ :: c₁ :: d₁ :: '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: tail3 ∧
      Leap.Export.hexValue a₁ = some va₁ ∧ Leap.Export.hexValue b₁ = some vb₁ ∧
      Leap.Export.hexValue c₁ = some vc₁ ∧ Leap.Export.hexValue d₁ = some vd₁ ∧
      Leap.Export.hexValue a₂ = some va₂ ∧ Leap.Export.hexValue b₂ = some vb₂ ∧
      Leap.Export.hexValue c₂ = some vc₂ ∧ Leap.Export.hexValue d₂ = some vd₂ ∧
      (0xD800 ≤ (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ∧
       (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ≤ 0xDBFF) ∧
      (0xDC00 ≤ (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ∧
       (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ≤ 0xDFFF) ∧
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize).val = cursor.val + 12 ∧
      bytes.val.drop (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize).val =
        bytesOfChars tail3 ∧
      Kernel.json.string_loop bytes
        (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize) start true =
        .ok (.Ok (s_u32, e_u32, esc), cursor')) := by
  have hmax := bytes.property
  have hdrop0 : bytes.val.drop cursor.val = 92#u8 :: 117#u8 :: bytesOfChars tail1 := by
    simpa [bytesOfChars_cons_cb, charBytes_backslash, charBytes_u] using hdrop
  have hget0 := list_getElem?_of_drop_cons hdrop0
  have hlen1 : cursor.val + 1 ≤ bytes.val.length := by
    have := congrArg List.length hdrop0; simp at this; omega
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hget1 : bytes.val[(Std.Usize.wrapping_add cursor 1#usize).val]? = some 117#u8 := by
    rw [hstep1]; exact list_getElem?_of_drop_cons (list_drop_succ_of_drop_cons hdrop0)
  rw [Kernel.json.string_loop.eq_def] at hok
  simp only [slice_get_usize_eq, hget0, hget1, u8_lit_92, u8_lit_117, Std.bind_ok, lift] at hok
  obtain ⟨s_out, hs_out, hok_fin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hok
  obtain ⟨s1_out, hs1_out, hs_eq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs_out
  obtain ⟨r1, hesc1, hok1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1_out
  cases r1 with
  | Err e1 =>
    have h1 := Result.ok_injective hok1; subst h1
    have h2 := Result.ok_injective hs_eq; subst h2
    exact absurd (Result.ok_injective hok_fin) (by simp)
  | Ok u1 =>
    obtain ⟨a₁, b₁, c₁, d₁, va₁, vb₁, vc₁, vd₁, tail2, hcs1, ha₁, hb₁, hc₁, hd₁, hu₁⟩ :=
      json_unicode_escape_sound_chars bytes cursor u1 ('\\' :: 'u' :: tail1) hdrop hesc1
    simp only [List.cons.injEq, true_and] at hcs1
    subst hcs1
    have h6_bytes : bytesOfChars ['\\', 'u', a₁, b₁, c₁, d₁] =
        [92#u8, 117#u8,
          U8.ofNatCore a₁.toNat (by have := hexValue_ascii ha₁; simp [UScalarTy.U8_numBits_eq]; omega),
          U8.ofNatCore b₁.toNat (by have := hexValue_ascii hb₁; simp [UScalarTy.U8_numBits_eq]; omega),
          U8.ofNatCore c₁.toNat (by have := hexValue_ascii hc₁; simp [UScalarTy.U8_numBits_eq]; omega),
          U8.ofNatCore d₁.toNat (by have := hexValue_ascii hd₁; simp [UScalarTy.U8_numBits_eq]; omega)] := by
      simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
        charBytes_ascii (hexValue_ascii ha₁), charBytes_ascii (hexValue_ascii hb₁),
        charBytes_ascii (hexValue_ascii hc₁), charBytes_ascii (hexValue_ascii hd₁),
        List.cons_append, List.nil_append]
    have hdrop_split1 : bytes.val.drop cursor.val =
        bytesOfChars ['\\', 'u', a₁, b₁, c₁, d₁] ++ bytesOfChars tail2 := by
      have h : ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ :: tail2) =
          ['\\', 'u', a₁, b₁, c₁, d₁] ++ tail2 := rfl
      rw [h, bytesOfChars_append] at hdrop; exact hdrop
    have hlen6 : cursor.val + 6 ≤ bytes.val.length := by
      have := congrArg List.length hdrop_split1; rw [h6_bytes] at this; simp at this; omega
    have hstep6 := usize_wrapping_add_eq cursor 6#usize (n := 6) rfl (by omega)
    have hdrop6 : bytes.val.drop (Std.Usize.wrapping_add cursor 6#usize).val = bytesOfChars tail2 := by
      rw [hstep6]
      have h := list_drop_add_of_drop_append hdrop_split1
      rw [h6_bytes] at h; simpa using h
    simp only [range_contains_u32, Std.bind_ok] at hok1
    have hv1 : (56320#u32).val = 56320 := rfl
    have hv2 : (57344#u32).val = 57344 := rfl
    have hv3 : (55296#u32).val = 55296 := rfl
    by_cases hlo1 : (56320#u32).val ≤ u1.val ∧ u1.val < (57344#u32).val
    · simp only [decide_eq_true hlo1, ↓reduceIte] at hok1
      obtain ⟨e0, he0⟩ := error_from_toStr_ok "unpaired JSON surrogate" (by simp [U32.max, U32.numBits]; decide)
      rw [he0, Std.bind_ok] at hok1
      have h1 := Result.ok_injective hok1; subst h1
      have h2 := Result.ok_injective hs_eq; subst h2
      exact absurd (Result.ok_injective hok_fin) (by simp)
    · simp only [decide_eq_false hlo1, Bool.false_eq_true, ↓reduceIte] at hok1
      by_cases hhi1 : (55296#u32).val ≤ u1.val ∧ u1.val < (56320#u32).val
      · simp only [decide_eq_true hhi1, ↓reduceIte] at hok1
        obtain ⟨r2, hesc2, hok2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hok1
        cases r2 with
        | Err e2 =>
          have h1 := Result.ok_injective hok2; subst h1
          have h2 := Result.ok_injective hs_eq; subst h2
          exact absurd (Result.ok_injective hok_fin) (by simp)
        | Ok u2 =>
          obtain ⟨a₂, b₂, c₂, d₂, va₂, vb₂, vc₂, vd₂, tail3, rfl, ha₂, hb₂, hc₂, hd₂, hu₂⟩ :=
            json_unicode_escape_sound_chars bytes (Std.Usize.wrapping_add cursor 6#usize) u2
              tail2 hdrop6 hesc2
          by_cases hlo2 : (56320#u32).val ≤ u2.val ∧ u2.val < (57344#u32).val
          · simp only [decide_eq_true hlo2, ↓reduceIte] at hok2
            have h1 := Result.ok_injective hok2; subst h1
            have h2 := Result.ok_injective hs_eq; subst h2
            have h6_bytes2 : bytesOfChars ['\\', 'u', a₂, b₂, c₂, d₂] =
                [92#u8, 117#u8,
                  U8.ofNatCore a₂.toNat (by have := hexValue_ascii ha₂; simp [UScalarTy.U8_numBits_eq]; omega),
                  U8.ofNatCore b₂.toNat (by have := hexValue_ascii hb₂; simp [UScalarTy.U8_numBits_eq]; omega),
                  U8.ofNatCore c₂.toNat (by have := hexValue_ascii hc₂; simp [UScalarTy.U8_numBits_eq]; omega),
                  U8.ofNatCore d₂.toNat (by have := hexValue_ascii hd₂; simp [UScalarTy.U8_numBits_eq]; omega)] := by
              simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
                charBytes_ascii (hexValue_ascii ha₂), charBytes_ascii (hexValue_ascii hb₂),
                charBytes_ascii (hexValue_ascii hc₂), charBytes_ascii (hexValue_ascii hd₂),
                List.cons_append, List.nil_append]
            have hdrop_split2 : bytes.val.drop (Std.Usize.wrapping_add cursor 6#usize).val =
                bytesOfChars ['\\', 'u', a₂, b₂, c₂, d₂] ++ bytesOfChars tail3 := by
              have h : ('\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: tail3) =
                  ['\\', 'u', a₂, b₂, c₂, d₂] ++ tail3 := rfl
              rw [h, bytesOfChars_append] at hdrop6; exact hdrop6
            have hlen12 : (Std.Usize.wrapping_add cursor 6#usize).val + 6 ≤ bytes.val.length := by
              have hlen := congrArg List.length hdrop_split2
              rw [h6_bytes2] at hlen
              simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at hlen
              omega
            have hstep12 := usize_wrapping_add_eq (Std.Usize.wrapping_add cursor 6#usize) 6#usize
              (n := 6) rfl (by omega)
            have hdrop12 : bytes.val.drop
                (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize).val =
                bytesOfChars tail3 := by
              rw [hstep12]
              have h := list_drop_add_of_drop_append hdrop_split2
              rw [h6_bytes2] at h; simpa using h
            exact Or.inr ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, va₁, vb₁, vc₁, vd₁, va₂, vb₂, vc₂, vd₂,
              tail3, rfl, ha₁, hb₁, hc₁, hd₁, ha₂, hb₂, hc₂, hd₂,
              by omega, by omega, by rw [hstep12, hstep6], hdrop12, hok_fin⟩
          · simp only [decide_eq_false hlo2, Bool.false_eq_true, ↓reduceIte] at hok2
            obtain ⟨e0, he0⟩ := error_from_toStr_ok "unpaired JSON surrogate" (by simp [U32.max, U32.numBits]; decide)
            rw [he0, Std.bind_ok] at hok2
            have h1 := Result.ok_injective hok2; subst h1
            have h2 := Result.ok_injective hs_eq; subst h2
            exact absurd (Result.ok_injective hok_fin) (by simp)
      · simp only [decide_eq_false hhi1, Bool.false_eq_true, ↓reduceIte] at hok1
        have h1 := Result.ok_injective hok1; subst h1
        have h2 := Result.ok_injective hs_eq; subst h2
        exact Or.inl ⟨a₁, b₁, c₁, d₁, va₁, vb₁, vc₁, vd₁, tail2, rfl, ha₁, hb₁, hc₁, hd₁,
          by omega, hstep6, hdrop6, hok_fin⟩

/-- Soundness of `Kernel.json.string_loop`: whenever it returns `.ok (.Ok (s_u32, e_u32, esc),
cursor')` on UTF-8 input `bytes`, the scanned prefix satisfies `JsonStringBodyRel` and the
returned cursor lands right after the closing quote, preserving the exact trailing suffix. -/
theorem json_string_loop_sound (bytes : Slice Std.U8) (start : Std.Usize)
    (hlocal : bytes.val.length ≤ U32.max) :
    ∀ (after : List Char) (accEsc : Bool) (cursor : Std.Usize)
      (s_u32 e_u32 : Std.U32) (esc : Bool) (cursor' : Std.Usize),
      start.val ≤ cursor.val →
      bytes.val.drop cursor.val = bytesOfChars after →
      Kernel.json.string_loop bytes cursor start accEsc =
        .ok (.Ok (s_u32, e_u32, esc), cursor') →
      ∃ (raw out rest : List Char) (escBody : Bool),
        after = raw ++ '"' :: rest ∧
        JsonStringBodyRel raw out escBody ∧
        esc = (accEsc || escBody) ∧
        s_u32.val = start.val ∧
        e_u32.val = cursor.val + (bytesOfChars raw).length ∧
        cursor'.val = cursor.val + (bytesOfChars raw).length + 1 ∧
        bytes.val.drop cursor'.val = bytesOfChars rest := by
  have hmax := bytes.property
  intro after
  induction hlen : after.length using Nat.strongRecOn generalizing after with
  | ind n ih =>
    intro accEsc cursor s_u32 e_u32 esc cursor' hle hdrop hok
    cases after with
    | nil =>
      have hge : bytes.val.length ≤ cursor.val := by
        have := congrArg List.length hdrop; simp at this; omega
      have hget : bytes.val[cursor.val]? = none := List.getElem?_eq_none hge
      rw [Kernel.json.string_loop.eq_def] at hok
      simp only [slice_get_usize_eq, hget, Std.bind_ok] at hok
      obtain ⟨e0, he0⟩ := error_from_toStr_ok "unterminated JSON string" (by simp [U32.max, U32.numBits]; decide)
      rw [he0, Std.bind_ok] at hok
      exact absurd (Result.ok_injective hok) (by simp)
    | cons c tail =>
      by_cases hq : c = '"'
      · subst hq
        have hdrop' : bytes.val.drop cursor.val = 34#u8 :: bytesOfChars tail := by
          simpa [bytesOfChars_cons_cb, charBytes_quote] using hdrop
        obtain ⟨s0, e0, c0, hs0, he0, hc0, hsuf0, hstep0⟩ :=
          json_string_loop_step_quote bytes start cursor accEsc (bytesOfChars tail) hlocal hle hdrop'
        rw [hstep0] at hok
        have hinj := Result.ok_injective hok
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hinj
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hinj
        exact ⟨[], [], tail, false, rfl, .nil, by simp, hs0, by simpa using he0,
          by simpa using hc0, hsuf0⟩
      · by_cases hbs : c = '\\'
        · subst hbs
          have hdrop' : bytes.val.drop cursor.val = 92#u8 :: bytesOfChars tail := by
            simpa [bytesOfChars_cons_cb, charBytes_backslash] using hdrop
          have hget0 := list_getElem?_of_drop_cons hdrop'
          have hlen1 : cursor.val + 1 ≤ bytes.val.length := by
            have := congrArg List.length hdrop'; simp at this; omega
          have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
          have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val = bytesOfChars tail := by
            rw [hstep1]; exact list_drop_succ_of_drop_cons hdrop'
          cases tail with
          | nil =>
            have hge1 : bytes.val.length ≤ (Std.Usize.wrapping_add cursor 1#usize).val := by
              have hlen := congrArg List.length hdrop1
              simp only [List.length_drop, bytesOfChars_nil, List.length_nil] at hlen
              omega
            have hget1 : bytes.val[(Std.Usize.wrapping_add cursor 1#usize).val]? = none :=
              List.getElem?_eq_none hge1
            rw [Kernel.json.string_loop.eq_def] at hok
            simp only [slice_get_usize_eq, hget0, hget1, u8_lit_92, Std.bind_ok, lift] at hok
            obtain ⟨e0, he0⟩ := error_from_toStr_ok "invalid JSON escape" (by simp [U32.max, U32.numBits]; decide)
            rw [he0] at hok
            simp only [Std.bind_ok] at hok
            exact absurd (Result.ok_injective hok) (by simp)
          | cons e tail1 =>
            by_cases hsimp : (simpleEscapeChar? e).isSome
            · obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp hsimp
              have he_ascii := simpleEscape_ascii hch
              have he_b := charBytes_ascii he_ascii
              have hdrop_s : bytes.val.drop cursor.val =
                  92#u8 :: U8.ofNatCore e.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) ::
                    bytesOfChars tail1 := by
                simpa [bytesOfChars_cons_cb, charBytes_backslash, he_b] using hdrop
              obtain ⟨hstep2, hdrop2, hloop⟩ :=
                json_string_loop_step_simple bytes start cursor accEsc hch _ hdrop_s
              rw [hloop] at hok
              obtain ⟨raw, out, rest, escBody, rfl, hrel, rfl, hs, he, hca, hsuf⟩ :=
                ih tail1.length (by simp [← hlen]) tail1 rfl true
                  (Std.Usize.wrapping_add cursor 2#usize) s_u32 e_u32 esc cursor' (by omega) hdrop2 hok
              have hraw_len : (bytesOfChars ('\\' :: e :: raw)).length = 2 + (bytesOfChars raw).length := by
                simp only [bytesOfChars_cons_cb, charBytes_backslash, he_b, List.cons_append,
                  List.nil_append, List.length_cons]
                omega
              exact ⟨'\\' :: e :: raw, ch :: out, rest, true, rfl, .simple hch hrel,
                by simp, hs, by rw [he, hstep2, hraw_len]; omega,
                by rw [hca, hstep2, hraw_len]; omega, hsuf⟩
            · by_cases hu : e = 'u'
              · subst hu
                rcases json_string_loop_sound_u bytes start cursor accEsc tail1 hdrop hok with
                  ⟨a, b, c, d, va, vb, vc, vd, tail2, rfl, ha, hb, hc, hd, hns, hstep6, hdrop6, hok'⟩ |
                  ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, va₁, vb₁, vc₁, vd₁, va₂, vb₂, vc₂, vd₂,
                   tail3, rfl, ha₁, hb₁, hc₁, hd₁, ha₂, hb₂, hc₂, hd₂, hhi, hlo, hstep12, hdrop12, hok'⟩
                · obtain ⟨raw, out, rest, escBody, rfl, hrel, rfl, hs, he, hca, hsuf⟩ :=
                    ih tail2.length (by simp [← hlen]; omega) tail2 rfl true
                      (Std.Usize.wrapping_add cursor 6#usize) s_u32 e_u32 esc cursor'
                      (by omega) hdrop6 hok'
                  have hraw_len : (bytesOfChars ('\\' :: 'u' :: a :: b :: c :: d :: raw)).length =
                      6 + (bytesOfChars raw).length := by
                    simp only [bytesOfChars_cons_cb, charBytes_backslash, charBytes_u,
                      charBytes_ascii (hexValue_ascii ha), charBytes_ascii (hexValue_ascii hb),
                      charBytes_ascii (hexValue_ascii hc), charBytes_ascii (hexValue_ascii hd),
                      List.cons_append, List.nil_append, List.length_cons]
                    omega
                  exact ⟨'\\' :: 'u' :: a :: b :: c :: d :: raw,
                    Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd) :: out,
                    rest, true, rfl, .bmp ha hb hc hd hns hrel,
                    by simp, hs, by rw [he, hstep6, hraw_len]; omega,
                    by rw [hca, hstep6, hraw_len]; omega, hsuf⟩
                · obtain ⟨raw, out, rest, escBody, rfl, hrel, rfl, hs, he, hca, hsuf⟩ :=
                    ih tail3.length (by simp [← hlen]; omega) tail3 rfl true
                      (Std.Usize.wrapping_add (Std.Usize.wrapping_add cursor 6#usize) 6#usize)
                      s_u32 e_u32 esc cursor' (by omega) hdrop12 hok'
                  have hraw_len : (bytesOfChars ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ ::
                      '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: raw)).length =
                      12 + (bytesOfChars raw).length := by
                    simp only [bytesOfChars_cons_cb, charBytes_backslash, charBytes_u,
                      charBytes_ascii (hexValue_ascii ha₁), charBytes_ascii (hexValue_ascii hb₁),
                      charBytes_ascii (hexValue_ascii hc₁), charBytes_ascii (hexValue_ascii hd₁),
                      charBytes_ascii (hexValue_ascii ha₂), charBytes_ascii (hexValue_ascii hb₂),
                      charBytes_ascii (hexValue_ascii hc₂), charBytes_ascii (hexValue_ascii hd₂),
                      List.cons_append, List.nil_append, List.length_cons]
                    omega
                  exact ⟨'\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ ::
                    '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: raw,
                    Char.ofNat (0x10000 +
                      ((((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) - 0xD800) * 0x400 +
                      ((((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) - 0xDC00)) :: out,
                    rest, true, rfl, .surrogate ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo hrel,
                    by simp, hs, by rw [he, hstep12, hraw_len]; omega,
                    by rw [hca, hstep12, hraw_len]; omega, hsuf⟩
              · exact absurd (json_string_loop_rejects_bad_esc bytes start cursor accEsc
                  e tail1 hsimp hu hdrop hok) id
        · by_cases hctrl : c.toNat < 0x20
          · have hc_b := charBytes_ascii (by omega : c.toNat < 0x80)
            have hdrop' : bytes.val.drop cursor.val =
                U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) :: bytesOfChars tail := by
              simpa [bytesOfChars_cons_cb, hc_b] using hdrop
            have hget := list_getElem?_of_drop_cons hdrop'
            have hne34 : U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) ≠ 34#u8 := by
              intro h; have := congrArg UScalar.val h; simp at this; omega
            have hne92 : U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) ≠ 92#u8 := by
              intro h; have := congrArg UScalar.val h; simp at this; omega
            have hlt32 : U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) < 32#u8 := by
              change c.toNat < 32; exact hctrl
            generalize U8.ofNatCore c.toNat (by simp [UScalarTy.U8_numBits_eq]; omega) = b0
              at hget hne34 hne92 hlt32
            rw [Kernel.json.string_loop.eq_def] at hok
            simp only [slice_get_usize_eq, hget, Std.bind_ok, lift] at hok
            split at hok
            · exfalso; exact hne34 rfl
            · exfalso; exact hne92 rfl
            · rw [ite_eq_left hlt32] at hok
              obtain ⟨e0, he0⟩ := error_from_toStr_ok "control character in JSON string" (by simp [U32.max, U32.numBits]; decide)
              rw [he0] at hok
              simp only [Std.bind_ok] at hok
              exact absurd (Result.ok_injective hok) (by simp)
          · have hp : PlainChar c := ⟨by omega, hq, hbs⟩
            have hdrop' : bytes.val.drop cursor.val = bytesOfChars [c] ++ bytesOfChars tail := by
              rw [bytesOfChars_cons] at hdrop; exact hdrop
            obtain ⟨cursor1, hc1, hskip⟩ := json_string_loop_skip_plain_bytes bytes start accEsc
              (bytesOfChars [c]) (bytesOfChars tail) cursor hdrop' (plainByte_of_plainChar hp)
            rw [hskip] at hok
            have hdrop1 : bytes.val.drop cursor1.val = bytesOfChars tail := by
              rw [hc1]; exact list_drop_add_of_drop_append hdrop'
            obtain ⟨raw, out, rest, escBody, rfl, hrel, rfl, hs, he, hca, hsuf⟩ :=
              ih tail.length (by simp [← hlen]) tail rfl accEsc cursor1
                s_u32 e_u32 esc cursor' (by omega) hdrop1 hok
            have hlen_c : (bytesOfChars (c :: raw)).length =
                (bytesOfChars [c]).length + (bytesOfChars raw).length := by
              rw [bytesOfChars_cons, List.length_append]
            refine ⟨c :: raw, c :: out, rest, escBody, rfl, .plain hp hrel, rfl, hs,
              by omega, by omega, hsuf⟩

/-- Soundness of `Kernel.json.string`: whenever it returns `.ok (.Ok (s_u32, e_u32, esc),
cursor')` on UTF-8 input starting at an opening `"`, the input matches `Leap.Export.string` with
the exact same remaining suffix. -/
theorem json_string_sound (bytes : Slice Std.U8) (cursor : Std.Usize)
    (hlocal : bytes.val.length ≤ U32.max)
    (after : List Char)
    (hdrop : bytes.val.drop cursor.val = bytesOfChars ('"' :: after))
    {s_u32 e_u32 : Std.U32} {esc : Bool} {cursor' : Std.Usize}
    (hok : Kernel.json.string bytes cursor = .ok (.Ok (s_u32, e_u32, esc), cursor')) :
    ∃ (raw out rest : List Char),
      after = raw ++ '"' :: rest ∧
      JsonStringBodyRel raw out esc ∧
      Leap.Export.string.run ('"' :: after) = some (String.ofList out, rest) ∧
      s_u32.val = cursor.val + 1 ∧
      e_u32.val = cursor.val + 1 + (bytesOfChars raw).length ∧
      cursor'.val = cursor.val + 1 + (bytesOfChars raw).length + 1 ∧
      (bytes.val.take e_u32.val).drop s_u32.val = bytesOfChars raw ∧
      bytes.val.drop cursor'.val = bytesOfChars rest := by
  have hdrop' : bytes.val.drop cursor.val = 34#u8 :: bytesOfChars after := by
    simpa [bytesOfChars_cons_cb, charBytes_quote] using hdrop
  have hlen1 : cursor.val + 1 ≤ bytes.val.length := by
    have := congrArg List.length hdrop'; simp at this; omega
  have hmax := bytes.property
  have hstep1 := usize_wrapping_add_eq cursor 1#usize (n := 1) rfl (by omega)
  have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add cursor 1#usize).val = bytesOfChars after := by
    rw [hstep1]; exact list_drop_succ_of_drop_cons hdrop'
  unfold Kernel.json.string at hok
  simp only [lift, Std.bind_ok] at hok
  obtain ⟨raw, out, rest, escBody, rfl, hrel, hesc_eq, hs, he, hca, hsuf⟩ :=
    json_string_loop_sound bytes (Std.Usize.wrapping_add cursor 1#usize) hlocal
      after false (Std.Usize.wrapping_add cursor 1#usize) s_u32 e_u32 esc cursor'
      (Nat.le_refl _) hdrop1 hok
  simp only [Bool.false_or] at hesc_eq
  subst hesc_eq
  have hexp := (jsonStringBodyRel_iff_export_string ('"' :: raw ++ '"' :: rest)
    (String.ofList out) rest).mpr ⟨raw, out, esc, rfl, rfl, hrel⟩
  have hslice : (bytes.val.take e_u32.val).drop s_u32.val = bytesOfChars raw := by
    rw [List.drop_take, hs, he, hstep1]
    have hsub : cursor.val + 1 + (bytesOfChars raw).length - (cursor.val + 1) =
        (bytesOfChars raw).length := by omega
    rw [hsub, ← hstep1, hdrop1, bytesOfChars_append, List.take_left]
  exact ⟨raw, out, rest, rfl, hrel, hexp, by rw [hs, hstep1], by rw [he, hstep1],
    by rw [hca, hstep1], hslice, hsuf⟩

/-! ### Extracted `Kernel.json.decode_loop`, `Kernel.json.decode`, and `Kernel.json.Value.as_str` -/

/-- Read the Lean `String` denoted by a `Cow Str String`. -/
def cowToString : Kernel.alloc.borrow.Cow Str String → Result String
  | .Borrowed s => StdModel.stringOfStr s
  | .Owned s => .ok s

private theorem json_decode_loop_skip_plain_bytes (raw : Str) (bytes : Slice Std.U8)
    (hbytes : bytes = raw) (out : String) (run : Std.Usize) :
    ∀ (bs tail : List Std.U8) («at» : Std.Usize),
      bytes.val.drop «at».val = bs ++ tail →
      (∀ b ∈ bs, b ≠ 92#u8) →
      ∃ at' : Std.Usize, at'.val = «at».val + bs.length ∧
        Kernel.json.decode_loop raw bytes out run «at» =
          Kernel.json.decode_loop raw bytes out run at'
  | [], tail, «at», _, _ => ⟨«at», by simp, rfl⟩
  | b :: bs, tail, «at», hdrop, hall => by
    have hne : b ≠ 92#u8 := hall b (by simp)
    have hlt_len : «at».val < bytes.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hget : bytes.val[«at».val]? = some b := list_getElem?_of_drop_cons (by simpa using hdrop)
    have hmax := bytes.property
    have hstep := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
    have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add «at» 1#usize).val = bs ++ tail := by
      rw [hstep]; exact list_drop_succ_of_drop_cons (by simpa using hdrop)
    obtain ⟨at', hat', heq⟩ := json_decode_loop_skip_plain_bytes raw bytes hbytes out run bs tail
      (Std.Usize.wrapping_add «at» 1#usize) hdrop1 (fun x hx => hall x (by simp [hx]))
    refine ⟨at', by rw [hat', hstep]; simp; omega, ?_⟩
    rw [Kernel.json.decode_loop.eq_def]
    have hlt_u : «at» < Slice.len bytes := hlt_len
    have hidx : Slice.index_usize bytes «at» = .ok b := by
      rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget]
    have hne_b : (b != 92#u8) = true := by simp [hne]
    simp only [hlt_u, ↓reduceIte, hidx, Std.bind_ok, hne_b, lift]
    exact heq

private theorem str_index_range_bytesOfChars (raw : Str)
    (doneChars runChars remChars : List Char)
    (hraw : raw.val = bytesOfChars (doneChars ++ runChars ++ remChars))
    (run «at» : Std.Usize)
    (hrun : run.val = (bytesOfChars doneChars).length)
    (hat : «at».val = (bytesOfChars (doneChars ++ runChars)).length) :
    ∃ sub : Str, sub.val = bytesOfChars runChars ∧
      Str.Insts.CoreOpsIndexIndex.index
        Kernel.core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr raw
        { start := run, «end» := «at» } = .ok sub := by
  have h1 : raw.val = bytesOfChars (doneChars ++ (runChars ++ remChars)) := by
    simpa [List.append_assoc] using hraw
  have hcb1 := charBoundary_bytesOfChars_append raw doneChars (runChars ++ remChars) h1
  have hcb2 := charBoundary_bytesOfChars_append raw (doneChars ++ runChars) remChars hraw
  have hle1 : (bytesOfChars doneChars).length ≤ (bytesOfChars (doneChars ++ runChars)).length := by
    rw [bytesOfChars_append, List.length_append]; omega
  have hle2 : (bytesOfChars (doneChars ++ runChars)).length ≤ raw.val.length := by
    rw [hraw, bytesOfChars_append (doneChars ++ runChars) remChars, List.length_append]; omega
  have hslice : (raw.val.take «at».val).drop run.val = bytesOfChars runChars := by
    rw [hraw, hat, hrun, bytesOfChars_append (doneChars ++ runChars) remChars,
      List.take_left, bytesOfChars_append doneChars runChars, List.drop_left]
  refine ⟨Slice.from ((raw.val.take «at».val).drop run.val)
      (by have := raw.property; simp; omega), by rw [Slice.from_val]; exact hslice, ?_⟩
  simp [Str.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet, hrun, hat, hle1, hle2, hcb1, hcb2]

private theorem str_index_rangeFrom_bytesOfChars (raw : Str)
    (doneChars runChars : List Char)
    (hraw : raw.val = bytesOfChars (doneChars ++ runChars))
    (run : Std.Usize) (hrun : run.val = (bytesOfChars doneChars).length) :
    ∃ sub : Str, sub.val = bytesOfChars runChars ∧
      Str.Insts.CoreOpsIndexIndex.index
        Kernel.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr raw
        { start := run } = .ok sub := by
  have hcb1 := charBoundary_bytesOfChars_append raw doneChars runChars hraw
  have hcb2 : StdModel.charBoundary raw raw.val.length = true := by
    simp [StdModel.charBoundary]
  have hle : (bytesOfChars doneChars).length ≤ raw.val.length := by
    rw [hraw, bytesOfChars_append, List.length_append]; omega
  have hslice : (raw.val.take raw.val.length).drop run.val = bytesOfChars runChars := by
    rw [List.take_length, hraw, hrun, bytesOfChars_append, List.drop_left]
  refine ⟨Slice.from ((raw.val.take raw.val.length).drop run.val)
      (by have := raw.property; simp; omega), by rw [Slice.from_val]; exact hslice, ?_⟩
  simp [Str.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet, Slice.len, hrun, hle, hcb1, hcb2]

private theorem string_append_ofList (s : String) (cs₁ cs₂ : List Char) :
    s ++ String.ofList cs₁ ++ String.ofList cs₂ = s ++ String.ofList (cs₁ ++ cs₂) := by
  rw [String.append_assoc]
  congr 1
  apply String.ext
  simp

private theorem string_push_eq_append (s : String) (c : Char) :
    s.push c = s ++ String.ofList [c] := by
  apply String.ext
  simp [String.toList_push]

private theorem u32_wrapping_sub_val (x y : Std.U32) (hle : y.val ≤ x.val) :
    (Std.U32.wrapping_sub x y).val = x.val - y.val := by
  have hxb : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub]
  change (2 ^ 32 - y.val + x.val) % 2 ^ 32 = x.val - y.val
  have : 2 ^ 32 - y.val + x.val = (x.val - y.val) + 2 ^ 32 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u32_wrapping_add_val (x y : Std.U32) (hlt : x.val + y.val < 2 ^ 32) :
    (Std.U32.wrapping_add x y).val = x.val + y.val := by
  change (x.bv + y.bv).toNat = x.val + y.val
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hlt

private theorem surrogate_codepoint_u32_val (u₁ u₂ : Std.U32)
    (hhi : 0xD800 ≤ u₁.val ∧ u₁.val < 0xDC00)
    (hlo : 0xDC00 ≤ u₂.val ∧ u₂.val < 0xE000) :
    (Std.U32.wrapping_add
      (Std.U32.wrapping_add 65536#u32
        (Std.UScalar.wrapping_shl_IScalar (Std.U32.wrapping_sub u₁ 55296#u32) 10#i32))
      (Std.U32.wrapping_sub u₂ 56320#u32)).val =
    0x10000 + (u₁.val - 0xD800) * 0x400 + (u₂.val - 0xDC00) := by
  have h55296 : (55296#u32).val = 55296 := rfl
  have h56320 : (56320#u32).val = 56320 := rfl
  have h65536 : (65536#u32).val = 65536 := rfl
  have hi4 : (Std.U32.wrapping_sub u₁ 55296#u32).val = u₁.val - 55296 :=
    u32_wrapping_sub_val u₁ 55296#u32 (by omega)
  have hi5 : (Std.UScalar.wrapping_shl_IScalar (Std.U32.wrapping_sub u₁ 55296#u32) 10#i32).val =
      (u₁.val - 55296) * 1024 := by
    change ((Std.U32.wrapping_sub u₁ 55296#u32).bv.shiftLeft ((10#i32).bv.toNat % 32)).toNat = _
    have h10 : (10#i32).bv.toNat % 32 = 10 := by decide
    rw [h10, BitVec.shiftLeft, BitVec.toNat_ofNat]
    change ((Std.U32.wrapping_sub u₁ 55296#u32).val <<< 10) % 2 ^ 32 = _
    rw [hi4, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hi6 : (Std.U32.wrapping_add 65536#u32
      (Std.UScalar.wrapping_shl_IScalar (Std.U32.wrapping_sub u₁ 55296#u32) 10#i32)).val =
      65536 + (u₁.val - 55296) * 1024 := by
    rw [u32_wrapping_add_val _ _ (by rw [h65536, hi5]; omega), h65536, hi5]
  have hi7 : (Std.U32.wrapping_sub u₂ 56320#u32).val = u₂.val - 56320 :=
    u32_wrapping_sub_val u₂ 56320#u32 (by omega)
  rw [u32_wrapping_add_val _ _ (by rw [hi6, hi7]; omega), hi6, hi7]

private theorem json_decode_loop_step_simple (raw : Str) (bytes : Slice Std.U8)
    (hbytes : bytes = raw) (doneChars runChars rem0 : List Char) (out : String)
    (run «at» : Std.Usize) {e ch : Char} (he_esc : simpleEscapeChar? e = some ch)
    (hraw : raw.val = bytesOfChars (doneChars ++ runChars ++ ('\\' :: e :: rem0)))
    (hrun : run.val = (bytesOfChars doneChars).length)
    (hat : «at».val = (bytesOfChars (doneChars ++ runChars)).length) :
    (Std.Usize.wrapping_add «at» 2#usize).val =
      (bytesOfChars (doneChars ++ runChars ++ ['\\', e])).length ∧
    Kernel.json.decode_loop raw bytes out run «at» =
      Kernel.json.decode_loop raw bytes ((out ++ String.ofList runChars).push ch)
        (Std.Usize.wrapping_add «at» 2#usize) (Std.Usize.wrapping_add «at» 2#usize) := by
  have hmax := bytes.property
  have he_ascii := simpleEscape_ascii he_esc
  have he_b := charBytes_ascii he_ascii
  set eb := U8.ofNatCore e.toNat (by simp [UScalarTy.U8_numBits_eq]; omega)
  have hdrop : bytes.val.drop «at».val = 92#u8 :: eb :: bytesOfChars rem0 := by
    rw [hbytes, hraw, hat, bytesOfChars_append (doneChars ++ runChars), List.drop_left]
    simp [bytesOfChars_cons_cb, charBytes_backslash, he_b]
  have hlen2 : «at».val + 2 ≤ bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt_u : «at» < Slice.len bytes := by change «at».val < bytes.val.length; omega
  have hget0 := list_getElem?_of_drop_cons hdrop
  have hstep1 := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
  have hstep2 := usize_wrapping_add_eq «at» 2#usize (n := 2) rfl (by omega)
  have hget1 : bytes.val[(Std.Usize.wrapping_add «at» 1#usize).val]? = some eb := by
    rw [hstep1]; exact list_getElem?_of_drop_cons (list_drop_succ_of_drop_cons hdrop)
  obtain ⟨sub, hsub, hstr_idx⟩ := str_index_range_bytesOfChars raw doneChars runChars
    ('\\' :: e :: rem0) hraw run «at» hrun hat
  have hstr_ok := stringOfStr_bytesOfChars sub runChars hsub
  have hlen_next : (Std.Usize.wrapping_add «at» 2#usize).val =
      (bytesOfChars (doneChars ++ runChars ++ ['\\', e])).length := by
    rw [hstep2, hat, bytesOfChars_append (doneChars ++ runChars), List.length_append]
    simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, he_b,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  refine ⟨hlen_next, ?_⟩
  have he_cases : (eb = 98#u8 ∧ ch = Char.ofNat 8) ∨ (eb = 102#u8 ∧ ch = Char.ofNat 12) ∨
      (eb = 110#u8 ∧ ch = '\n') ∨ (eb = 114#u8 ∧ ch = '\r') ∨ (eb = 116#u8 ∧ ch = '\t') ∨
      ((eb = 34#u8 ∨ eb = 92#u8 ∨ eb = 47#u8) ∧ Char.ofNat eb.val = ch) :=
    simpleEscape_decode_cases he_esc _
  rw [Kernel.json.decode_loop.eq_def]
  have hidx0 : Slice.index_usize bytes «at» = .ok 92#u8 := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget0]
  have hidx1 : Slice.index_usize bytes (Std.Usize.wrapping_add «at» 1#usize) = .ok eb := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget1]
  simp only [hlt_u, ↓reduceIte, hidx0, bne_self_eq_false, Bool.false_eq_true, Std.bind_ok,
    hstr_idx, alloc.string.String.push_str, hstr_ok, lift, hidx1]
  rcases he_cases with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, hch⟩
  · rw [h, u8_lit_98]; simp only [alloc.string.String.push, Std.bind_ok, uncurry]
  · rw [h, u8_lit_102]; simp only [alloc.string.String.push, Std.bind_ok, uncurry]
  · rw [h, u8_lit_110]; simp only [alloc.string.String.push, Std.bind_ok, uncurry]
  · rw [h, u8_lit_114]; simp only [alloc.string.String.push, Std.bind_ok, uncurry]
  · rw [h, u8_lit_116]; simp only [alloc.string.String.push, Std.bind_ok, uncurry]
  · rcases h with h | h | h
    · rw [h] at hch ⊢; rw [u8_lit_34]
      simp only [Char.Insts.CoreConvertFromU8.from, Std.bind_ok, alloc.string.String.push, uncurry]
      have hch' : Char.ofNat (34#8#uscalar : Std.U8).val = ch := hch
      rw [hch']
      split <;> first | contradiction | simp only [Std.bind_ok]
    · rw [h] at hch ⊢; rw [u8_lit_92]
      simp only [Char.Insts.CoreConvertFromU8.from, Std.bind_ok, alloc.string.String.push, uncurry]
      have hch' : Char.ofNat (92#8#uscalar : Std.U8).val = ch := hch
      rw [hch']
      split <;> first | contradiction | simp only [Std.bind_ok]
    · rw [h] at hch ⊢; rw [u8_lit_47]
      simp only [Char.Insts.CoreConvertFromU8.from, Std.bind_ok, alloc.string.String.push, uncurry]
      have hch' : Char.ofNat (47#8#uscalar : Std.U8).val = ch := hch
      rw [hch']
      split <;> first | contradiction | simp only [Std.bind_ok]

private theorem json_decode_loop_step_bmp (raw : Str) (bytes : Slice Std.U8)
    (hbytes : bytes = raw) (doneChars runChars rem0 : List Char) (out : String)
    (run «at» : Std.Usize) {a b c d : Char} {va vb vc vd : Nat}
    (ha : Leap.Export.hexValue a = some va) (hb : Leap.Export.hexValue b = some vb)
    (hc : Leap.Export.hexValue c = some vc) (hd : Leap.Export.hexValue d = some vd)
    (hns : ¬ (0xD800 ≤ (((va * 16 + vb) * 16 + vc) * 16 + vd) ∧
              (((va * 16 + vb) * 16 + vc) * 16 + vd) ≤ 0xDFFF))
    (hraw : raw.val = bytesOfChars (doneChars ++ runChars ++ ('\\' :: 'u' :: a :: b :: c :: d :: rem0)))
    (hrun : run.val = (bytesOfChars doneChars).length)
    (hat : «at».val = (bytesOfChars (doneChars ++ runChars)).length) :
    let at_next := Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 4#usize) 2#usize
    at_next.val = (bytesOfChars (doneChars ++ runChars ++ ['\\', 'u', a, b, c, d])).length ∧
    Kernel.json.decode_loop raw bytes out run «at» =
      Kernel.json.decode_loop raw bytes
        ((out ++ String.ofList runChars).push
          (Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd)))
        at_next at_next := by
  have hmax := bytes.property
  have hba := charBytes_ascii (hexValue_ascii ha)
  have hbb := charBytes_ascii (hexValue_ascii hb)
  have hbc := charBytes_ascii (hexValue_ascii hc)
  have hbd := charBytes_ascii (hexValue_ascii hd)
  set ba := U8.ofNatCore a.toNat (by have := hexValue_ascii ha; simp [UScalarTy.U8_numBits_eq]; omega)
  set bb := U8.ofNatCore b.toNat (by have := hexValue_ascii hb; simp [UScalarTy.U8_numBits_eq]; omega)
  set bc := U8.ofNatCore c.toNat (by have := hexValue_ascii hc; simp [UScalarTy.U8_numBits_eq]; omega)
  set bd := U8.ofNatCore d.toNat (by have := hexValue_ascii hd; simp [UScalarTy.U8_numBits_eq]; omega)
  have hdrop : bytes.val.drop «at».val = 92#u8 :: 117#u8 :: ba :: bb :: bc :: bd :: bytesOfChars rem0 := by
    rw [hbytes, hraw, hat, bytesOfChars_append (doneChars ++ runChars), List.drop_left]
    simp [bytesOfChars_cons_cb, charBytes_backslash, charBytes_u, hba, hbb, hbc, hbd]
  have hlen6 : «at».val + 6 ≤ bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt_u : «at» < Slice.len bytes := by change «at».val < bytes.val.length; omega
  have hget0 := list_getElem?_of_drop_cons hdrop
  have hstep1 := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
  have hstep4 := usize_wrapping_add_eq «at» 4#usize (n := 4) rfl (by omega)
  have hstep6 := usize_wrapping_add_eq (Std.Usize.wrapping_add «at» 4#usize) 2#usize (n := 2) rfl (by omega)
  have hget1 : bytes.val[(Std.Usize.wrapping_add «at» 1#usize).val]? = some 117#u8 := by
    rw [hstep1]; exact list_getElem?_of_drop_cons (list_drop_succ_of_drop_cons hdrop)
  obtain ⟨sub, hsub, hstr_idx⟩ := str_index_range_bytesOfChars raw doneChars runChars
    ('\\' :: 'u' :: a :: b :: c :: d :: rem0) hraw run «at» hrun hat
  have hstr_ok := stringOfStr_bytesOfChars sub runChars hsub
  have heval := json_unicode_escape_at_prefix bytes «at» ba bb bc bd _ hdrop
  rw [hexByteVal?_eq_hexValue_ascii (hexValue_ascii ha),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hb),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hc),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hd), ha, hb, hc, hd] at heval
  obtain ⟨u, hu, hesc_ok⟩ := heval
  have hva := hexValue_lt ha; have hvb := hexValue_lt hb
  have hvc := hexValue_lt hc; have hvd := hexValue_lt hd
  have hfrom_u32 : core.char.methods.Char.from_u32 u = .ok (some (Char.ofNat u.val)) := by
    unfold core.char.methods.Char.from_u32
    rw [ite_eq_left (by omega)]
  have hlen_next : (Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 4#usize) 2#usize).val =
      (bytesOfChars (doneChars ++ runChars ++ ['\\', 'u', a, b, c, d])).length := by
    rw [hstep6, hstep4, hat, bytesOfChars_append (doneChars ++ runChars), List.length_append]
    simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
      hba, hbb, hbc, hbd, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  refine ⟨hlen_next, ?_⟩
  rw [Kernel.json.decode_loop.eq_def]
  have hidx0 : Slice.index_usize bytes «at» = .ok 92#u8 := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget0]
  have hidx1 : Slice.index_usize bytes (Std.Usize.wrapping_add «at» 1#usize) = .ok 117#u8 := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget1]
  have hv1 : (55296#u32).val = 55296 := rfl
  have hv2 : (56320#u32).val = 56320 := rfl
  have hnot_hi : ¬ ((55296#u32).val ≤ u.val ∧ u.val < (56320#u32).val) := by omega
  simp only [hlt_u, ↓reduceIte, hidx0, bne_self_eq_false, Bool.false_eq_true, Std.bind_ok,
    hstr_idx, alloc.string.String.push_str, hstr_ok, lift, hidx1, u8_lit_117, hesc_ok,
    range_contains_u32, decide_eq_false hnot_hi, uncurry, hfrom_u32,
    core.option.Option.expect, Result.ofOption, alloc.string.String.push]
  rw [hu]

private theorem json_decode_loop_step_surrogate (raw : Str) (bytes : Slice Std.U8)
    (hbytes : bytes = raw) (doneChars runChars rem0 : List Char) (out : String)
    (run «at» : Std.Usize)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Char} {va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ : Nat}
    (ha₁ : Leap.Export.hexValue a₁ = some va₁) (hb₁ : Leap.Export.hexValue b₁ = some vb₁)
    (hc₁ : Leap.Export.hexValue c₁ = some vc₁) (hd₁ : Leap.Export.hexValue d₁ = some vd₁)
    (ha₂ : Leap.Export.hexValue a₂ = some va₂) (hb₂ : Leap.Export.hexValue b₂ = some vb₂)
    (hc₂ : Leap.Export.hexValue c₂ = some vc₂) (hd₂ : Leap.Export.hexValue d₂ = some vd₂)
    (hhi : 0xD800 ≤ (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ∧
           (((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) ≤ 0xDBFF)
    (hlo : 0xDC00 ≤ (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ∧
           (((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) ≤ 0xDFFF)
    (hraw : raw.val = bytesOfChars (doneChars ++ runChars ++
      ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ :: '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: rem0)))
    (hrun : run.val = (bytesOfChars doneChars).length)
    (hat : «at».val = (bytesOfChars (doneChars ++ runChars)).length) :
    let at_next := Std.Usize.wrapping_add
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 6#usize) 4#usize) 2#usize
    at_next.val = (bytesOfChars (doneChars ++ runChars ++
      ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂])).length ∧
    Kernel.json.decode_loop raw bytes out run «at» =
      Kernel.json.decode_loop raw bytes
        ((out ++ String.ofList runChars).push
          (Char.ofNat (0x10000 +
            ((((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) - 0xD800) * 0x400 +
            ((((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) - 0xDC00))))
        at_next at_next := by
  have hmax := bytes.property
  have hba₁ := charBytes_ascii (hexValue_ascii ha₁)
  have hbb₁ := charBytes_ascii (hexValue_ascii hb₁)
  have hbc₁ := charBytes_ascii (hexValue_ascii hc₁)
  have hbd₁ := charBytes_ascii (hexValue_ascii hd₁)
  have hba₂ := charBytes_ascii (hexValue_ascii ha₂)
  have hbb₂ := charBytes_ascii (hexValue_ascii hb₂)
  have hbc₂ := charBytes_ascii (hexValue_ascii hc₂)
  have hbd₂ := charBytes_ascii (hexValue_ascii hd₂)
  set ba₁ := U8.ofNatCore a₁.toNat (by have := hexValue_ascii ha₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set bb₁ := U8.ofNatCore b₁.toNat (by have := hexValue_ascii hb₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set bc₁ := U8.ofNatCore c₁.toNat (by have := hexValue_ascii hc₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set bd₁ := U8.ofNatCore d₁.toNat (by have := hexValue_ascii hd₁; simp [UScalarTy.U8_numBits_eq]; omega)
  set ba₂ := U8.ofNatCore a₂.toNat (by have := hexValue_ascii ha₂; simp [UScalarTy.U8_numBits_eq]; omega)
  set bb₂ := U8.ofNatCore b₂.toNat (by have := hexValue_ascii hb₂; simp [UScalarTy.U8_numBits_eq]; omega)
  set bc₂ := U8.ofNatCore c₂.toNat (by have := hexValue_ascii hc₂; simp [UScalarTy.U8_numBits_eq]; omega)
  set bd₂ := U8.ofNatCore d₂.toNat (by have := hexValue_ascii hd₂; simp [UScalarTy.U8_numBits_eq]; omega)
  have hdrop : bytes.val.drop «at».val =
      92#u8 :: 117#u8 :: ba₁ :: bb₁ :: bc₁ :: bd₁ ::
      92#u8 :: 117#u8 :: ba₂ :: bb₂ :: bc₂ :: bd₂ :: bytesOfChars rem0 := by
    rw [hbytes, hraw, hat, bytesOfChars_append (doneChars ++ runChars), List.drop_left]
    simp [bytesOfChars_cons_cb, charBytes_backslash, charBytes_u,
      hba₁, hbb₁, hbc₁, hbd₁, hba₂, hbb₂, hbc₂, hbd₂]
  have hlen12 : «at».val + 12 ≤ bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt_u : «at» < Slice.len bytes := by change «at».val < bytes.val.length; omega
  have hget0 := list_getElem?_of_drop_cons hdrop
  have hstep1 := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
  have hstep6 := usize_wrapping_add_eq «at» 6#usize (n := 6) rfl (by omega)
  have hstep10 := usize_wrapping_add_eq (Std.Usize.wrapping_add «at» 6#usize) 4#usize (n := 4) rfl (by omega)
  have hstep12 := usize_wrapping_add_eq
    (Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 6#usize) 4#usize) 2#usize (n := 2) rfl (by omega)
  have hget1 : bytes.val[(Std.Usize.wrapping_add «at» 1#usize).val]? = some 117#u8 := by
    rw [hstep1]; exact list_getElem?_of_drop_cons (list_drop_succ_of_drop_cons hdrop)
  have hdrop6 : bytes.val.drop (Std.Usize.wrapping_add «at» 6#usize).val =
      92#u8 :: 117#u8 :: ba₂ :: bb₂ :: bc₂ :: bd₂ :: bytesOfChars rem0 := by
    rw [hstep6]
    have h := list_drop_add_of_drop_append (bs := [92#u8, 117#u8, ba₁, bb₁, bc₁, bd₁])
      (tl := 92#u8 :: 117#u8 :: ba₂ :: bb₂ :: bc₂ :: bd₂ :: bytesOfChars rem0) (by simpa using hdrop)
    simpa using h
  obtain ⟨sub, hsub, hstr_idx⟩ := str_index_range_bytesOfChars raw doneChars runChars
    ('\\' :: 'u' :: a₁ :: b₁ :: c₁ :: d₁ :: '\\' :: 'u' :: a₂ :: b₂ :: c₂ :: d₂ :: rem0)
    hraw run «at» hrun hat
  have hstr_ok := stringOfStr_bytesOfChars sub runChars hsub
  have heval1 := json_unicode_escape_at_prefix bytes «at» ba₁ bb₁ bc₁ bd₁ _ hdrop
  rw [hexByteVal?_eq_hexValue_ascii (hexValue_ascii ha₁),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hb₁),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hc₁),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hd₁), ha₁, hb₁, hc₁, hd₁] at heval1
  obtain ⟨u₁, hu₁, hesc1_ok⟩ := heval1
  have heval2 := json_unicode_escape_at_prefix bytes (Std.Usize.wrapping_add «at» 6#usize)
    ba₂ bb₂ bc₂ bd₂ _ hdrop6
  rw [hexByteVal?_eq_hexValue_ascii (hexValue_ascii ha₂),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hb₂),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hc₂),
    hexByteVal?_eq_hexValue_ascii (hexValue_ascii hd₂), ha₂, hb₂, hc₂, hd₂] at heval2
  obtain ⟨u₂, hu₂, hesc2_ok⟩ := heval2
  have hcode_val := surrogate_codepoint_u32_val u₁ u₂ (by omega) (by omega)
  have hfrom_u32 : core.char.methods.Char.from_u32
      (Std.U32.wrapping_add
        (Std.U32.wrapping_add 65536#u32
          (Std.UScalar.wrapping_shl_IScalar (Std.U32.wrapping_sub u₁ 55296#u32) 10#i32))
        (Std.U32.wrapping_sub u₂ 56320#u32)) =
      .ok (some (Char.ofNat
        (Std.U32.wrapping_add
          (Std.U32.wrapping_add 65536#u32
            (Std.UScalar.wrapping_shl_IScalar (Std.U32.wrapping_sub u₁ 55296#u32) 10#i32))
          (Std.U32.wrapping_sub u₂ 56320#u32)).val)) := by
    unfold core.char.methods.Char.from_u32
    rw [ite_eq_left (by omega)]
  have hlen_next : (Std.Usize.wrapping_add
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 6#usize) 4#usize) 2#usize).val =
      (bytesOfChars (doneChars ++ runChars ++
        ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂])).length := by
    rw [hstep12, hstep10, hstep6, hat, bytesOfChars_append (doneChars ++ runChars), List.length_append]
    simp only [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_backslash, charBytes_u,
      hba₁, hbb₁, hbc₁, hbd₁, hba₂, hbb₂, hbc₂, hbd₂,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  refine ⟨hlen_next, ?_⟩
  rw [Kernel.json.decode_loop.eq_def]
  have hidx0 : Slice.index_usize bytes «at» = .ok 92#u8 := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget0]
  have hidx1 : Slice.index_usize bytes (Std.Usize.wrapping_add «at» 1#usize) = .ok 117#u8 := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, hget1]
  have hv1 : (55296#u32).val = 55296 := rfl
  have hv2 : (56320#u32).val = 56320 := rfl
  have his_hi : (55296#u32).val ≤ u₁.val ∧ u₁.val < (56320#u32).val := by omega
  simp only [hlt_u, ↓reduceIte, hidx0, bne_self_eq_false, Bool.false_eq_true, Std.bind_ok,
    hstr_idx, alloc.string.String.push_str, hstr_ok, lift, hidx1, u8_lit_117, hesc1_ok,
    range_contains_u32, decide_eq_true his_hi, hesc2_ok, uncurry,
    hfrom_u32, core.option.Option.expect, Result.ofOption, alloc.string.String.push]
  rw [hcode_val, hu₁, hu₂]

/-- Extracted `Kernel.json.decode_loop` never panics (including at `Option.expect`) and produces
the exact decoded string specified by `JsonStringBodyRel`. -/
theorem json_decode_loop_of_bodyRel (raw : Str) (bytes : Slice Std.U8) (hbytes : bytes = raw)
    {remChars remOut : List Char} {remEsc : Bool}
    (hrel : JsonStringBodyRel remChars remOut remEsc) :
    ∀ (doneChars runChars : List Char) (out : String) (run «at» : Std.Usize),
      raw.val = bytesOfChars (doneChars ++ runChars ++ remChars) →
      (∀ c ∈ runChars, PlainChar c) →
      run.val = (bytesOfChars doneChars).length →
      «at».val = (bytesOfChars (doneChars ++ runChars)).length →
      Kernel.json.decode_loop raw bytes out run «at» =
        .ok (.inr (out ++ String.ofList (runChars ++ remOut))) := by
  induction hrel with
  | nil =>
    intro doneChars runChars out run «at» hraw _ hrun hat
    have hraw' : raw.val = bytesOfChars (doneChars ++ runChars) := by simpa using hraw
    have hat_eq : «at».val = bytes.val.length := by rw [hbytes, hat, hraw']
    have hnotlt : ¬ («at» < Slice.len bytes) := by change ¬ («at».val < bytes.val.length); omega
    obtain ⟨sub, hsub, hidx⟩ := str_index_rangeFrom_bytesOfChars raw doneChars runChars hraw' run hrun
    have hstr := stringOfStr_bytesOfChars sub runChars hsub
    rw [Kernel.json.decode_loop.eq_def]
    simp [hnotlt, hidx, alloc.string.String.push_str, hstr]
  | plain hp hrest ih =>
    intro doneChars runChars out run «at» hraw hrun_plain hrun hat
    rename_i c rem0 out0 esc0
    have hdrop : bytes.val.drop «at».val = bytesOfChars [c] ++ bytesOfChars rem0 := by
      rw [hbytes, hraw, hat, bytesOfChars_append (doneChars ++ runChars), List.drop_left,
        bytesOfChars_cons]
    obtain ⟨at1, hat1, hskip⟩ := json_decode_loop_skip_plain_bytes raw bytes hbytes out run
      (bytesOfChars [c]) (bytesOfChars rem0) «at» hdrop
      (fun b hb => fun heq => (plainByte_of_plainChar hp b hb).2.2 (by rw [heq]; rfl))
    have hraw1 : raw.val = bytesOfChars (doneChars ++ (runChars ++ [c]) ++ rem0) := by
      simpa [List.append_assoc] using hraw
    have hplain1 : ∀ x ∈ runChars ++ [c], PlainChar x := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hrun_plain x h
      · exact hp
    have hat1_eq : at1.val = (bytesOfChars (doneChars ++ (runChars ++ [c]))).length := by
      rw [hat1, hat, ← List.append_assoc, bytesOfChars_append (doneChars ++ runChars) [c],
        List.length_append]
    rw [hskip, ih doneChars (runChars ++ [c]) out run at1 hraw1 hplain1 hrun hat1_eq]
    simp [List.append_assoc]
  | simple he_esc hrest ih =>
    rename_i e ch rem0 out0 esc0
    intro doneChars runChars out run «at» hraw _ hrun hat
    obtain ⟨hlen_next, hstep⟩ := json_decode_loop_step_simple raw bytes hbytes doneChars runChars
      rem0 out run «at» he_esc hraw hrun hat
    have hraw_next : raw.val = bytesOfChars ((doneChars ++ runChars ++ ['\\', e]) ++ [] ++ rem0) := by
      simpa [List.append_assoc] using hraw
    have hih := ih (doneChars ++ runChars ++ ['\\', e]) []
      ((out ++ String.ofList runChars).push ch)
      (Std.Usize.wrapping_add «at» 2#usize) (Std.Usize.wrapping_add «at» 2#usize)
      hraw_next (fun _ hc => by cases hc) hlen_next (by simpa using hlen_next)
    rw [hstep, hih, string_push_eq_append, string_append_ofList, string_append_ofList]
    simp
  | bmp ha hb hc hd hns hrest ih =>
    rename_i a b c d va vb vc vd rem0 out0 esc0
    intro doneChars runChars out run «at» hraw _ hrun hat
    obtain ⟨hlen_next, hstep⟩ := json_decode_loop_step_bmp raw bytes hbytes doneChars runChars
      rem0 out run «at» ha hb hc hd hns hraw hrun hat
    have hraw_next : raw.val = bytesOfChars ((doneChars ++ runChars ++ ['\\', 'u', a, b, c, d]) ++ [] ++ rem0) := by
      simpa [List.append_assoc] using hraw
    set at_next := Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 4#usize) 2#usize
    have hih := ih (doneChars ++ runChars ++ ['\\', 'u', a, b, c, d]) []
      ((out ++ String.ofList runChars).push (Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd)))
      at_next at_next hraw_next (fun _ hc => by cases hc) hlen_next (by simpa using hlen_next)
    rw [hstep, hih, string_push_eq_append, string_append_ofList, string_append_ofList]
    simp
  | surrogate ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo hrest ih =>
    rename_i a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ va₁ vb₁ vc₁ vd₁ va₂ vb₂ vc₂ vd₂ rem0 out0 esc0
    intro doneChars runChars out run «at» hraw _ hrun hat
    obtain ⟨hlen_next, hstep⟩ := json_decode_loop_step_surrogate raw bytes hbytes doneChars runChars
      rem0 out run «at» ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hhi hlo hraw hrun hat
    have hraw_next : raw.val = bytesOfChars ((doneChars ++ runChars ++
        ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂]) ++ [] ++ rem0) := by
      simpa [List.append_assoc] using hraw
    set at_next := Std.Usize.wrapping_add
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add «at» 6#usize) 4#usize) 2#usize
    have hih := ih (doneChars ++ runChars ++ ['\\', 'u', a₁, b₁, c₁, d₁, '\\', 'u', a₂, b₂, c₂, d₂])
      [] ((out ++ String.ofList runChars).push
        (Char.ofNat (0x10000 +
          ((((va₁ * 16 + vb₁) * 16 + vc₁) * 16 + vd₁) - 0xD800) * 0x400 +
          ((((va₂ * 16 + vb₂) * 16 + vc₂) * 16 + vd₂) - 0xDC00))))
      at_next at_next hraw_next (fun _ hc => by cases hc) hlen_next (by simpa using hlen_next)
    rw [hstep, hih, string_push_eq_append, string_append_ofList, string_append_ofList]
    simp

/-- Extracted `Kernel.json.decode` succeeds without panic on any `Item.String` whose slice
satisfies `JsonStringBodyRel`, returning `Cow.Borrowed` on the unescaped fast subset (`esc = false`)
and `Cow.Owned` when escapes are present (`esc = true`), with identical decoded string. -/
theorem json_decode_of_bodyRel (w64 : System.Platform.numBits = 64)
    (text : Str) (pre raw suf : List Char)
    (htext : text.val = bytesOfChars (pre ++ raw ++ suf))
    (s_u32 e_u32 : Std.U32)
    (hs : s_u32.val = (bytesOfChars pre).length)
    (he : e_u32.val = (bytesOfChars (pre ++ raw)).length)
    {out : List Char} {esc : Bool} (hrel : JsonStringBodyRel raw out esc) :
    ∃ cow : Kernel.alloc.borrow.Cow Str String,
      Kernel.json.decode text (.String s_u32 e_u32 esc) = .ok (.Ok cow) ∧
      cowToString cow = .ok (String.ofList out) ∧
      (esc = false → ∃ rawSlice, cow = .Borrowed rawSlice ∧ rawSlice.val = bytesOfChars raw) ∧
      (esc = true → cow = .Owned (String.ofList out)) := by
  have hcast_s : (UScalar.cast .Usize s_u32).val = s_u32.val := by
    have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    simp only [UScalar.cast_val_eq, hnum]
    have := s_u32.hBounds; simp [UScalarTy.U32_numBits_eq] at this; omega
  have hcast_e : (UScalar.cast .Usize e_u32).val = e_u32.val := by
    have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    simp only [UScalar.cast_val_eq, hnum]
    have := e_u32.hBounds; simp [UScalarTy.U32_numBits_eq] at this; omega
  obtain ⟨rawSlice, hrawSlice, hstr_idx⟩ := str_index_range_bytesOfChars text pre raw suf htext
    (UScalar.cast .Usize s_u32) (UScalar.cast .Usize e_u32) (by rw [hcast_s, hs]) (by rw [hcast_e, he])
  unfold Kernel.json.decode
  simp only [lift, Std.bind_ok, hstr_idx]
  cases esc with
  | false =>
    obtain ⟨rfl, _⟩ := (jsonStringBodyRel_unescaped_iff raw out).mp hrel
    refine ⟨.Borrowed rawSlice, rfl, stringOfStr_bytesOfChars rawSlice raw hrawSlice,
      fun _ => ⟨rawSlice, rfl, hrawSlice⟩, fun h => by cases h⟩
  | true =>
    have hisize : rawSlice.val.length ≤ Isize.max.toNat := by
      have hlen_le : rawSlice.val.length ≤ e_u32.val := by
        rw [hrawSlice, he, bytesOfChars_append, List.length_append]; omega
      have he_lt : e_u32.val < 2 ^ 32 := by
        have := e_u32.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
      have himax : Isize.max.toNat = 2 ^ 63 - 1 := by
        simp [Isize.max, Isize.numBits, w64]
      omega
    have hcap : alloc.string.String.with_capacity (Slice.len rawSlice) = .ok "" := by
      simp [alloc.string.String.with_capacity, Slice.len, hisize]
    have hraw_loop : rawSlice.val = bytesOfChars ([] ++ [] ++ raw) := by simpa using hrawSlice
    obtain ⟨rawBytes, hrawBytes⟩ : ∃ b : Slice Std.U8, b = rawSlice := ⟨rawSlice, rfl⟩
    have hloop := json_decode_loop_of_bodyRel rawSlice rawBytes (by rw [hrawBytes]) hrel [] [] "" 0#usize 0#usize
      hraw_loop (fun _ hc => by cases hc) rfl rfl
    have has_bytes : core.str.Str.as_bytes rawSlice = Result.ok rawBytes := by rw [hrawBytes]; rfl
    have hdec_eq : (if true = true then do
        let bytes ← core.str.Str.as_bytes rawSlice
        let i ← core.str.Str.len rawSlice
        let out ← alloc.string.String.with_capacity i
        let s ← Kernel.json.decode_loop rawSlice bytes out 0#usize 0#usize
        match s with
        | Sum.inl r => Result.ok r
        | Sum.inr s1 => Result.ok (core.result.Result.Ok (Kernel.alloc.borrow.Cow.Owned s1))
      else Result.ok (core.result.Result.Ok (Kernel.alloc.borrow.Cow.Borrowed rawSlice))) =
        Result.ok (core.result.Result.Ok (Kernel.alloc.borrow.Cow.Owned (String.ofList out))) := by
      rw [ite_eq_left rfl, has_bytes, Std.bind_ok]
      simp only [core.str.Str.len, hcap, Std.bind_ok]
      rw [hloop]
      simp only [Std.bind_ok, List.nil_append, String.empty_append]
    refine ⟨.Owned (String.ofList out), ?_, rfl, (fun h => by cases h), fun _ => rfl⟩
    exact hdec_eq

/-- `Kernel.json.Value.as_str` delegates directly to `Kernel.json.decode` on the indexed item. -/
theorem json_value_as_str_eq_decode (w64 : System.Platform.numBits = 64)
    (v : Kernel.json.Value) (item : Kernel.json.Item)
    (hitem : v.doc.items.val[v.index.val]? = some item) :
    Kernel.json.Value.as_str v = Kernel.json.decode v.text item := by
  have hcast : (UScalar.cast .Usize v.index).val = v.index.val := by
    have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
    simp only [UScalar.cast_val_eq, hnum]
    have := v.index.hBounds; simp [UScalarTy.U32_numBits_eq] at this; omega
  have hvitem : Kernel.json.Value.item v = .ok item := by
    unfold Kernel.json.Value.item
    simp only [lift, alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
      Slice.getElem?_Usize_eq, hcast, Std.bind_ok]
    rw [alloc.vec.Vec.val] at hitem
    rw [hitem]
  unfold Kernel.json.Value.as_str
  rw [hvitem, Std.bind_ok]

/-- End-to-end record-level theorem deriving the local `≤ U32.max` offset bound from
`Document.parse`'s strict `< U32.max` length guard: scanning with `Kernel.json.string` and
decoding with `Kernel.json.decode` agrees with `Leap.Export.string` and preserves the exact
trailing suffix. -/
theorem json_string_decode_of_record_lt_u32_max (w64 : System.Platform.numBits = 64)
    (text : Str) (hrecord : text.val.length < U32.max)
    (pre after : List Char) (cursor : Std.Usize)
    (htext : text.val = bytesOfChars (pre ++ '"' :: after))
    (hcur : cursor.val = (bytesOfChars pre).length) :
    (∀ s rest, Leap.Export.string.run ('"' :: after) = some (s, rest) →
      ∃ s_u32 e_u32 esc cursor' cow,
        Kernel.json.string text cursor = .ok (.Ok (s_u32, e_u32, esc), cursor') ∧
        text.val.drop cursor'.val = bytesOfChars rest ∧
        Kernel.json.decode text (.String s_u32 e_u32 esc) = .ok (.Ok cow) ∧
        cowToString cow = .ok s) ∧
    (∀ s_u32 e_u32 esc cursor',
      Kernel.json.string text cursor = .ok (.Ok (s_u32, e_u32, esc), cursor') →
      ∃ s rest cow,
        Leap.Export.string.run ('"' :: after) = some (s, rest) ∧
        text.val.drop cursor'.val = bytesOfChars rest ∧
        Kernel.json.decode text (.String s_u32 e_u32 esc) = .ok (.Ok cow) ∧
        cowToString cow = .ok s) := by
  have hlocal : text.val.length ≤ U32.max := u32_offset_bound_of_lt hrecord
  have hdrop : text.val.drop cursor.val = bytesOfChars ('"' :: after) := by
    rw [htext, hcur, bytesOfChars_append, List.drop_left]
  constructor
  · intro s rest hexp
    obtain ⟨raw, out, esc, hafter, rfl, hrel⟩ :=
      (jsonStringBodyRel_iff_export_string ('"' :: after) s rest).mp hexp
    rw [List.cons_append] at hafter
    cases hafter
    obtain ⟨s_u32, e_u32, cursor', hs, he, _, _, hsuf, hscan⟩ :=
      json_string_of_bodyRel text cursor hlocal hrel rest hdrop
    have hpre_q : (bytesOfChars (pre ++ ['"'])).length = cursor.val + 1 := by
      have hqlen : (bytesOfChars ['"']).length = 1 := by
        rw [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_quote]; rfl
      rw [bytesOfChars_append, List.length_append, hcur, hqlen]
    have hpre_q_raw : (bytesOfChars (pre ++ ['"'] ++ raw)).length =
        cursor.val + 1 + (bytesOfChars raw).length := by
      rw [bytesOfChars_append, List.length_append, hpre_q]
    have htext_split : text.val = bytesOfChars ((pre ++ ['"']) ++ raw ++ ('"' :: rest)) := by
      simpa [List.append_assoc] using htext
    obtain ⟨cow, hdec, hcow, _, _⟩ := json_decode_of_bodyRel w64 text
      (pre ++ ['"']) raw ('"' :: rest) htext_split s_u32 e_u32
      (by rw [hs, hpre_q]) (by rw [he, hpre_q_raw]) hrel
    exact ⟨s_u32, e_u32, esc, cursor', cow, hscan, hsuf, hdec, hcow⟩
  · intro s_u32 e_u32 esc cursor' hscan
    obtain ⟨raw, out, rest, rfl, hrel, hexp, hs, he, _, _, hsuf⟩ :=
      json_string_sound text cursor hlocal after hdrop hscan
    have hpre_q : (bytesOfChars (pre ++ ['"'])).length = cursor.val + 1 := by
      have hqlen : (bytesOfChars ['"']).length = 1 := by
        rw [bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_quote]; rfl
      rw [bytesOfChars_append, List.length_append, hcur, hqlen]
    have hpre_q_raw : (bytesOfChars (pre ++ ['"'] ++ raw)).length =
        cursor.val + 1 + (bytesOfChars raw).length := by
      rw [bytesOfChars_append, List.length_append, hpre_q]
    have htext_split : text.val = bytesOfChars ((pre ++ ['"']) ++ raw ++ ('"' :: rest)) := by
      simpa [List.append_assoc] using htext
    obtain ⟨cow, hdec, hcow, _, _⟩ := json_decode_of_bodyRel w64 text
      (pre ++ ['"']) raw ('"' :: rest) htext_split s_u32 e_u32
      (by rw [hs, hpre_q]) (by rw [he, hpre_q_raw]) hrel
    exact ⟨String.ofList out, rest, cow, hexp, hsuf, hdec, hcow⟩

/-! ### Controls: embedded `\u0000` NUL, raw `0x00` rejection, surrogate pairs, lone surrogates -/

/-- Embedded `\u0000` inside a JSON string is accepted by `Kernel.json.string` + `Kernel.json.decode`
and decodes to `'\x00'`, preserving the trailing suffix. -/
theorem json_string_decode_embedded_nul_ok (w64 : System.Platform.numBits = 64)
    (text : Str) (hrecord : text.val.length < U32.max) (rest : List Char)
    (htext : text.val = bytesOfChars ("\"\\u0000\"".toList ++ rest)) :
    ∃ s_u32 e_u32 cursor' cow,
      Kernel.json.string text 0#usize = .ok (.Ok (s_u32, e_u32, true), cursor') ∧
      text.val.drop cursor'.val = bytesOfChars rest ∧
      Kernel.json.decode text (.String s_u32 e_u32 true) = .ok (.Ok cow) ∧
      cowToString cow = .ok (String.ofList ['\x00']) := by
  have hrel : JsonStringBodyRel ['\\', 'u', '0', '0', '0', '0'] ['\x00'] true := by
    have h := JsonStringBodyRel.bmp (a := '0') (b := '0') (c := '0') (d := '0')
      (va := 0) (vb := 0) (vc := 0) (vd := 0)
      (by decide) (by decide) (by decide) (by decide) (by omega) .nil
    exact h
  have hlocal := u32_offset_bound_of_lt hrecord
  have hdrop : text.val.drop (0#usize).val =
      bytesOfChars ('"' :: ['\\', 'u', '0', '0', '0', '0'] ++ '"' :: rest) := by
    simpa using htext
  obtain ⟨s_u32, e_u32, cursor', hs, he, _, _, hsuf, hscan⟩ :=
    json_string_of_bodyRel text 0#usize hlocal hrel rest hdrop
  have htext_split : text.val =
      bytesOfChars (['"'] ++ ['\\', 'u', '0', '0', '0', '0'] ++ ('"' :: rest)) := by
    simpa using htext
  obtain ⟨cow, hdec, hcow, _, _⟩ := json_decode_of_bodyRel w64 text
    ['"'] ['\\', 'u', '0', '0', '0', '0'] ('"' :: rest) htext_split s_u32 e_u32
    (by rw [hs]; rfl) (by rw [he]; rfl) hrel
  exact ⟨s_u32, e_u32, cursor', cow, hscan, hsuf, hdec, hcow⟩

/-- Raw control byte `0x00` inside a JSON string is rejected by `Kernel.json.string`. -/
theorem json_string_rejects_raw_nul (text : Str) (rest : List Char)
    (htext : text.val = bytesOfChars ('"' :: '\x00' :: '"' :: rest)) :
    ∃ e cursor', Kernel.json.string text 0#usize = .ok (.Err e, cursor') := by
  have hbytes : text.val = 34#u8 :: 0#u8 :: 34#u8 :: bytesOfChars rest := by
    simpa [bytesOfChars_cons_cb, charBytes_quote, charBytes_nul] using htext
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have hstep1 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    have hlen : 1 ≤ text.val.length := by rw [hbytes]; simp
    have hmax := text.property
    have hv := usize_wrapping_add_eq 0#usize 1#usize (n := 1) rfl (by rw [h0]; omega)
    omega
  have h0_lt : (0#u8 : Std.U8) < 32#u8 := by decide
  obtain ⟨e0, he0⟩ := error_from_toStr_ok "control character in JSON string" (by simp [U32.max, U32.numBits]; decide)
  have hloop : ∀ (bytes : Slice Std.U8), bytes.val = 34#u8 :: 0#u8 :: 34#u8 :: bytesOfChars rest →
      Kernel.json.string_loop bytes 1#usize 1#usize false = .ok (.Err e0, 1#usize) := by
    intro bytes hb
    rw [Kernel.json.string_loop.eq_def]
    simp only [slice_get_usize_eq, hb, h1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Std.bind_ok]
    have h0_eq : (0#u8 : Std.U8) = (0#8#uscalar : Std.U8) := rfl
    rw [h0_eq]
    split
    · contradiction
    · contradiction
    · simp only [← h0_eq, h0_lt, ↓reduceIte, he0, Std.bind_ok]
  refine ⟨e0, 1#usize, ?_⟩
  unfold Kernel.json.string
  simp only [lift, Std.bind_ok, hstep1]
  exact hloop text hbytes

/-- Valid UTF-16 surrogate pair `"\uD83D\uDE00"` is accepted and decodes to `'😀'` (U+1F600),
preserving the trailing suffix. -/
theorem json_string_decode_surrogate_pair_ok (w64 : System.Platform.numBits = 64)
    (text : Str) (hrecord : text.val.length < U32.max) (rest : List Char)
    (htext : text.val = bytesOfChars ("\"\\uD83D\\uDE00\"".toList ++ rest)) :
    ∃ s_u32 e_u32 cursor' cow,
      Kernel.json.string text 0#usize = .ok (.Ok (s_u32, e_u32, true), cursor') ∧
      text.val.drop cursor'.val = bytesOfChars rest ∧
      Kernel.json.decode text (.String s_u32 e_u32 true) = .ok (.Ok cow) ∧
      cowToString cow = .ok (String.ofList [Char.ofNat 0x1F600]) := by
  have hrel : JsonStringBodyRel
      ['\\', 'u', 'D', '8', '3', 'D', '\\', 'u', 'D', 'E', '0', '0']
      [Char.ofNat 0x1F600] true := by
    have h := JsonStringBodyRel.surrogate (a₁ := 'D') (b₁ := '8') (c₁ := '3') (d₁ := 'D')
      (a₂ := 'D') (b₂ := 'E') (c₂ := '0') (d₂ := '0')
      (va₁ := 13) (vb₁ := 8) (vc₁ := 3) (vd₁ := 13)
      (va₂ := 13) (vb₂ := 14) (vc₂ := 0) (vd₂ := 0)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) .nil
    simpa using h
  have hlocal := u32_offset_bound_of_lt hrecord
  have hdrop : text.val.drop (0#usize).val =
      bytesOfChars ('"' :: ['\\', 'u', 'D', '8', '3', 'D', '\\', 'u', 'D', 'E', '0', '0'] ++
        '"' :: rest) := by
    simpa using htext
  obtain ⟨s_u32, e_u32, cursor', hs, he, _, _, hsuf, hscan⟩ :=
    json_string_of_bodyRel text 0#usize hlocal hrel rest hdrop
  have htext_split : text.val =
      bytesOfChars (['"'] ++ ['\\', 'u', 'D', '8', '3', 'D', '\\', 'u', 'D', 'E', '0', '0'] ++
        ('"' :: rest)) := by
    simpa using htext
  obtain ⟨cow, hdec, hcow, _, _⟩ := json_decode_of_bodyRel w64 text
    ['"'] ['\\', 'u', 'D', '8', '3', 'D', '\\', 'u', 'D', 'E', '0', '0'] ('"' :: rest)
    htext_split s_u32 e_u32 (by rw [hs]; rfl) (by rw [he]; rfl) hrel
  exact ⟨s_u32, e_u32, cursor', cow, hscan, hsuf, hdec, hcow⟩

/-- Lone high surrogate `"\uD800"` is rejected by `Kernel.json.string`. -/
theorem json_string_rejects_lone_high_surrogate (text : Str) (hlocal : text.val.length ≤ U32.max)
    (rest : List Char)
    (htext : text.val = bytesOfChars ("\"\\uD800\"".toList ++ rest)) :
    ∀ s_u32 e_u32 esc cursor',
      Kernel.json.string text 0#usize ≠ .ok (.Ok (s_u32, e_u32, esc), cursor') := by
  intro s_u32 e_u32 esc cursor' hok
  obtain ⟨raw, out, rest', heq, hrel, _, _, _, _, _, _⟩ :=
    json_string_sound text 0#usize hlocal ("\\uD800\"".toList ++ rest) (by simpa using htext) hok
  cases hrel with
  | nil => simp at heq
  | plain hp _ =>
    simp at heq; obtain ⟨rfl, _⟩ := heq; exact hp.2.2 rfl
  | simple hsimp _ =>
    simp at heq; obtain ⟨rfl, _⟩ := heq; simp [simpleEscapeChar?] at hsimp
  | bmp ha hb hc hd hns _ =>
    simp at heq
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := heq
    have : (13 : Nat) = _ := Option.some.inj (by rw [← ha]; decide)
    have : (8 : Nat) = _ := Option.some.inj (by rw [← hb]; decide)
    have : (0 : Nat) = _ := Option.some.inj (by rw [← hc]; decide)
    have : (0 : Nat) = _ := Option.some.inj (by rw [← hd]; decide)
    omega
  | surrogate _ _ _ _ _ _ _ _ _ _ _ =>
    simp at heq

/-- Lone low surrogate `"\uDC00"` is rejected by `Kernel.json.string`. -/
theorem json_string_rejects_lone_low_surrogate (text : Str) (hlocal : text.val.length ≤ U32.max)
    (rest : List Char)
    (htext : text.val = bytesOfChars ("\"\\uDC00\"".toList ++ rest)) :
    ∀ s_u32 e_u32 esc cursor',
      Kernel.json.string text 0#usize ≠ .ok (.Ok (s_u32, e_u32, esc), cursor') := by
  intro s_u32 e_u32 esc cursor' hok
  obtain ⟨raw, out, rest', heq, hrel, _, _, _, _, _, _⟩ :=
    json_string_sound text 0#usize hlocal ("\\uDC00\"".toList ++ rest) (by simpa using htext) hok
  cases hrel with
  | nil => simp at heq
  | plain hp _ =>
    simp at heq; obtain ⟨rfl, _⟩ := heq; exact hp.2.2 rfl
  | simple hsimp _ =>
    simp at heq; obtain ⟨rfl, _⟩ := heq; simp [simpleEscapeChar?] at hsimp
  | bmp ha hb hc hd hns _ =>
    simp at heq
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := heq
    have : (13 : Nat) = _ := Option.some.inj (by rw [← ha]; decide)
    have : (12 : Nat) = _ := Option.some.inj (by rw [← hb]; decide)
    have : (0 : Nat) = _ := Option.some.inj (by rw [← hc]; decide)
    have : (0 : Nat) = _ := Option.some.inj (by rw [← hd]; decide)
    omega
  | surrogate _ _ _ _ _ _ _ _ _ _ _ =>
    simp at heq

/-! ### Extracted `Kernel.ingest.plain_end` and `Kernel.ingest.Exact.plain_string`

Unlike `Kernel.json.Document.parse`, `Kernel.ingest.Exact.plain_string` operates on an arbitrary
remaining block slice (`Slice Std.U8`, whose length may exceed `U32.max`), accepts strictly the
unescaped `PlainChar` fast subset, rejects escapes and control bytes with `none`, and preserves
the exact trailing suffix. -/

/-- `Kernel.ingest.plain_end_loop` finds the closing `"` after any run of `PlainByte`s, with no
`U32.max` length restriction. -/
theorem ingest_plain_end_loop_of_plain (bytes : Slice Std.U8) :
    ∀ (mid tail : List Std.U8) («at» : Std.Usize),
      bytes.val.drop «at».val = mid ++ 34#u8 :: tail →
      (∀ b ∈ mid, PlainByte b) →
      ∃ idx : Std.Usize, idx.val = «at».val + mid.length ∧
        Kernel.ingest.plain_end_loop bytes «at» = .ok (some idx)
  | [], tail, «at», hdrop, _ => by
    have hget := list_getElem?_of_drop_cons (by simpa using hdrop)
    refine ⟨«at», by simp, ?_⟩
    rw [Kernel.ingest.plain_end_loop.eq_def]
    simp only [slice_get_usize_eq, hget, u8_lit_34, Std.bind_ok]
  | b :: mid, tail, «at», hdrop, hall => by
    have hp := hall b (by simp)
    have hget := list_getElem?_of_drop_cons (by simpa using hdrop)
    have hlen1 : «at».val + 1 ≤ bytes.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hmax := bytes.property
    have hstep := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
    have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add «at» 1#usize).val = mid ++ 34#u8 :: tail := by
      rw [hstep]; exact list_drop_succ_of_drop_cons (by simpa using hdrop)
    obtain ⟨idx, hidx, hres⟩ := ingest_plain_end_loop_of_plain bytes mid tail
      (Std.Usize.wrapping_add «at» 1#usize) hdrop1 (fun x hx => hall x (by simp [hx]))
    refine ⟨idx, by rw [hidx, hstep]; simp; omega, ?_⟩
    rw [Kernel.ingest.plain_end_loop.eq_def]
    simp only [slice_get_usize_eq, hget, Std.bind_ok, lift]
    have hne34 : b ≠ 34#u8 := fun h => hp.2.1 (by rw [h]; rfl)
    have hne92 : b ≠ 92#u8 := fun h => hp.2.2 (by rw [h]; rfl)
    have hge0 : 0#u8 ≤ b := Nat.zero_le _
    have hnotlt : ¬ (b < 32#u8) := by
      intro h; have hlt : b.val < 32 := h; have hge := hp.1; omega
    split
    · exfalso; exact hne34 rfl
    · exfalso; exact hne92 rfl
    · rw [ite_eq_left hge0, ite_eq_right hnotlt, Std.bind_ok]
      exact hres

/-- `Kernel.ingest.plain_end_loop` returns `none` upon encountering `\` or any control byte `< 32`
after a `PlainByte` prefix. -/
theorem ingest_plain_end_loop_rejects_bad (bytes : Slice Std.U8) (bad : Std.U8)
    (hbad : bad = 92#u8 ∨ bad.val < 32) :
    ∀ (mid tail : List Std.U8) («at» : Std.Usize),
      bytes.val.drop «at».val = mid ++ bad :: tail →
      (∀ b ∈ mid, PlainByte b) →
      Kernel.ingest.plain_end_loop bytes «at» = .ok none
  | [], tail, «at», hdrop, _ => by
    have hget := list_getElem?_of_drop_cons (by simpa using hdrop)
    rw [Kernel.ingest.plain_end_loop.eq_def]
    simp only [slice_get_usize_eq, hget, Std.bind_ok]
    rcases hbad with rfl | hlt
    · simp only [u8_lit_92]
    · have hne34 : bad ≠ 34#u8 := by intro h; rw [h] at hlt; simp at hlt
      have hne92 : bad ≠ 92#u8 := by intro h; rw [h] at hlt; simp at hlt
      have hge0 : 0#u8 ≤ bad := Nat.zero_le _
      have hlt32 : bad < 32#u8 := hlt
      split
      · exfalso; exact hne34 rfl
      · exfalso; exact hne92 rfl
      · rw [ite_eq_left hlt32, ite_eq_left hge0]
        simp only [Std.bind_ok]
  | b :: mid, tail, «at», hdrop, hall => by
    have hp := hall b (by simp)
    have hget := list_getElem?_of_drop_cons (by simpa using hdrop)
    have hlen1 : «at».val + 1 ≤ bytes.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hmax := bytes.property
    have hstep := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
    have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add «at» 1#usize).val = mid ++ bad :: tail := by
      rw [hstep]; exact list_drop_succ_of_drop_cons (by simpa using hdrop)
    rw [Kernel.ingest.plain_end_loop.eq_def]
    simp only [slice_get_usize_eq, hget, Std.bind_ok, lift]
    have hne34 : b ≠ 34#u8 := fun h => hp.2.1 (by rw [h]; rfl)
    have hne92 : b ≠ 92#u8 := fun h => hp.2.2 (by rw [h]; rfl)
    have hge0 : 0#u8 ≤ b := Nat.zero_le _
    have hnotlt : ¬ (b < 32#u8) := by
      intro h; have hlt : b.val < 32 := h; have hge := hp.1; omega
    split
    · exfalso; exact hne34 rfl
    · exfalso; exact hne92 rfl
    · rw [ite_eq_left hge0, ite_eq_right hnotlt, Std.bind_ok]
      exact ingest_plain_end_loop_rejects_bad bytes bad hbad mid tail
        (Std.Usize.wrapping_add «at» 1#usize) hdrop1 (fun x hx => hall x (by simp [hx]))

/-- Soundness of `Kernel.ingest.plain_end_loop`: returning `some idx` means the slice from `at`
to `idx` consists exclusively of `PlainByte`s and `bytes[idx] = '"'`. -/
theorem ingest_plain_end_loop_sound (bytes : Slice Std.U8) :
    ∀ (rem : List Std.U8) («at» idx : Std.Usize),
      bytes.val.drop «at».val = rem →
      Kernel.ingest.plain_end_loop bytes «at» = .ok (some idx) →
      ∃ (mid tail : List Std.U8),
        rem = mid ++ 34#u8 :: tail ∧
        idx.val = «at».val + mid.length ∧
        (∀ b ∈ mid, PlainByte b) := by
  have hmax := bytes.property
  intro rem
  induction rem with
  | nil =>
    intro «at» idx hdrop hok
    have hge : bytes.val.length ≤ «at».val := by
      have := congrArg List.length hdrop; simp at this; omega
    have hget : bytes.val[«at».val]? = none := List.getElem?_eq_none hge
    rw [Kernel.ingest.plain_end_loop.eq_def] at hok
    simp only [slice_get_usize_eq, hget, Std.bind_ok] at hok
    exact absurd (Result.ok_injective hok) (by simp)
  | cons b tl ih =>
    intro «at» idx hdrop hok
    have hget := list_getElem?_of_drop_cons hdrop
    have hlen1 : «at».val + 1 ≤ bytes.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hstep := usize_wrapping_add_eq «at» 1#usize (n := 1) rfl (by omega)
    rw [Kernel.ingest.plain_end_loop.eq_def] at hok
    simp only [slice_get_usize_eq, hget, Std.bind_ok, lift] at hok
    by_cases h34 : b = 34#u8
    · subst h34
      rw [u8_lit_34] at hok
      have hinj := Result.ok_injective hok
      simp only [Option.some.injEq] at hinj
      subst hinj
      exact ⟨[], tl, rfl, by simp, fun _ hc => by cases hc⟩
    · by_cases h92 : b = 92#u8
      · subst h92; rw [u8_lit_92] at hok; exact absurd (Result.ok_injective hok) (by simp)
      · by_cases hlt : b.val < 32
        · have hge0 : 0#u8 ≤ b := Nat.zero_le _
          have hlt32 : b < 32#u8 := hlt
          split at hok
          · exfalso; exact h34 rfl
          · exfalso; exact h92 rfl
          · rw [ite_eq_left hlt32, ite_eq_left hge0] at hok
            simp only [Std.bind_ok] at hok
            exact absurd (Result.ok_injective hok) (by simp)
        · have hnotlt : ¬ (b < 32#u8) := by intro h; exact hlt h
          have hok' : Kernel.ingest.plain_end_loop bytes (Std.Usize.wrapping_add «at» 1#usize) =
              .ok (some idx) := by
            split at hok
            · exfalso; exact h34 rfl
            · exfalso; exact h92 rfl
            · rw [ite_eq_right hnotlt] at hok
              simpa [Std.bind_ok, lift] using hok
          have hdrop1 : bytes.val.drop (Std.Usize.wrapping_add «at» 1#usize).val = tl := by
            rw [hstep]; exact list_drop_succ_of_drop_cons hdrop
          obtain ⟨mid, tail, rfl, hidx, hall⟩ :=
            ih (Std.Usize.wrapping_add «at» 1#usize) idx hdrop1 hok'
          have hpb : PlainByte b := ⟨by omega, fun h => h34 (UScalar.eq_of_val_eq h),
            fun h => h92 (UScalar.eq_of_val_eq h)⟩
          refine ⟨b :: mid, tail, rfl, by rw [hidx, hstep]; simp; omega, fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | htl
          · exact hpb
          · exact hall x htl

private theorem ingest_exact_literal_1_cons (ex : Kernel.ingest.Exact) (pfx : Slice Std.U8)
    (hpfx : pfx.val = [34#u8]) (tl : List Std.U8) (h : ex.rest.val = 34#u8 :: tl) :
    ∃ ex1 : Kernel.ingest.Exact, ex1.rest.val = tl ∧
      Kernel.ingest.Exact.literal ex pfx = .ok (some (), ex1) := by
  have htl_len : tl.length ≤ Usize.max := by
    have := ex.rest.property; rw [h] at this; simp at this; omega
  have hstrip : core.slice.Slice.strip_prefix (Kernel.Slice.Insts.CoreSliceSlicePattern Std.U8)
      core.cmp.PartialEqU8 ex.rest pfx =
      .ok (some (Slice.from tl htl_len)) := by
    unfold core.slice.Slice.strip_prefix Kernel.Slice.Insts.CoreSliceSlicePattern
      _root_.Slice.Insts.CoreSliceSlicePattern.as_slice StdModel.sliceEq
    simp only [_root_.Bind.bind, Std.bind_ok, Slice.from_val, h, hpfx,
      List.length_cons, List.length_nil, Nat.not_lt_of_le (Nat.le_add_left 1 tl.length),
      ↓reduceIte, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.zip_cons_cons, List.zip_nil_right, List.allM, core.cmp.impls.PartialEqU8.eq,
      liftFun2, decide_true, Pure.pure, pure]
  refine ⟨{ rest := Slice.from tl htl_len }, Slice.from_val tl htl_len, ?_⟩
  unfold Kernel.ingest.Exact.literal
  rw [hstrip, Std.bind_ok]

private theorem ingest_exact_literal_quote_cons (ex : Kernel.ingest.Exact) (tl : List Std.U8)
    (h : ex.rest.val = 34#u8 :: tl) :
    ∃ ex1 : Kernel.ingest.Exact, ex1.rest.val = tl ∧
      Kernel.ingest.Exact.literal ex (Array.to_slice (Array.make 1#usize [34#u8])) =
        .ok (some (), ex1) :=
  ingest_exact_literal_1_cons ex _ (by simp [Array.to_slice, Array.make, Slice.from_val]) tl h

private theorem ingest_exact_literal_1_sound (ex ex1 : Kernel.ingest.Exact) (pfx : Slice Std.U8)
    (hpfx : pfx.val = [34#u8])
    (h : Kernel.ingest.Exact.literal ex pfx = .ok (some (), ex1)) :
    ex.rest.val = 34#u8 :: ex1.rest.val := by
  have hlen_pfx : pfx.val.length = 1 := by rw [hpfx]; rfl
  unfold Kernel.ingest.Exact.literal core.slice.Slice.strip_prefix
    Kernel.Slice.Insts.CoreSliceSlicePattern _root_.Slice.Insts.CoreSliceSlicePattern.as_slice
    StdModel.sliceEq at h
  simp only [Std.bind_ok, Slice.from_val, hlen_pfx] at h
  cases hval : ex.rest.val with
  | nil =>
    simp only [hval, List.length_nil, Nat.zero_lt_one, ↓reduceIte, Std.bind_ok] at h
    exact absurd (Result.ok_injective h) (by simp)
  | cons b tl =>
    simp only [hval, hpfx, List.length_cons, List.length_nil,
      Nat.not_lt_of_le (Nat.le_add_left 1 tl.length), ↓reduceIte,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.zip_cons_cons, List.zip_nil_right, List.allM, core.cmp.impls.PartialEqU8.eq,
      liftFun2, _root_.Bind.bind, Pure.pure, pure, Std.bind_ok] at h
    by_cases hb : b = 34#u8
    · subst hb
      simp only [decide_true, ↓reduceIte, Std.bind_ok] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at hinj
      rw [← hinj, Slice.from_val]
    · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at h
      exact absurd (Result.ok_injective h) (by simp)

private theorem ingest_exact_literal_quote_sound (ex ex1 : Kernel.ingest.Exact)
    (h : Kernel.ingest.Exact.literal ex (Array.to_slice (Array.make 1#usize [34#u8])) =
      .ok (some (), ex1)) :
    ex.rest.val = 34#u8 :: ex1.rest.val :=
  ingest_exact_literal_1_sound ex ex1 _ (by simp [Array.to_slice, Array.make, Slice.from_val]) h

/-- Completeness and exact suffix preservation of `Kernel.ingest.Exact.plain_string` on the
unescaped `PlainChar` fast subset. Note there is NO `U32.max` bound on `ex.rest.val.length`:
`Exact`'s remaining block may exceed `U32.max`. -/
theorem ingest_plain_string_of_plain (ex : Kernel.ingest.Exact)
    (cs : List Char) (tail : List Std.U8)
    (hplain : ∀ c ∈ cs, PlainChar c)
    (hrest : ex.rest.val = 34#u8 :: bytesOfChars cs ++ 34#u8 :: tail) :
    ∃ (raw : Str) (ex' : Kernel.ingest.Exact),
      Kernel.ingest.Exact.plain_string ex = .ok (some raw, ex') ∧
      raw.val = bytesOfChars cs ∧
      StdModel.stringOfStr raw = .ok (String.ofList cs) ∧
      ex'.rest.val = tail := by
  obtain ⟨ex1, hex1, hlit⟩ := ingest_exact_literal_quote_cons ex
    (bytesOfChars cs ++ 34#u8 :: tail) (by simpa using hrest)
  obtain ⟨idx, hidx, hpend⟩ := ingest_plain_end_loop_of_plain ex1.rest (bytesOfChars cs) tail
    0#usize (by simpa using hex1) (plainBytes_of_all_plainChar hplain)
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, Nat.zero_add] at hidx
  have hlen1 : idx.val + 1 ≤ ex1.rest.val.length := by
    rw [hex1, hidx]; simp
  have hmax1 := ex1.rest.property
  have hstep := usize_wrapping_add_eq idx 1#usize (n := 1) rfl (by omega)
  have hs1 : ∃ s1 : Slice Std.U8, s1.val = bytesOfChars cs ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        ex1.rest { «end» := idx } = .ok s1 := by
    refine ⟨Slice.from (ex1.rest.val.take idx.val) (by simp), ?_, ?_⟩
    · rw [Slice.from_val, hex1, hidx]; exact List.take_left
    · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        (by omega : idx.val ≤ ex1.rest.val.length)]
  obtain ⟨s1, hs1_val, hs1_ok⟩ := hs1
  have hutf8 : core.str.converts.from_utf8 s1 = .ok (.Ok s1) := by
    simp [core.str.converts.from_utf8, hs1_val, utf8Error_bytesOfChars]
  have hs2 : ∃ s2 : Slice Std.U8, s2.val = tail ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        ex1.rest { start := Std.Usize.wrapping_add idx 1#usize } = .ok s2 := by
    refine ⟨Slice.from (ex1.rest.val.drop (Std.Usize.wrapping_add idx 1#usize).val)
        (by simp; omega), ?_, ?_⟩
    · rw [Slice.from_val, hstep, hex1, hidx]
      have h : (bytesOfChars cs ++ 34#u8 :: tail).drop (bytesOfChars cs).length = 34#u8 :: tail :=
        List.drop_left
      exact list_drop_succ_of_drop_cons h
    · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        hstep, hlen1, ↓reduceIte, Slice.drop]
  obtain ⟨s2, hs2_val, hs2_ok⟩ := hs2
  refine ⟨s1, { rest := s2 }, ?_, hs1_val, stringOfStr_bytesOfChars s1 cs hs1_val, hs2_val⟩
  unfold Kernel.ingest.Exact.plain_string Kernel.ingest.plain_end
  simp only [lift, hlit, Std.bind_ok, uncurry, hpend, hs1_ok, hutf8, core.result.Result.ok, hs2_ok]

/-- Soundness and exact characterization of `Kernel.ingest.Exact.plain_string`: every `some raw`
result comes exclusively from the unescaped `PlainChar` fast subset, preserves the exact trailing
suffix, and agrees with `Leap.Export.string` whenever the trailing suffix is UTF-8. Works for
arbitrary `ex.rest.val.length` (which may exceed `U32.max`). -/
theorem ingest_plain_string_sound (ex ex' : Kernel.ingest.Exact) (raw : Str)
    (hok : Kernel.ingest.Exact.plain_string ex = .ok (some raw, ex')) :
    ∃ (cs : List Char) (tail : List Std.U8),
      (∀ c ∈ cs, PlainChar c) ∧
      ex.rest.val = 34#u8 :: bytesOfChars cs ++ 34#u8 :: tail ∧
      raw.val = bytesOfChars cs ∧
      StdModel.stringOfStr raw = .ok (String.ofList cs) ∧
      ex'.rest.val = tail := by
  unfold Kernel.ingest.Exact.plain_string Kernel.ingest.plain_end at hok
  simp only [lift, Std.bind_ok] at hok
  obtain ⟨⟨o, ex1⟩, hlit, hok1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hok
  simp only [uncurry] at hok1
  cases o with
  | none => exact absurd (Result.ok_injective hok1) (by simp)
  | some _ =>
    have hex1 := ingest_exact_literal_quote_sound ex ex1 hlit
    obtain ⟨o1, hpend, hok2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hok1
    cases o1 with
    | none => exact absurd (Result.ok_injective hok2) (by simp)
    | some idx =>
      dsimp only at hok2
      obtain ⟨mid, tail, hex1_val, hidx, hall⟩ :=
        ingest_plain_end_loop_sound ex1.rest ex1.rest.val 0#usize idx (by simp) hpend
      have h0 : (0#usize).val = 0 := rfl
      rw [h0, Nat.zero_add] at hidx
      have hlen1 : idx.val + 1 ≤ ex1.rest.val.length := by
        rw [hex1_val, hidx]; simp
      have hmax1 := ex1.rest.property
      have hstep := usize_wrapping_add_eq idx 1#usize (n := 1) rfl (by omega)
      have hs1_ok : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) ex1.rest { «end» := idx } =
          .ok (Slice.from (ex1.rest.val.take idx.val) (by simp)) := by
        simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
          (by omega : idx.val ≤ ex1.rest.val.length)]
      have hs1_val : (Slice.from (ex1.rest.val.take idx.val) (by simp)).val = mid := by
        rw [Slice.from_val, hex1_val, hidx]; exact List.take_left
      rw [hs1_ok, Std.bind_ok] at hok2
      simp only [core.str.converts.from_utf8, hs1_val, Std.bind_ok] at hok2
      cases hutf : StdModel.utf8Error mid 0 with
      | some e =>
        simp only [hutf, core.result.Result.ok, Std.bind_ok] at hok2
        exact absurd (Result.ok_injective hok2) (by simp)
      | none =>
        obtain ⟨cs, rfl⟩ := utf8Error_none_exists_chars mid 0 hutf
        have hplain := all_plainChar_of_plainBytes hall
        have hs2_ok : core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) ex1.rest
            { start := Std.Usize.wrapping_add idx 1#usize } =
            .ok (Slice.from (ex1.rest.val.drop (Std.Usize.wrapping_add idx 1#usize).val)
              (by simp; omega)) := by
          simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            hstep, hlen1, ↓reduceIte, Slice.drop]
        have hs2_val : (Slice.from (ex1.rest.val.drop (Std.Usize.wrapping_add idx 1#usize).val)
            (by simp; omega)).val = tail := by
          rw [Slice.from_val, hstep, hex1_val, hidx]
          have h : (bytesOfChars cs ++ 34#u8 :: tail).drop (bytesOfChars cs).length = 34#u8 :: tail :=
            List.drop_left
          exact list_drop_succ_of_drop_cons h
        simp only [hutf, core.result.Result.ok, Std.bind_ok, hs2_ok] at hok2
        have hinj := Result.ok_injective hok2
        simp only [Prod.mk.injEq] at hinj
        obtain ⟨hraw_opt, rfl⟩ := hinj
        have hraw_eq := Option.some.inj hraw_opt
        rw [← hraw_eq]
        refine ⟨cs, tail, hplain, ?_, hs1_val, stringOfStr_bytesOfChars _ cs hs1_val, hs2_val⟩
        rw [hex1, hex1_val]; simp

/-- Distinction between the unescaped fast subset and full JSON: `Kernel.ingest.Exact.plain_string`
returns `none` whenever a backslash escape `\` (even a valid JSON escape accepted by
`Leap.Export.string` and `Kernel.json.string`) appears before the closing quote. -/
theorem ingest_plain_string_rejects_escaped (ex : Kernel.ingest.Exact)
    (pre : List Char) (tail : List Std.U8)
    (hplain : ∀ c ∈ pre, PlainChar c)
    (hrest : ex.rest.val = 34#u8 :: bytesOfChars pre ++ 92#u8 :: tail) :
    ∃ ex1 : Kernel.ingest.Exact,
      Kernel.ingest.Exact.plain_string ex = .ok (none, ex1) := by
  obtain ⟨ex1, hex1, hlit⟩ := ingest_exact_literal_quote_cons ex
    (bytesOfChars pre ++ 92#u8 :: tail) (by simpa using hrest)
  have hpend := ingest_plain_end_loop_rejects_bad ex1.rest 92#u8 (Or.inl rfl)
    (bytesOfChars pre) tail 0#usize (by simpa using hex1) (plainBytes_of_all_plainChar hplain)
  refine ⟨ex1, ?_⟩
  unfold Kernel.ingest.Exact.plain_string Kernel.ingest.plain_end
  simp [lift, hlit, hpend]

/-- On the unescaped `PlainChar` fast subset (within a record `< U32.max`),
`Kernel.ingest.Exact.plain_string`, `Kernel.json.string` + `Kernel.json.decode` (via the borrowed
`Cow.Borrowed` path), and `Leap.Export.string` all agree on both the decoded string and the exact
remaining suffix. -/
theorem ingest_plain_string_agrees_with_json (w64 : System.Platform.numBits = 64)
    (text : Str) (hrecord : text.val.length < U32.max)
    (cs rest : List Char) (hplain : ∀ c ∈ cs, PlainChar c)
    (htext : text.val = bytesOfChars ('"' :: cs ++ '"' :: rest)) :
    ∃ (raw : Str) (ex' : Kernel.ingest.Exact) (s_u32 e_u32 : Std.U32) (cursor' : Std.Usize),
      Leap.Export.string.run ('"' :: cs ++ '"' :: rest) = some (String.ofList cs, rest) ∧
      Kernel.ingest.Exact.plain_string { rest := text } = .ok (some raw, ex') ∧
      StdModel.stringOfStr raw = .ok (String.ofList cs) ∧
      ex'.rest.val = bytesOfChars rest ∧
      Kernel.json.string text 0#usize = .ok (.Ok (s_u32, e_u32, false), cursor') ∧
      text.val.drop cursor'.val = bytesOfChars rest ∧
      Kernel.json.decode text (.String s_u32 e_u32 false) = .ok (.Ok (.Borrowed raw)) := by
  have hrel : JsonStringBodyRel cs cs false :=
    (jsonStringBodyRel_unescaped_iff cs cs).mpr ⟨rfl, hplain⟩
  have hexp := (jsonStringBodyRel_iff_export_string ('"' :: cs ++ '"' :: rest)
    (String.ofList cs) rest).mpr ⟨cs, cs, false, rfl, rfl, hrel⟩
  have hrest_bytes : text.val = 34#u8 :: bytesOfChars cs ++ 34#u8 :: bytesOfChars rest := by
    simpa [List.cons_append, bytesOfChars_cons_cb, bytesOfChars_append, charBytes_quote] using htext
  obtain ⟨raw, ex', hps, hraw_val, hstr_ok, hex'_val⟩ :=
    ingest_plain_string_of_plain { rest := text } cs (bytesOfChars rest) hplain hrest_bytes
  have hlocal := u32_offset_bound_of_lt hrecord
  obtain ⟨s_u32, e_u32, cursor', hs, he, _, _, hsuf, hscan⟩ :=
    json_string_of_bodyRel text 0#usize hlocal hrel rest (by simpa using htext)
  have htext_split : text.val = bytesOfChars (['"'] ++ cs ++ ('"' :: rest)) := by
    simpa [List.cons_append] using htext
  have he_len : e_u32.val = (bytesOfChars (['"'] ++ cs)).length := by
    rw [he, bytesOfChars_append, bytesOfChars_cons_cb, bytesOfChars_nil, charBytes_quote]
    simp; omega
  obtain ⟨cow, hdec, _, hbor, _⟩ := json_decode_of_bodyRel w64 text ['"'] cs ('"' :: rest)
    htext_split s_u32 e_u32 (by rw [hs]; rfl) he_len hrel
  obtain ⟨rawSlice, rfl, hrawSlice_val⟩ := hbor rfl
  have hraw_eq : rawSlice = raw := Slice.ext rawSlice raw (by rw [hrawSlice_val, hraw_val])
  subst hraw_eq
  exact ⟨rawSlice, ex', s_u32, e_u32, cursor', hexp, hps, hstr_ok, hex'_val, hscan, hsuf, hdec⟩

end LeapRefinement.Reader
