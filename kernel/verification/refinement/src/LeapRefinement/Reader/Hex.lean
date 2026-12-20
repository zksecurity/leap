module

public import LeapRefinement.Export.Json

/-!
# Strict Lowercase Even-Length Hex Specification for ByteArray Literals

Pure specification and properties of strict lowercase even-length hexadecimal decoding after JSON
string unescaping:
- `hexLowerNibble?` accepts only `'0'..'9'` and `'a'..'f'`, rejecting uppercase `'A'..'F'`,
  whitespace, NUL, and non-ASCII scalars.
- `decodeHexChars` / `decodeHexBytes` and `encodeHexChars` / `encodeHexBytes` form a canonical
  roundtrip bijection between `List UInt8` and strict lowercase even-length hex strings (including
  empty `""` ↔ `[]` and arbitrary bytes `0x00..0xff`).
- `decodeJsonHexString` composes `Leap.Export.string` (JSON unescaping with suffix preservation)
  before `decodeHexBytes`, with positive and negative controls (JSON-escaped lowercase hex
  accepted; JSON-escaped uppercase hex, odd length, whitespace, and NUL rejected).
-/

@[expose] public section

namespace LeapRefinement.Reader

open Leap.Export

/-! ### Lowercase hex nibble decoding and encoding -/

/-- Decode one strict lowercase ASCII hexadecimal digit (`'0'..'9'`, `'a'..'f'`). -/
def hexLowerNibble? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Encode a nibble `n < 16` as a lowercase ASCII hexadecimal digit. -/
def hexLowerDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

theorem hexLowerNibble?_lt {c : Char} {n : Nat} (h : hexLowerNibble? c = some n) : n < 16 := by
  unfold hexLowerNibble? at h
  split at h
  · rename_i h1
    simp only [Option.some.injEq] at h
    have hle : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := h1
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at hle
    change c.toNat - 48 = n at h
    omega
  · split at h
    · rename_i h2
      simp only [Option.some.injEq] at h
      have hle : 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'f'.toNat := h2
      change 97 ≤ c.toNat ∧ c.toNat ≤ 102 at hle
      change c.toNat - 97 + 10 = n at h
      omega
    · cases h

theorem hexLowerNibble?_upper_none {c : Char} (hlo : 'A' ≤ c) (hhi : c ≤ 'F') :
    hexLowerNibble? c = none := by
  have h1 : 65 ≤ c.toNat := hlo
  have h2 : c.toNat ≤ 70 := hhi
  unfold hexLowerNibble?
  rw [ite_eq_right (by show ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57); omega)]
  rw [ite_eq_right (by show ¬(97 ≤ c.toNat ∧ c.toNat ≤ 102); omega)]

theorem hexLowerNibble?_nul_none : hexLowerNibble? '\x00' = none := by
  decide

theorem hexLowerNibble?_ws_none {c : Char} (h : isWhitespace c = true) :
    hexLowerNibble? c = none := by
  unfold isWhitespace at h
  have hc : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem hexLowerNibble?_nonAscii_none {c : Char} (h : 0x80 ≤ c.toNat) :
    hexLowerNibble? c = none := by
  unfold hexLowerNibble?
  rw [ite_eq_right (by show ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57); omega)]
  rw [ite_eq_right (by show ¬(97 ≤ c.toNat ∧ c.toNat ≤ 102); omega)]

private theorem char_toNat_ofNat_small {k : Nat} (hk : k < 0xd800) :
    (Char.ofNat k).toNat = k := by
  have hvalid : k.isValidChar := Or.inl hk
  simp only [Char.ofNat, hvalid, ↓reduceDIte, Char.ofNatAux, Char.toNat, UInt32.toNat,
    BitVec.toNat_ofNatLT]

theorem hexLowerNibble?_digit {n : Nat} (hn : n < 16) :
    hexLowerNibble? (hexLowerDigit n) = some n := by
  unfold hexLowerDigit hexLowerNibble?
  by_cases h10 : n < 10
  · rw [ite_eq_left h10]
    have hnat : (Char.ofNat ('0'.toNat + n)).toNat = 48 + n :=
      char_toNat_ofNat_small (by change 48 + n < 0xd800; omega)
    rw [ite_eq_left (by show 48 ≤ (Char.ofNat ('0'.toNat + n)).toNat ∧ (Char.ofNat ('0'.toNat + n)).toNat ≤ 57; omega)]
    congr 1; change (Char.ofNat ('0'.toNat + n)).toNat - 48 = n; omega
  · rw [ite_eq_right h10]
    have hnat : (Char.ofNat ('a'.toNat + (n - 10))).toNat = 97 + (n - 10) :=
      char_toNat_ofNat_small (by change 97 + (n - 10) < 0xd800; omega)
    rw [ite_eq_right (by show ¬(48 ≤ (Char.ofNat ('a'.toNat + (n - 10))).toNat ∧ (Char.ofNat ('a'.toNat + (n - 10))).toNat ≤ 57); omega)]
    rw [ite_eq_left (by show 97 ≤ (Char.ofNat ('a'.toNat + (n - 10))).toNat ∧ (Char.ofNat ('a'.toNat + (n - 10))).toNat ≤ 102; omega)]
    congr 1; change (Char.ofNat ('a'.toNat + (n - 10))).toNat - 97 + 10 = n; omega

theorem hexLowerDigit_of_nibble {c : Char} {n : Nat} (h : hexLowerNibble? c = some n) :
    hexLowerDigit n = c := by
  unfold hexLowerNibble? at h
  split at h
  · rename_i h1
    simp only [Option.some.injEq] at h
    have hle : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := h1
    change c.toNat - 48 = n at h
    unfold hexLowerDigit
    rw [ite_eq_left (by omega)]
    have heq : '0'.toNat + n = c.toNat := by change 48 + n = c.toNat; omega
    rw [heq]
    exact Char.ofNat_toNat c
  · split at h
    · rename_i h2
      simp only [Option.some.injEq] at h
      have hle : 97 ≤ c.toNat ∧ c.toNat ≤ 102 := h2
      change c.toNat - 97 + 10 = n at h
      unfold hexLowerDigit
      rw [ite_eq_right (by omega)]
      have heq : 'a'.toNat + (n - 10) = c.toNat := by change 97 + (n - 10) = c.toNat; omega
      rw [heq]
      exact Char.ofNat_toNat c
    · cases h

/-! ### Even-length strict lowercase hex string decoding and encoding -/

/-- Decode a list of characters as strict lowercase even-length hex bytes. -/
def decodeHexChars : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest =>
    match hexLowerNibble? hi, hexLowerNibble? lo, decodeHexChars rest with
    | some a, some b, some bs => some (UInt8.ofNat (a * 16 + b) :: bs)
    | _, _, _ => none

/-- Decode a Lean `String` as strict lowercase even-length hex bytes. -/
def decodeHexBytes (s : String) : Option (List UInt8) :=
  decodeHexChars s.toList

/-- Encode a byte list as its canonical lowercase even-length hex character list. -/
def encodeHexChars : List UInt8 → List Char
  | [] => []
  | b :: bs => hexLowerDigit (b.toNat / 16) :: hexLowerDigit (b.toNat % 16) :: encodeHexChars bs

/-- Encode a byte list as its canonical lowercase even-length hex `String`. -/
def encodeHexBytes (bs : List UInt8) : String :=
  String.ofList (encodeHexChars bs)

theorem decodeHexBytes_empty : decodeHexBytes "" = some [] := rfl

theorem decodeHexBytes_nul_byte : decodeHexBytes "00" = some [0] := by decide

theorem decodeHexChars_encodeHexChars :
    ∀ bs : List UInt8, decodeHexChars (encodeHexChars bs) = some bs
  | [] => rfl
  | b :: bs => by
    unfold encodeHexChars decodeHexChars
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    have hhi : b.toNat / 16 < 16 := by omega
    have hlo : b.toNat % 16 < 16 := by omega
    rw [hexLowerNibble?_digit hhi, hexLowerNibble?_digit hlo, decodeHexChars_encodeHexChars bs]
    dsimp only
    congr 1; congr 1
    have hrec : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
    rw [hrec]
    exact UInt8.ofNat_toNat

theorem decodeHexBytes_encodeHexBytes (bs : List UInt8) :
    decodeHexBytes (encodeHexBytes bs) = some bs := by
  unfold decodeHexBytes encodeHexBytes
  rw [String.toList_ofList]
  exact decodeHexChars_encodeHexChars bs

theorem encodeHexChars_decodeHexChars :
    ∀ {cs : List Char} {bs : List UInt8},
      decodeHexChars cs = some bs → encodeHexChars bs = cs
  | [], bs, h => by
    simp only [decodeHexChars, Option.some.injEq] at h
    subst h; rfl
  | [_], _, h => by simp [decodeHexChars] at h
  | hi :: lo :: rest, bs, h => by
    unfold decodeHexChars at h
    cases hhi : hexLowerNibble? hi with
    | none => simp [hhi] at h
    | some a =>
      cases hlo : hexLowerNibble? lo with
      | none => simp [hhi, hlo] at h
      | some b =>
        cases hrest : decodeHexChars rest with
        | none => simp [hhi, hlo, hrest] at h
        | some tl =>
          simp only [hhi, hlo, hrest, Option.some.injEq] at h
          subst h
          have ha : a < 16 := hexLowerNibble?_lt hhi
          have hb : b < 16 := hexLowerNibble?_lt hlo
          have hval : (UInt8.ofNat (a * 16 + b)).toNat = a * 16 + b := by
            simp [UInt8.toNat, UInt8.ofNat, Nat.mod_eq_of_lt (by omega : a * 16 + b < 256)]
          unfold encodeHexChars
          rw [hval]
          have hdiv : (a * 16 + b) / 16 = a := by omega
          have hmod : (a * 16 + b) % 16 = b := by omega
          rw [hdiv, hmod, hexLowerDigit_of_nibble hhi, hexLowerDigit_of_nibble hlo,
            encodeHexChars_decodeHexChars hrest]

theorem encodeHexBytes_decodeHexBytes {s : String} {bs : List UInt8}
    (h : decodeHexBytes s = some bs) : encodeHexBytes bs = s := by
  unfold encodeHexBytes
  rw [encodeHexChars_decodeHexChars h]
  exact String.ofList_toList

theorem decodeHexBytes_injective {s₁ s₂ : String} {bs : List UInt8}
    (h₁ : decodeHexBytes s₁ = some bs) (h₂ : decodeHexBytes s₂ = some bs) :
    s₁ = s₂ := by
  rw [← encodeHexBytes_decodeHexBytes h₁, ← encodeHexBytes_decodeHexBytes h₂]

theorem encodeHexChars_length :
    ∀ bs : List UInt8, (encodeHexChars bs).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [encodeHexChars, encodeHexChars_length bs]; omega

theorem decodeHexChars_length {cs : List Char} {bs : List UInt8}
    (h : decodeHexChars cs = some bs) : cs.length = 2 * bs.length := by
  rw [← encodeHexChars_decodeHexChars h]
  exact encodeHexChars_length bs

theorem decodeHexBytes_odd_none {s : String} (hodd : s.toList.length % 2 = 1) :
    decodeHexBytes s = none := by
  cases h : decodeHexBytes s with
  | none => rfl
  | some bs =>
    have hlen := decodeHexChars_length h
    omega

theorem decodeHexChars_mem_isSome :
    ∀ {cs : List Char} {bs : List UInt8},
      decodeHexChars cs = some bs → ∀ c ∈ cs, (hexLowerNibble? c).isSome = true
  | [], _, _, _, hc => by cases hc
  | [_], _, h, _, _ => by simp [decodeHexChars] at h
  | hi :: lo :: rest, bs, h, c, hc => by
    unfold decodeHexChars at h
    cases hhi : hexLowerNibble? hi with
    | none => simp [hhi] at h
    | some a =>
      cases hlo : hexLowerNibble? lo with
      | none => simp [hhi, hlo] at h
      | some b =>
        cases hrest : decodeHexChars rest with
        | none => simp [hhi, hlo, hrest] at h
        | some tl =>
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hmem
          · simp [hhi]
          · simp [hlo]
          · exact decodeHexChars_mem_isSome hrest c hmem

theorem decodeHexBytes_none_of_invalid_char {s : String} {c : Char}
    (hmem : c ∈ s.toList) (hinv : hexLowerNibble? c = none) :
    decodeHexBytes s = none := by
  cases h : decodeHexBytes s with
  | none => rfl
  | some bs =>
    have hs := decodeHexChars_mem_isSome h c hmem
    simp [hinv] at hs

theorem decodeHexBytes_upper_none {s : String} {c : Char}
    (hmem : c ∈ s.toList) (hlo : 'A' ≤ c) (hhi : c ≤ 'F') :
    decodeHexBytes s = none :=
  decodeHexBytes_none_of_invalid_char hmem (hexLowerNibble?_upper_none hlo hhi)

theorem decodeHexBytes_ws_none {s : String} {c : Char}
    (hmem : c ∈ s.toList) (hws : isWhitespace c = true) :
    decodeHexBytes s = none :=
  decodeHexBytes_none_of_invalid_char hmem (hexLowerNibble?_ws_none hws)

theorem decodeHexBytes_nul_none {s : String} (hmem : '\x00' ∈ s.toList) :
    decodeHexBytes s = none :=
  decodeHexBytes_none_of_invalid_char hmem hexLowerNibble?_nul_none

theorem decodeHexBytes_nonAscii_none {s : String} {c : Char}
    (hmem : c ∈ s.toList) (hhi : 0x80 ≤ c.toNat) :
    decodeHexBytes s = none :=
  decodeHexBytes_none_of_invalid_char hmem (hexLowerNibble?_nonAscii_none hhi)

theorem decodeHexChars_append :
    ∀ {cs₁ cs₂ : List Char} {bs₁ : List UInt8},
      decodeHexChars cs₁ = some bs₁ →
      decodeHexChars (cs₁ ++ cs₂) = (decodeHexChars cs₂).map (bs₁ ++ ·)
  | [], cs₂, bs₁, h => by
    simp only [decodeHexChars, Option.some.injEq] at h
    subst h
    cases h2 : decodeHexChars cs₂ <;> simp [h2]
  | [_], _, _, h => by simp [decodeHexChars] at h
  | hi :: lo :: rest, cs₂, bs₁, h => by
    unfold decodeHexChars at h
    cases hhi : hexLowerNibble? hi with
    | none => simp [hhi] at h
    | some a =>
      cases hlo : hexLowerNibble? lo with
      | none => simp [hhi, hlo] at h
      | some b =>
        cases hrest : decodeHexChars rest with
        | none => simp [hhi, hlo, hrest] at h
        | some tl =>
          simp only [hhi, hlo, hrest, Option.some.injEq] at h
          subst h
          simp only [List.cons_append]
          change (match hexLowerNibble? hi, hexLowerNibble? lo, decodeHexChars (rest ++ cs₂) with
            | some a, some b, some bs => some (UInt8.ofNat (a * 16 + b) :: bs)
            | _, _, _ => none) = _
          rw [hhi, hlo, decodeHexChars_append hrest]
          cases decodeHexChars cs₂ <;> rfl

/-! ### Composition with JSON string unescaping (`Leap.Export.string`) -/

/-- Parse a JSON string token via `Leap.Export.string` (preserving the remaining suffix), then
decode the resulting unescaped string as strict lowercase even-length hex bytes. -/
def decodeJsonHexString (input : List Char) : Option (List UInt8 × List Char) := do
  let (s, rest) ← Leap.Export.string.run input
  let bs ← decodeHexBytes s
  pure (bs, rest)

theorem decodeJsonHexString_eq (input : List Char) :
    decodeJsonHexString input =
      match Leap.Export.string.run input with
      | none => none
      | some (s, rest) => (decodeHexBytes s).map (fun bs => (bs, rest)) := by
  unfold decodeJsonHexString
  cases h1 : Leap.Export.string.run input with
  | none => rfl
  | some p =>
    cases h2 : decodeHexBytes p.1 <;> simp [h2]

private theorem export_string_run_quote (body rest : List Char) :
    Leap.Export.string.run ('"' :: body ++ rest) =
      ((Leap.Export.stringChars (rest.length + body.length + 1)).run (body ++ rest)).map
        (fun p => (String.ofList p.1, p.2)) := by
  have hlen : (body ++ rest).length + 1 = rest.length + body.length + 1 := by simp; omega
  unfold Leap.Export.string
  simp only [Leap.Export.expect, Leap.Export.next, StateT.run, bind, StateT.bind, pure,
    StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    List.cons_append, Option.bind_some, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [hlen]
  cases Leap.Export.stringChars (rest.length + body.length + 1) (body ++ rest) <;> rfl

private theorem stringChars_quote (f : Nat) (rest : List Char) :
    (Leap.Export.stringChars (f + 1)).run ('"' :: rest) = some ([], rest) := rfl

private theorem stringChars_step_plain (f : Nat) (c : Char) (tl : List Char)
    (hq : c ≠ '"') (hbs : c ≠ '\\') (hctrl : ¬ c.toNat < 0x20) :
    (Leap.Export.stringChars (f + 1)).run (c :: tl) =
      ((Leap.Export.stringChars f).run tl).map (fun p => (c :: p.1, p.2)) := by
  rw [Leap.Export.stringChars.eq_2]
  simp only [Leap.Export.next, StateT.run, bind, StateT.bind, pure, Option.bind_some]
  rw [ite_eq_right hctrl]
  simp only [StateT.bind, StateT.pure]
  cases Leap.Export.stringChars f tl <;> rfl

private theorem stringChars_step_esc (f : Nat) (tl tl' : List Char) (c : Char)
    (hesc : Leap.Export.escape.run tl = some (c, tl')) :
    (Leap.Export.stringChars (f + 1)).run ('\\' :: tl) =
      ((Leap.Export.stringChars f).run tl').map (fun p => (c :: p.1, p.2)) := by
  rw [Leap.Export.stringChars.eq_2]
  simp only [Leap.Export.next, StateT.run, bind, StateT.bind, pure, StateT.pure,
    Option.bind_some]
  simp only [StateT.run] at hesc
  rw [hesc, Option.bind_some]
  cases Leap.Export.stringChars f tl' <;> rfl

private theorem escape_run_u4 (a b c d : Char) (va vb vc vd : Nat) (tl : List Char)
    (ha : Leap.Export.hexValue a = some va) (hb : Leap.Export.hexValue b = some vb)
    (hc : Leap.Export.hexValue c = some vc) (hd : Leap.Export.hexValue d = some vd)
    (hlo : (((va * 16 + vb) * 16 + vc) * 16 + vd) < 0xD800) :
    Leap.Export.escape.run ('u' :: a :: b :: c :: d :: tl) =
      some (Char.ofNat (((va * 16 + vb) * 16 + vc) * 16 + vd), tl) := by
  unfold Leap.Export.escape Leap.Export.hex4 Leap.Export.charOf
  simp only [Leap.Export.next, StateT.run, bind, StateT.bind, pure, StateT.pure,
    Option.bind_some, ha, hb, hc, hd]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl hlo)]
  rfl

/-- JSON string unescaping occurs before strict lowercase hex decoding: `"\u0061\u0066"` unescapes
to `"af"` and decodes to `[0xaf]`, preserving the trailing suffix. -/
theorem decodeJsonHexString_escaped_lower_ok (rest : List Char) :
    decodeJsonHexString ("\"\\u0061\\u0066\"".toList ++ rest) = some ([0xaf], rest) := by
  have h1 : Leap.Export.string.run ("\"\\u0061\\u0066\"".toList ++ rest) = some ("af", rest) := by
    have hq := export_string_run_quote "\\u0061\\u0066\"".toList rest
    change Leap.Export.string.run ('"' :: "\\u0061\\u0066\"".toList ++ rest) = some ("af", rest)
    rw [hq]
    have he1 : Leap.Export.escape.run ('u' :: '0' :: '0' :: '6' :: '1' ::
        '\\' :: 'u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest) =
        some ('a', '\\' :: 'u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest) :=
      escape_run_u4 '0' '0' '6' '1' 0 0 6 1 _ (by decide) (by decide) (by decide) (by decide) (by omega)
    have he2 : Leap.Export.escape.run ('u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest) =
        some ('f', '"' :: rest) :=
      escape_run_u4 '0' '0' '6' '6' 0 0 6 6 _ (by decide) (by decide) (by decide) (by decide) (by omega)
    change ((Leap.Export.stringChars (rest.length + 13 + 1)).run
      ('\\' :: 'u' :: '0' :: '0' :: '6' :: '1' :: '\\' :: 'u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest)).map _ = _
    rw [stringChars_step_esc _ _ _ 'a' he1, stringChars_step_esc _ _ _ 'f' he2,
      stringChars_quote]
    rfl
  rw [decodeJsonHexString_eq, h1]
  have h2 : decodeHexBytes "af" = some [0xaf] := by decide
  simp [h2]

/-- JSON-escaped uppercase hex (`"\u0041\u0066"` → `"Af"`) is rejected after unescaping. -/
theorem decodeJsonHexString_escaped_upper_none (rest : List Char) :
    decodeJsonHexString ("\"\\u0041\\u0066\"".toList ++ rest) = none := by
  have h1 : Leap.Export.string.run ("\"\\u0041\\u0066\"".toList ++ rest) = some ("Af", rest) := by
    have hq := export_string_run_quote "\\u0041\\u0066\"".toList rest
    change Leap.Export.string.run ('"' :: "\\u0041\\u0066\"".toList ++ rest) = some ("Af", rest)
    rw [hq]
    have he1 : Leap.Export.escape.run ('u' :: '0' :: '0' :: '4' :: '1' ::
        '\\' :: 'u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest) =
        some ('A', '\\' :: 'u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest) :=
      escape_run_u4 '0' '0' '4' '1' 0 0 4 1 _ (by decide) (by decide) (by decide) (by decide) (by omega)
    have he2 : Leap.Export.escape.run ('u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest) =
        some ('f', '"' :: rest) :=
      escape_run_u4 '0' '0' '6' '6' 0 0 6 6 _ (by decide) (by decide) (by decide) (by decide) (by omega)
    change ((Leap.Export.stringChars (rest.length + 13 + 1)).run
      ('\\' :: 'u' :: '0' :: '0' :: '4' :: '1' :: '\\' :: 'u' :: '0' :: '0' :: '6' :: '6' :: '"' :: rest)).map _ = _
    rw [stringChars_step_esc _ _ _ 'A' he1, stringChars_step_esc _ _ _ 'f' he2,
      stringChars_quote]
    rfl
  rw [decodeJsonHexString_eq, h1]
  have h2 : decodeHexBytes "Af" = none := by decide
  simp [h2]

/-- Empty JSON string `""` decodes to the empty byte list `[]`, preserving the suffix. -/
theorem decodeJsonHexString_empty_ok (rest : List Char) :
    decodeJsonHexString ("\"\"".toList ++ rest) = some ([], rest) := by
  have h1 : Leap.Export.string.run ("\"\"".toList ++ rest) = some ("", rest) := by
    have hq := export_string_run_quote "\"".toList rest
    change Leap.Export.string.run ('"' :: "\"".toList ++ rest) = some ("", rest)
    rw [hq]
    change ((Leap.Export.stringChars (rest.length + 1 + 1)).run ('"' :: rest)).map _ = _
    rw [stringChars_quote]; rfl
  rw [decodeJsonHexString_eq, h1]
  rfl

/-- Odd-length hex `"0"` is rejected. -/
theorem decodeJsonHexString_odd_none (rest : List Char) :
    decodeJsonHexString ("\"0\"".toList ++ rest) = none := by
  have h1 : Leap.Export.string.run ("\"0\"".toList ++ rest) = some ("0", rest) := by
    have hq := export_string_run_quote "0\"".toList rest
    change Leap.Export.string.run ('"' :: "0\"".toList ++ rest) = some ("0", rest)
    rw [hq]
    change ((Leap.Export.stringChars (rest.length + 2 + 1)).run ('0' :: '"' :: rest)).map _ = _
    rw [stringChars_step_plain _ '0' ('"' :: rest) (by decide) (by decide) (by decide),
      stringChars_quote]
    rfl
  rw [decodeJsonHexString_eq, h1]
  rfl

/-- Escaped NUL inside hex (`"\u0000\u0000"`) unescapes to two NUL characters and is rejected. -/
theorem decodeJsonHexString_escaped_nul_none (rest : List Char) :
    decodeJsonHexString ("\"\\u0000\\u0000\"".toList ++ rest) = none := by
  have h1 : Leap.Export.string.run ("\"\\u0000\\u0000\"".toList ++ rest) =
      some (String.ofList ['\x00', '\x00'], rest) := by
    have hq := export_string_run_quote "\\u0000\\u0000\"".toList rest
    change Leap.Export.string.run ('"' :: "\\u0000\\u0000\"".toList ++ rest) =
      some (String.ofList ['\x00', '\x00'], rest)
    rw [hq]
    have he1 : Leap.Export.escape.run ('u' :: '0' :: '0' :: '0' :: '0' ::
        '\\' :: 'u' :: '0' :: '0' :: '0' :: '0' :: '"' :: rest) =
        some ('\x00', '\\' :: 'u' :: '0' :: '0' :: '0' :: '0' :: '"' :: rest) :=
      escape_run_u4 '0' '0' '0' '0' 0 0 0 0 _ (by decide) (by decide) (by decide) (by decide) (by omega)
    have he2 : Leap.Export.escape.run ('u' :: '0' :: '0' :: '0' :: '0' :: '"' :: rest) =
        some ('\x00', '"' :: rest) :=
      escape_run_u4 '0' '0' '0' '0' 0 0 0 0 _ (by decide) (by decide) (by decide) (by decide) (by omega)
    change ((Leap.Export.stringChars (rest.length + 13 + 1)).run
      ('\\' :: 'u' :: '0' :: '0' :: '0' :: '0' :: '\\' :: 'u' :: '0' :: '0' :: '0' :: '0' :: '"' :: rest)).map _ = _
    rw [stringChars_step_esc _ _ _ '\x00' he1, stringChars_step_esc _ _ _ '\x00' he2,
      stringChars_quote]
    rfl
  rw [decodeJsonHexString_eq, h1]
  have h2 : decodeHexBytes (String.ofList ['\x00', '\x00']) = none := by decide
  simp [h2]

end LeapRefinement.Reader
