module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.JsonString
public import LeapRefinement.Reader.JsonObject
public import LeapRefinement.Reader.Records

/-!
# Extracted JSON Number Scanner and Caller Invariants

Proves record-local parser invariants for `Kernel.json.skip_whitespace`,
`Kernel.json.number`, and the number-dispatch / top-level number cases of
`Kernel.json.Document.value` and `Kernel.json.Document.parse` directly against the extracted
`Kernel.Funs` bodies (no axioms beyond the extraction boundary, no opaque fast-path assumptions;
recursive object/array/string document parsing is proved in `LeapRefinement.Reader.Document`):

- **Whitespace scanner (`Kernel.json.skip_whitespace`)**: exact total specification advancing
  over JSON whitespace bytes (`' '`, `'\t'`, `'\n'`, `'\r'`) without wrapping.
- **Digit run scanner (`Kernel.json.number`'s inner closure)**: exact total specification
  consuming the maximal contiguous run of ASCII digits `'0'..'9'`.
- **Number grammar (`JsonNumberParts`, `JsonNumberGrammar`)**: exact soundness and
  completeness of `Kernel.json.number` covering optional `'-'`, non-empty integer digits with
  the RFC 8259 leading-zero rule (`CanonicalNatDigits`), optional fraction `'.'` + digits,
  optional exponent `'e'`/`'E'` + optional `'+'`/`'-'` + digits, and maximal-munch delimiter
  boundaries.
- **Non-empty spans, UTF-8 boundaries, and natural-index safety**: every `Item.Number s e`
  produced by `Kernel.json.number` has a non-empty span `s < e` of pure ASCII bytes (ruling
  out the synthetic empty-slice panic `json_as_natural_empty_number_panics` from
  `Reader.JsonObject`); on valid UTF-8 input (`v.text.val = bytesOfChars textCs`), both `s`
  and `e` are UTF-8 character boundaries (`NumberSliceAt`), whenever all bytes of the span
  are ASCII digits `CanonicalNatDigits` and `ValueNaturalDigits` hold and `Kernel.ingest.index`
  succeeds without panicking, and whenever the number carries a minus sign, fraction, or
  exponent `Kernel.json.Value.natural_digits` and `Kernel.ingest.index` concretely return
  `.ok (.Err _)`.
- **Caller dispatch and top-level `Document.parse`**: proves `Document.value` number dispatch,
  top-level `Document.parse` acceptance/rejection of numbers and trailing delimiters (alongside
  `json_document_parse_rejects_ge_u32_max` from `Reader.JsonString`), and concrete controls on
  actual UTF-8 `toStr` inputs kept distinct from synthetic `Item.Number` controls in
  `Reader.JsonObject`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Byte Predicates and Low-Level Slice / UTF-8 Boundary Helpers -/

/-- RFC 8259 JSON whitespace bytes (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isJsonWs (b : Std.U8) : Bool :=
  b == 32#u8 || b == 9#u8 || b == 10#u8 || b == 13#u8

/-- ASCII decimal digit predicate (`'0'..'9'`, bytes `48..57`). -/
def isAsciiDigit (b : Std.U8) : Bool :=
  decide (48 ≤ b.val ∧ b.val ≤ 57)

private theorem u32_max_eq : U32.max = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]

private theorem usize_max_eq (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem usize_wrapping_add_one (w64 : System.Platform.numBits = 64)
    (c : Std.Usize) (hlt : c.val + 1 < 2 ^ 64) :
    (Std.Usize.wrapping_add c 1#usize).val = c.val + 1 := by
  simp only [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size,
    UScalarTy.numBits, w64]
  have h1 : (1#usize).val = 1 := rfl
  rw [h1]
  exact Nat.mod_eq_of_lt hlt

private theorem usize_wrapping_sub_eq (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (hle : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have ha : a.val < 2 ^ 64 := by
    have := a.hBounds; simpa [UScalarTy.numBits, w64] using this
  simp only [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, UScalar.size,
    UScalarTy.numBits, w64]
  omega

private theorem usize_cast_u32_val (c : Std.Usize) (hlt : c.val < 2 ^ 32) :
    (UScalar.cast .U32 c).val = c.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt hlt

private theorem u32_cast_usize_val' (w64 : System.Platform.numBits = 64) (u : Std.U32) :
    (UScalar.cast .Usize u).val = u.val := by
  have hlt : u.val < 2 ^ 32 := by
    have := u.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, w64]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact evaluation of `core.slice.Slice.get` at a `Usize` index. -/
theorem slice_get_usize_eq {T : Type _} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i =
      .ok s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
  dsimp only
  rfl

private theorem option_u8_beq_some (b c : Std.U8) :
    ((some b : Option Std.U8) == some c) = (b == c) := rfl

private theorem option_u8_eq_some (o : Option Std.U8) (c : Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some c) =
      .ok (o == some c) := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq
    core.cmp.PartialEqShared core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU8
  cases o with
  | none => rfl
  | some b =>
    dsimp only
    unfold core.cmp.impls.PartialEqU8.eq liftFun2
    congr 1
    rw [option_u8_beq_some]
    by_cases h : b = c
    · subst h; simp
    · simp [h, beq_false_of_ne h]

private theorem slice_index_usize_u8_eq (s : Slice Std.U8) (i : Std.Usize) {b : Std.U8}
    (hb : s.val[i.val]? = some b) :
    Slice.index_usize s i = .ok b := by
  unfold Slice.index_usize
  have hx : s[i]? = some b := hb
  rw [hx]

private theorem u32_bound_short' (s : String) (h : s.toByteArray.size ≤ 64) :
    s.toByteArray.size ≤ U32.max := by
  have hmax := u32_max_eq
  omega

private theorem list_slice_drop_take_len {α : Type _} (l : List α) (a b : Nat)
    (hab : a ≤ b) (hbl : b ≤ l.length) :
    ((l.drop a).take (b - a)).length = b - a := by
  simp only [List.length_take, List.length_drop]
  omega

private theorem list_drop_take_append {α : Type _} (l : List α) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (l.drop a).take (c - a) = (l.drop a).take (b - a) ++ (l.drop b).take (c - b) := by
  have hsplit : c - a = (b - a) + (c - b) := by omega
  rw [hsplit, List.take_add, List.drop_drop]
  have hadd : a + (b - a) = b := by omega
  rw [hadd]

private theorem list_drop_take_one {α : Type _} (l : List α) (a : Nat) {x : α}
    (hx : l[a]? = some x) :
    (l.drop a).take 1 = [x] := by
  have hlt : a < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  rw [List.drop_eq_getElem_cons hlt]
  have heq : l[a]'hlt = x := by
    have h1 := List.getElem?_eq_getElem hlt
    rw [hx] at h1
    exact (Option.some.inj h1).symm
  rw [heq]
  rfl

private theorem list_drop_take_getElem_mem {α : Type _} {l : List α} {a b : Nat}
    (hab : a ≤ b) (hbl : b ≤ l.length)
    {P : α → Prop}
    (hP : ∀ k (hk : k < l.length), a ≤ k → k < b → P (l[k]'hk)) :
    ∀ x ∈ (l.drop a).take (b - a), P x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj_lt : j < b - a := by
    simp only [List.length_take, List.length_drop] at hj; omega
  rw [List.getElem_take, List.getElem_drop]
  exact hP (a + j) (by omega) (by omega) (by omega)

/-- Any position pointing at an ASCII byte (`< 0x80`) is a UTF-8 character boundary. -/
theorem charBoundary_of_ascii_byte (s : Str) (i : Nat) {b : Std.U8}
    (hb : s.val[i]? = some b) (hascii : b.val < 0x80) :
    StdModel.charBoundary s i = true := by
  unfold StdModel.charBoundary
  by_cases hlen : i = s.val.length
  · rw [ite_eq_left hlen]
  · rw [ite_eq_right hlen, hb]
    exact decide_eq_true (Or.inl hascii)

/-- In `bytesOfChars cs`, every position immediately following an ASCII byte (`< 0x80`) is a
UTF-8 character boundary (either end-of-slice or the leading byte of the next UTF-8 scalar). -/
private theorem bytesOfChars_not_cont_after_ascii :
    ∀ (cs : List Char) (i : Nat) (bprev : Std.U8),
      (bytesOfChars cs)[i]? = some bprev →
      bprev.val < 0x80 →
      ∀ bnext, (bytesOfChars cs)[i + 1]? = some bnext →
        bnext.val < 0x80 ∨ 0xC0 ≤ bnext.val
  | [], i, _, hprev, _, _, _ => by
    simp [bytesOfChars] at hprev
  | c :: rest, i, bprev, hprev, hascii, bnext, hnext => by
    rw [bytesOfChars_cons] at hprev hnext
    by_cases hc : c.toNat < 0x80
    · rw [bytesOfChars_ascii hc] at hprev hnext
      cases i with
      | zero =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hnext
        cases rest with
        | nil => simp [bytesOfChars] at hnext
        | cons c2 rest2 =>
          rw [bytesOfChars_cons] at hnext
          obtain ⟨b0, bs0, hbc2, hlead⟩ := bytesOfChars_head_nonContinuation c2
          rw [hbc2] at hnext
          simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hnext
          subst hnext
          exact hlead
      | succ i' =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at hprev hnext
        exact bytesOfChars_not_cont_after_ascii rest i' bprev hprev hascii bnext hnext
    · have hge80 : ∀ b ∈ bytesOfChars [c], 0x80 ≤ b.val :=
        bytesOfChars_nonAscii_mem (by omega)
      have hge_len : (bytesOfChars [c]).length ≤ i := by
        by_contra hlt
        have hlt' : i < (bytesOfChars [c]).length := by omega
        rw [List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt'] at hprev
        have heq := Option.some.inj hprev
        have := hge80 bprev (heq ▸ List.getElem_mem hlt')
        omega
      rw [List.getElem?_append_right hge_len] at hprev
      rw [List.getElem?_append_right (by omega : (bytesOfChars [c]).length ≤ i + 1)] at hnext
      have hsub : i + 1 - (bytesOfChars [c]).length = (i - (bytesOfChars [c]).length) + 1 := by omega
      rw [hsub] at hnext
      exact bytesOfChars_not_cont_after_ascii rest (i - (bytesOfChars [c]).length) bprev
        hprev hascii bnext hnext

/-- In any valid UTF-8 `Str` (`s.val = bytesOfChars cs`), every position `e` with `0 < e ≤ s.val.length`
immediately following an ASCII byte is a UTF-8 character boundary. -/
theorem charBoundary_after_ascii_in_utf8 (s : Str) (cs : List Char)
    (hs : s.val = bytesOfChars cs) (e : Nat) (hpos : 0 < e) (hle : e ≤ s.val.length)
    (hascii : (s.val[e - 1]'(by omega)).val < 0x80) :
    StdModel.charBoundary s e = true := by
  unfold StdModel.charBoundary
  by_cases heq : e = s.val.length
  · rw [ite_eq_left heq]
  · rw [ite_eq_right heq]
    have hlt : e < s.val.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    apply decide_eq_true
    have hprev : (bytesOfChars cs)[e - 1]? = some (s.val[e - 1]'(by omega)) := by
      rw [← hs, List.getElem?_eq_getElem (by omega)]
    have hnext : (bytesOfChars cs)[(e - 1) + 1]? = some (s.val[e]'hlt) := by
      rw [Nat.sub_add_cancel hpos, ← hs, List.getElem?_eq_getElem hlt]
    exact bytesOfChars_not_cont_after_ascii cs (e - 1) _ hprev hascii _ hnext

/-! ## Section 2: Extracted `Kernel.json.skip_whitespace` -/

private theorem skip_whitespace_loop_spec (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (cursor : Std.Usize),
      cursor.val + rem = bytes.val.length →
      ∃ cursor' : Std.Usize,
        Kernel.json.skip_whitespace_loop bytes cursor = .ok cursor' ∧
        cursor.val ≤ cursor'.val ∧
        cursor'.val ≤ bytes.val.length ∧
        (∀ k (hk : k < bytes.val.length), cursor.val ≤ k → k < cursor'.val →
          isJsonWs (bytes.val[k]'hk) = true) ∧
        (∀ b, bytes.val[cursor'.val]? = some b → isJsonWs b = false)
  | 0, cursor, hrem => by
    have hnone : bytes.val[cursor.val]? = none := List.getElem?_eq_none (by omega)
    refine ⟨cursor, ?_, Nat.le_refl _, by omega, fun k _ h1 h2 => by omega,
      fun b hb => by rw [hnone] at hb; cases hb⟩
    rw [Kernel.json.skip_whitespace_loop.eq_def, slice_get_usize_eq, Std.bind_ok, hnone]
    dsimp only
    rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
  | rem' + 1, cursor, hrem => by
    have hlt : cursor.val < bytes.val.length := by omega
    obtain ⟨b, hsome⟩ : ∃ b, bytes.val[cursor.val]? = some b := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hb_eq : bytes.val[cursor.val]'hlt = b := by
      have h1 := List.getElem?_eq_getElem hlt
      rw [hsome] at h1
      exact (Option.some.inj h1).symm
    cases hws : isJsonWs b with
    | false =>
      have hne : b ≠ 32#u8 ∧ b ≠ 9#u8 ∧ b ≠ 10#u8 ∧ b ≠ 13#u8 := by
        unfold isJsonWs at hws
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hws
        exact ⟨hws.1.1.1, hws.1.1.2, hws.1.2, hws.2⟩
      refine ⟨cursor, ?_, Nat.le_refl _, by omega, fun k _ h1 h2 => by omega,
        fun b' hb' => by rw [hsome] at hb'; cases Option.some.inj hb'; exact hws⟩
      rw [Kernel.json.skip_whitespace_loop.eq_def, slice_get_usize_eq, Std.bind_ok, hsome]
      dsimp only
      split
      · exact absurd rfl hne.1
      · exact absurd rfl hne.2.1
      · exact absurd rfl hne.2.2.1
      · exact absurd rfl hne.2.2.2
      · rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
    | true =>
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      let cursor1 := Std.Usize.wrapping_add cursor 1#usize
      obtain ⟨cursor', hih, hle1, hle2, hall, hstop⟩ :=
        skip_whitespace_loop_spec w64 bytes hlen rem' cursor1 (by simp [cursor1, hadd]; omega)
      have hor : b = 32#u8 ∨ b = 9#u8 ∨ b = 10#u8 ∨ b = 13#u8 := by
        unfold isJsonWs at hws
        simp only [Bool.or_eq_true, beq_iff_eq] at hws
        rcases hws with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      refine ⟨cursor', ?_, by simp [cursor1, hadd] at hle1; omega, hle2, ?_, hstop⟩
      · rw [Kernel.json.skip_whitespace_loop.eq_def, slice_get_usize_eq, Std.bind_ok, hsome]
        dsimp only
        split
        · rw [Std.bind_ok, ite_eq_left rfl]; dsimp only [lift]; rw [Std.bind_ok]; exact hih
        · rw [Std.bind_ok, ite_eq_left rfl]; dsimp only [lift]; rw [Std.bind_ok]; exact hih
        · rw [Std.bind_ok, ite_eq_left rfl]; dsimp only [lift]; rw [Std.bind_ok]; exact hih
        · rw [Std.bind_ok, ite_eq_left rfl]; dsimp only [lift]; rw [Std.bind_ok]; exact hih
        · rename_i h32 h9 h10 h13
          rcases hor with rfl | rfl | rfl | rfl
          · exact absurd rfl h32
          · exact absurd rfl h9
          · exact absurd rfl h10
          · exact absurd rfl h13
      · intro k hk hge hlt'
        by_cases hkeq : k = cursor.val
        · subst hkeq; rw [hb_eq]; exact hws
        · exact hall k hk (by simp [cursor1, hadd]; omega) hlt'

/-- Exact total specification of `Kernel.json.skip_whitespace` on any slice of length `< 2^32`. -/
theorem json_skip_whitespace_spec (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length) :
    ∃ cursor' : Std.Usize,
      Kernel.json.skip_whitespace bytes cursor = .ok cursor' ∧
      cursor.val ≤ cursor'.val ∧
      cursor'.val ≤ bytes.val.length ∧
      (∀ k (hk : k < bytes.val.length), cursor.val ≤ k → k < cursor'.val →
        isJsonWs (bytes.val[k]'hk) = true) ∧
      (∀ b, bytes.val[cursor'.val]? = some b → isJsonWs b = false) :=
  skip_whitespace_loop_spec w64 bytes hlen (bytes.val.length - cursor.val) cursor (by omega)

/-- Corollary: `skip_whitespace` is a no-op when the current byte is not JSON whitespace
(or at EOF). -/
theorem json_skip_whitespace_at_non_ws (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (hnon : ∀ b, bytes.val[cursor.val]? = some b → isJsonWs b = false) :
    Kernel.json.skip_whitespace bytes cursor = .ok cursor := by
  obtain ⟨cursor', hok, hle1, hle2, hall, _⟩ := json_skip_whitespace_spec w64 bytes hlen cursor hcur
  have heq : cursor' = cursor := by
    apply UScalar.eq_of_val_eq
    by_contra hne
    have hlt : cursor.val < cursor'.val := by omega
    have hlt_len : cursor.val < bytes.val.length := by omega
    have hws := hall cursor.val hlt_len (Nat.le_refl _) hlt
    have hnws := hnon _ (List.getElem?_eq_getElem hlt_len)
    rw [hws] at hnws; cases hnws
  rwa [heq] at hok

/-- Corollary: if `bytes.val.drop cursor.val = ws ++ rest` where every byte in `ws` is JSON
whitespace and `rest.head?` is not JSON whitespace, `skip_whitespace` lands exactly at
`cursor.val + ws.length`. -/
theorem json_skip_whitespace_exact (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (ws rest : List Std.U8)
    (hdrop : bytes.val.drop cursor.val = ws ++ rest)
    (hws : ∀ b ∈ ws, isJsonWs b = true)
    (hstop : ∀ b, rest.head? = some b → isJsonWs b = false) :
    ∃ cursor' : Std.Usize,
      Kernel.json.skip_whitespace bytes cursor = .ok cursor' ∧
      cursor'.val = cursor.val + ws.length := by
  obtain ⟨cursor', hok, hle1, hle2, hall, hstop'⟩ :=
    json_skip_whitespace_spec w64 bytes hlen cursor hcur
  have hlen_drop : bytes.val.length - cursor.val = ws.length + rest.length := by
    have := congrArg List.length hdrop
    simpa [List.length_drop, List.length_append] using this
  have hget_add : ∀ j, bytes.val[cursor.val + j]? = (ws ++ rest)[j]? := by
    intro j
    rw [← hdrop, List.getElem?_drop]
  have hval : cursor'.val = cursor.val + ws.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hj : cursor'.val - cursor.val < ws.length := by omega
      have hidx : bytes.val[cursor'.val]? = some (ws[cursor'.val - cursor.val]'hj) := by
        have h1 := hget_add (cursor'.val - cursor.val)
        have h2 : cursor.val + (cursor'.val - cursor.val) = cursor'.val := by omega
        rw [h2] at h1
        rw [h1, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      have h1 := hstop' _ hidx
      have h2 := hws _ (List.getElem_mem hj)
      rw [h1] at h2; cases h2
    · have hpos : cursor.val + ws.length < cursor'.val := hgt
      have hlt_len : cursor.val + ws.length < bytes.val.length := by omega
      have h1 := hall (cursor.val + ws.length) hlt_len (by omega) hpos
      have hidx : bytes.val[cursor.val + ws.length]? = rest.head? := by
        rw [hget_add ws.length, List.getElem?_append_right (Nat.le_refl _)]
        simp [List.head?_eq_getElem?]
      rw [List.getElem?_eq_getElem hlt_len] at hidx
      have h2 := hstop _ hidx.symm
      rw [h1] at h2; cases h2
  exact ⟨cursor', hok, hval⟩

/-! ## Section 3: Extracted Digit-Run Scanner (`json.number`'s Inner Closure) -/

private theorem number_digits_loop_spec (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (cursor : Std.Usize),
      cursor.val + rem = bytes.val.length →
      ∃ cursor' : Std.Usize,
        Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call_loop
          bytes cursor = .ok cursor' ∧
        cursor.val ≤ cursor'.val ∧
        cursor'.val ≤ bytes.val.length ∧
        (∀ k (hk : k < bytes.val.length), cursor.val ≤ k → k < cursor'.val →
          48 ≤ (bytes.val[k]'hk).val ∧ (bytes.val[k]'hk).val ≤ 57) ∧
        (∀ b, bytes.val[cursor'.val]? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57))
  | 0, cursor, hrem => by
    have hnone : bytes.val[cursor.val]? = none := List.getElem?_eq_none (by omega)
    refine ⟨cursor, ?_, Nat.le_refl _, by omega, fun k _ h1 h2 => by omega,
      fun b hb => by rw [hnone] at hb; cases hb⟩
    rw [Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call_loop.eq_def,
      slice_get_usize_eq, Std.bind_ok, hnone]
    simp only [core.option.Option.is_some_and_none, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  | rem' + 1, cursor, hrem => by
    have hlt : cursor.val < bytes.val.length := by omega
    let b := bytes.val[cursor.val]'hlt
    have hsome : bytes.val[cursor.val]? = some b := List.getElem?_eq_getElem hlt
    by_cases hdig : 48 ≤ b.val ∧ b.val ≤ 57
    · have hadd := usize_wrapping_add_one w64 cursor (by omega)
      let cursor1 := Std.Usize.wrapping_add cursor 1#usize
      obtain ⟨cursor', hih, hle1, hle2, hall, hstop⟩ :=
        number_digits_loop_spec w64 bytes hlen rem' cursor1 (by simp [cursor1, hadd]; omega)
      refine ⟨cursor', ?_, by simp [cursor1, hadd] at hle1; omega, hle2, ?_, hstop⟩
      · rw [Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call_loop.eq_def,
          slice_get_usize_eq, Std.bind_ok, hsome, core.option.Option.is_some_and_some]
        unfold Kernel.core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
          core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once
        dsimp only
        rw [decide_eq_true hdig, Std.bind_ok, ite_eq_left rfl]
        dsimp only [lift]
        rw [Std.bind_ok]
        exact hih
      · intro k hk hge hlt'
        by_cases hkeq : k = cursor.val
        · subst hkeq; exact hdig
        · exact hall k hk (by simp [cursor1, hadd]; omega) hlt'
    · refine ⟨cursor, ?_, Nat.le_refl _, by omega, fun k _ h1 h2 => by omega,
        fun b' hb' => by rw [hsome] at hb'; cases Option.some.inj hb'; exact hdig⟩
      rw [Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call_loop.eq_def,
        slice_get_usize_eq, Std.bind_ok, hsome, core.option.Option.is_some_and_some]
      unfold Kernel.core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool
        core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once
      dsimp only
      rw [decide_eq_false hdig, Std.bind_ok, ite_eq_right Bool.false_ne_true]

/-- Exact total specification of `Kernel.json.number`'s digit-run helper closure:
consumes the maximal contiguous run of ASCII digits starting at `cursor` and returns
`(count, cursor')` with `count = cursor' - cursor`. -/
theorem json_number_digits_spec (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length) :
    ∃ (count cursor' : Std.Usize),
      Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor =
        .ok (count, cursor') ∧
      cursor.val ≤ cursor'.val ∧
      cursor'.val ≤ bytes.val.length ∧
      count.val = cursor'.val - cursor.val ∧
      (∀ k (hk : k < bytes.val.length), cursor.val ≤ k → k < cursor'.val →
        48 ≤ (bytes.val[k]'hk).val ∧ (bytes.val[k]'hk).val ≤ 57) ∧
      (∀ b, bytes.val[cursor'.val]? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57)) := by
  obtain ⟨cursor', hloop, hle1, hle2, hall, hstop⟩ :=
    number_digits_loop_spec w64 bytes hlen (bytes.val.length - cursor.val) cursor (by omega)
  have hsub := usize_wrapping_sub_eq w64 cursor' cursor hle1
  refine ⟨Std.Usize.wrapping_sub cursor' cursor, cursor', ?_, hle1, hle2, hsub, hall, hstop⟩
  unfold Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call
  rw [hloop, Std.bind_ok]
  dsimp only [lift]
  rw [Std.bind_ok]

/-- Exact digit-run corollary when `bytes.val.drop cursor.val = ds ++ rest` with all bytes in
`ds` ASCII digits and `rest.head?` not an ASCII digit. -/
private theorem json_number_digits_exact (w64 : System.Platform.numBits = 64)
    (bytes : Slice Std.U8) (hlen : bytes.val.length < 2 ^ 32)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (ds rest : List Std.U8)
    (hdrop : bytes.val.drop cursor.val = ds ++ rest)
    (hds : ∀ b ∈ ds, 48 ≤ b.val ∧ b.val ≤ 57)
    (hstop : ∀ b, rest.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57)) :
    ∃ (count cursor' : Std.Usize),
      Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor =
        .ok (count, cursor') ∧
      count.val = ds.length ∧
      cursor'.val = cursor.val + ds.length := by
  obtain ⟨count, cursor', hcall, hle1, hle2, hcnt, hall, hstop'⟩ :=
    json_number_digits_spec w64 bytes hlen cursor hcur
  have hlen_drop : bytes.val.length - cursor.val = ds.length + rest.length := by
    have := congrArg List.length hdrop
    simpa [List.length_drop, List.length_append] using this
  have hget_add : ∀ j, bytes.val[cursor.val + j]? = (ds ++ rest)[j]? := by
    intro j; rw [← hdrop, List.getElem?_drop]
  have hval : cursor'.val = cursor.val + ds.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hj : cursor'.val - cursor.val < ds.length := by omega
      have hidx : bytes.val[cursor'.val]? = some (ds[cursor'.val - cursor.val]'hj) := by
        have h1 := hget_add (cursor'.val - cursor.val)
        have h2 : cursor.val + (cursor'.val - cursor.val) = cursor'.val := by omega
        rw [h2] at h1
        rw [h1, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      exact hstop' _ hidx (hds _ (List.getElem_mem hj))
    · have hlt_len : cursor.val + ds.length < bytes.val.length := by omega
      have h1 := hall (cursor.val + ds.length) hlt_len (by omega) hgt
      have hidx : bytes.val[cursor.val + ds.length]? = rest.head? := by
        rw [hget_add ds.length, List.getElem?_append_right (Nat.le_refl _)]
        simp [List.head?_eq_getElem?]
      rw [List.getElem?_eq_getElem hlt_len] at hidx
      exact hstop _ hidx.symm h1
  exact ⟨count, cursor', hcall, by omega, hval⟩

/-! ## Section 4: RFC 8259 JSON Number Grammar and Exact `Kernel.json.number` Spec -/

/-- Decomposed parts of an RFC 8259 JSON number token. -/
structure JsonNumberParts where
  neg : Bool
  intDigits : List Std.U8
  fracDigits : Option (List Std.U8)
  expPart : Option (Std.U8 × Option Std.U8 × List Std.U8)

/-- Raw byte serialization of `JsonNumberParts`. -/
def JsonNumberParts.bytes (p : JsonNumberParts) : List Std.U8 :=
  (if p.neg then [45#u8] else []) ++
  p.intDigits ++
  (match p.fracDigits with | none => [] | some fs => 46#u8 :: fs) ++
  (match p.expPart with
    | none => []
    | some (e, sgn, es) => e :: (match sgn with | none => [] | some sb => [sb]) ++ es)

/-- Whether a `JsonNumberParts` carries no minus sign, no fraction, and no exponent. -/
def JsonNumberParts.isNatural (p : JsonNumberParts) : Bool :=
  !p.neg && p.fracDigits.isNone && p.expPart.isNone

/-- Validity of `JsonNumberParts` under the RFC 8259 number grammar (including the exact
leading-zero rule `CanonicalNatDigits` on `intDigits`). -/
def JsonNumberParts.Valid (p : JsonNumberParts) : Prop :=
  CanonicalNatDigits p.intDigits ∧
  (∀ fs, p.fracDigits = some fs → fs ≠ [] ∧ ∀ b ∈ fs, 48 ≤ b.val ∧ b.val ≤ 57) ∧
  (∀ e sgn es, p.expPart = some (e, sgn, es) →
    (e = 101#u8 ∨ e = 69#u8) ∧
    (∀ sb, sgn = some sb → sb = 43#u8 ∨ sb = 45#u8) ∧
    es ≠ [] ∧
    ∀ b ∈ es, 48 ≤ b.val ∧ b.val ≤ 57)

/-- A raw byte list conforms to the RFC 8259 JSON number grammar. -/
def JsonNumberGrammar (raw : List Std.U8) : Prop :=
  ∃ p : JsonNumberParts, p.Valid ∧ raw = p.bytes

/-- Maximal-munch stopping condition on the byte immediately following a JSON number `p`. -/
def JsonNumberBoundary (p : JsonNumberParts) (nextByte : Option Std.U8) : Prop :=
  (∀ b, nextByte = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57)) ∧
  (p.expPart = none → ∀ b, nextByte = some b → b ≠ 101#u8 ∧ b ≠ 69#u8) ∧
  (p.fracDigits = none → p.expPart = none → ∀ b, nextByte = some b → b ≠ 46#u8)

/-- Every valid JSON number is non-empty (`p.bytes ≠ []`). -/
theorem JsonNumberParts.bytes_ne_nil {p : JsonNumberParts} (hv : p.Valid) :
    p.bytes ≠ [] := by
  have hint_ne : p.intDigits ≠ [] := hv.1.1
  unfold JsonNumberParts.bytes
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_nil] at hlen
  exact hint_ne (List.eq_nil_of_length_eq_zero (by omega))

/-- Every byte in a valid JSON number is pure ASCII (`< 0x80`). -/
theorem JsonNumberParts.bytes_ascii {p : JsonNumberParts} (hv : p.Valid) :
    ∀ b ∈ p.bytes, b.val < 0x80 := by
  intro b hb
  unfold JsonNumberParts.bytes at hb
  simp only [List.mem_append] at hb
  rcases hb with ((hneg | hint) | hfrac) | hexp
  · cases hn : p.neg <;> simp [hn] at hneg
    subst hneg; decide
  · have := hv.1.2.1 b hint; omega
  · cases hf : p.fracDigits with
    | none => simp [hf] at hfrac
    | some fs =>
      simp only [hf, List.mem_cons] at hfrac
      rcases hfrac with rfl | hfs
      · decide
      · have := (hv.2.1 fs hf).2 b hfs; omega
  · cases he : p.expPart with
    | none => simp [he] at hexp
    | some t =>
      rcases t with ⟨eb, sgn, es⟩
      obtain ⟨heb, hsgn, _, hes⟩ := hv.2.2 eb sgn es he
      simp only [he, List.cons_append, List.mem_cons, List.mem_append] at hexp
      rcases hexp with rfl | (hs | hes_m)
      · rcases heb with rfl | rfl <;> decide
      · cases hsg : sgn with
        | none => simp [hsg] at hs
        | some sb =>
          simp only [hsg, List.mem_singleton] at hs
          subst hs
          rcases hsgn b hsg with rfl | rfl <;> decide
      · have := hes b hes_m; omega

/-- A valid JSON number consists solely of ASCII digits if and only if it has no minus sign,
no fraction, and no exponent. -/
theorem JsonNumberParts.all_digits_iff_isNatural {p : JsonNumberParts} (hv : p.Valid) :
    (∀ b ∈ p.bytes, 48 ≤ b.val ∧ b.val ≤ 57) ↔ p.isNatural = true := by
  constructor
  · intro hall
    have hneg : p.neg = false := by
      cases h : p.neg with
      | false => rfl
      | true =>
        have h45 : (45#u8 : Std.U8) ∈ p.bytes := by simp [JsonNumberParts.bytes, h]
        have := hall 45#u8 h45
        have hval : (45#u8).val = 45 := rfl
        omega
    have hfrac : p.fracDigits = none := by
      cases h : p.fracDigits with
      | none => rfl
      | some fs =>
        have h46 : (46#u8 : Std.U8) ∈ p.bytes := by simp [JsonNumberParts.bytes, h]
        have := hall 46#u8 h46
        have hval : (46#u8).val = 46 := rfl
        omega
    have hexp : p.expPart = none := by
      cases h : p.expPart with
      | none => rfl
      | some t =>
        rcases t with ⟨e, sgn, es⟩
        have he : e ∈ p.bytes := by simp [JsonNumberParts.bytes, h]
        have hbd := hall e he
        have hev := (hv.2.2 e sgn es h).1
        rcases hev with rfl | rfl
        · have hval : (101#u8).val = 101 := rfl; omega
        · have hval : (69#u8).val = 69 := rfl; omega
    simp [JsonNumberParts.isNatural, hneg, hfrac, hexp]
  · intro hnat
    simp only [JsonNumberParts.isNatural, Bool.and_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at hnat
    rcases hnat with ⟨⟨hneg, hfrac⟩, hexp⟩
    have hbytes : p.bytes = p.intDigits := by
      simp [JsonNumberParts.bytes, hneg, hfrac, hexp]
    rw [hbytes]
    exact hv.1.2.1

/-- When `p.Valid` and `p.isNatural = true`, `p.bytes = p.intDigits` and `CanonicalNatDigits p.bytes`. -/
theorem JsonNumberParts.canonical_of_isNatural {p : JsonNumberParts} (hv : p.Valid)
    (hnat : p.isNatural = true) :
    p.bytes = p.intDigits ∧ CanonicalNatDigits p.bytes := by
  simp only [JsonNumberParts.isNatural, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hnat
  rcases hnat with ⟨⟨hneg, hfrac⟩, hexp⟩
  have hbytes : p.bytes = p.intDigits := by
    simp [JsonNumberParts.bytes, hneg, hfrac, hexp]
  exact ⟨hbytes, hbytes ▸ hv.1⟩

/-- Soundness of `Kernel.json.number`: every `.ok (.Ok (s, e), cursor')` return on a slice
of length `< U32.max` yields a non-empty span `[cursor, cursor')` conforming to the exact
RFC 8259 number grammar (including `CanonicalNatDigits` on the integer part) and satisfying
the maximal-munch stopping boundary at `cursor'`. -/
theorem json_number_ok_spec (w64 : System.Platform.numBits = 64)
    {bytes : Slice Std.U8} (hlen : bytes.val.length < U32.max)
    {cursor cursor' : Std.Usize} (hcur : cursor.val ≤ bytes.val.length)
    {s e : Std.U32}
    (hok : Kernel.json.number bytes cursor = .ok (.Ok (s, e), cursor')) :
    s.val = cursor.val ∧
    e.val = cursor'.val ∧
    cursor.val < cursor'.val ∧
    cursor'.val ≤ bytes.val.length ∧
    let raw := (bytes.val.drop s.val).take (e.val - s.val)
    raw ≠ [] ∧
    ∃ p : JsonNumberParts,
      p.Valid ∧ raw = p.bytes ∧ JsonNumberBoundary p bytes.val[cursor'.val]? := by
  have hlen32 : bytes.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  unfold Kernel.json.number at hok
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok] at hok
  -- Step 1: optional leading '-'
  let neg : Bool := (bytes.val[cursor.val]? == some 45#u8)
  have hcur1 : ∃ cursor1 : Std.Usize,
      (if neg = true then Result.ok (Std.Usize.wrapping_add cursor 1#usize)
        else Result.ok cursor) = .ok cursor1 ∧
      cursor1.val = cursor.val + (if neg then 1 else 0) ∧
      cursor1.val ≤ bytes.val.length ∧
      (bytes.val.drop cursor.val).take (cursor1.val - cursor.val) =
        (if neg then [45#u8] else []) := by
    cases hneg : neg with
    | false =>
      refine ⟨cursor, rfl, by simp, hcur, by simp⟩
    | true =>
      have h45 : bytes.val[cursor.val]? = some 45#u8 := by
        simpa [neg] using hneg
      have hlt : cursor.val < bytes.val.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at h45; cases h45
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      refine ⟨Std.Usize.wrapping_add cursor 1#usize, rfl, by simp [hadd], by omega, ?_⟩
      simp only [hadd, Nat.add_sub_cancel_left]
      exact list_drop_take_one bytes.val cursor.val h45
  obtain ⟨cursor1, hcur1_eq, hcur1_val, hcur1_le, hneg_slice⟩ := hcur1
  rw [show (bytes.val[cursor.val]? == some 45#u8) = neg from rfl, hcur1_eq, Std.bind_ok] at hok
  -- Step 2: integer digits
  obtain ⟨count, cursor2, hdig1, hle12, hle2l, hcnt1, hall1, hstop1⟩ :=
    json_number_digits_spec w64 bytes hlen32 cursor1 hcur1_le
  rw [hdig1, Std.bind_ok] at hok
  dsimp only [uncurry] at hok
  have hcnt_pos : count.val > 0 := by
    by_contra h0
    have hcz : count = 0#usize := UScalar.eq_of_val_eq (by change count.val = 0; omega)
    rw [hcz, ite_eq_left rfl] at hok
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    cases Result.ok_injective hok
  have hcnt_ne0 : count ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; change count.val = 0 at this; omega
  rw [ite_eq_right hcnt_ne0] at hok
  -- Step 3: leading-zero check
  let intDigits := (bytes.val.drop cursor1.val).take (cursor2.val - cursor1.val)
  have hint_len : intDigits.length = count.val := by
    have h1 := list_slice_drop_take_len bytes.val cursor1.val cursor2.val hle12 hle2l
    change ((bytes.val.drop cursor1.val).take (cursor2.val - cursor1.val)).length = count.val
    omega
  have hint_ne : intDigits ≠ [] := by
    intro h; rw [h] at hint_len; simp at hint_len; omega
  have hint_all : ∀ b ∈ intDigits, 48 ≤ b.val ∧ b.val ≤ 57 :=
    list_drop_take_getElem_mem hle12 hle2l hall1
  have hlead_and_s :
      (intDigits.length > 1 → intDigits.head? ≠ some 48#u8) ∧
      (if count > 1#usize then
          do
            let i ← Slice.index_usize bytes cursor1
            if i = 48#u8 then do
              let e ← core.convert.IntoFrom.into
                Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "invalid JSON number")
              Result.ok (Sum.inr (core.result.Result.Err e, cursor2))
            else Result.ok (Sum.inl cursor2)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor2) := by
    by_cases hgt1 : count > 1#usize
    · have hgt1' : 1 < count.val := hgt1
      have hc1_lt : cursor1.val < bytes.val.length := by omega
      let b0 := bytes.val[cursor1.val]'hc1_lt
      have hb0_some : bytes.val[cursor1.val]? = some b0 := List.getElem?_eq_getElem hc1_lt
      have hidx0 := slice_index_usize_u8_eq bytes cursor1 hb0_some
      have hb0_ne : b0 ≠ 48#u8 := by
        intro hb0_eq
        rw [ite_eq_left hgt1, hidx0, Std.bind_ok, hb0_eq, ite_eq_left rfl] at hok
        obtain ⟨sSum, hsSum, hok2⟩ := bind_eq_ok hok
        obtain ⟨_, _, hsSum⟩ := bind_eq_ok hsSum
        have := Result.ok_injective hsSum
        rw [← this] at hok2
        cases Result.ok_injective hok2
      have h0_eq : intDigits.head? = some b0 := by
        have hpos : 0 < intDigits.length := by omega
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
        simp only [intDigits, List.getElem_take, List.getElem_drop, Nat.add_zero]
        rfl
      refine ⟨fun _ => by rw [h0_eq]; intro h; exact hb0_ne (Option.some.inj h), ?_⟩
      rw [ite_eq_left hgt1, hidx0, Std.bind_ok, ite_eq_right hb0_ne]
    · have hle1 : count.val ≤ 1 := by
        have : ¬ (1 < count.val) := hgt1
        omega
      refine ⟨fun h => by omega, ?_⟩
      rw [ite_eq_right hgt1]
  have hint_canon : CanonicalNatDigits intDigits := ⟨hint_ne, hint_all, hlead_and_s.1⟩
  rw [hlead_and_s.2, Std.bind_ok] at hok
  dsimp only at hok
  -- Step 4: optional fraction
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok] at hok
  let hasFrac : Bool := (bytes.val[cursor2.val]? == some 46#u8)
  have hfrac_step : ∃ (cursor4 : Std.Usize) (fracDigits : Option (List Std.U8)),
      (if hasFrac = true then do
          let cursor4 ← lift (Std.Usize.wrapping_add cursor2 1#usize)
          let (i, cursor5) ←
            Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor4
          if i = 0#usize then do
            let e ← core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid JSON number")
            Result.ok (Sum.inr (core.result.Result.Err e, cursor5))
          else Result.ok (Sum.inl cursor5)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor4) ∧
      cursor2.val ≤ cursor4.val ∧
      cursor4.val ≤ bytes.val.length ∧
      (bytes.val.drop cursor2.val).take (cursor4.val - cursor2.val) =
        (match fracDigits with | none => [] | some fs => 46#u8 :: fs) ∧
      (∀ fs, fracDigits = some fs → fs ≠ [] ∧ ∀ b ∈ fs, 48 ≤ b.val ∧ b.val ≤ 57) ∧
      (∀ b, bytes.val[cursor4.val]? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57)) ∧
      (fracDigits = none → ∀ b, bytes.val[cursor4.val]? = some b → b ≠ 46#u8) := by
    cases hf : hasFrac with
    | false =>
      have hne46 : ∀ b, bytes.val[cursor2.val]? = some b → b ≠ 46#u8 := by
        intro b hb heq; subst heq
        have : hasFrac = true := by simp [hasFrac, hb]
        rw [hf] at this; cases this
      refine ⟨cursor2, none, rfl, Nat.le_refl _, hle2l, by simp,
        fun _ h => (by cases h), hstop1, fun _ => hne46⟩
    | true =>
      have h46 : bytes.val[cursor2.val]? = some 46#u8 := by simpa [hasFrac] using hf
      have hlt2 : cursor2.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h46; cases h46
      have hadd2 := usize_wrapping_add_one w64 cursor2 (by omega)
      let cursor3 := Std.Usize.wrapping_add cursor2 1#usize
      obtain ⟨cntF, cursor5, hdigF, hle35, hle5l, hcntF, hallF, hstopF⟩ :=
        json_number_digits_spec w64 bytes hlen32 cursor3 (by simp [cursor3, hadd2]; omega)
      have hcntF_ne0 : cntF ≠ 0#usize := by
        intro h0
        rw [show (bytes.val[cursor2.val]? == some 46#u8) = hasFrac from rfl, hf,
          ite_eq_left rfl] at hok
        dsimp only [lift] at hok
        rw [Std.bind_ok, hdigF, Std.bind_ok] at hok
        dsimp only [uncurry] at hok
        rw [h0, ite_eq_left rfl] at hok
        obtain ⟨s1, hs1, hok2⟩ := bind_eq_ok hok
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        have := Result.ok_injective hs1
        rw [← this] at hok2
        cases Result.ok_injective hok2
      have hcntF_pos : cntF.val > 0 := by
        by_contra h0; exact hcntF_ne0 (UScalar.eq_of_val_eq (by change cntF.val = 0; omega))
      let fs := (bytes.val.drop cursor3.val).take (cursor5.val - cursor3.val)
      have hfs_len : fs.length = cntF.val := by
        have h1 := list_slice_drop_take_len bytes.val cursor3.val cursor5.val hle35 hle5l
        change ((bytes.val.drop cursor3.val).take (cursor5.val - cursor3.val)).length = cntF.val
        omega
      have hfs_ne : fs ≠ [] := by intro h; rw [h] at hfs_len; simp at hfs_len; omega
      have hfs_all : ∀ b ∈ fs, 48 ≤ b.val ∧ b.val ≤ 57 :=
        list_drop_take_getElem_mem hle35 hle5l hallF
      have hslice_f : (bytes.val.drop cursor2.val).take (cursor5.val - cursor2.val) = 46#u8 :: fs := by
        have hsp := list_drop_take_append bytes.val cursor2.val cursor3.val cursor5.val
          (by simp [cursor3, hadd2]) hle35
        rw [hsp, show cursor3.val - cursor2.val = 1 by simp [cursor3, hadd2],
          list_drop_take_one bytes.val cursor2.val h46]
        rfl
      refine ⟨cursor5, some fs, ?_, by simp [cursor3, hadd2] at hle35; omega, hle5l,
        hslice_f, fun fs' h => by cases Option.some.inj h; exact ⟨hfs_ne, hfs_all⟩,
        hstopF, fun h => by cases h⟩
      rw [ite_eq_left rfl]
      dsimp only [lift]
      rw [Std.bind_ok, hdigF, Std.bind_ok]
      dsimp only [uncurry]
      rw [ite_eq_right hcntF_ne0]
  obtain ⟨cursor4, fracDigits, hfrac_eq, hle24, hle4l, hfrac_slice, hfrac_valid, hstop4, hno46⟩ :=
    hfrac_step
  rw [show (bytes.val[cursor2.val]? == some 46#u8) = hasFrac from rfl, hfrac_eq, Std.bind_ok] at hok
  dsimp only at hok
  -- Step 5: optional exponent
  rw [slice_get_usize_eq, Std.bind_ok] at hok
  -- Case split on `bytes.val[cursor4.val]?` directly (avoiding auxiliary matcher mismatch):
  have hcur_lt4 : cursor.val < cursor4.val := by omega
  have hexp_branch :
      (∃ eb, bytes.val[cursor4.val]? = some eb ∧ (eb = 101#u8 ∨ eb = 69#u8)) ∨
      (∀ b, bytes.val[cursor4.val]? = some b → b ≠ 101#u8 ∧ b ≠ 69#u8) := by
    cases ho : bytes.val[cursor4.val]? with
    | none => exact Or.inr (fun _ h => by cases h)
    | some b =>
      by_cases h101 : b = 101#u8
      · exact Or.inl ⟨b, rfl, Or.inl h101⟩
      · by_cases h69 : b = 69#u8
        · exact Or.inl ⟨b, rfl, Or.inr h69⟩
        · exact Or.inr (fun b' h => by cases Option.some.inj h; exact ⟨h101, h69⟩)
  rcases hexp_branch with ⟨eb, heb_some, heb_ok⟩ | hne_exp
  · -- Exponent present
    rw [heb_some] at hok
    dsimp only at hok
    have hstep_e :
        (do
          let cursor5 ← lift (Std.Usize.wrapping_add cursor4 1#usize)
          let o3 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes cursor5
          let b3 ←
            match o3 with
            | none => Result.ok false
            | some i =>
              match i with
              | 43#uscalar => Result.ok true
              | 45#uscalar => Result.ok true
              | _ => Result.ok false
          let cursor6 ←
            if b3 = true then Result.ok (Std.Usize.wrapping_add cursor5 1#usize)
            else Result.ok cursor5
          let (i, cursor7) ←
            Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor6
          if i = 0#usize then do
            let e1 ← core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid JSON number")
            Result.ok (core.result.Result.Err e1, cursor7)
          else do
            let i1 ← lift (UScalar.cast .U32 cursor)
            let i2 ← lift (UScalar.cast .U32 cursor7)
            Result.ok (core.result.Result.Ok (i1, i2), cursor7)) =
        Result.ok (.Ok (s, e), cursor') := by
      rcases heb_ok with rfl | rfl
      · split at hok
        · rw [Std.bind_ok, ite_eq_left rfl] at hok; exact hok
        · contradiction
        · rename_i hne _; exact absurd rfl hne
      · split at hok
        · contradiction
        · rw [Std.bind_ok, ite_eq_left rfl] at hok; exact hok
        · rename_i _ hne; exact absurd rfl hne
    have hlt4 : cursor4.val < bytes.val.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at heb_some; cases heb_some
    have hadd4 := usize_wrapping_add_one w64 cursor4 (by omega)
    let cursor5 := Std.Usize.wrapping_add cursor4 1#usize
    dsimp only [lift] at hstep_e
    rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok] at hstep_e
    have hsgn_branch :
        (∃ sb, bytes.val[cursor5.val]? = some sb ∧ (sb = 43#u8 ∨ sb = 45#u8)) ∨
        (∀ sb, bytes.val[cursor5.val]? = some sb → sb ≠ 43#u8 ∧ sb ≠ 45#u8) := by
      cases ho : bytes.val[cursor5.val]? with
      | none => exact Or.inr (fun _ h => by cases h)
      | some sb =>
        by_cases h43 : sb = 43#u8
        · exact Or.inl ⟨sb, rfl, Or.inl h43⟩
        · by_cases h45 : sb = 45#u8
          · exact Or.inl ⟨sb, rfl, Or.inr h45⟩
          · exact Or.inr (fun sb' h => by cases Option.some.inj h; exact ⟨h43, h45⟩)
    have hsgn_step : ∃ (cursor6 : Std.Usize) (sgn : Option Std.U8),
        (do
          let (i, cursor7) ←
            Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor6
          if i = 0#usize then do
            let e1 ← core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid JSON number")
            Result.ok (core.result.Result.Err e1, cursor7)
          else do
            let i1 ← lift (UScalar.cast .U32 cursor)
            let i2 ← lift (UScalar.cast .U32 cursor7)
            Result.ok (core.result.Result.Ok (i1, i2), cursor7)) =
          Result.ok (.Ok (s, e), cursor') ∧
        cursor5.val ≤ cursor6.val ∧
        cursor6.val ≤ bytes.val.length ∧
        (bytes.val.drop cursor5.val).take (cursor6.val - cursor5.val) =
          (match sgn with | none => [] | some sb => [sb]) ∧
        (∀ sb, sgn = some sb → sb = 43#u8 ∨ sb = 45#u8) := by
      rcases hsgn_branch with ⟨sb, hsb_some, hsb_ok⟩ | hne_sgn
      · have hlt5 : cursor5.val < bytes.val.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsb_some; cases hsb_some
        have hadd5 := usize_wrapping_add_one w64 cursor5 (by omega)
        rw [hsb_some] at hstep_e
        dsimp only at hstep_e
        have hstep_s :
            (do
              let (i, cursor7) ←
                Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes
                  (Std.Usize.wrapping_add cursor5 1#usize)
              if i = 0#usize then do
                let e1 ← core.convert.IntoFrom.into
                  Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "invalid JSON number")
                Result.ok (core.result.Result.Err e1, cursor7)
              else do
                let i1 ← lift (UScalar.cast .U32 cursor)
                let i2 ← lift (UScalar.cast .U32 cursor7)
                Result.ok (core.result.Result.Ok (i1, i2), cursor7)) =
            Result.ok (.Ok (s, e), cursor') := by
          rcases hsb_ok with rfl | rfl
          · split at hstep_e
            · rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok] at hstep_e; exact hstep_e
            · contradiction
            · rename_i hne _; exact absurd rfl hne
          · split at hstep_e
            · contradiction
            · rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok] at hstep_e; exact hstep_e
            · rename_i _ hne; exact absurd rfl hne
        refine ⟨Std.Usize.wrapping_add cursor5 1#usize, some sb, hstep_s,
          by simp [hadd5], by simp [hadd5]; omega, ?_,
          fun sb' h => by cases Option.some.inj h; exact hsb_ok⟩
        simp only [hadd5, Nat.add_sub_cancel_left]
        exact list_drop_take_one bytes.val cursor5.val hsb_some
      · have hstep_s :
            (do
              let (i, cursor7) ←
                Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor5
              if i = 0#usize then do
                let e1 ← core.convert.IntoFrom.into
                  Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "invalid JSON number")
                Result.ok (core.result.Result.Err e1, cursor7)
              else do
                let i1 ← lift (UScalar.cast .U32 cursor)
                let i2 ← lift (UScalar.cast .U32 cursor7)
                Result.ok (core.result.Result.Ok (i1, i2), cursor7)) =
            Result.ok (.Ok (s, e), cursor') := by
          cases ho5 : bytes.val[cursor5.val]? with
          | none =>
            rw [ho5] at hstep_e; dsimp only at hstep_e
            rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok] at hstep_e
            exact hstep_e
          | some sb =>
            obtain ⟨h43, h45⟩ := hne_sgn sb ho5
            rw [ho5] at hstep_e; dsimp only at hstep_e
            split at hstep_e
            · exact absurd rfl h43
            · exact absurd rfl h45
            · rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok] at hstep_e
              exact hstep_e
        exact ⟨cursor5, none, hstep_s, Nat.le_refl _, by simp [cursor5, hadd4]; omega,
          by simp, fun _ h => by cases h⟩
    obtain ⟨cursor6, sgn, hstep_d, hle56, hle6l, hsgn_slice, hsgn_valid⟩ := hsgn_step
    obtain ⟨cntE, cursor7, hdigE, hle67, hle7l, hcntE, hallE, hstopE⟩ :=
      json_number_digits_spec w64 bytes hlen32 cursor6 hle6l
    rw [hdigE, Std.bind_ok] at hstep_d
    dsimp only [uncurry] at hstep_d
    have hcntE_ne0 : cntE ≠ 0#usize := by
      intro h0
      rw [h0, ite_eq_left rfl] at hstep_d
      obtain ⟨_, _, hstep_d⟩ := bind_eq_ok hstep_d
      cases Result.ok_injective hstep_d
    have hcntE_pos : cntE.val > 0 := by
      by_contra h0; exact hcntE_ne0 (UScalar.eq_of_val_eq (by change cntE.val = 0; omega))
    rw [ite_eq_right hcntE_ne0] at hstep_d
    dsimp only [lift] at hstep_d
    rw [Std.bind_ok, Std.bind_ok] at hstep_d
    have hfinal := Result.ok_injective hstep_d
    cases hfinal
    have hs_val := usize_cast_u32_val cursor (by omega)
    have he_val := usize_cast_u32_val cursor' (by omega)
    let es := (bytes.val.drop cursor6.val).take (cursor'.val - cursor6.val)
    have hes_len : es.length = cntE.val := by
      have h1 := list_slice_drop_take_len bytes.val cursor6.val cursor'.val hle67 hle7l
      change ((bytes.val.drop cursor6.val).take (cursor'.val - cursor6.val)).length = cntE.val
      omega
    have hes_ne : es ≠ [] := by intro h; rw [h] at hes_len; simp at hes_len; omega
    have hes_all : ∀ b ∈ es, 48 ≤ b.val ∧ b.val ≤ 57 :=
      list_drop_take_getElem_mem hle67 hle7l hallE
    let p : JsonNumberParts := ⟨neg, intDigits, fracDigits, some (eb, sgn, es)⟩
    have hp_valid : p.Valid := ⟨hint_canon, hfrac_valid, fun e' sgn' es' h => by
      cases Option.some.inj h; exact ⟨heb_ok, hsgn_valid, hes_ne, hes_all⟩⟩
    have hraw_eq : (bytes.val.drop (UScalar.cast .U32 cursor).val).take
        ((UScalar.cast .U32 cursor').val - (UScalar.cast .U32 cursor).val) = p.bytes := by
      rw [hs_val, he_val]
      have h1 := list_drop_take_append bytes.val cursor.val cursor4.val cursor'.val
        (by omega) (by simp [cursor5, hadd4] at hle56; omega)
      have h2 := list_drop_take_append bytes.val cursor.val cursor2.val cursor4.val
        (by omega) hle24
      have h3 := list_drop_take_append bytes.val cursor.val cursor1.val cursor2.val
        (by omega) hle12
      have h4 := list_drop_take_append bytes.val cursor4.val cursor5.val cursor'.val
        (by simp [cursor5, hadd4]) (by omega)
      have h5 := list_drop_take_append bytes.val cursor5.val cursor6.val cursor'.val
        hle56 hle67
      rw [h1, h2, h3, h4, h5, hneg_slice, hfrac_slice, hsgn_slice,
        show cursor5.val - cursor4.val = 1 by simp [cursor5, hadd4],
        list_drop_take_one bytes.val cursor4.val heb_some]
      simp [p, JsonNumberParts.bytes, intDigits, es, List.append_assoc]
    refine ⟨hs_val, he_val, by simp [cursor5, hadd4] at hle56; omega, hle7l, ?_,
      p, hp_valid, hraw_eq, hstopE, fun h => (by cases h), fun _ h => (by cases h)⟩
    rw [hraw_eq]
    exact p.bytes_ne_nil hp_valid
  · -- No exponent
    have hstep_ne :
        (do
          let i ← lift (UScalar.cast .U32 cursor)
          let i1 ← lift (UScalar.cast .U32 cursor4)
          Result.ok (core.result.Result.Ok (E := Kernel.error_ast.Error Kernel.error.Diagnostic) (i, i1), cursor4)) =
        Result.ok (.Ok (s, e), cursor') := by
      cases ho4 : bytes.val[cursor4.val]? with
      | none =>
        rw [ho4] at hok; dsimp only at hok
        rw [Std.bind_ok, ite_eq_right Bool.false_ne_true] at hok; exact hok
      | some b =>
        obtain ⟨h101, h69⟩ := hne_exp b ho4
        rw [ho4] at hok; dsimp only at hok
        split at hok
        · exact absurd rfl h101
        · exact absurd rfl h69
        · rw [Std.bind_ok, ite_eq_right Bool.false_ne_true] at hok; exact hok
    dsimp only [lift] at hstep_ne
    rw [Std.bind_ok, Std.bind_ok] at hstep_ne
    have hfinal := Result.ok_injective hstep_ne
    cases hfinal
    have hs_val := usize_cast_u32_val cursor (by omega)
    have he_val := usize_cast_u32_val cursor' (by omega)
    let p : JsonNumberParts := ⟨neg, intDigits, fracDigits, none⟩
    have hp_valid : p.Valid := ⟨hint_canon, hfrac_valid, fun _ _ _ h => by cases h⟩
    have hraw_eq : (bytes.val.drop (UScalar.cast .U32 cursor).val).take
        ((UScalar.cast .U32 cursor').val - (UScalar.cast .U32 cursor).val) = p.bytes := by
      rw [hs_val, he_val]
      have h1 := list_drop_take_append bytes.val cursor.val cursor2.val cursor'.val
        (by omega) hle24
      have h2 := list_drop_take_append bytes.val cursor.val cursor1.val cursor2.val
        (by omega) hle12
      rw [h1, h2, hneg_slice, hfrac_slice]
      simp [p, JsonNumberParts.bytes, intDigits]
    refine ⟨hs_val, he_val, hcur_lt4, hle4l, ?_, p, hp_valid, hraw_eq,
      hstop4, fun _ => hne_exp, fun hf _ => hno46 hf⟩
    rw [hraw_eq]
    exact p.bytes_ne_nil hp_valid

/-- Completeness of `Kernel.json.number`: on any slice of length `< U32.max` whose suffix at
`cursor` starts with a valid `p.bytes` followed by a valid maximal-munch boundary,
`Kernel.json.number` concretely returns `.ok (.Ok (s, e), cursor')` spanning `p.bytes`. -/
theorem json_number_of_parts (w64 : System.Platform.numBits = 64)
    {bytes : Slice Std.U8} (hlen : bytes.val.length < U32.max)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (p : JsonNumberParts) (hv : p.Valid)
    (rest : List Std.U8) (hdrop : bytes.val.drop cursor.val = p.bytes ++ rest)
    (hbnd : JsonNumberBoundary p rest.head?) :
    ∃ (s e : Std.U32) (cursor' : Std.Usize),
      Kernel.json.number bytes cursor = .ok (.Ok (s, e), cursor') ∧
      s.val = cursor.val ∧
      e.val = cursor.val + p.bytes.length ∧
      cursor'.val = cursor.val + p.bytes.length := by
  have hlen32 : bytes.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hlen_drop : bytes.val.length - cursor.val = p.bytes.length + rest.length := by
    have := congrArg List.length hdrop
    simpa [List.length_drop, List.length_append] using this
  have hdrop_add : ∀ (k : Nat), bytes.val.drop (cursor.val + k) = (p.bytes ++ rest).drop k := by
    intro k; rw [← hdrop, List.drop_drop]
  have hget_add : ∀ (k : Nat), bytes.val[cursor.val + k]? = (p.bytes ++ rest)[k]? := by
    intro k; rw [← hdrop, List.getElem?_drop]
  have hint_ne : p.intDigits ≠ [] := hv.1.1
  have hint_all : ∀ b ∈ p.intDigits, 48 ≤ b.val ∧ b.val ≤ 57 := hv.1.2.1
  have hint_head_not_45 : ∀ b, p.intDigits.head? = some b → b ≠ 45#u8 := by
    intro b hb heq; subst heq
    have hmem : (45#u8 : Std.U8) ∈ p.intDigits := List.mem_of_head? hb
    have := hint_all 45#u8 hmem
    have : (45#u8).val = 45 := rfl; omega
  let fracBytes := match p.fracDigits with | none => [] | some fs => 46#u8 :: fs
  let expBytes := match p.expPart with
    | none => []
    | some (e, sgn, es) => e :: (match sgn with | none => [] | some sb => [sb]) ++ es
  have hpb_eq : p.bytes = (if p.neg then [45#u8] else []) ++ p.intDigits ++ fracBytes ++ expBytes := rfl
  have hpb_len : p.bytes.length =
      (if p.neg then 1 else 0) + p.intDigits.length + fracBytes.length + expBytes.length := by
    rw [hpb_eq]; cases p.neg <;> simp [List.length_append] <;> omega
  -- Step 1: leading '-'
  have hcur1 : ∃ cursor1 : Std.Usize,
      (if (bytes.val[cursor.val]? == some 45#u8) = true
        then Result.ok (Std.Usize.wrapping_add cursor 1#usize)
        else Result.ok cursor) = .ok cursor1 ∧
      cursor1.val = cursor.val + (if p.neg then 1 else 0) ∧
      bytes.val.drop cursor1.val = p.intDigits ++ (fracBytes ++ expBytes ++ rest) := by
    cases hneg : p.neg with
    | false =>
      have h0 : bytes.val[cursor.val]? = p.intDigits.head? := by
        have := hget_add 0
        simp only [Nat.add_zero, hpb_eq, hneg, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, List.append_assoc] at this
        cases hid : p.intDigits with
        | nil => exact absurd hid hint_ne
        | cons d ds => simp [hid] at this ⊢; exact this
      have hbeq : (bytes.val[cursor.val]? == some 45#u8) = false := by
        rw [h0]
        cases hid : p.intDigits.head? with
        | none => rfl
        | some b =>
          rw [option_u8_beq_some]
          exact beq_false_of_ne (hint_head_not_45 b hid)
      refine ⟨cursor, by rw [hbeq]; rfl, by simp, ?_⟩
      simpa [hpb_eq, hneg, List.append_assoc] using hdrop
    | true =>
      have h0 : bytes.val[cursor.val]? = some 45#u8 := by
        have := hget_add 0
        simpa [hpb_eq, hneg, List.append_assoc] using this
      have hlt : cursor.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      refine ⟨Std.Usize.wrapping_add cursor 1#usize, by simp [h0], by simp [hadd], ?_⟩
      rw [hadd, hdrop_add 1]
      simp [hpb_eq, hneg, List.append_assoc]
  obtain ⟨cursor1, hcur1_eq, hcur1_val, hcur1_drop⟩ := hcur1
  have hcur1_le : cursor1.val ≤ bytes.val.length := by omega
  -- Step 2: integer digits
  have hint_stop : ∀ b, (fracBytes ++ expBytes ++ rest).head? = some b →
      ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
    intro b hb
    cases hf : p.fracDigits with
    | some fs =>
      simp only [fracBytes, hf, List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; have : (46#u8).val = 46 := rfl; omega
    | none =>
      cases he : p.expPart with
      | some t =>
        rcases t with ⟨eb, sgn, es⟩
        simp only [fracBytes, hf, expBytes, he, List.nil_append, List.cons_append,
          List.head?_cons, Option.some.injEq] at hb
        subst hb
        rcases (hv.2.2 eb sgn es he).1 with rfl | rfl
        · have : (101#u8).val = 101 := rfl; omega
        · have : (69#u8).val = 69 := rfl; omega
      | none =>
        simp only [fracBytes, hf, expBytes, he, List.nil_append] at hb
        exact hbnd.1 b hb
  obtain ⟨count, cursor2, hdig1, hcnt1, hcur2_val⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor1 hcur1_le p.intDigits
      (fracBytes ++ expBytes ++ rest) hcur1_drop hint_all hint_stop
  have hcnt1_ne0 : count ≠ 0#usize := by
    intro h0; have := congrArg UScalar.val h0
    rw [hcnt1] at this
    exact hint_ne (List.eq_nil_of_length_eq_zero this)
  have hcur2_drop : bytes.val.drop cursor2.val = fracBytes ++ expBytes ++ rest := by
    rw [hcur2_val, ← List.drop_drop, hcur1_drop, List.drop_left]
  have hcur2_le : cursor2.val ≤ bytes.val.length := by omega
  -- Step 3: leading-zero check passes
  have hlead_ok :
      (if count > 1#usize then
          do
            let i ← Slice.index_usize bytes cursor1
            if i = 48#u8 then do
              let e ← core.convert.IntoFrom.into
                Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "invalid JSON number")
              Result.ok (Sum.inr (core.result.Result.Err e, cursor2))
            else Result.ok (Sum.inl cursor2)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor2) := by
    by_cases hgt1 : count > 1#usize
    · have hlen_gt1 : 1 < p.intDigits.length := by have : 1 < count.val := hgt1; omega
      have hne48_hd := hv.1.2.2 hlen_gt1
      cases hid : p.intDigits with
      | nil => exact absurd hid hint_ne
      | cons d ds =>
        have hidx0 : bytes.val[cursor1.val]? = some d := by
          have := congrArg List.head? hcur1_drop
          simpa [hid, List.head?_drop] using this
        have hne48 : d ≠ 48#u8 := by
          intro h; subst h; rw [hid] at hne48_hd; exact hne48_hd rfl
        rw [ite_eq_left hgt1, slice_index_usize_u8_eq bytes cursor1 hidx0, Std.bind_ok,
          ite_eq_right hne48]
    · rw [ite_eq_right hgt1]
  -- Step 4: optional fraction
  have hfrac_ok : ∃ cursor4 : Std.Usize,
      (if (bytes.val[cursor2.val]? == some 46#u8) = true then do
          let cursor4 ← lift (Std.Usize.wrapping_add cursor2 1#usize)
          let (i, cursor5) ←
            Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor4
          if i = 0#usize then do
            let e ← core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid JSON number")
            Result.ok (Sum.inr (core.result.Result.Err e, cursor5))
          else Result.ok (Sum.inl cursor5)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor4) ∧
      cursor4.val = cursor2.val + fracBytes.length ∧
      bytes.val.drop cursor4.val = expBytes ++ rest := by
    cases hf : p.fracDigits with
    | none =>
      have hne46 : (bytes.val[cursor2.val]? == some 46#u8) = false := by
        have h0 : bytes.val[cursor2.val]? = (expBytes ++ rest).head? := by
          have := congrArg List.head? hcur2_drop
          simpa [fracBytes, hf, List.head?_drop] using this
        rw [h0]
        cases he : p.expPart with
        | some t =>
          rcases t with ⟨eb, sgn, es⟩
          simp only [expBytes, he, List.cons_append, List.head?_cons]
          rcases (hv.2.2 eb sgn es he).1 with rfl | rfl <;> decide
        | none =>
          simp only [expBytes, he, List.nil_append]
          cases hrh : rest.head? with
          | none => rfl
          | some b =>
            rw [option_u8_beq_some]
            exact beq_false_of_ne (hbnd.2.2 hf he b hrh)
      refine ⟨cursor2, by rw [hne46]; rfl, by simp [fracBytes, hf],
        by simpa [fracBytes, hf] using hcur2_drop⟩
    | some fs =>
      obtain ⟨hfs_ne, hfs_all⟩ := hv.2.1 fs hf
      have h46 : bytes.val[cursor2.val]? = some 46#u8 := by
        have := congrArg List.head? hcur2_drop
        simpa [fracBytes, hf, List.head?_drop] using this
      have hlt2 : cursor2.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h46; cases h46
      have hadd2 := usize_wrapping_add_one w64 cursor2 (by omega)
      let cursor3 := Std.Usize.wrapping_add cursor2 1#usize
      have hcur3_drop : bytes.val.drop cursor3.val = fs ++ (expBytes ++ rest) := by
        rw [show cursor3.val = cursor2.val + 1 from hadd2, ← List.drop_drop, hcur2_drop]
        simp [fracBytes, hf]
      have hfs_stop : ∀ b, (expBytes ++ rest).head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
        intro b hb
        cases he : p.expPart with
        | some t =>
          rcases t with ⟨eb, sgn, es⟩
          simp only [expBytes, he, List.cons_append, List.head?_cons, Option.some.injEq] at hb
          subst hb
          rcases (hv.2.2 eb sgn es he).1 with rfl | rfl
          · have : (101#u8).val = 101 := rfl; omega
          · have : (69#u8).val = 69 := rfl; omega
        | none =>
          simp only [expBytes, he, List.nil_append] at hb
          exact hbnd.1 b hb
      obtain ⟨cntF, cursor5, hdigF, hcntF, hcur5_val⟩ :=
        json_number_digits_exact w64 bytes hlen32 cursor3 (by simp [cursor3, hadd2]; omega)
          fs (expBytes ++ rest) hcur3_drop hfs_all hfs_stop
      have hcntF_ne0 : cntF ≠ 0#usize := by
        intro h0; have := congrArg UScalar.val h0
        rw [hcntF] at this; exact hfs_ne (List.eq_nil_of_length_eq_zero this)
      refine ⟨cursor5, ?_, by simp [fracBytes, hf, hcur5_val, cursor3, hadd2]; omega, ?_⟩
      · simp only [h46, beq_self_eq_true, ↓reduceIte]
        dsimp only [lift]
        rw [Std.bind_ok, hdigF, Std.bind_ok]
        dsimp only [uncurry]
        rw [ite_eq_right hcntF_ne0]
      · rw [hcur5_val, ← List.drop_drop, hcur3_drop, List.drop_left]
  obtain ⟨cursor4, hfrac_eq, hcur4_val, hcur4_drop⟩ := hfrac_ok
  have hcur4_le : cursor4.val ≤ bytes.val.length := by omega
  -- Step 5: optional exponent
  cases he : p.expPart with
  | none =>
    have h0 : bytes.val[cursor4.val]? = rest.head? := by
      have := congrArg List.head? hcur4_drop
      simpa [expBytes, he, List.head?_drop] using this
    have hexp_len0 : expBytes.length = 0 := by simp [expBytes, he]
    have htot : cursor4.val = cursor.val + p.bytes.length := by omega
    refine ⟨UScalar.cast .U32 cursor, UScalar.cast .U32 cursor4, cursor4, ?_,
      usize_cast_u32_val cursor (by omega),
      by rw [usize_cast_u32_val cursor4 (by omega), htot], htot⟩
    unfold Kernel.json.number
    rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hcur1_eq, Std.bind_ok,
      hdig1, Std.bind_ok]
    dsimp only [uncurry]
    rw [ite_eq_right hcnt1_ne0, hlead_ok, Std.bind_ok]
    dsimp only
    rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hfrac_eq, Std.bind_ok]
    dsimp only
    rw [slice_get_usize_eq, Std.bind_ok, h0]
    cases hrh : rest.head? with
    | none =>
      dsimp only
      rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
      dsimp only [lift]
      rw [Std.bind_ok, Std.bind_ok]
    | some b =>
      obtain ⟨h101, h69⟩ := hbnd.2.1 he b hrh
      dsimp only
      split
      · exact absurd rfl h101
      · exact absurd rfl h69
      · rw [Std.bind_ok, ite_eq_right Bool.false_ne_true]
        dsimp only [lift]
        rw [Std.bind_ok, Std.bind_ok]
  | some t =>
    rcases t with ⟨eb, sgn, es⟩
    obtain ⟨heb_ok, hsgn_ok, hes_ne, hes_all⟩ := hv.2.2 eb sgn es he
    have heb_some : bytes.val[cursor4.val]? = some eb := by
      have := congrArg List.head? hcur4_drop
      simpa [expBytes, he, List.head?_drop] using this
    have hlt4 : cursor4.val < bytes.val.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at heb_some; cases heb_some
    have hadd4 := usize_wrapping_add_one w64 cursor4 (by omega)
    let cursor5 := Std.Usize.wrapping_add cursor4 1#usize
    have hcur5_drop : bytes.val.drop cursor5.val = sgn.toList ++ es ++ rest := by
      rw [show cursor5.val = cursor4.val + 1 from hadd4, ← List.drop_drop, hcur4_drop]
      cases sgn <;> simp [expBytes, he, List.drop_succ_cons]
    have hexp_len : expBytes.length = 1 + sgn.toList.length + es.length := by
      cases sgn <;> simp [expBytes, he] <;> omega
    have hsgn_cases : sgn = none ∨ ∃ sb, sgn = some sb := by
      cases sgn
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    have hcur6_spec : ∃ cursor6 : Std.Usize,
        cursor6.val = cursor5.val + sgn.toList.length ∧
        bytes.val.drop cursor6.val = es ++ rest ∧
        ∀ {α : Type _} (k : Std.Usize → Result α),
          (do
            let b3 ←
              match bytes.val[cursor5.val]? with
              | none => Result.ok false
              | some i =>
                match i with
                | 43#uscalar => Result.ok true
                | 45#uscalar => Result.ok true
                | _ => Result.ok false
            let c6 ←
              if b3 = true then Result.ok (Std.Usize.wrapping_add cursor5 1#usize)
              else Result.ok cursor5
            k c6) = k cursor6 := by
      rcases hsgn_cases with hsgn | ⟨sb, hsgn⟩
      · have h5 : bytes.val[cursor5.val]? = es.head? := by
          have := congrArg List.head? hcur5_drop
          cases hes_eq : es with
          | nil => exact absurd hes_eq hes_ne
          | cons d ds => simpa [hsgn, hes_eq, List.head?_drop] using this
        refine ⟨cursor5, by simp [hsgn], by simpa [hsgn] using hcur5_drop, ?_⟩
        intro α k
        rw [h5]
        cases hhd : es.head? with
        | none =>
          dsimp only; rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok]
        | some d =>
          have hd := hes_all d (List.mem_of_head? hhd)
          have h43 : d ≠ 43#u8 := by intro h; have := congrArg UScalar.val h; have : (43#u8).val = 43 := rfl; omega
          have h45 : d ≠ 45#u8 := by intro h; have := congrArg UScalar.val h; have : (45#u8).val = 45 := rfl; omega
          dsimp only
          split
          · exact absurd rfl h43
          · exact absurd rfl h45
          · rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok]
      · have hsb_some : bytes.val[cursor5.val]? = some sb := by
          have := congrArg List.head? hcur5_drop
          simpa [hsgn, List.head?_drop] using this
        have hlt5 : cursor5.val < bytes.val.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsb_some; cases hsb_some
        have hadd5 := usize_wrapping_add_one w64 cursor5 (by omega)
        refine ⟨Std.Usize.wrapping_add cursor5 1#usize, by simp [hsgn, hadd5], ?_, ?_⟩
        · rw [hadd5, ← List.drop_drop, hcur5_drop]; simp [hsgn]
        · intro α k
          rw [hsb_some]
          dsimp only
          rcases hsgn_ok sb hsgn with rfl | rfl
          · split
            · rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok]
            · contradiction
            · rename_i hne _; exact absurd rfl hne
          · split
            · contradiction
            · rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok]
            · rename_i _ hne; exact absurd rfl hne
    obtain ⟨cursor6, hcur6_val, hcur6_drop, hcur6_bind⟩ := hcur6_spec
    have hcur6_le : cursor6.val ≤ bytes.val.length := by simp [cursor5, hadd4] at hcur6_val; omega
    obtain ⟨cntE, cursor7, hdigE, hcntE, hcur7_val⟩ :=
      json_number_digits_exact w64 bytes hlen32 cursor6 hcur6_le es rest hcur6_drop hes_all hbnd.1
    have hcntE_ne0 : cntE ≠ 0#usize := by
      intro h0; have := congrArg UScalar.val h0
      rw [hcntE] at this; exact hes_ne (List.eq_nil_of_length_eq_zero this)
    have htot : cursor7.val = cursor.val + p.bytes.length := by
      simp [cursor5, hadd4] at hcur6_val; omega
    refine ⟨UScalar.cast .U32 cursor, UScalar.cast .U32 cursor7, cursor7, ?_,
      usize_cast_u32_val cursor (by omega),
      by rw [usize_cast_u32_val cursor7 (by omega), htot], htot⟩
    unfold Kernel.json.number
    rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hcur1_eq, Std.bind_ok,
      hdig1, Std.bind_ok]
    dsimp only [uncurry]
    rw [ite_eq_right hcnt1_ne0, hlead_ok, Std.bind_ok]
    dsimp only
    rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hfrac_eq, Std.bind_ok]
    dsimp only
    rw [slice_get_usize_eq, Std.bind_ok, heb_some]
    dsimp only
    have hfinish :
        (do
          let cursor5 ← lift (Std.Usize.wrapping_add cursor4 1#usize)
          let o3 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes cursor5
          let b3 ←
            match o3 with
            | none => Result.ok false
            | some i =>
              match i with
              | 43#uscalar => Result.ok true
              | 45#uscalar => Result.ok true
              | _ => Result.ok false
          let cursor6 ←
            if b3 = true then Result.ok (Std.Usize.wrapping_add cursor5 1#usize)
            else Result.ok cursor5
          let (i, cursor7) ←
            Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor6
          if i = 0#usize then do
            let e1 ← core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid JSON number")
            Result.ok (core.result.Result.Err e1, cursor7)
          else do
            let i1 ← lift (UScalar.cast .U32 cursor)
            let i2 ← lift (UScalar.cast .U32 cursor7)
            Result.ok (core.result.Result.Ok (i1, i2), cursor7)) =
        Result.ok (.Ok (UScalar.cast .U32 cursor, UScalar.cast .U32 cursor7), cursor7) := by
      dsimp only [lift]
      rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok, hcur6_bind]
      rw [hdigE, Std.bind_ok]
      dsimp only [uncurry]
      rw [ite_eq_right hcntE_ne0, Std.bind_ok, Std.bind_ok]
    rcases heb_ok with rfl | rfl
    · split
      · rw [Std.bind_ok, ite_eq_left rfl]; exact hfinish
      · contradiction
      · rename_i hne _; exact absurd rfl hne
    · split
      · contradiction
      · rw [Std.bind_ok, ite_eq_left rfl]; exact hfinish
      · rename_i _ hne; exact absurd rfl hne

/-- Bridge from `Kernel.json.number` on valid UTF-8 `v.text` to `NumberSliceAt`,
`CanonicalNatDigits`, `ValueNaturalDigits`, and `Kernel.ingest.index`:
any `Item.Number s e` installed from `Kernel.json.number v.text cursor = .ok (.Ok (s, e), cursor')`
has a non-empty `NumberSliceAt`, never triggers the synthetic empty-slice panic in `as_natural`,
satisfies `CanonicalNatDigits` and `ValueNaturalDigits` (with clean `ingest.index` success)
whenever all bytes in its span are ASCII digits, and is concretely rejected by both
`natural_digits` and `ingest.index` whenever it contains a minus sign, fraction, or exponent. -/
theorem json_number_natural_index_bridge (w64 : System.Platform.numBits = 64)
    {v : Kernel.json.Value} {textCs : List Char}
    (hutf8 : v.text.val = bytesOfChars textCs)
    (hlen : v.text.val.length < U32.max)
    {cursor cursor' : Std.Usize} (hcur : cursor.val ≤ v.text.val.length)
    {s e : Std.U32}
    (hnum : Kernel.json.number v.text cursor = .ok (.Ok (s, e), cursor'))
    (hitem : v.doc.items.val[v.index.val]? = some (.Number s e)) :
    let raw := (v.text.val.drop s.val).take (e.val - s.val)
    NumberSliceAt v.text (.Number s e) raw ∧
    raw ≠ [] ∧
    ((∀ b ∈ raw, 48 ≤ b.val ∧ b.val ≤ 57) →
      CanonicalNatDigits raw ∧
      ValueNaturalDigits v raw ∧
      ∃ idx : Kernel.ingest.Index,
        Kernel.ingest.index v = .ok (.Ok idx) ∧
        indexToNat idx = natOfDigitBytes raw ∧
        (natOfDigitBytes raw ≤ U64.max → ∃ u, idx = .Small u ∧ u.val = natOfDigitBytes raw) ∧
        (U64.max < natOfDigitBytes raw → ∃ b, idx = .Big b ∧ b.val = natOfDigitBytes raw)) ∧
    ((∃ b ∈ raw, ¬ (48 ≤ b.val ∧ b.val ≤ 57)) →
      (∃ err, Kernel.json.Value.natural_digits v = .ok (.Err err)) ∧
      (∃ err, Kernel.ingest.index v = .ok (.Err err))) := by
  obtain ⟨hs, he, hlt, hle, hne, p, hpv, hraw, _⟩ := json_number_ok_spec w64 hlen hcur hnum
  have hascii_all : ∀ b ∈ (v.text.val.drop s.val).take (e.val - s.val), b.val < 0x80 := by
    rw [hraw]; exact p.bytes_ascii hpv
  have hraw_len : ((v.text.val.drop s.val).take (e.val - s.val)).length = e.val - s.val :=
    list_slice_drop_take_len v.text.val s.val e.val (by omega) (by omega)
  have hcb_s : StdModel.charBoundary v.text s.val = true := by
    have hlt_s : s.val < v.text.val.length := by omega
    have hmem0 : v.text.val[s.val]'hlt_s ∈ (v.text.val.drop s.val).take (e.val - s.val) := by
      have h0 : 0 < ((v.text.val.drop s.val).take (e.val - s.val)).length := by omega
      have := List.getElem_mem h0
      simpa [List.getElem_take, List.getElem_drop] using this
    exact charBoundary_of_ascii_byte v.text s.val (List.getElem?_eq_getElem hlt_s) (hascii_all _ hmem0)
  have hcb_e : StdModel.charBoundary v.text e.val = true := by
    have hpos_e : 0 < e.val := by omega
    have hmem_last : v.text.val[e.val - 1]'(by omega) ∈ (v.text.val.drop s.val).take (e.val - s.val) := by
      have hj : e.val - s.val - 1 < ((v.text.val.drop s.val).take (e.val - s.val)).length := by omega
      have h1 := List.getElem_mem hj
      rw [List.getElem_take, List.getElem_drop] at h1
      have hidx : s.val + (e.val - s.val - 1) = e.val - 1 := by omega
      simpa [hidx] using h1
    exact charBoundary_after_ascii_in_utf8 v.text textCs hutf8 e.val hpos_e (by omega) (hascii_all _ hmem_last)
  have hns : NumberSliceAt v.text (.Number s e) ((v.text.val.drop s.val).take (e.val - s.val)) :=
    ⟨s, e, rfl, by omega, by omega, hcb_s, hcb_e, rfl⟩
  refine ⟨hns, hne, ?_, ?_⟩
  · intro hall
    have hnat : p.isNatural = true := (p.all_digits_iff_isNatural hpv).mp (hraw ▸ hall)
    have hcanon : CanonicalNatDigits ((v.text.val.drop s.val).take (e.val - s.val)) :=
      hraw.symm ▸ (p.canonical_of_isNatural hpv hnat).2
    have hvnd : ValueNaturalDigits v ((v.text.val.drop s.val).take (e.val - s.val)) :=
      ⟨s, e, hitem, hns, hne, hall⟩
    exact ⟨hcanon, hvnd, ingest_index_of_valueNaturalDigits w64 hvnd⟩
  · intro hbad
    exact ⟨(json_value_natural_digits_spec w64 hitem hns).2 hbad,
      ingest_index_rejects_non_digit w64 hitem hns hbad⟩

/-! ## Section 5: Malformed Number Rejections in `Kernel.json.number` -/

/-- `Kernel.json.number` concretely rejects inputs with no integer digit after the optional
leading `'-'` (e.g. `""`, `"-"`, `"-a"`, `".5"`, `"e1"`). -/
theorem json_number_rejects_no_digits (w64 : System.Platform.numBits = 64)
    {bytes : Slice Std.U8} (hlen : bytes.val.length < U32.max)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (hno : ∀ b, bytes.val[cursor.val + (if bytes.val[cursor.val]? == some 45#u8 then 1 else 0)]? = some b →
      ¬ (48 ≤ b.val ∧ b.val ≤ 57)) :
    ∃ err cursor', Kernel.json.number bytes cursor = .ok (.Err err, cursor') := by
  have hlen32 : bytes.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "invalid JSON number"
    (u32_bound_short' _ (by decide))
  let neg : Bool := (bytes.val[cursor.val]? == some 45#u8)
  have hcur1 : ∃ cursor1 : Std.Usize,
      (if neg = true then Result.ok (Std.Usize.wrapping_add cursor 1#usize)
        else Result.ok cursor) = .ok cursor1 ∧
      cursor1.val = cursor.val + (if neg then 1 else 0) ∧
      cursor1.val ≤ bytes.val.length := by
    cases hneg : neg with
    | false => exact ⟨cursor, rfl, by simp, hcur⟩
    | true =>
      have h45 : bytes.val[cursor.val]? = some 45#u8 := by simpa [neg] using hneg
      have hlt : cursor.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h45; cases h45
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      exact ⟨Std.Usize.wrapping_add cursor 1#usize, rfl, by simp [hadd], by omega⟩
  obtain ⟨cursor1, hcur1_eq, hcur1_val, hcur1_le⟩ := hcur1
  have hdrop1 : bytes.val.drop cursor1.val = [] ++ bytes.val.drop cursor1.val := rfl
  have hstop1 : ∀ b, (bytes.val.drop cursor1.val).head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
    intro b hb
    rw [List.head?_drop] at hb
    exact hno b (by simpa [neg, hcur1_val] using hb)
  obtain ⟨count, cursor2, hdig, hcnt, _⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor1 hcur1_le [] (bytes.val.drop cursor1.val)
      hdrop1 (fun _ h => by cases h) hstop1
  have hcz : count = 0#usize := UScalar.eq_of_val_eq (by simpa using hcnt)
  refine ⟨err, cursor2, ?_⟩
  unfold Kernel.json.number
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok,
    show (bytes.val[cursor.val]? == some 45#u8) = neg from rfl, hcur1_eq, Std.bind_ok,
    hdig, Std.bind_ok]
  dsimp only [uncurry]
  rw [hcz, ite_eq_left rfl, herr, Std.bind_ok]

/-- `Kernel.json.number` concretely rejects any number with a leading `'0'` followed by at
least one more ASCII digit (e.g. `"00"`, `"01"`, `"-00"`, `"-01"`, `"00.5"`, `"01e2"`). -/
theorem json_number_rejects_leading_zero (w64 : System.Platform.numBits = 64)
    {bytes : Slice Std.U8} (hlen : bytes.val.length < U32.max)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (neg : Bool) (d1 : Std.U8) (ds rest : List Std.U8)
    (hd1 : 48 ≤ d1.val ∧ d1.val ≤ 57)
    (hds : ∀ b ∈ ds, 48 ≤ b.val ∧ b.val ≤ 57)
    (hstop : ∀ b, rest.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57))
    (hdrop : bytes.val.drop cursor.val =
      (if neg then [45#u8] else []) ++ (48#u8 :: d1 :: ds) ++ rest) :
    ∃ err cursor', Kernel.json.number bytes cursor = .ok (.Err err, cursor') := by
  have hlen32 : bytes.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "invalid JSON number"
    (u32_bound_short' _ (by decide))
  have hlen_drop : bytes.val.length - cursor.val =
      (if neg then 1 else 0) + (ds.length + 2) + rest.length := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, List.length_cons] at this
    cases neg <;> simp at this ⊢ <;> omega
  have hcur1 : ∃ cursor1 : Std.Usize,
      (if (bytes.val[cursor.val]? == some 45#u8) = true
        then Result.ok (Std.Usize.wrapping_add cursor 1#usize)
        else Result.ok cursor) = .ok cursor1 ∧
      cursor1.val = cursor.val + (if neg then 1 else 0) ∧
      bytes.val.drop cursor1.val = (48#u8 :: d1 :: ds) ++ rest := by
    cases neg with
    | false =>
      have h0 : bytes.val[cursor.val]? = some 48#u8 := by
        have := congrArg List.head? hdrop
        simpa [List.head?_drop] using this
      refine ⟨cursor, by simp [h0], by simp, by simpa using hdrop⟩
    | true =>
      have h0 : bytes.val[cursor.val]? = some 45#u8 := by
        have := congrArg List.head? hdrop
        simpa [List.head?_drop] using this
      have hlt : cursor.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      refine ⟨Std.Usize.wrapping_add cursor 1#usize, by simp [h0], by simp [hadd], ?_⟩
      rw [hadd, ← List.drop_drop, hdrop]; rfl
  obtain ⟨cursor1, hcur1_eq, hcur1_val, hcur1_drop⟩ := hcur1
  have hall : ∀ b ∈ (48#u8 :: d1 :: ds), 48 ≤ b.val ∧ b.val ≤ 57 := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb1
    · have : (48#u8).val = 48 := rfl; omega
    · rcases List.mem_cons.mp hb1 with rfl | hb2
      · exact hd1
      · exact hds b hb2
  obtain ⟨count, cursor2, hdig, hcnt, _⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor1 (by omega)
      (48#u8 :: d1 :: ds) rest hcur1_drop hall hstop
  have hcnt_ne0 : count ≠ 0#usize := by
    intro h0; have := congrArg UScalar.val h0; simp [hcnt] at this
  have hcnt_gt1 : count > 1#usize := by
    change 1 < count.val; simp [hcnt]
  have hidx0 : bytes.val[cursor1.val]? = some 48#u8 := by
    have := congrArg List.head? hcur1_drop
    simpa [List.head?_drop] using this
  refine ⟨err, cursor2, ?_⟩
  unfold Kernel.json.number
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hcur1_eq, Std.bind_ok,
    hdig, Std.bind_ok]
  dsimp only [uncurry]
  rw [ite_eq_right hcnt_ne0, ite_eq_left hcnt_gt1, slice_index_usize_u8_eq bytes cursor1 hidx0,
    Std.bind_ok, ite_eq_left rfl, herr, Std.bind_ok, Std.bind_ok]

/-- `Kernel.json.number` concretely rejects a valid integer part followed by `'.'` with no
following ASCII digit (e.g. `"0."`, `"1."`, `"1.e2"`, `"-0."`). -/
theorem json_number_rejects_dangling_dot (w64 : System.Platform.numBits = 64)
    {bytes : Slice Std.U8} (hlen : bytes.val.length < U32.max)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (neg : Bool) (intDigits rest : List Std.U8)
    (hint : CanonicalNatDigits intDigits)
    (hstop : ∀ b, rest.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57))
    (hdrop : bytes.val.drop cursor.val =
      (if neg then [45#u8] else []) ++ intDigits ++ (46#u8 :: rest)) :
    ∃ err cursor', Kernel.json.number bytes cursor = .ok (.Err err, cursor') := by
  have hlen32 : bytes.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "invalid JSON number"
    (u32_bound_short' _ (by decide))
  have hlen_drop : bytes.val.length - cursor.val =
      (if neg then 1 else 0) + intDigits.length + (rest.length + 1) := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, List.length_cons] at this
    cases neg <;> simp at this ⊢ <;> omega
  have hint_ne : intDigits ≠ [] := hint.1
  have hint_all : ∀ b ∈ intDigits, 48 ≤ b.val ∧ b.val ≤ 57 := hint.2.1
  have hcur1 : ∃ cursor1 : Std.Usize,
      (if (bytes.val[cursor.val]? == some 45#u8) = true
        then Result.ok (Std.Usize.wrapping_add cursor 1#usize)
        else Result.ok cursor) = .ok cursor1 ∧
      cursor1.val = cursor.val + (if neg then 1 else 0) ∧
      bytes.val.drop cursor1.val = intDigits ++ (46#u8 :: rest) := by
    cases neg with
    | false =>
      have h0 : bytes.val[cursor.val]? = intDigits.head? := by
        have := congrArg List.head? hdrop
        cases hid : intDigits with
        | nil => exact absurd hid hint_ne
        | cons d ds => simpa [hid, List.head?_drop] using this
      have hbeq : (bytes.val[cursor.val]? == some 45#u8) = false := by
        rw [h0]
        cases hhd : intDigits.head? with
        | none => rfl
        | some d =>
          have hd := hint_all d (List.mem_of_head? hhd)
          have hne : d ≠ 45#u8 := by intro h; have := congrArg UScalar.val h; have : (45#u8).val = 45 := rfl; omega
          rw [option_u8_beq_some]; exact beq_false_of_ne hne
      refine ⟨cursor, by rw [hbeq]; rfl, by simp, by simpa using hdrop⟩
    | true =>
      have h0 : bytes.val[cursor.val]? = some 45#u8 := by
        have := congrArg List.head? hdrop; simpa [List.head?_drop] using this
      have hlt : cursor.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      refine ⟨Std.Usize.wrapping_add cursor 1#usize, by simp [h0], by simp [hadd], ?_⟩
      rw [hadd, ← List.drop_drop, hdrop]; rfl
  obtain ⟨cursor1, hcur1_eq, hcur1_val, hcur1_drop⟩ := hcur1
  have hstop46 : ∀ b, (46#u8 :: rest).head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
    intro b hb; simp at hb; subst hb; have : (46#u8).val = 46 := rfl; omega
  obtain ⟨count, cursor2, hdig1, hcnt1, hcur2_val⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor1 (by omega) intDigits (46#u8 :: rest)
      hcur1_drop hint_all hstop46
  have hcnt1_ne0 : count ≠ 0#usize := by
    intro h0; have := congrArg UScalar.val h0; rw [hcnt1] at this
    exact hint_ne (List.eq_nil_of_length_eq_zero this)
  have hlead_ok :
      (if count > 1#usize then
          do
            let i ← Slice.index_usize bytes cursor1
            if i = 48#u8 then do
              let e ← core.convert.IntoFrom.into
                Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "invalid JSON number")
              Result.ok (Sum.inr (core.result.Result.Err e, cursor2))
            else Result.ok (Sum.inl cursor2)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor2) := by
    by_cases hgt1 : count > 1#usize
    · have hlen_gt1 : 1 < intDigits.length := by have : 1 < count.val := hgt1; omega
      have hne48_hd := hint.2.2 hlen_gt1
      cases hid : intDigits with
      | nil => exact absurd hid hint_ne
      | cons d ds =>
        have hidx0 : bytes.val[cursor1.val]? = some d := by
          have := congrArg List.head? hcur1_drop; simpa [hid, List.head?_drop] using this
        have hne48 : d ≠ 48#u8 := by intro h; subst h; rw [hid] at hne48_hd; exact hne48_hd rfl
        rw [ite_eq_left hgt1, slice_index_usize_u8_eq bytes cursor1 hidx0, Std.bind_ok,
          ite_eq_right hne48]
    · rw [ite_eq_right hgt1]
  have hcur2_drop : bytes.val.drop cursor2.val = 46#u8 :: rest := by
    rw [hcur2_val, ← List.drop_drop, hcur1_drop, List.drop_left]
  have h46 : bytes.val[cursor2.val]? = some 46#u8 := by
    have := congrArg List.head? hcur2_drop; simpa [List.head?_drop] using this
  have hlt2 : cursor2.val < bytes.val.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at h46; cases h46
  have hadd2 := usize_wrapping_add_one w64 cursor2 (by omega)
  let cursor3 := Std.Usize.wrapping_add cursor2 1#usize
  have hcur3_drop : bytes.val.drop cursor3.val = [] ++ rest := by
    rw [show cursor3.val = cursor2.val + 1 from hadd2, ← List.drop_drop, hcur2_drop]; rfl
  obtain ⟨cntF, cursor5, hdigF, hcntF, _⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor3 (by simp [cursor3, hadd2]; omega)
      [] rest hcur3_drop (fun _ h => by cases h) hstop
  have hcntF0 : cntF = 0#usize := UScalar.eq_of_val_eq (by simpa using hcntF)
  refine ⟨err, cursor5, ?_⟩
  unfold Kernel.json.number
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hcur1_eq, Std.bind_ok,
    hdig1, Std.bind_ok]
  dsimp only [uncurry]
  rw [ite_eq_right hcnt1_ne0, hlead_ok, Std.bind_ok]
  dsimp only
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok]
  simp only [h46, beq_self_eq_true, ↓reduceIte]
  dsimp only [lift]
  rw [Std.bind_ok, hdigF, Std.bind_ok]
  dsimp only [uncurry]
  rw [hcntF0, ite_eq_left rfl, herr, Std.bind_ok, Std.bind_ok]

/-- `Kernel.json.number` concretely rejects a valid integer (with optional fraction) followed by
`'e'`/`'E'` (and optional `'+'`/`'-'`) with no following ASCII digit (e.g. `"1e"`, `"1E"`,
`"1e+"`, `"1e-"`, `"1.5e+"`). -/
theorem json_number_rejects_dangling_exp (w64 : System.Platform.numBits = 64)
    {bytes : Slice Std.U8} (hlen : bytes.val.length < U32.max)
    (cursor : Std.Usize) (hcur : cursor.val ≤ bytes.val.length)
    (p : JsonNumberParts) (hv : p.Valid) (hnoExp : p.expPart = none)
    (eb : Std.U8) (heb : eb = 101#u8 ∨ eb = 69#u8)
    (sgn : Option Std.U8) (hsgn : ∀ sb, sgn = some sb → sb = 43#u8 ∨ sb = 45#u8)
    (rest : List Std.U8)
    (hsgn_none : sgn = none → ∀ b, rest.head? = some b → b ≠ 43#u8 ∧ b ≠ 45#u8)
    (hstop : ∀ b, rest.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57))
    (hdrop : bytes.val.drop cursor.val =
      p.bytes ++ (eb :: (match sgn with | none => [] | some sb => [sb]) ++ rest)) :
    ∃ err cursor', Kernel.json.number bytes cursor = .ok (.Err err, cursor') := by
  have hlen32 : bytes.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "invalid JSON number"
    (u32_bound_short' _ (by decide))
  let sgnBytes := match sgn with | none => [] | some sb => [sb]
  let tail := eb :: sgnBytes ++ rest
  have hlen_drop : bytes.val.length - cursor.val = p.bytes.length + (1 + sgnBytes.length + rest.length) := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, List.length_cons] at this
    change bytes.val.length - cursor.val = p.bytes.length + (1 + sgnBytes.length + rest.length)
    have hsg_len : (match sgn with | none => [] | some sb => [sb]).length = sgnBytes.length := rfl
    omega
  have hint_ne : p.intDigits ≠ [] := hv.1.1
  have hint_all : ∀ b ∈ p.intDigits, 48 ≤ b.val ∧ b.val ≤ 57 := hv.1.2.1
  let fracBytes := match p.fracDigits with | none => [] | some fs => 46#u8 :: fs
  have hpb_eq : p.bytes = (if p.neg then [45#u8] else []) ++ p.intDigits ++ fracBytes := by
    simp [JsonNumberParts.bytes, fracBytes, hnoExp]
  have hpb_len : p.bytes.length = (if p.neg then 1 else 0) + p.intDigits.length + fracBytes.length := by
    rw [hpb_eq]; cases p.neg <;> simp [List.length_append]; omega
  have hcur1 : ∃ cursor1 : Std.Usize,
      (if (bytes.val[cursor.val]? == some 45#u8) = true
        then Result.ok (Std.Usize.wrapping_add cursor 1#usize)
        else Result.ok cursor) = .ok cursor1 ∧
      cursor1.val = cursor.val + (if p.neg then 1 else 0) ∧
      bytes.val.drop cursor1.val = p.intDigits ++ (fracBytes ++ tail) := by
    cases hneg : p.neg with
    | false =>
      have h0 : bytes.val[cursor.val]? = p.intDigits.head? := by
        have := congrArg List.head? hdrop
        cases hid : p.intDigits with
        | nil => exact absurd hid hint_ne
        | cons d ds => simpa [hpb_eq, hneg, hid, List.head?_drop, tail, sgnBytes] using this
      have hbeq : (bytes.val[cursor.val]? == some 45#u8) = false := by
        rw [h0]
        cases hhd : p.intDigits.head? with
        | none => rfl
        | some d =>
          have hd := hint_all d (List.mem_of_head? hhd)
          have hne : d ≠ 45#u8 := by intro h; have := congrArg UScalar.val h; have : (45#u8).val = 45 := rfl; omega
          rw [option_u8_beq_some]; exact beq_false_of_ne hne
      refine ⟨cursor, by rw [hbeq]; rfl, by simp,
        by simpa [hpb_eq, hneg, tail, sgnBytes, List.append_assoc] using hdrop⟩
    | true =>
      have h0 : bytes.val[cursor.val]? = some 45#u8 := by
        have := congrArg List.head? hdrop
        simpa [hpb_eq, hneg, List.head?_drop] using this
      have hlt : cursor.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
      have hadd := usize_wrapping_add_one w64 cursor (by omega)
      refine ⟨Std.Usize.wrapping_add cursor 1#usize, by simp [h0], by simp [hadd], ?_⟩
      rw [hadd, ← List.drop_drop, hdrop]
      simp [hpb_eq, hneg, tail, sgnBytes, List.append_assoc]
  obtain ⟨cursor1, hcur1_eq, hcur1_val, hcur1_drop⟩ := hcur1
  have hcur1_le : cursor1.val ≤ bytes.val.length := by omega
  have hint_stop : ∀ b, (fracBytes ++ tail).head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
    intro b hb
    cases hf : p.fracDigits with
    | some fs =>
      simp only [fracBytes, hf, List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; have : (46#u8).val = 46 := rfl; omega
    | none =>
      simp only [fracBytes, hf, tail, List.nil_append, List.cons_append, List.head?_cons,
        Option.some.injEq] at hb
      subst hb
      rcases heb with rfl | rfl
      · have : (101#u8).val = 101 := rfl; omega
      · have : (69#u8).val = 69 := rfl; omega
  obtain ⟨count, cursor2, hdig1, hcnt1, hcur2_val⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor1 hcur1_le p.intDigits (fracBytes ++ tail)
      hcur1_drop hint_all hint_stop
  have hcnt1_ne0 : count ≠ 0#usize := by
    intro h0; have := congrArg UScalar.val h0; rw [hcnt1] at this
    exact hint_ne (List.eq_nil_of_length_eq_zero this)
  have hlead_ok :
      (if count > 1#usize then
          do
            let i ← Slice.index_usize bytes cursor1
            if i = 48#u8 then do
              let e ← core.convert.IntoFrom.into
                Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "invalid JSON number")
              Result.ok (Sum.inr (core.result.Result.Err e, cursor2))
            else Result.ok (Sum.inl cursor2)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor2) := by
    by_cases hgt1 : count > 1#usize
    · have hlen_gt1 : 1 < p.intDigits.length := by have : 1 < count.val := hgt1; omega
      have hne48_hd := hv.1.2.2 hlen_gt1
      cases hid : p.intDigits with
      | nil => exact absurd hid hint_ne
      | cons d ds =>
        have hidx0 : bytes.val[cursor1.val]? = some d := by
          have := congrArg List.head? hcur1_drop; simpa [hid, List.head?_drop] using this
        have hne48 : d ≠ 48#u8 := by intro h; subst h; rw [hid] at hne48_hd; exact hne48_hd rfl
        rw [ite_eq_left hgt1, slice_index_usize_u8_eq bytes cursor1 hidx0, Std.bind_ok,
          ite_eq_right hne48]
    · rw [ite_eq_right hgt1]
  have hcur2_drop : bytes.val.drop cursor2.val = fracBytes ++ tail := by
    rw [hcur2_val, ← List.drop_drop, hcur1_drop, List.drop_left]
  have hcur2_le : cursor2.val ≤ bytes.val.length := by omega
  have hfrac_ok : ∃ cursor4 : Std.Usize,
      (if (bytes.val[cursor2.val]? == some 46#u8) = true then do
          let cursor4 ← lift (Std.Usize.wrapping_add cursor2 1#usize)
          let (i, cursor5) ←
            Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor4
          if i = 0#usize then do
            let e ← core.convert.IntoFrom.into
              Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
              (toStr "invalid JSON number")
            Result.ok (Sum.inr (core.result.Result.Err e, cursor5))
          else Result.ok (Sum.inl cursor5)
        else Result.ok (Sum.inl cursor2)
      : Result (Std.Usize ⊕ (core.result.Result (Std.U32 × Std.U32)
          (Kernel.error_ast.Error Kernel.error.Diagnostic) × Std.Usize))) = .ok (Sum.inl cursor4) ∧
      cursor4.val = cursor2.val + fracBytes.length ∧
      bytes.val.drop cursor4.val = tail := by
    cases hf : p.fracDigits with
    | none =>
      have h0 : bytes.val[cursor2.val]? = some eb := by
        have := congrArg List.head? hcur2_drop
        simpa [fracBytes, hf, tail, List.head?_drop] using this
      have hne46 : (bytes.val[cursor2.val]? == some 46#u8) = false := by
        rw [h0]; rcases heb with rfl | rfl <;> decide
      refine ⟨cursor2, by rw [hne46]; rfl, by simp [fracBytes, hf],
        by simpa [fracBytes, hf] using hcur2_drop⟩
    | some fs =>
      obtain ⟨hfs_ne, hfs_all⟩ := hv.2.1 fs hf
      have h46 : bytes.val[cursor2.val]? = some 46#u8 := by
        have := congrArg List.head? hcur2_drop; simpa [fracBytes, hf, List.head?_drop] using this
      have hlt2 : cursor2.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h46; cases h46
      have hadd2 := usize_wrapping_add_one w64 cursor2 (by omega)
      let cursor3 := Std.Usize.wrapping_add cursor2 1#usize
      have hcur3_drop : bytes.val.drop cursor3.val = fs ++ tail := by
        rw [show cursor3.val = cursor2.val + 1 from hadd2, ← List.drop_drop, hcur2_drop]
        simp [fracBytes, hf]
      have hfs_stop : ∀ b, tail.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
        intro b hb
        simp only [tail, List.cons_append, List.head?_cons, Option.some.injEq] at hb
        subst hb
        rcases heb with rfl | rfl
        · have : (101#u8).val = 101 := rfl; omega
        · have : (69#u8).val = 69 := rfl; omega
      obtain ⟨cntF, cursor5, hdigF, hcntF, hcur5_val⟩ :=
        json_number_digits_exact w64 bytes hlen32 cursor3 (by simp [cursor3, hadd2]; omega)
          fs tail hcur3_drop hfs_all hfs_stop
      have hcntF_ne0 : cntF ≠ 0#usize := by
        intro h0; have := congrArg UScalar.val h0; rw [hcntF] at this
        exact hfs_ne (List.eq_nil_of_length_eq_zero this)
      refine ⟨cursor5, ?_, by simp [fracBytes, hf, hcur5_val, cursor3, hadd2]; omega, ?_⟩
      · simp only [h46, beq_self_eq_true, ↓reduceIte]
        dsimp only [lift]
        rw [Std.bind_ok, hdigF, Std.bind_ok]
        dsimp only [uncurry]
        rw [ite_eq_right hcntF_ne0]
      · rw [hcur5_val, ← List.drop_drop, hcur3_drop, List.drop_left]
  obtain ⟨cursor4, hfrac_eq, hcur4_val, hcur4_drop⟩ := hfrac_ok
  have heb_some : bytes.val[cursor4.val]? = some eb := by
    have := congrArg List.head? hcur4_drop
    simpa [tail, List.head?_drop] using this
  have hlt4 : cursor4.val < bytes.val.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at heb_some; cases heb_some
  have hadd4 := usize_wrapping_add_one w64 cursor4 (by omega)
  let cursor5 := Std.Usize.wrapping_add cursor4 1#usize
  have hcur5_drop : bytes.val.drop cursor5.val = sgnBytes ++ rest := by
    rw [show cursor5.val = cursor4.val + 1 from hadd4, ← List.drop_drop, hcur4_drop]
    simp [tail]
  have hsgn_step : ∃ cursor6 : Std.Usize,
      cursor6.val ≤ bytes.val.length ∧
      (∀ b, (bytes.val.drop cursor6.val).head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57)) ∧
      ∀ {α : Type _} (k : Std.Usize → Result α),
        (do
          let b3 ←
            match bytes.val[cursor5.val]? with
            | none => Result.ok false
            | some i =>
              match i with
              | 43#uscalar => Result.ok true
              | 45#uscalar => Result.ok true
              | _ => Result.ok false
          let c6 ←
            if b3 = true then Result.ok (Std.Usize.wrapping_add cursor5 1#usize)
            else Result.ok cursor5
          k c6) = k cursor6 := by
    cases hs : sgn with
    | none =>
      have h5_drop : bytes.val.drop cursor5.val = rest := by simpa [sgnBytes, hs] using hcur5_drop
      have h5 : bytes.val[cursor5.val]? = rest.head? := by rw [← List.head?_drop, h5_drop]
      refine ⟨cursor5, by simp [cursor5, hadd4]; omega, by rw [h5_drop]; exact hstop, ?_⟩
      intro α k
      rw [h5]
      cases hrh : rest.head? with
      | none =>
        dsimp only; rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok]
      | some b =>
        obtain ⟨h43, h45⟩ := hsgn_none hs b hrh
        dsimp only
        split
        · exact absurd rfl h43
        · exact absurd rfl h45
        · rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, Std.bind_ok]
    | some sb =>
      have hsb_some : bytes.val[cursor5.val]? = some sb := by
        have := congrArg List.head? hcur5_drop; simpa [sgnBytes, hs, List.head?_drop] using this
      have hlt5 : cursor5.val < bytes.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsb_some; cases hsb_some
      have hadd5 := usize_wrapping_add_one w64 cursor5 (by omega)
      refine ⟨Std.Usize.wrapping_add cursor5 1#usize, by simp [hadd5]; omega, ?_, ?_⟩
      · rw [hadd5, ← List.drop_drop, hcur5_drop]; simpa [sgnBytes, hs] using hstop
      · intro α k
        rw [hsb_some]; dsimp only
        rcases hsgn sb hs with rfl | rfl
        · split
          · rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok]
          · contradiction
          · rename_i hne _; exact absurd rfl hne
        · split
          · contradiction
          · rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok]
          · rename_i _ hne; exact absurd rfl hne
  obtain ⟨cursor6, hcur6_le, hstop6, hcur6_bind⟩ := hsgn_step
  obtain ⟨cntE, cursor7, hdigE, hcntE, _⟩ :=
    json_number_digits_exact w64 bytes hlen32 cursor6 hcur6_le [] (bytes.val.drop cursor6.val)
      rfl (fun _ h => by cases h) hstop6
  have hcntE0 : cntE = 0#usize := UScalar.eq_of_val_eq (by simpa using hcntE)
  refine ⟨err, cursor7, ?_⟩
  unfold Kernel.json.number
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hcur1_eq, Std.bind_ok,
    hdig1, Std.bind_ok]
  dsimp only [uncurry]
  rw [ite_eq_right hcnt1_ne0, hlead_ok, Std.bind_ok]
  dsimp only
  rw [slice_get_usize_eq, Std.bind_ok, option_u8_eq_some, Std.bind_ok, hfrac_eq, Std.bind_ok]
  dsimp only
  rw [slice_get_usize_eq, Std.bind_ok, heb_some]
  dsimp only
  have hfinish :
      (do
        let cursor5 ← lift (Std.Usize.wrapping_add cursor4 1#usize)
        let o3 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes cursor5
        let b3 ←
          match o3 with
          | none => Result.ok false
          | some i =>
            match i with
            | 43#uscalar => Result.ok true
            | 45#uscalar => Result.ok true
            | _ => Result.ok false
        let cursor6 ←
          if b3 = true then Result.ok (Std.Usize.wrapping_add cursor5 1#usize)
          else Result.ok cursor5
        let (i, cursor7) ←
          Kernel.json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor6
        if i = 0#usize then do
          let e1 ← core.convert.IntoFrom.into
            Kernel.error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
            (toStr "invalid JSON number")
          Result.ok (core.result.Result.Err e1, cursor7)
        else do
          let i1 ← lift (UScalar.cast .U32 cursor)
          let i2 ← lift (UScalar.cast .U32 cursor7)
          Result.ok (core.result.Result.Ok (i1, i2), cursor7)) =
      Result.ok (.Err err, cursor7) := by
    dsimp only [lift]
    rw [Std.bind_ok, slice_get_usize_eq, Std.bind_ok, hcur6_bind, hdigE, Std.bind_ok]
    dsimp only [uncurry]
    rw [hcntE0, ite_eq_left rfl, herr, Std.bind_ok]
  rcases heb with rfl | rfl
  · split
    · rw [Std.bind_ok, ite_eq_left rfl]; exact hfinish
    · contradiction
    · rename_i hne _; exact absurd rfl hne
  · split
    · contradiction
    · rw [Std.bind_ok, ite_eq_left rfl]; exact hfinish
    · rename_i _ hne; exact absurd rfl hne

/-! ## Section 6: Caller Dispatch (`Document.push`, `Document.value`, `Document.parse`) -/

/-- Exact specification of `Kernel.json.Document.push` when `self.items.val.length < U32.max`. -/
theorem json_document_push_spec (w64 : System.Platform.numBits = 64)
    (self : Kernel.json.Document) (item : Kernel.json.Item)
    (hlen : self.items.val.length < U32.max) :
    ∃ (idx : Std.U32) (newItems : alloc.vec.Vec Kernel.json.Item),
      Kernel.json.Document.push self item = .ok (idx, { self with items := newItems }) ∧
      newItems.val = self.items.val ++ [item] ∧
      idx.val = self.items.val.length := by
  have hlen_lt_usize : self.items.val.length < Usize.max := by
    have := u32_max_eq; have := usize_max_eq w64; omega
  have hpush_ok : ∃ newItems : alloc.vec.Vec Kernel.json.Item,
      alloc.vec.Vec.push self.items item = .ok newItems ∧
      newItems.val = self.items.val ++ [item] := by
    unfold alloc.vec.Vec.push
    have hcond : (decide (self.items.val.length + 1 ≤ U32.max) ||
        decide (self.items.val.length + 1 ≤ Usize.max)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl (by omega)
    dsimp only
    rw [dite_eq_left hcond]
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]
  obtain ⟨newItems, hpush, hnew_val⟩ := hpush_ok
  have hnew_len : (alloc.vec.Vec.len newItems).val = self.items.val.length + 1 := by
    simp [alloc.vec.Vec.len, hnew_val]
  have hsub := usize_wrapping_sub_eq w64 (alloc.vec.Vec.len newItems) 1#usize (by
    rw [hnew_len]; exact Nat.le_add_left 1 _)
  have hsub_val : (Std.Usize.wrapping_sub (alloc.vec.Vec.len newItems) 1#usize).val =
      self.items.val.length := by
    rw [hsub, hnew_len]; rfl
  have hcast := usize_cast_u32_val (Std.Usize.wrapping_sub (alloc.vec.Vec.len newItems) 1#usize)
    (by rw [hsub_val]; have := u32_max_eq; omega)
  refine ⟨UScalar.cast .U32 (Std.Usize.wrapping_sub (alloc.vec.Vec.len newItems) 1#usize),
    newItems, ?_, hnew_val, by rw [hcast, hsub_val]⟩
  unfold Kernel.json.Document.push
  rw [hpush, Std.bind_ok]
  dsimp only [lift]
  rw [Std.bind_ok, Std.bind_ok]

/-- Caller dispatch for `Kernel.json.Document.value` when the first non-whitespace byte is
`'-'` or `'0'..'9'`: dispatches directly to `Kernel.json.number`, pushing `Item.Number s e` on
success or propagating `.Err err` with unchanged `self` on failure. -/
theorem json_document_value_number_dispatch (w64 : System.Platform.numBits = 64)
    (self : Kernel.json.Document) (bytes : Slice Std.U8) (cursor depth : Std.Usize)
    {c1 : Std.Usize} {b : Std.U8}
    (hws : Kernel.json.skip_whitespace bytes cursor = .ok c1)
    (hb : bytes.val[c1.val]? = some b)
    (hstart : b = 45#u8 ∨ (48 ≤ b.val ∧ b.val ≤ 57)) :
    (∀ s e c2,
      Kernel.json.number bytes c1 = .ok (.Ok (s, e), c2) →
      self.items.val.length < U32.max →
      ∃ (idx : Std.U32) (newItems : alloc.vec.Vec Kernel.json.Item),
        Kernel.json.Document.value self bytes cursor depth =
          .ok (.Ok idx, { self with items := newItems }, c2) ∧
        newItems.val = self.items.val ++ [.Number s e] ∧
        idx.val = self.items.val.length) ∧
    (∀ err c2,
      Kernel.json.number bytes c1 = .ok (.Err err, c2) →
      Kernel.json.Document.value self bytes cursor depth = .ok (.Err err, self, c2)) := by
  have hnot : b ≠ 123#u8 ∧ b ≠ 91#u8 ∧ b ≠ 34#u8 ∧ b ≠ 116#u8 ∧ b ≠ 102#u8 ∧ b ≠ 110#u8 := by
    rcases hstart with rfl | ⟨hlo, hhi⟩
    · decide
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg UScalar.val h <;>
        (have : (123#u8).val = 123 := rfl) <;>
        (have : (91#u8).val = 91 := rfl) <;>
        (have : (34#u8).val = 34 := rfl) <;>
        (have : (116#u8).val = 116 := rfl) <;>
        (have : (102#u8).val = 102 := rfl) <;>
        (have : (110#u8).val = 110 := rfl) <;> omega
  have hstep : Kernel.json.Document.value self bytes cursor depth =
      (do
        let (r, cursor2) ← Kernel.json.number bytes c1
        match r with
        | .Ok val =>
          let (start, «end») := val
          let (i1, self1) ← Kernel.json.Document.push self (.Number start «end»)
          Result.ok (.Ok i1, self1, cursor2)
        | .Err e =>
          Result.ok (.Err e, self, cursor2)) := by
    rw [Kernel.json.Document.value.eq_def, hws, Std.bind_ok, slice_get_usize_eq, Std.bind_ok, hb]
    dsimp only
    split
    · exact absurd rfl hnot.1
    · exact absurd rfl hnot.2.1
    · exact absurd rfl hnot.2.2.1
    · exact absurd rfl hnot.2.2.2.1
    · exact absurd rfl hnot.2.2.2.2.1
    · exact absurd rfl hnot.2.2.2.2.2
    · rw [Std.bind_ok]; rfl
    · rename_i _ _ _ _ _ _ hne45
      rcases hstart with rfl | ⟨hlo, hhi⟩
      · exact absurd rfl hne45
      · have h1 : (48#u8 : Std.U8) ≤ b := hlo
        have h2 : b ≤ (57#u8 : Std.U8) := hhi
        rw [ite_eq_left h1, ite_eq_left h2, Std.bind_ok]; rfl
  constructor
  · intro s e c2 hnum hlen
    obtain ⟨idx, newItems, hpush, hnew, hidx⟩ := json_document_push_spec w64 self (.Number s e) hlen
    refine ⟨idx, newItems, ?_, hnew, hidx⟩
    rw [hstep, hnum, Std.bind_ok]
    change (do
      let (i1, self1) ← Kernel.json.Document.push self (.Number s e)
      Result.ok (core.result.Result.Ok i1, self1, c2)) = _
    rw [hpush, Std.bind_tc_ok]
  · intro err c2 hnum
    rw [hstep, hnum, Std.bind_ok]
    rfl

/-- Top-level `Kernel.json.Document.parse` on a valid UTF-8 JSON number surrounded by optional
JSON whitespace: concretely succeeds with a single `Item.Number s e` spanning `p.bytes`,
establishes `NumberSliceAt` and non-emptiness, and connects directly to `CanonicalNatDigits`
and `Kernel.ingest.index`. -/
theorem json_document_parse_number_ok (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (text : Str) {textCs : List Char}
    (hutf8 : text.val = bytesOfChars textCs)
    (hlen : text.val.length < U32.max)
    (ws1 ws2 : List Std.U8) (p : JsonNumberParts) (hv : p.Valid)
    (htext : text.val = ws1 ++ p.bytes ++ ws2)
    (hws1 : ∀ b ∈ ws1, isJsonWs b = true)
    (hws2 : ∀ b ∈ ws2, isJsonWs b = true) :
    ∃ (s e : Std.U32) (v : Kernel.json.Value) (doc1 : Kernel.json.Document),
      Kernel.json.Document.parse doc text = .ok (.Ok v, doc1) ∧
      v = { text, doc := doc1, index := 0#u32 } ∧
      doc1.items.val = [.Number s e] ∧
      s.val = ws1.length ∧
      e.val = ws1.length + p.bytes.length ∧
      NumberSliceAt text (.Number s e) p.bytes ∧
      p.bytes ≠ [] ∧
      (p.isNatural = true →
        CanonicalNatDigits p.bytes ∧
        ValueNaturalDigits v p.bytes ∧
        ∃ idx : Kernel.ingest.Index,
          Kernel.ingest.index v = .ok (.Ok idx) ∧
          indexToNat idx = natOfDigitBytes p.bytes) ∧
      (p.isNatural = false →
        ∃ err, Kernel.ingest.index v = .ok (.Err err)) := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hcast_max := u32_cast_usize_val' w64 core.num.U32.MAX
  have hmax : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have hlt_max : ¬ (Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    change ¬ ((UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val)
    rw [hcast_max, hmax]
    change ¬ (U32.max ≤ text.val.length)
    omega
  have hp_ne := p.bytes_ne_nil hv
  have hp_first : ∃ b0, p.bytes.head? = some b0 ∧ (b0 = 45#u8 ∨ (48 ≤ b0.val ∧ b0.val ≤ 57)) := by
    cases hneg : p.neg with
    | true => exact ⟨45#u8, by simp [JsonNumberParts.bytes, hneg], Or.inl rfl⟩
    | false =>
      cases hid : p.intDigits with
      | nil => exact absurd hid hv.1.1
      | cons d ds =>
        have hd := hv.1.2.1 d (by simp [hid])
        exact ⟨d, by simp [JsonNumberParts.bytes, hneg, hid], Or.inr hd⟩
  obtain ⟨b0, hb0_hd, hb0_start⟩ := hp_first
  have hb0_nws : ∀ b, (p.bytes ++ ws2).head? = some b → isJsonWs b = false := by
    intro b hb
    have h1 : (p.bytes ++ ws2).head? = p.bytes.head? := by
      cases hpb : p.bytes with
      | nil => exact absurd hpb hp_ne
      | cons _ _ => rfl
    rw [h1, hb0_hd] at hb
    cases Option.some.inj hb
    rcases hb0_start with rfl | ⟨hlo, hhi⟩
    · decide
    · unfold isJsonWs
      have h32 : b0 ≠ 32#u8 := by intro h; have := congrArg UScalar.val h; have : (32#u8).val = 32 := rfl; omega
      have h9 : b0 ≠ 9#u8 := by intro h; have := congrArg UScalar.val h; have : (9#u8).val = 9 := rfl; omega
      have h10 : b0 ≠ 10#u8 := by intro h; have := congrArg UScalar.val h; have : (10#u8).val = 10 := rfl; omega
      have h13 : b0 ≠ 13#u8 := by intro h; have := congrArg UScalar.val h; have : (13#u8).val = 13 := rfl; omega
      simp [beq_false_of_ne h32, beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h13]
  have hdrop0 : text.val.drop (0#usize).val = ws1 ++ (p.bytes ++ ws2) := by
    simpa [List.append_assoc] using htext
  obtain ⟨c1, hskip1, hc1_val⟩ :=
    json_skip_whitespace_exact w64 text hlen32 0#usize (Nat.zero_le _) ws1 (p.bytes ++ ws2)
      hdrop0 hws1 hb0_nws
  have hc1_val' : c1.val = ws1.length := by simpa using hc1_val
  have hc1_le : c1.val ≤ text.val.length := by
    have := congrArg List.length htext; simp [List.length_append] at this; omega
  have hdrop1 : text.val.drop c1.val = p.bytes ++ ws2 := by
    rw [hc1_val', htext, List.append_assoc, List.drop_left]
  have hb0_at : text.val[c1.val]? = some b0 := by
    have := congrArg List.head? hdrop1
    cases hpb : p.bytes with
    | nil => exact absurd hpb hp_ne
    | cons d ds =>
      rw [hpb] at this hb0_hd
      simp only [List.head?_drop, List.cons_append, List.head?_cons] at this hb0_hd
      rw [this]; exact hb0_hd
  have hbnd : JsonNumberBoundary p ws2.head? := by
    have hws_non : ∀ b, ws2.head? = some b →
        ¬ (48 ≤ b.val ∧ b.val ≤ 57) ∧ b ≠ 101#u8 ∧ b ≠ 69#u8 ∧ b ≠ 46#u8 := by
      intro b hb
      have hws := hws2 b (List.mem_of_head? hb)
      unfold isJsonWs at hws
      simp only [Bool.or_eq_true, beq_iff_eq] at hws
      rcases hws with ((rfl | rfl) | rfl) | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    exact ⟨fun b hb => (hws_non b hb).1,
      fun _ b hb => ⟨(hws_non b hb).2.1, (hws_non b hb).2.2.1⟩,
      fun _ _ b hb => (hws_non b hb).2.2.2⟩
  obtain ⟨s, e, c2, hnum, hs_val, he_val, hc2_val⟩ :=
    json_number_of_parts w64 hlen c1 hc1_le p hv ws2 hdrop1 hbnd
  let emptyDoc : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
  have hempty_lt : emptyDoc.items.val.length < U32.max := by
    have := u32_max_eq; simp [emptyDoc, alloc.vec.Vec.new]; omega
  obtain ⟨idx, newItems, hval_eq, hnew_val, hidx_val⟩ :=
    (json_document_value_number_dispatch w64 emptyDoc text 0#usize 0#usize hskip1 hb0_at hb0_start).1
      s e c2 hnum hempty_lt
  have hidx0 : idx = 0#u32 := UScalar.eq_of_val_eq (by simpa [emptyDoc, alloc.vec.Vec.new] using hidx_val)
  have hc2_le : c2.val ≤ text.val.length := by
    have := congrArg List.length htext; simp [List.length_append] at this; omega
  have hdrop2 : text.val.drop c2.val = ws2 ++ [] := by
    rw [hc2_val, hc1_val', htext, List.append_nil]
    rw [← List.length_append, List.drop_left]
  obtain ⟨c3, hskip2, hc3_val⟩ :=
    json_skip_whitespace_exact w64 text hlen32 c2 hc2_le ws2 [] hdrop2 hws2 (fun _ h => by cases h)
  have hc3_eof : c3 = Slice.len text := by
    apply UScalar.eq_of_val_eq
    have := congrArg List.length htext
    simp only [List.length_append] at this
    change c3.val = text.val.length
    omega
  let doc1 : Kernel.json.Document := { emptyDoc with items := newItems }
  let v : Kernel.json.Value := { text, doc := doc1, index := 0#u32 }
  have hdoc1_items : doc1.items.val = [.Number s e] := by
    simpa [doc1, emptyDoc, alloc.vec.Vec.new] using hnew_val
  have hitem0 : v.doc.items.val[v.index.val]? = some (.Number s e) := by
    simp [v, hdoc1_items]
  have hraw_eq : (text.val.drop s.val).take (e.val - s.val) = p.bytes := by
    rw [hs_val, he_val, hc1_val', htext, List.append_assoc, List.drop_left]
    simp only [Nat.add_sub_cancel_left, List.take_left]
  have hbridge := json_number_natural_index_bridge w64 hutf8 hlen hc1_le hnum hitem0
  rw [hraw_eq] at hbridge
  refine ⟨s, e, v, doc1, ?_, rfl, hdoc1_items, by omega, by omega, hbridge.1, hp_ne, ?_, ?_⟩
  · unfold Kernel.json.Document.parse
    simp only [alloc.vec.Vec.clear, core.str.Str.as_bytes, lift, Std.bind_ok]
    erw [Std.bind_ok]
    rw [ite_eq_right hlt_max, hval_eq, Std.bind_ok]
    dsimp only [uncurry]
    rw [hskip2, Std.bind_ok, hc3_eof, bne_self_eq_false, ite_eq_right Bool.false_ne_true, hidx0]
  · intro hnat
    obtain ⟨hcan, hvnd, idx', hidx', hval', _, _⟩ :=
      hbridge.2.2.1 ((p.all_digits_iff_isNatural hv).mpr hnat)
    exact ⟨hcan, hvnd, idx', hidx', hval'⟩
  · intro hnotnat
    have hbad : ∃ b ∈ p.bytes, ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
      by_contra hno
      have hall : ∀ b ∈ p.bytes, 48 ≤ b.val ∧ b.val ≤ 57 := by
        intro b hb; by_contra hnb; exact hno ⟨b, hb, hnb⟩
      have := (p.all_digits_iff_isNatural hv).mp hall
      rw [hnotnat] at this; cases this
    exact (hbridge.2.2.2 hbad).2

/-- Top-level `Kernel.json.Document.parse` concretely rejects a valid JSON number followed by
any non-whitespace trailing byte at a maximal-munch boundary (`hbnd`), such as `"0a"`, `"12 34"`,
or `"0,1"` at top level. -/
theorem json_document_parse_number_rejects_trailing (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (text : Str)
    (hlen : text.val.length < U32.max)
    (ws1 ws2 : List Std.U8) (p : JsonNumberParts) (hv : p.Valid)
    (trail : Std.U8) (rest : List Std.U8)
    (htext : text.val = ws1 ++ p.bytes ++ ws2 ++ (trail :: rest))
    (hws1 : ∀ b ∈ ws1, isJsonWs b = true)
    (hws2 : ∀ b ∈ ws2, isJsonWs b = true)
    (htrail_nws : isJsonWs trail = false)
    (hbnd : JsonNumberBoundary p (ws2 ++ (trail :: rest)).head?) :
    ∃ err doc1, Kernel.json.Document.parse doc text = .ok (.Err err, doc1) := by
  have hlen32 : text.val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hcast_max := u32_cast_usize_val' w64 core.num.U32.MAX
  have hmax : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have hlt_max : ¬ (Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    change ¬ ((UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val)
    rw [hcast_max, hmax]; change ¬ (U32.max ≤ text.val.length); omega
  have hp_ne := p.bytes_ne_nil hv
  have hp_first : ∃ b0, p.bytes.head? = some b0 ∧ (b0 = 45#u8 ∨ (48 ≤ b0.val ∧ b0.val ≤ 57)) := by
    cases hneg : p.neg with
    | true => exact ⟨45#u8, by simp [JsonNumberParts.bytes, hneg], Or.inl rfl⟩
    | false =>
      cases hid : p.intDigits with
      | nil => exact absurd hid hv.1.1
      | cons d ds =>
        have hd := hv.1.2.1 d (by simp [hid])
        exact ⟨d, by simp [JsonNumberParts.bytes, hneg, hid], Or.inr hd⟩
  obtain ⟨b0, hb0_hd, hb0_start⟩ := hp_first
  let afterNum := ws2 ++ (trail :: rest)
  have hb0_nws : ∀ b, (p.bytes ++ afterNum).head? = some b → isJsonWs b = false := by
    intro b hb
    have h1 : (p.bytes ++ afterNum).head? = p.bytes.head? := by
      cases hpb : p.bytes with | nil => exact absurd hpb hp_ne | cons _ _ => rfl
    rw [h1, hb0_hd] at hb; cases Option.some.inj hb
    rcases hb0_start with rfl | ⟨hlo, hhi⟩
    · decide
    · unfold isJsonWs
      have h32 : b0 ≠ 32#u8 := by intro h; have := congrArg UScalar.val h; have : (32#u8).val = 32 := rfl; omega
      have h9 : b0 ≠ 9#u8 := by intro h; have := congrArg UScalar.val h; have : (9#u8).val = 9 := rfl; omega
      have h10 : b0 ≠ 10#u8 := by intro h; have := congrArg UScalar.val h; have : (10#u8).val = 10 := rfl; omega
      have h13 : b0 ≠ 13#u8 := by intro h; have := congrArg UScalar.val h; have : (13#u8).val = 13 := rfl; omega
      simp [beq_false_of_ne h32, beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h13]
  have hdrop0 : text.val.drop (0#usize).val = ws1 ++ (p.bytes ++ afterNum) := by
    simpa [afterNum, List.append_assoc] using htext
  obtain ⟨c1, hskip1, hc1_val⟩ :=
    json_skip_whitespace_exact w64 text hlen32 0#usize (Nat.zero_le _) ws1 (p.bytes ++ afterNum)
      hdrop0 hws1 hb0_nws
  have hc1_val' : c1.val = ws1.length := by simpa using hc1_val
  have hc1_le : c1.val ≤ text.val.length := by
    have := congrArg List.length htext; simp [List.length_append] at this; omega
  have hdrop1 : text.val.drop c1.val = p.bytes ++ afterNum := by
    rw [hc1_val', htext]; simp [afterNum, List.append_assoc]
  have hb0_at : text.val[c1.val]? = some b0 := by
    have := congrArg List.head? hdrop1
    cases hpb : p.bytes with
    | nil => exact absurd hpb hp_ne
    | cons d ds =>
      rw [hpb] at this hb0_hd
      simp only [List.head?_drop, List.cons_append, List.head?_cons] at this hb0_hd
      rw [this]; exact hb0_hd
  obtain ⟨s, e, c2, hnum, _, _, hc2_val⟩ :=
    json_number_of_parts w64 hlen c1 hc1_le p hv afterNum hdrop1 hbnd
  let emptyDoc : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
  have hempty_lt : emptyDoc.items.val.length < U32.max := by
    have := u32_max_eq; simp [emptyDoc, alloc.vec.Vec.new]; omega
  obtain ⟨idx, newItems, hval_eq, _, _⟩ :=
    (json_document_value_number_dispatch w64 emptyDoc text 0#usize 0#usize hskip1 hb0_at hb0_start).1
      s e c2 hnum hempty_lt
  have hc2_le : c2.val ≤ text.val.length := by
    have := congrArg List.length htext; simp [List.length_append] at this; omega
  have hdrop2 : text.val.drop c2.val = ws2 ++ (trail :: rest) := by
    rw [hc2_val, hc1_val', htext]; simp [List.append_assoc]
  obtain ⟨c3, hskip2, hc3_val⟩ :=
    json_skip_whitespace_exact w64 text hlen32 c2 hc2_le ws2 (trail :: rest) hdrop2 hws2
      (fun b hb => by simp at hb; subst hb; exact htrail_nws)
  have hc3_ne : (c3 != Slice.len text) = true := by
    simp only [bne_iff_ne]
    intro heq
    have hval := congrArg UScalar.val heq
    have hlen_t := congrArg List.length htext
    simp only [List.length_append, List.length_cons] at hlen_t
    change c3.val = text.val.length at hval
    omega
  obtain ⟨err, herr⟩ := error_diagnostic_from_toStr "trailing JSON content"
    (u32_bound_short' _ (by decide))
  refine ⟨err, { emptyDoc with items := newItems }, ?_⟩
  unfold Kernel.json.Document.parse
  simp only [alloc.vec.Vec.clear, core.str.Str.as_bytes, lift, Std.bind_ok]
  erw [Std.bind_ok]
  rw [ite_eq_right hlt_max, hval_eq, Std.bind_ok]
  dsimp only [uncurry]
  rw [hskip2, Std.bind_ok, hc3_ne, ite_eq_left rfl, herr, Std.bind_ok]

/-- Top-level `Kernel.json.Document.parse` propagates any error returned by `Kernel.json.number`
when the first non-whitespace byte is `'-'` or `'0'..'9'`. -/
theorem json_document_parse_number_err (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) (text : Str)
    (hlen : text.val.length < U32.max)
    {c1 c2 : Std.Usize} {b : Std.U8} {err : Kernel.error_ast.Error Kernel.error.Diagnostic}
    (hskip : Kernel.json.skip_whitespace text 0#usize = .ok c1)
    (hb : text.val[c1.val]? = some b)
    (hstart : b = 45#u8 ∨ (48 ≤ b.val ∧ b.val ≤ 57))
    (hnum_err : Kernel.json.number text c1 = .ok (.Err err, c2)) :
    Kernel.json.Document.parse doc text =
      .ok (.Err err, { items := .new _, links := .new _, stack := .new _ }) := by
  have hcast_max := u32_cast_usize_val' w64 core.num.U32.MAX
  have hmax : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have hlt_max : ¬ (Slice.len text ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    change ¬ ((UScalar.cast .Usize core.num.U32.MAX).val ≤ (Slice.len text).val)
    rw [hcast_max, hmax]; change ¬ (U32.max ≤ text.val.length); omega
  let emptyDoc : Kernel.json.Document := { items := .new _, links := .new _, stack := .new _ }
  have hval := (json_document_value_number_dispatch w64 emptyDoc text 0#usize 0#usize
    hskip hb hstart).2 err c2 hnum_err
  unfold Kernel.json.Document.parse
  simp only [alloc.vec.Vec.clear, core.str.Str.as_bytes, lift, Std.bind_ok]
  erw [Std.bind_ok]
  rw [ite_eq_right hlt_max, hval, Std.bind_ok]
  rfl

/-! ## Section 7: Reachable Concrete Controls on Actual UTF-8 `toStr` Inputs

These controls exercise `Kernel.json.Document.parse` end-to-end on concrete `toStr` inputs,
kept distinct from the synthetic `Item.Number ""` and `Item.Number "00"` controls in
`Reader.JsonObject` (which are unreachable from `Kernel.json.number`). -/

private theorem toStr_ascii_bytes (s : String) (h : s.toByteArray.size ≤ 64)
    (bs : List Std.U8) (hbs : bytesOfChars s.toList = bs) :
    (toStr s).val = bs := by
  rw [toStr_val s (u32_bound_short' s h), hbs]

private theorem canon_single_digit (d : Std.U8) (hd : 48 ≤ d.val ∧ d.val ≤ 57) :
    CanonicalNatDigits [d] :=
  ⟨by simp, fun b hb => by simp at hb; subst hb; exact hd, fun h => by simp at h⟩

/-- Reachable control: `"0"` parses cleanly through `Document.parse`, satisfies
`CanonicalNatDigits`, and `ingest.index` returns `Index.Small 0#u64`. -/
theorem control_parse_nat_zero (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ v doc1,
      Kernel.json.Document.parse doc (toStr "0") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.index v = .ok (.Ok (.Small 0#u64)) := by
  have hutf8 : (toStr "0").val = bytesOfChars "0".toList :=
    toStr_val "0" (u32_bound_short' "0" (by decide))
  have hval : (toStr "0").val = [48#u8] :=
    toStr_ascii_bytes "0" (by decide) [48#u8] (by decide)
  let p : JsonNumberParts := ⟨false, [48#u8], none, none⟩
  have hv : p.Valid := by
    refine ⟨canon_single_digit 48#u8 (by decide), ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  obtain ⟨s, e, v, doc1, hparse, _, _, _, _, _, _, hnat, _⟩ :=
    json_document_parse_number_ok w64 doc (toStr "0") hutf8
      (by rw [hval]; have := u32_max_eq; simp; omega)
      [] [] p hv (by rw [hval]; rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨_, hvnd, _⟩ := hnat rfl
  obtain ⟨idx, hidx, _, hsm, _⟩ := ingest_index_of_valueNaturalDigits w64 hvnd
  have h0 : natOfDigitBytes p.bytes = 0 := by decide
  obtain ⟨u, rfl, hu⟩ := hsm (by rw [h0]; exact Nat.zero_le _)
  have hu0 : u = 0#u64 := UScalar.eq_of_val_eq (by rw [hu, h0]; rfl)
  exact ⟨v, doc1, hparse, hu0 ▸ hidx⟩

/-- Reachable control: `" 42 "` (with surrounding whitespace) parses cleanly through
`Document.parse`, satisfies `CanonicalNatDigits`, and `ingest.index` returns `Index.Small 42#u64`. -/
theorem control_parse_nat_42_ws (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ v doc1,
      Kernel.json.Document.parse doc (toStr " 42 ") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.index v = .ok (.Ok (.Small 42#u64)) := by
  have hutf8 : (toStr " 42 ").val = bytesOfChars " 42 ".toList :=
    toStr_val " 42 " (u32_bound_short' " 42 " (by decide))
  have hval : (toStr " 42 ").val = [32#u8, 52#u8, 50#u8, 32#u8] :=
    toStr_ascii_bytes " 42 " (by decide) [32#u8, 52#u8, 50#u8, 32#u8] (by decide)
  let p : JsonNumberParts := ⟨false, [52#u8, 50#u8], none, none⟩
  have hv : p.Valid := by
    refine ⟨⟨by simp, fun b hb => ?_, fun _ => by decide⟩, ?_, ?_⟩
    · simp [p] at hb; rcases hb with rfl | rfl <;> decide
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  obtain ⟨s, e, v, doc1, hparse, _, _, _, _, _, _, hnat, _⟩ :=
    json_document_parse_number_ok w64 doc (toStr " 42 ") hutf8
      (by rw [hval]; have := u32_max_eq; simp; omega)
      [32#u8] [32#u8] p hv (by rw [hval]; rfl)
      (by intro b hb; simp at hb; subst hb; decide)
      (by intro b hb; simp at hb; subst hb; decide)
  obtain ⟨_, hvnd, _⟩ := hnat rfl
  obtain ⟨idx, hidx, _, hsm, _⟩ := ingest_index_of_valueNaturalDigits w64 hvnd
  have h42 : natOfDigitBytes p.bytes = 42 := by decide
  obtain ⟨u, rfl, hu⟩ := hsm (by rw [h42]; simp [U64.max, U64.numBits, UScalarTy.U64_numBits_eq])
  have hu42 : u = 42#u64 := UScalar.eq_of_val_eq (by rw [hu, h42]; rfl)
  exact ⟨v, doc1, hparse, hu42 ▸ hidx⟩

/-- Reachable control: `"-1"` parses as a valid JSON number, and `ingest.index` concretely
rejects it without panicking. -/
theorem control_parse_negative_rejected_as_index (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ v doc1 err,
      Kernel.json.Document.parse doc (toStr "-1") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.index v = .ok (.Err err) := by
  have hutf8 : (toStr "-1").val = bytesOfChars "-1".toList :=
    toStr_val "-1" (u32_bound_short' "-1" (by decide))
  have hval : (toStr "-1").val = [45#u8, 49#u8] :=
    toStr_ascii_bytes "-1" (by decide) [45#u8, 49#u8] (by decide)
  let p : JsonNumberParts := ⟨true, [49#u8], none, none⟩
  have hv : p.Valid := by
    refine ⟨canon_single_digit 49#u8 (by decide), ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  obtain ⟨_, _, v, doc1, hparse, _, _, _, _, _, _, _, hnonnat⟩ :=
    json_document_parse_number_ok w64 doc (toStr "-1") hutf8
      (by rw [hval]; have := u32_max_eq; simp; omega)
      [] [] p hv (by rw [hval]; rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨err, herr⟩ := hnonnat rfl
  exact ⟨v, doc1, err, hparse, herr⟩

/-- Reachable control: `"1.0"` parses as a valid JSON number, and `ingest.index` concretely
rejects it without panicking. -/
theorem control_parse_fraction_rejected_as_index (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ v doc1 err,
      Kernel.json.Document.parse doc (toStr "1.0") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.index v = .ok (.Err err) := by
  have hutf8 : (toStr "1.0").val = bytesOfChars "1.0".toList :=
    toStr_val "1.0" (u32_bound_short' "1.0" (by decide))
  have hval : (toStr "1.0").val = [49#u8, 46#u8, 48#u8] :=
    toStr_ascii_bytes "1.0" (by decide) [49#u8, 46#u8, 48#u8] (by decide)
  let p : JsonNumberParts := ⟨false, [49#u8], some [48#u8], none⟩
  have hv : p.Valid := by
    refine ⟨canon_single_digit 49#u8 (by decide), fun fs h => ?_, fun _ _ _ h => by cases h⟩
    cases Option.some.inj h
    exact ⟨by simp, fun b hb => by simp at hb; subst hb; decide⟩
  obtain ⟨_, _, v, doc1, hparse, _, _, _, _, _, _, _, hnonnat⟩ :=
    json_document_parse_number_ok w64 doc (toStr "1.0") hutf8
      (by rw [hval]; have := u32_max_eq; simp; omega)
      [] [] p hv (by rw [hval]; rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨err, herr⟩ := hnonnat rfl
  exact ⟨v, doc1, err, hparse, herr⟩

/-- Reachable control: `"1E+2"` parses as a valid JSON number, and `ingest.index` concretely
rejects it without panicking. -/
theorem control_parse_exponent_rejected_as_index (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ v doc1 err,
      Kernel.json.Document.parse doc (toStr "1E+2") = .ok (.Ok v, doc1) ∧
      Kernel.ingest.index v = .ok (.Err err) := by
  have hutf8 : (toStr "1E+2").val = bytesOfChars "1E+2".toList :=
    toStr_val "1E+2" (u32_bound_short' "1E+2" (by decide))
  have hval : (toStr "1E+2").val = [49#u8, 69#u8, 43#u8, 50#u8] :=
    toStr_ascii_bytes "1E+2" (by decide) [49#u8, 69#u8, 43#u8, 50#u8] (by decide)
  let p : JsonNumberParts := ⟨false, [49#u8], none, some (69#u8, some 43#u8, [50#u8])⟩
  have hv : p.Valid := by
    refine ⟨canon_single_digit 49#u8 (by decide), ?_, ?_⟩
    · intro _ h; cases h
    · intro e sgn es h
      cases Option.some.inj h
      exact ⟨Or.inr rfl, fun sb hs => (by cases Option.some.inj hs; exact Or.inl rfl),
        by simp, fun b hb => (by simp at hb; subst hb; decide)⟩
  obtain ⟨_, _, v, doc1, hparse, _, _, _, _, _, _, _, hnonnat⟩ :=
    json_document_parse_number_ok w64 doc (toStr "1E+2") hutf8
      (by rw [hval]; have := u32_max_eq; simp; omega)
      [] [] p hv (by rw [hval]; rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨err, herr⟩ := hnonnat rfl
  exact ⟨v, doc1, err, hparse, herr⟩

/-- Reachable malformed control: `"00"` is concretely rejected by `Document.parse` (contrasting
with the synthetic `Item.Number "00"` control in `Reader.JsonObject`). -/
theorem control_parse_rejects_leading_zero_00 (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ err, Kernel.json.Document.parse doc (toStr "00") =
      .ok (.Err err, { items := .new _, links := .new _, stack := .new _ }) := by
  have hval : (toStr "00").val = [48#u8, 48#u8] :=
    toStr_ascii_bytes "00" (by decide) [48#u8, 48#u8] (by decide)
  have hlen : (toStr "00").val.length < U32.max := by rw [hval]; have := u32_max_eq; simp; omega
  have hlen32 : (toStr "00").val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hskip : Kernel.json.skip_whitespace (toStr "00") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "00") hlen32 0#usize (Nat.zero_le _)
      (by intro b hb; rw [hval] at hb; simp at hb; subst hb; decide)
  obtain ⟨err, c2, hnum⟩ := json_number_rejects_leading_zero w64 hlen 0#usize (Nat.zero_le _)
    false 48#u8 [] [] (by decide) (fun _ h => by cases h) (fun _ h => by cases h)
    (by simp [hval])
  have hb0 : (toStr "00").val[(0#usize).val]? = some 48#u8 := by simp [hval]
  exact ⟨err, json_document_parse_number_err w64 doc (toStr "00") hlen hskip
    hb0 (Or.inr (by decide)) hnum⟩

/-- Reachable malformed control: `"-01"` is concretely rejected by `Document.parse`. -/
theorem control_parse_rejects_leading_zero_neg (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ err, Kernel.json.Document.parse doc (toStr "-01") =
      .ok (.Err err, { items := .new _, links := .new _, stack := .new _ }) := by
  have hval : (toStr "-01").val = [45#u8, 48#u8, 49#u8] :=
    toStr_ascii_bytes "-01" (by decide) [45#u8, 48#u8, 49#u8] (by decide)
  have hlen : (toStr "-01").val.length < U32.max := by rw [hval]; have := u32_max_eq; simp; omega
  have hlen32 : (toStr "-01").val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hskip : Kernel.json.skip_whitespace (toStr "-01") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "-01") hlen32 0#usize (Nat.zero_le _)
      (by intro b hb; rw [hval] at hb; simp at hb; subst hb; decide)
  obtain ⟨err, c2, hnum⟩ := json_number_rejects_leading_zero w64 hlen 0#usize (Nat.zero_le _)
    true 49#u8 [] [] (by decide) (fun _ h => by cases h) (fun _ h => by cases h)
    (by simp [hval])
  exact ⟨err, json_document_parse_number_err w64 doc (toStr "-01") hlen hskip
    (by simp [hval]) (Or.inl rfl) hnum⟩

/-- Reachable malformed control: bare `"-"` is concretely rejected by `Document.parse`. -/
theorem control_parse_rejects_bare_minus (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ err, Kernel.json.Document.parse doc (toStr "-") =
      .ok (.Err err, { items := .new _, links := .new _, stack := .new _ }) := by
  have hval : (toStr "-").val = [45#u8] :=
    toStr_ascii_bytes "-" (by decide) [45#u8] (by decide)
  have hlen : (toStr "-").val.length < U32.max := by rw [hval]; have := u32_max_eq; simp; omega
  have hlen32 : (toStr "-").val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hskip : Kernel.json.skip_whitespace (toStr "-") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "-") hlen32 0#usize (Nat.zero_le _)
      (by intro b hb; rw [hval] at hb; simp at hb; subst hb; decide)
  obtain ⟨err, c2, hnum⟩ := json_number_rejects_no_digits w64 hlen 0#usize (Nat.zero_le _)
    (by intro b hb; simp [hval] at hb)
  exact ⟨err, json_document_parse_number_err w64 doc (toStr "-") hlen hskip
    (by simp [hval]) (Or.inl rfl) hnum⟩

/-- Reachable malformed control: `"1."` (dangling decimal point) is concretely rejected by
`Document.parse`. -/
theorem control_parse_rejects_dangling_dot (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ err, Kernel.json.Document.parse doc (toStr "1.") =
      .ok (.Err err, { items := .new _, links := .new _, stack := .new _ }) := by
  have hval : (toStr "1.").val = [49#u8, 46#u8] :=
    toStr_ascii_bytes "1." (by decide) [49#u8, 46#u8] (by decide)
  have hlen : (toStr "1.").val.length < U32.max := by rw [hval]; have := u32_max_eq; simp; omega
  have hlen32 : (toStr "1.").val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hskip : Kernel.json.skip_whitespace (toStr "1.") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "1.") hlen32 0#usize (Nat.zero_le _)
      (by intro b hb; rw [hval] at hb; simp at hb; subst hb; decide)
  obtain ⟨err, c2, hnum⟩ := json_number_rejects_dangling_dot w64 hlen 0#usize (Nat.zero_le _)
    false [49#u8] [] (canon_single_digit 49#u8 (by decide))
    (fun _ h => by cases h) (by simp [hval])
  have hb0 : (toStr "1.").val[(0#usize).val]? = some 49#u8 := by simp [hval]
  exact ⟨err, json_document_parse_number_err w64 doc (toStr "1.") hlen hskip
    hb0 (Or.inr (by decide)) hnum⟩

/-- Reachable malformed control: `"1e+"` (dangling exponent sign) is concretely rejected by
`Document.parse`. -/
theorem control_parse_rejects_dangling_exp (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    ∃ err, Kernel.json.Document.parse doc (toStr "1e+") =
      .ok (.Err err, { items := .new _, links := .new _, stack := .new _ }) := by
  have hval : (toStr "1e+").val = [49#u8, 101#u8, 43#u8] :=
    toStr_ascii_bytes "1e+" (by decide) [49#u8, 101#u8, 43#u8] (by decide)
  have hlen : (toStr "1e+").val.length < U32.max := by rw [hval]; have := u32_max_eq; simp; omega
  have hlen32 : (toStr "1e+").val.length < 2 ^ 32 := by have := u32_max_eq; omega
  have hskip : Kernel.json.skip_whitespace (toStr "1e+") 0#usize = .ok 0#usize :=
    json_skip_whitespace_at_non_ws w64 (toStr "1e+") hlen32 0#usize (Nat.zero_le _)
      (by intro b hb; rw [hval] at hb; simp at hb; subst hb; decide)
  let p : JsonNumberParts := ⟨false, [49#u8], none, none⟩
  have hv : p.Valid := by
    refine ⟨canon_single_digit 49#u8 (by decide), ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  obtain ⟨err, c2, hnum⟩ := json_number_rejects_dangling_exp w64 hlen 0#usize (Nat.zero_le _)
    p hv rfl 101#u8 (Or.inl rfl) (some 43#u8)
    (fun sb h => by cases Option.some.inj h; exact Or.inl rfl)
    [] (fun h => by cases h) (fun _ h => by cases h) (by simp [p, JsonNumberParts.bytes, hval])
  have hb0 : (toStr "1e+").val[(0#usize).val]? = some 49#u8 := by simp [hval]
  exact ⟨err, json_document_parse_number_err w64 doc (toStr "1e+") hlen hskip
    hb0 (Or.inr (by decide)) hnum⟩

/-- Reachable delimiter control: on `"0a"`, `json.number` stops at `'a'` (returning span `[0, 1)`),
and `Document.parse` concretely rejects the trailing `'a'` byte. -/
theorem control_parse_rejects_trailing_delimiter (w64 : System.Platform.numBits = 64)
    (doc : Kernel.json.Document) :
    (∃ s e c', Kernel.json.number (toStr "0a") 0#usize = .ok (.Ok (s, e), c') ∧
      s.val = 0 ∧ e.val = 1 ∧ c'.val = 1) ∧
    (∃ err doc1, Kernel.json.Document.parse doc (toStr "0a") = .ok (.Err err, doc1)) := by
  have hval : (toStr "0a").val = [48#u8, 97#u8] :=
    toStr_ascii_bytes "0a" (by decide) [48#u8, 97#u8] (by decide)
  have hlen : (toStr "0a").val.length < U32.max := by rw [hval]; have := u32_max_eq; simp; omega
  let p : JsonNumberParts := ⟨false, [48#u8], none, none⟩
  have hv : p.Valid := by
    refine ⟨canon_single_digit 48#u8 (by decide), ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  have hbnd : JsonNumberBoundary p ([97#u8] : List Std.U8).head? := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb; simp at hb; subst hb; decide
    · intro _ b hb; simp at hb; subst hb; decide
    · intro _ _ b hb; simp at hb; subst hb; decide
  constructor
  · obtain ⟨s, e, c', hnum, hs, he, hc'⟩ :=
      json_number_of_parts w64 hlen 0#usize (Nat.zero_le _) p hv [97#u8]
        (by simp [p, JsonNumberParts.bytes, hval]) hbnd
    exact ⟨s, e, c', hnum, hs, he, hc'⟩
  · exact json_document_parse_number_rejects_trailing w64 doc (toStr "0a") hlen
      [] [] p hv 97#u8 [] (by simp [p, JsonNumberParts.bytes, hval])
      (fun _ h => by cases h) (fun _ h => by cases h) (by decide) hbnd

end LeapRefinement.Reader
