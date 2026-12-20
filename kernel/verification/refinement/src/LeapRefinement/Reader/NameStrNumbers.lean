module

public import LeapRefinement.Reader.NameStrText

/-! # General number scans at the exact reader's two integer fields -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std

/-- A local non-whitespace byte fixes the cursor, regardless of spaces inside a later string. -/
theorem skip_at (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    (small : line.val.length < U32.max) {c : Std.Usize} {b : Std.U8}
    (atByte : line.val[c.val]? = some b) (nonws : isJsonWs b = false) :
    Kernel.json.skip_whitespace line c = .ok c := by
  have bound : line.val.length < 2 ^ 32 := by
    have max : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]
    omega
  apply json_skip_whitespace_at_non_ws w64 line bound c
    (List.getElem?_eq_some_iff.mp atByte).choose.le
  intro x hx
  cases Option.some.inj (atByte.symm.trans hx)
  exact nonws

private theorem digit_nonws {b : Std.U8} (digit : 48 ≤ b.val ∧ b.val ≤ 57) :
    isJsonWs b = false := by
  have ne (x : Std.U8) (lo : x.val < 48) : b ≠ x := by
    intro eq
    rw [eq] at digit
    omega
  simp only [isJsonWs, beq_false_of_ne (ne 32#u8 (by decide)), beq_false_of_ne (ne 9#u8 (by decide)),
    beq_false_of_ne (ne 10#u8 (by decide)), beq_false_of_ne (ne 13#u8 (by decide)), Bool.or_self]

private theorem Field.starts {xs ds : List Std.U8} {pos : Nat} {n : Std.U64}
    (field : Field xs pos ds n) : ∃ b, xs[pos]? = some b ∧ 48 ≤ b.val ∧ b.val ≤ 57 := by
  obtain ⟨valid, _, _, _, drop, _⟩ := field
  have good : CanonicalNatDigits ds := valid.1
  simp only [JsonNumberParts.bytes, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil] at drop
  cases ds with
  | nil => exact False.elim (good.1 rfl)
  | cons b bs =>
    refine ⟨b, ?_, good.2.1 b (by simp)⟩
    rw [← List.head?_drop, drop, List.cons_append, List.head?_cons]

/-- The scan spans the field digits exactly. The comma remains at the next cursor. -/
theorem Field.number (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    (small : line.val.length < U32.max) {pos : Nat} {ds : List Std.U8} {n : Std.U64}
    (field : Field line.val pos ds n) :
    ∃ (c : Std.Usize) (s e : Std.U32) (next : Std.Usize),
      c.val = pos ∧ Kernel.json.number line c = .ok (.Ok (s, e), next) ∧
      s.val = pos ∧ e.val = pos + ds.length ∧ next.val = pos + ds.length ∧
      line.val[next.val]? = some 44#u8 ∧
      (line.val.drop s.val).take (e.val - s.val) = ds := by
  obtain ⟨valid, _, _, _, drop, comma, stop⟩ := field
  have lt := (List.getElem?_eq_some_iff.mp comma).choose
  let c : Std.Usize := UScalar.ofNatCore pos
    (Nat.lt_trans (show pos < line.val.length by omega) line.len.hBounds)
  have offset : c.val = pos := by simp [c]
  obtain ⟨s, e, next, scan, hs, he, hn⟩ := json_number_of_parts w64 small c (by omega)
    ⟨false, ds, none, none⟩ valid (line.val.drop (pos + ds.length))
    (by rw [offset]; exact drop) (by rw [List.head?_drop]; exact stop)
  simp only [JsonNumberParts.bytes, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, offset] at hs he hn drop
  refine ⟨c, s, e, next, offset, scan, hs, he, hn, hn.symm ▸ comma, ?_⟩
  rw [hs, he, Nat.add_sub_cancel_left, drop, List.take_left]

/-- Parsing the field appends one number item. Its digit witness applies to any
later document retaining the item at the returned index, including the root's. -/
theorem Field.value (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    {chars : List Char} (utf8 : line.val = bytesOfChars chars) (small : line.val.length < U32.max)
    {pos : Nat} {ds : List Std.U8} {n : Std.U64} (field : Field line.val pos ds n)
    (doc : Kernel.json.Document) (depth : Std.Usize) (room : doc.items.val.length < U32.max) :
    ∃ (c next : Std.Usize) (s e idx : Std.U32) (items : alloc.vec.Vec Kernel.json.Item),
      c.val = pos ∧ next.val = pos + ds.length ∧ s.val = pos ∧ e.val = pos + ds.length ∧
      line.val[next.val]? = some 44#u8 ∧
      Kernel.json.Document.value doc line c depth =
        .ok (.Ok idx, { doc with items }, next) ∧
      idx.val = doc.items.val.length ∧ items.val = doc.items.val ++ [.Number s e] ∧
      ∀ final : Kernel.json.Document, final.items.val[idx.val]? = some (.Number s e) →
        ValueNaturalDigits { text := line, doc := final, index := idx } ds := by
  obtain ⟨c, s, e, next, atPos, scan, hs, he, hn, comma, slice⟩ := field.number w64 small
  obtain ⟨b, hb, digit⟩ := field.starts
  rw [← atPos] at hb
  have skip := skip_at w64 small hb (digit_nonws digit)
  obtain ⟨idx, items, run, val, hi⟩ :=
    (json_document_value_number_dispatch w64 doc line c depth skip hb (.inr digit)).1
      s e next scan room
  refine ⟨c, next, s, e, idx, items, atPos, hn, hs, he, comma, run, hi, val, ?_⟩
  intro final link
  have bound := (List.getElem?_eq_some_iff.mp hb).choose.le
  have bridge := json_number_natural_index_bridge w64
    (v := { text := line, doc := final, index := idx }) utf8 small bound scan link
  dsimp only at bridge
  rw [slice] at bridge
  exact (bridge.2.2.1 field.1.1.2.1).2.1

end LeapRefinement.Reader.NameStr
