module

public import LeapRefinement.Reader.NameStrText

/-! # The four fixed keys and plain component of a string name -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std

private theorem fixed_plain (xs : List Char)
    (test : xs.all (fun c => decide (32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\')) = true) :
    ∀ c ∈ xs, PlainChar c :=
  fun c mem => by unfold PlainChar; exact of_decide_eq_true (List.all_eq_true.mp test c mem)

private theorem span {line : Slice Std.U8} (small : line.val.length < U32.max)
    {pos : Nat} {body : List Char} (before after : List Char)
    (offset : (bytesOfChars before).length = pos)
    (split : line.val = bytesOfChars (before ++ ('"' :: body ++ '"' :: after)))
    (plain : ∀ ch ∈ body, PlainChar ch) : QuotedAt line pos body :=
  offset ▸ quoted_at small before body after split plain

/-- Each string scan is on the full line, at a byte offset determined by the two decimal fields. -/
theorem quoted_fields {line : Slice Std.U8} {ds ps raw : List Std.U8} {cs : List Char}
    {id rawPre : Std.U64} (small : line.val.length < U32.max) (layout : line.val = record ds ps raw)
    (first : Field line.val 6 ds id) (second : Field line.val (20 + ds.length) ps rawPre)
    (bytes : raw = bytesOfChars cs) (plain : ∀ ch ∈ cs, PlainChar ch) :
    QuotedAt line 1 "in".toList ∧
    QuotedAt line (7 + ds.length) "str".toList ∧
    QuotedAt line (14 + ds.length) "pre".toList ∧
    QuotedAt line (21 + (ds.length + ps.length)) "str".toList ∧
    QuotedAt line (27 + (ds.length + ps.length)) cs := by
  have text := (text_utf8 layout first second bytes).1
  have d := decimal_bytes first.1.1.2.1
  have p := decimal_bytes second.1.1.2.1
  have key : ∀ ch ∈ "str".toList, PlainChar ch := by apply fixed_plain; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine span small "{".toList
      (":".toList ++ decimalChars ds ++ ",\"str\":{\"pre\":".toList ++ decimalChars ps ++
        ",\"str\":\"".toList ++ cs ++ "\"}}".toList) rfl ?_ (by apply fixed_plain; decide)
    rw [text]
    simp only [textChars, List.append_assoc]
    rfl
  · refine span small ("{\"in\":".toList ++ decimalChars ds ++ ",".toList)
      (":{\"pre\":".toList ++ decimalChars ps ++ ",\"str\":\"".toList ++ cs ++ "\"}}".toList)
      ?_ ?_ key
    · simp only [bytesOfChars_append, d, List.length_append]
      change 6 + ds.length + 1 = _
      omega
    · rw [text]
      simp only [textChars, List.append_assoc]
      rfl
  · refine span small ("{\"in\":".toList ++ decimalChars ds ++ ",\"str\":{".toList)
      (":".toList ++ decimalChars ps ++ ",\"str\":\"".toList ++ cs ++ "\"}}".toList)
      ?_ ?_ (by apply fixed_plain; decide)
    · simp only [bytesOfChars_append, d, List.length_append]
      change 6 + ds.length + 8 = _
      omega
    · rw [text]
      simp only [textChars, List.append_assoc]
      rfl
  · refine span small ("{\"in\":".toList ++ decimalChars ds ++ ",\"str\":{\"pre\":".toList ++
      decimalChars ps ++ ",".toList) (":\"".toList ++ cs ++ "\"}}".toList) ?_ ?_ key
    · simp only [bytesOfChars_append, d, p, List.length_append]
      change 6 + ds.length + 14 + ps.length + 1 = _
      omega
    · rw [text]
      simp only [textChars, List.append_assoc]
      rfl
  · refine span small ("{\"in\":".toList ++ decimalChars ds ++ ",\"str\":{\"pre\":".toList ++
      decimalChars ps ++ ",\"str\":".toList) "}}".toList ?_ ?_ plain
    · simp only [bytesOfChars_append, d, p, List.length_append]
      change 6 + ds.length + 14 + ps.length + 7 = _
      omega
    · rw [text]
      simp only [textChars, List.append_assoc, List.cons_append]
      rfl

/-- Positions visited by the two object loops outside strings and numbers.
The two commas are accounted for by the numeric field scans. -/
theorem punctuation {line : Slice Std.U8} {ds ps raw : List Std.U8}
    (layout : line.val = record ds ps raw) :
    let m := ds.length
    let h := m + ps.length
    let z := raw.length
    line.val[0]? = some 123#u8 ∧ line.val[5]? = some 58#u8 ∧
    line.val[12 + m]? = some 58#u8 ∧ line.val[13 + m]? = some 123#u8 ∧
    line.val[19 + m]? = some 58#u8 ∧ line.val[26 + h]? = some 58#u8 ∧
    line.val[29 + h + z]? = some 125#u8 ∧ line.val[30 + h + z]? = some 125#u8 := by
  intro m h z
  let a := start.val ++ ds
  let b := a ++ beforePre.val ++ ps
  let c := b ++ beforeStr.val ++ [34#u8] ++ raw
  have la : a.length = 6 + m := List.length_append
  have lb : b.length = 20 + h := by
    have lp : beforePre.val.length = 14 := rfl
    rw [show b = a ++ beforePre.val ++ ps from rfl, List.length_append, List.length_append, la, lp]
    unfold h
    omega
  have lc : c.length = 28 + h + z := by
    have ls : beforeStr.val.length = 7 := rfl
    simp only [c, List.length_append, List.length_singleton, ls, lb]
    unfold z
    omega
  have da : line.val.drop a.length =
      beforePre.val ++ ps ++ beforeStr.val ++ [34#u8] ++ raw ++ [34#u8] ++ close.val := by
    rw [layout]
    change (a ++ beforePre.val ++ ps ++ beforeStr.val ++ [34#u8] ++ raw ++ [34#u8] ++ close.val).drop a.length = _
    simp only [List.append_assoc, List.drop_left]
  have db : line.val.drop b.length =
      beforeStr.val ++ [34#u8] ++ raw ++ [34#u8] ++ close.val := by
    rw [layout]
    change (b ++ beforeStr.val ++ [34#u8] ++ raw ++ [34#u8] ++ close.val).drop b.length = _
    simp only [List.append_assoc, List.drop_left]
  have dc : line.val.drop c.length = [34#u8] ++ close.val := by
    rw [layout]
    change (c ++ [34#u8] ++ close.val).drop c.length = _
    rw [List.append_assoc, List.drop_left]
  refine ⟨by rw [layout]; rfl, by rw [layout]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 12 + m = a.length + 6 by omega, ← List.getElem?_drop, da]
    rfl
  · rw [show 13 + m = a.length + 7 by omega, ← List.getElem?_drop, da]
    rfl
  · rw [show 19 + m = a.length + 13 by omega, ← List.getElem?_drop, da]
    rfl
  · rw [show 26 + h = b.length + 6 by omega, ← List.getElem?_drop, db]
    rfl
  · rw [show 29 + h + z = c.length + 1 by omega, ← List.getElem?_drop, dc]
    rfl
  · rw [show 30 + h + z = c.length + 2 by omega, ← List.getElem?_drop, dc]
    rfl

end LeapRefinement.Reader.NameStr
