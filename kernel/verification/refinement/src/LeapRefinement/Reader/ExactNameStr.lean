module

public import LeapRefinement.Reader.ExactLiteral
public import LeapRefinement.Reader.ExactNatural
public import LeapRefinement.Reader.ExactLine
public import LeapRefinement.Reader.JsonNumber

/-! # The cursor operations of a string name record -/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std Kernel.ingest

/-- The scan, bounded line, and exact continuation after either slice exhaustion or LF. -/
def FirstLine (s line : Slice Std.U8) (more : Bool) (tail : Slice Std.U8) : Prop :=
  ∃ n : Std.Usize,
    Kernel.parse.line_len s = .ok n ∧ n.val = line.val.length ∧ n.val = s.val.idxOf 10#u8 ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      s { «end» := n } = .ok line ∧ line.val.length < U32.max ∧
    ((more = false ∧ s.val = line.val ∧ tail.val = [] ∧ s.val.splitOn 10#u8 = [line.val]) ∨
     (more = true ∧ s.val = line.val ++ 10#u8 :: tail.val ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        s { start := Std.Usize.wrapping_add n 1#usize } = .ok tail ∧
      s.val.splitOn 10#u8 = line.val :: tail.val.splitOn 10#u8))

/-- A successful line check identifies the general reader's first line and suffix.
An LF with an empty suffix still leaves an empty line pending. -/
theorem exact_line_hit {s : Slice Std.U8} {c c' : Exact} {pre : List Std.U8} {more : Bool}
    (suffix : s.val = pre ++ c.rest.val) (clean : 10#u8 ∉ pre)
    (hit : c.end_of_line s.len = .ok (some more, c')) :
    ∃ line : Slice Std.U8, line.val = pre ∧ FirstLine s line more c'.rest := by
  obtain ⟨n, line, scan, idx, len, cut, _, reject | ⟨same, small, _, cases⟩⟩ :=
    exact_line_split_spec suffix clean
  · rw [reject.2.2] at hit
    cases Result.ok_injective hit
  refine ⟨line, same.symm, n, scan, len, idx, cut, len ▸ small, ?_⟩
  rw [← same]
  rcases cases with ⟨_, empty, done, lines⟩ | ⟨_, _, rest, range, lf, step, _, lines⟩
  · rw [done] at hit
    cases Result.ok_injective hit
    exact .inl ⟨rfl, by rw [suffix, empty, List.append_nil], empty, lines⟩
  · rw [step] at hit
    cases Result.ok_injective hit
    exact .inr ⟨rfl, by rw [suffix, lf], range, lines⟩

namespace NameStr

def start := Array.to_slice (Array.make 6#usize
  [123#u8, 34#u8, 105#u8, 110#u8, 34#u8, 58#u8])

def beforePre := Array.to_slice (Array.make 14#usize
  [44#u8, 34#u8, 115#u8, 116#u8, 114#u8, 34#u8, 58#u8,
   123#u8, 34#u8, 112#u8, 114#u8, 101#u8, 34#u8, 58#u8])

def beforeStr := Array.to_slice (Array.make 7#usize
  [44#u8, 34#u8, 115#u8, 116#u8, 114#u8, 34#u8, 58#u8])

def close := Array.to_slice (Array.make 2#usize [125#u8, 125#u8])

def record (idDigits preDigits component : List Std.U8) : List Std.U8 :=
  start.val ++ idDigits ++ beforePre.val ++ preDigits ++ beforeStr.val ++
    [34#u8] ++ component ++ [34#u8] ++ close.val

/-- Both indices are raw decimal fields, with the comma still in the scanned line. -/
def Field (line : List Std.U8) (offset : Nat) (ds : List Std.U8) (v : Std.U64) : Prop :=
  let p : JsonNumberParts := ⟨false, ds, none, none⟩
  p.Valid ∧ 1 ≤ ds.length ∧ ds.length ≤ 19 ∧ v.val = natOfDigitBytes ds ∧
  line.drop offset = p.bytes ++ line.drop (offset + ds.length) ∧
  line[offset + ds.length]? = some 44#u8 ∧ JsonNumberBoundary p line[offset + ds.length]?

private theorem comma {p : JsonNumberParts} : JsonNumberBoundary p (some 44#u8) := by
  simp only [JsonNumberBoundary, Option.some.injEq, forall_eq']
  exact ⟨by decide, fun _ => by decide, fun _ _ => by decide⟩

private theorem field {line ds left right : List Std.U8} {offset : Nat} {v : Std.U64}
    (eq : line = left ++ ds ++ 44#u8 :: right) (size : left.length = offset)
    (canon : CanonicalNatDigits ds) (lo : 1 ≤ ds.length) (hi : ds.length ≤ 19)
    (val : v.val = natOfDigitBytes ds) : Field line offset ds v := by
  have stop : offset + ds.length = (left ++ ds).length := by rw [List.length_append, size]
  have atEnd : line[offset + ds.length]? = some 44#u8 := by
    rw [eq, stop, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  refine ⟨by simp [JsonNumberParts.Valid, canon], lo, hi, val, ?_, atEnd, by rw [atEnd]; exact comma⟩
  simp only [JsonNumberParts.bytes, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  rw [eq, stop, List.drop_left, List.append_assoc, ← size, List.drop_left]

private theorem clean_record {ds ps raw : List Std.U8}
    (idClean : 10#u8 ∉ ds) (preClean : 10#u8 ∉ ps) (plain : ∀ b ∈ raw, PlainByte b) :
    10#u8 ∉ record ds ps raw := by
  have rawClean : 10#u8 ∉ raw := fun h => (by decide : ¬ 32 ≤ (10#u8).val) (plain _ h).1
  simp only [record, List.mem_append, List.mem_singleton, idClean, preClean, rawClean, or_false]
  decide

private theorem id_comma (ds ps raw : List Std.U8) :
    ∃ right, record ds ps raw = start.val ++ ds ++ 44#u8 :: right := by
  simp only [record, List.append_assoc]
  exact ⟨_, rfl⟩

private theorem pre_comma (ds ps raw : List Std.U8) :
    ∃ right, record ds ps raw = (start.val ++ ds ++ beforePre.val) ++ ps ++ 44#u8 :: right := by
  simp only [record, List.append_assoc]
  exact ⟨_, rfl⟩

end NameStr

open NameStr

/-- Compose the cursor calls for a string name. The second value is the raw
prefix index passed to the lookup, which takes no cursor argument. -/
theorem exact_name_str_spec {rest : Slice Std.U8} {c c1 c2 c3 c4 c5 c6 c7 c8 : Exact}
    {id rawPre : Std.U64} {raw : Str} {more : Bool}
    (init : Exact.new rest = .ok c)
    (openId : c.literal start = .ok (some (), c1))
    (readId : c1.natural = .ok (some id, c2))
    (openPre : c2.literal beforePre = .ok (some (), c3))
    (readPre : c3.natural = .ok (some rawPre, c4))
    (openStr : c4.literal beforeStr = .ok (some (), c5))
    (readStr : c5.plain_string = .ok (some raw, c6))
    (braces : c6.literal close = .ok (some (), c7))
    (finish : c7.end_of_line rest.len = .ok (some more, c8)) :
    ∃ (line : Slice Std.U8) (ds ps : List Std.U8) (cs : List Char),
      FirstLine rest line more c8.rest ∧ line.val = record ds ps raw.val ∧ 10#u8 ∉ line.val ∧
      Field line.val 6 ds id ∧ Field line.val (20 + ds.length) ps rawPre ∧
      (∀ ch ∈ cs, PlainChar ch) ∧ raw.val = bytesOfChars cs ∧
      StdModel.stringOfStr raw = .ok (String.ofList cs) := by
  cases Result.ok_injective init
  obtain ⟨ds, idEq, idCanon, idLo, idHi, idVal, idClean, _⟩ := exact_natural_spec readId
  obtain ⟨ps, preEq, preCanon, preLo, preHi, preVal, preClean, _⟩ := exact_natural_spec readPre
  obtain ⟨cs, tail, plain, strEq, bytes, decoded, tailEq⟩ := ingest_plain_string_sound _ _ _ readStr
  have suffix : rest.val = record ds ps raw.val ++ c7.rest.val := by
    have beginEq : rest.val = start.val ++ c1.rest.val := (exact_literal_hit openId).1
    rw [beginEq, idEq, (exact_literal_hit openPre).1, preEq, (exact_literal_hit openStr).1,
      strEq, ← tailEq, (exact_literal_hit braces).1, bytes]
    simp only [record, List.append_assoc, List.cons_append, List.nil_append]
  have clean := clean_record idClean preClean
    (show ∀ b ∈ raw.val, PlainByte b by rw [bytes]; exact plainBytes_of_all_plainChar plain)
  obtain ⟨line, layout, scan⟩ := exact_line_hit suffix clean finish
  refine ⟨line, ds, ps, cs, scan, layout, by rw [layout]; exact clean, ?_, ?_, plain, bytes, decoded⟩
  · obtain ⟨_, eq⟩ := id_comma ds ps raw.val
    exact field (layout.trans eq) rfl idCanon idLo idHi idVal
  · obtain ⟨_, eq⟩ := pre_comma ds ps raw.val
    refine field (layout.trans eq) ?_ preCanon preLo preHi preVal
    rw [List.length_append, List.length_append]
    change 6 + ds.length + 14 = _
    omega

end LeapRefinement.Reader
