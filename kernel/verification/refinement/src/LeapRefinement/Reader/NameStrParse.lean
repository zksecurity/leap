module

public import LeapRefinement.Reader.NameStrInner

/-! # The root object and the complete parse of a string name -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel.json

/-- Parse the line into nine items. The two numbers are retained in the final
document, and the inner object's links precede the outer object's links. -/
theorem parse_record (w64 : System.Platform.numBits = 64) (doc : Document)
    {line : Slice Std.U8} {ds ps raw : List Std.U8} {cs : List Char}
    {id rawPre : Std.U64} (small : line.val.length < U32.max) (layout : line.val = record ds ps raw)
    (first : Field line.val 6 ds id) (second : Field line.val (20 + ds.length) ps rawPre)
    (bytes : raw = bytesOfChars cs) (plain : ∀ ch ∈ cs, PlainChar ch) :
    ∃ (out : Document) (a b f g h j r : Item),
      Document.parse doc line = .ok (.Ok ⟨line, out, 8#u32⟩, out) ∧
      out.items.val = [a, b, f, g, h, j, r, .Object 0#u32 2#u32, .Object 4#u32 2#u32] ∧
      out.stack.val = [] ∧ out.links.val = [3#u32, 4#u32, 5#u32, 6#u32, 0#u32, 1#u32, 2#u32, 7#u32] ∧
      ScannedStringAt line a "in".toList ∧ ScannedStringAt line f "str".toList ∧
      ScannedStringAt line g "pre".toList ∧ ScannedStringAt line j "str".toList ∧
      ScannedStringAt line r cs ∧ ValueNaturalDigits ⟨line, out, 1#u32⟩ ds ∧
      ValueNaturalDigits ⟨line, out, 4#u32⟩ ps := by
  subst raw
  have utf8 := (text_utf8 layout first second (cs := cs) rfl).1
  obtain ⟨key, str, pre, inner, body⟩ := quoted_fields small layout first second rfl plain
  obtain ⟨brace, colon, col2, openInner, col3, col4, endInner, endOuter⟩ := punctuation layout
  let d : Document := ⟨.new _, .new _, .new _⟩
  let base := alloc.vec.Vec.len d.stack
  have max : U32.max = 4294967295 := by rw [U32.max, U32.numBits]; rfl
  obtain ⟨start, d2, a, b, hstart, quote, items2, links2, stack2, sa, digits, loop⟩ :=
    first_pair w64 utf8 small (num := 6) key rfl colon first d 0#usize base 0#u32 1#u32 rfl rfl
      (by rw [max]; decide) (by rw [max]; decide)
  change d2.items.val = [a, b] at items2
  obtain ⟨secondKey, d3, f, hsecond, items3, links3, stack3, sf, last⟩ :=
    last_key w64 small (child := 13 + ds.length) str
      (by rw [show (bytesOfChars "str".toList).length = 3 from rfl]; omega)
      (by rw [show 13 + ds.length - 1 = 12 + ds.length by omega]; exact col2)
      d2 0#usize base 2#u32 (by rw [items2]; rfl)
      (by rw [items2, List.length_cons, List.length_singleton]; omega)
  have size3 : d3.items.val.length = 3 := by rw [items3, items2]; rfl
  obtain ⟨cursor, after, d8, g, h, j, r, hc, ha, value, items8, stack8, links8, sg, sj, sr, preDigits⟩ :=
    inner_value w64 utf8 small second pre inner body openInner col3 col4 endInner d3 size3
      (by rw [stack3]; exact stack2) (by rw [links3, links2]; rfl)
  have length := congrArg List.length layout
  rw [record_length] at length
  have endAt : line.val[after.val]? = some 125#u8 := by rw [ha]; exact endOuter
  have depth : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp only [Std.Usize.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add,
      show UScalarTy.Usize.numBits = 64 by simp [UScalarTy.numBits, w64]]
    rfl
  rw [← depth] at value
  obtain ⟨closed, items, lnk, st, done⟩ :=
    last cursor after line.len 7#u32 d8 hc value endAt
      (by change line.val.length = _; omega) (by rw [stack8, max]; decide)
  have allItems : closed.items.val = [a, b, f, g, h, j, r, .Object 0#u32 2#u32] := by
    rw [items, items8, items3, items2]; rfl
  have allLinks : closed.links.val = [3#u32, 4#u32, 5#u32, 6#u32] := by rw [lnk, links8]
  have allStack : closed.stack.val = d.stack.val ++ [0#u32, 1#u32, 2#u32, 7#u32] := by
    rw [st, stack8]; rfl
  obtain ⟨out, run, oi, ol, os⟩ :=
    finish_object w64 utf8 small d closed 0#usize start line.len 0#usize (by rw [MAX_DEPTH]; decide)
      brace hstart.symm quote ((loop secondKey (by omega)).trans done)
      0#u32 1#u32 2#u32 7#u32 4#u32 8#u32 allStack
      (by rw [allItems]; rfl) (by rw [allItems]; rfl) sa sf (by decide)
      (by rw [allLinks]; rfl) (by rw [allItems]; rfl)
      (by rw [allLinks, allStack, max]; decide)
      (by rw [allItems]; simp only [List.length_cons, List.length_nil]; omega)
  rw [allItems] at oi
  exact ⟨out, a, b, f, g, h, j, r, document_parse_of_value_eof w64 doc line small run rfl, oi, os,
    by rw [ol, allLinks]; rfl, sa, sf, sg, sj, sr, digits out (by rw [oi]; rfl),
    preDigits out (by rw [oi]; rfl)⟩

end LeapRefinement.Reader.NameStr
