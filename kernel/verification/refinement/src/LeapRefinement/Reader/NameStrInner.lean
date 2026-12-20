module

public import LeapRefinement.Reader.NameStrObject
public import LeapRefinement.Reader.NameStrQuotes

/-! # The nested prefix and component object -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel.json

/-- Starting after the three outer items, the nested value pushes four leaves
and one object. Only the two inner pairs move to links. -/
theorem inner_value (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    {chars : List Char} (utf8 : line.val = bytesOfChars chars) (small : line.val.length < U32.max)
    {m : Nat} {ps : List Std.U8} {n : Std.U64} {cs : List Char}
    (field : Field line.val (20 + m) ps n)
    (pre : QuotedAt line (14 + m) "pre".toList)
    (str : QuotedAt line (21 + (m + ps.length)) "str".toList)
    (component : QuotedAt line (27 + (m + ps.length)) cs)
    (brace : line.val[13 + m]? = some 123#u8)
    (col1 : line.val[19 + m]? = some 58#u8)
    (col2 : line.val[26 + (m + ps.length)]? = some 58#u8)
    (close : line.val[29 + (m + ps.length) + (bytesOfChars cs).length]? = some 125#u8)
    (d : Document) (count : d.items.val.length = 3)
    (stack : d.stack.val = [0#u32, 1#u32]) (links : d.links.val = []) :
    ∃ (c stop : Std.Usize) (out : Document) (a b f g : Item),
      c.val = 13 + m ∧ stop.val = 30 + (m + ps.length) + (bytesOfChars cs).length ∧
      Document.value d line c 1#usize = .ok (.Ok 7#u32, out, stop) ∧
      out.items.val = d.items.val ++ [a, b, f, g, .Object 0#u32 2#u32] ∧
      out.stack.val = [0#u32, 1#u32] ∧ out.links.val = [3#u32, 4#u32, 5#u32, 6#u32] ∧
      ScannedStringAt line a "pre".toList ∧ ScannedStringAt line f "str".toList ∧
      ScannedStringAt line g cs ∧
      ∀ final : Document, final.items.val[4]? = some b →
        ValueNaturalDigits ⟨line, final, 4#u32⟩ ps := by
  let base := alloc.vec.Vec.len d.stack
  have max : U32.max = 4294967295 := by rw [U32.max, U32.numBits]; rfl
  have three : (bytesOfChars "pre".toList).length = 3 := rfl
  obtain ⟨start, d5, a, b, hstart, quote, items5, links5, stack5, sa, digits, loop⟩ :=
    first_pair w64 utf8 small pre (by rw [three]; omega)
      (by rw [show 20 + m - 1 = 19 + m by omega]; exact col1) field d 1#usize base 3#u32 4#u32
      (by rw [count]; rfl) (by rw [count]; rfl) (by omega) (by rw [stack, max]; decide)
  have size5 : d5.items.val.length = 5 := by rw [items5, List.length_append, count]; rfl
  have keySize : (bytesOfChars "str".toList).length = 3 := rfl
  obtain ⟨second, d6, f, hsecond, items6, links6, stack6, sf, last⟩ :=
    last_key w64 small (child := 27 + (m + ps.length)) str (by rw [keySize]; omega)
      (by rw [show 27 + (m + ps.length) - 1 = 26 + (m + ps.length) by omega]; exact col2)
      d5 1#usize base 5#u32 (by rw [size5]; rfl) (by omega)
  have size6 : d6.items.val.length = 6 := by rw [items6, List.length_append, size5]; rfl
  obtain ⟨cursor, after, d7, g, hc, ha, value, items7, links7, stack7, sg⟩ :=
    string_value w64 small component d6 (Std.Usize.wrapping_add 1#usize 1#usize)
      6#u32 (by rw [size6]; rfl) (by omega)
  rw [show 29 + (m + ps.length) + (bytesOfChars cs).length = after.val by omega] at close
  have bound := (List.getElem?_eq_some_iff.mp close).choose
  let stop : Std.Usize := UScalar.ofNatCore (after.val + 1) (lt_of_le_of_lt bound line.len.hBounds)
  have st7 : d7.stack.val = [0#u32, 1#u32, 3#u32, 4#u32] := by
    rw [stack7, stack6, stack5, stack]; rfl
  obtain ⟨closed, items, lnk, st, done⟩ :=
    last cursor after stop 6#u32 d7 hc value close rfl (by rw [st7, max]; decide)
  have allItems : closed.items.val = d.items.val ++ [a, b, f, g] := by
    rw [items, items7, items6, items5, List.append_assoc, List.append_assoc]; rfl
  have allLinks : closed.links.val = [] := by rw [lnk, links7, links6, links5, links]
  have allStack : closed.stack.val = d.stack.val ++ [3#u32, 4#u32, 5#u32, 6#u32] := by
    rw [st, st7, stack]; rfl
  have lt := (List.getElem?_eq_some_iff.mp brace).choose
  let c : Std.Usize := UScalar.ofNatCore (13 + m) (Nat.lt_trans lt line.len.hBounds)
  have at3 : closed.items.val[3]? = some a := by
    rw [allItems, List.getElem?_append_right (by omega), count]; rfl
  have at5 : closed.items.val[5]? = some f := by
    rw [allItems, List.getElem?_append_right (by omega), count]; rfl
  have seven : closed.items.val.length = 7 := by rw [allItems, List.length_append, count]; rfl
  obtain ⟨out, run, oi, ol, os⟩ :=
    finish_object w64 utf8 small d closed c start stop 1#usize (by rw [MAX_DEPTH]; decide)
      brace (by change 13 + m + 1 = _; omega) quote ((loop second (by omega)).trans done)
      3#u32 4#u32 5#u32 6#u32 0#u32 7#u32 allStack at3 at5 sa sf (by decide)
      (by rw [allLinks]; rfl) (by rw [seven]; rfl)
      (by rw [allLinks, allStack, stack, max]; decide) (by omega)
  exact ⟨c, stop, out, a, b, f, g, rfl, by change after.val + 1 = _; omega, run,
    by rw [oi, allItems, List.append_assoc]; rfl, os.trans stack,
    by rw [ol, allLinks]; rfl, sa, sf, sg, digits⟩

end LeapRefinement.Reader.NameStr
