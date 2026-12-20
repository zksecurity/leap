module

public import LeapRefinement.Reader.NameStrNumbers
public import LeapRefinement.Reader.Document

/-! # Constructing the two member steps of a string name object -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel.json

private theorem stack_pair (d : Document) (k v : Std.U32)
    (room : d.stack.val.length + 1 < U32.max) :
    ∃ a b, alloc.vec.Vec.push d.stack k = .ok a ∧ alloc.vec.Vec.push a v = .ok b ∧
      b.val = d.stack.val ++ [k, v] := by
  obtain ⟨a, ha, ea⟩ := vec_push_ok_of_lt d.stack k (by omega)
  obtain ⟨b, hb, eb⟩ := vec_push_ok_of_lt a v (by simpa only [ea, List.length_append,
    List.length_singleton] using room)
  exact ⟨a, b, ha, hb, by rw [eb, ea, List.append_assoc]; rfl⟩

/-- Push the key, parse the integer, then put the pair on the stack. The saved
number span gives the digits at the same slot in any document retaining it. -/
theorem first_pair (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    {chars : List Char} (utf8 : line.val = bytesOfChars chars) (small : line.val.length < U32.max)
    {pos num : Nat} {key : List Char} {ds : List Std.U8} {n : Std.U64}
    (quoted : QuotedAt line pos key) (offset : pos + 3 + (bytesOfChars key).length = num)
    (colon : line.val[num - 1]? = some 58#u8) (field : Field line.val num ds n)
    (d : Document) (depth base : Std.Usize) (k v : Std.U32)
    (hk : k.val = d.items.val.length) (hv : v.val = d.items.val.length + 1)
    (room : d.items.val.length + 1 < U32.max) (space : d.stack.val.length + 1 < U32.max) :
    ∃ (c : Std.Usize) (d' : Document) (ki vi : Item),
      c.val = pos ∧ line.val[c.val]? = some 34#u8 ∧
      d'.items.val = d.items.val ++ [ki, vi] ∧ d'.links = d.links ∧
      d'.stack.val = d.stack.val ++ [k, v] ∧ ScannedStringAt line ki key ∧
      (∀ final : Document, final.items.val[v.val]? = some vi →
        ValueNaturalDigits ⟨line, final, v⟩ ds) ∧
      ∀ next : Std.Usize, next.val = num + ds.length + 1 →
        Document.object_loop line d c depth base (some 125#u8) MAX_DEPTH =
          Document.object_loop line d' next depth base (some 125#u8) MAX_DEPTH := by
  obtain ⟨c, s, e, c2, hc, quote, scan, _, he, hn, keyScan⟩ := quoted
  obtain ⟨i, its, push, ei, hi⟩ :=
    json_document_push_spec w64 d (.String s e false) (by omega)
  have ik : i = k := UScalar.eq_of_val_eq (hi.trans hk.symm)
  subst i
  have count : its.val.length = d.items.val.length + 1 := by rw [ei, List.length_append]; rfl
  obtain ⟨c4, c5, a, b, j, items, start, stop, _, _, comma, run, hj, changeItems, digits⟩ :=
    field.value w64 utf8 small { d with items := its } (Std.Usize.wrapping_add depth 1#usize)
      (by change its.val.length < _; omega)
  have jv : j = v := UScalar.eq_of_val_eq (hj.trans (count.trans hv.symm))
  subst j
  obtain ⟨st1, st2, sp1, sp2, stack⟩ := stack_pair d k v space
  refine ⟨c, { d with items, stack := st2 }, _, _, hc, quote, ?_, rfl, stack,
    keyScan, digits, ?_⟩
  · change items.val = _
    change items.val = its.val ++ _ at changeItems
    rw [changeItems, ei, List.append_assoc]
    rfl
  · intro next hnext
    rw [show num - 1 = c2.val by omega] at colon
    exact document_object_loop_step_comma w64 line d _ _ c c c2 c2 c4 c5 c5 next depth base
      s e k v false st1 st2 (skip_at w64 small quote (by decide)) quote scan push
      (skip_at w64 small colon (by decide)) colon (by omega) run sp1 sp2
      (skip_at w64 small comma (by decide)) comma (by omega)

/-- The second key is pushed before its child is parsed. The closing step uses
the child's returned document, so a nested object drains its own stack first. -/
theorem last_key (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    (small : line.val.length < U32.max) {pos child : Nat} {key : List Char}
    (quoted : QuotedAt line pos key) (offset : pos + 3 + (bytesOfChars key).length = child)
    (colon : line.val[child - 1]? = some 58#u8)
    (d : Document) (depth base : Std.Usize) (k : Std.U32)
    (hk : k.val = d.items.val.length) (room : d.items.val.length < U32.max) :
    ∃ (c : Std.Usize) (d' : Document) (ki : Item),
      c.val = pos ∧ d'.items.val = d.items.val ++ [ki] ∧ d'.links = d.links ∧
      d'.stack = d.stack ∧ ScannedStringAt line ki key ∧
      ∀ (start stop next : Std.Usize) (v : Std.U32) (out : Document),
        start.val = child →
        Document.value d' line start (Std.Usize.wrapping_add depth 1#usize) =
          .ok (.Ok v, out, stop) →
        line.val[stop.val]? = some 125#u8 → next.val = stop.val + 1 →
        out.stack.val.length + 1 < U32.max →
        ∃ (closed : Document), closed.items = out.items ∧ closed.links = out.links ∧
          closed.stack.val = out.stack.val ++ [k, v] ∧
          Document.object_loop line d c depth base (some 125#u8) MAX_DEPTH =
            .ok (.inr (closed, next)) := by
  obtain ⟨c, s, e, c2, hc, quote, scan, _, he, hn, keyScan⟩ := quoted
  obtain ⟨i, its, push, ei, hi⟩ := json_document_push_spec w64 d (.String s e false) room
  have ik : i = k := UScalar.eq_of_val_eq (hi.trans hk.symm)
  subst i
  refine ⟨c, { d with items := its }, _, hc, ei, rfl, rfl, keyScan, ?_⟩
  intro start stop next v out hstart val brace hnext space
  obtain ⟨st1, st2, sp1, sp2, stack⟩ := stack_pair out k v space
  rw [show child - 1 = c2.val by omega] at colon
  refine ⟨{ out with stack := st2 }, rfl, rfl, stack, ?_⟩
  exact document_object_loop_step_close w64 line d _ out c c c2 c2 start stop stop next depth base
    s e k v false st1 st2 (skip_at w64 small quote (by decide)) quote scan push
    (skip_at w64 small colon (by decide)) colon (by omega) val sp1 sp2
    (skip_at w64 small brace (by decide)) brace hnext.symm

/-- String value of the inner pair, with the exact decoded component. -/
theorem string_value (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    (small : line.val.length < U32.max) {pos : Nat} {cs : List Char}
    (quoted : QuotedAt line pos cs) (d : Document) (depth : Std.Usize) (v : Std.U32)
    (hv : v.val = d.items.val.length) (room : d.items.val.length < U32.max) :
    ∃ (c stop : Std.Usize) (out : Document) (item : Item),
      c.val = pos ∧ stop.val = pos + 2 + (bytesOfChars cs).length ∧
      Document.value d line c depth = .ok (.Ok v, out, stop) ∧
      out.items.val = d.items.val ++ [item] ∧ out.links = d.links ∧
      out.stack = d.stack ∧ ScannedStringAt line item cs := by
  obtain ⟨c, s, e, stop, hc, quote, scan, _, he, hn, body⟩ := quoted
  obtain ⟨i, its, push, ei, hi⟩ := json_document_push_spec w64 d (.String s e false) room
  have iv : i = v := UScalar.eq_of_val_eq (hi.trans hv.symm)
  subst i
  exact ⟨c, stop, _, _, hc, by omega, document_value_dispatch_string d line c depth c
    (skip_at w64 small quote (by decide)) quote scan push, ei, rfl, rfl, body⟩

end LeapRefinement.Reader.NameStr
