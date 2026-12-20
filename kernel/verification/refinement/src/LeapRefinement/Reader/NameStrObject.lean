module

public import LeapRefinement.Reader.NameStrPairs

/-! # Closing a two-member object with distinct scanned keys -/

@[expose] public section

namespace LeapRefinement.Reader.NameStr

open Aeneas Aeneas.Std Kernel.json

private theorem distinct_keys (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    {chars : List Char} (utf8 : line.val = bytesOfChars chars) (d : Document)
    (base : Std.Usize) (k v l u : Std.U32)
    (slots : d.stack.val.drop base.val = [k, v, l, u])
    {a b : Item} {ka kb : List Char}
    (ia : d.items.val[k.val]? = some a) (ib : d.items.val[l.val]? = some b)
    (sa : ScannedStringAt line a ka) (sb : ScannedStringAt line b kb)
    (ne : String.ofList ka ≠ String.ofList kb) :
    Document.reject_duplicate_keys d line base = .ok (.Ok ()) := by
  have length := congrArg List.length slots
  simp only [List.length_drop, List.length_cons, List.length_nil] at length
  refine (json_reject_duplicate_keys_spec w64 d line chars base utf8 (by omega)
    [ka, kb] (by rw [slots]; rfl) ?_).1 (by simp [ne])
  intro i hi
  change i < 2 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨k, a, by rw [slots]; rfl, ia, sa⟩
  · exact ⟨l, b, by rw [slots]; rfl, ib, sb⟩

private theorem advance {c next : Std.Usize} (eq : c.val + 1 = next.val) :
    Std.Usize.wrapping_add c 1#usize = next := by
  apply UScalar.eq_of_val_eq
  simp only [Std.Usize.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add]
  exact (Nat.mod_eq_of_lt (eq.symm ▸ next.hBounds)).trans eq

/-- Check the two keys, transfer four stack slots to links and append the
container. The child items stay in order and the enclosing stack is restored. -/
theorem finish_object (w64 : System.Platform.numBits = 64) {line : Slice Std.U8}
    {chars : List Char} (utf8 : line.val = bytesOfChars chars) (small : line.val.length < U32.max)
    (d closed : Document) (c start stop depth : Std.Usize)
    (limit : ¬ (depth ≥ MAX_DEPTH)) (brace : line.val[c.val]? = some 123#u8)
    (step : c.val + 1 = start.val) (quote : line.val[start.val]? = some 34#u8)
    (loop : Document.object_loop line d start depth (alloc.vec.Vec.len d.stack)
      (some 125#u8) MAX_DEPTH = .ok (.inr (closed, stop)))
    (k v l u first idx : Std.U32) (stack : closed.stack.val = d.stack.val ++ [k, v, l, u])
    {a b : Item} {ka kb : List Char}
    (ia : closed.items.val[k.val]? = some a) (ib : closed.items.val[l.val]? = some b)
    (sa : ScannedStringAt line a ka) (sb : ScannedStringAt line b kb)
    (ne : String.ofList ka ≠ String.ofList kb)
    (hf : first.val = closed.links.val.length) (hi : idx.val = closed.items.val.length)
    (space : closed.links.val.length + closed.stack.val.length < U32.max)
    (room : closed.items.val.length < U32.max) :
    ∃ out : Document,
      Document.value d line c depth = .ok (.Ok idx, out, stop) ∧
      out.items.val = closed.items.val ++ [.Object first 2#u32] ∧
      out.links.val = closed.links.val ++ [k, v, l, u] ∧ out.stack.val = d.stack.val := by
  let base := alloc.vec.Vec.len d.stack
  have hb : base.val = d.stack.val.length := rfl
  have slots : closed.stack.val.drop base.val = [k, v, l, u] := by
    rw [hb, stack, List.drop_left]
  have dup := distinct_keys w64 utf8 closed base k v l u slots ia ib sa sb ne
  obtain ⟨f, len, drained, close, items, links, restore, fval, lval⟩ :=
    json_document_close_ok_of_lt closed base (by rw [hb, stack, List.length_append]; omega) space
  have ef : f = first := UScalar.eq_of_val_eq (fval.trans hf.symm)
  subst f
  have four : len = 4#u32 := by
    apply UScalar.eq_of_val_eq
    rw [lval, hb, stack, List.length_append, Nat.add_sub_cancel_left]
    rfl
  subst len
  obtain ⟨q, div, val⟩ := UScalar.div_spec 4#u32 (y := 2#u32) (by decide)
  have two : q = 2#u32 := UScalar.eq_of_val_eq val
  subst q
  obtain ⟨i, its, push, ei, eidx⟩ :=
    json_document_push_spec w64 drained (.Object first 2#u32) (by rw [items]; exact room)
  have eq : i = idx := UScalar.eq_of_val_eq (by rw [eidx, items, hi])
  subst i
  have obj := document_object_nonempty_ok d closed drained _ line c depth start start stop
    first 4#u32 2#u32 idx limit (advance step) (skip_at w64 small quote (by decide))
    (by rw [quote]; decide) loop dup close div push
  refine ⟨_, document_value_dispatch_object d line c depth c (skip_at w64 small brace (by decide))
    brace obj, ?_, ?_, ?_⟩
  · rw [items] at ei
    exact ei
  · rw [slots] at links
    exact links
  · rw [hb, stack, List.take_left] at restore
    exact restore

end LeapRefinement.Reader.NameStr
