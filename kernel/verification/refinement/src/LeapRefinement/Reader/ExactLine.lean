module

public import LeapRefinement.Reader.LineScan

/-! # Exact reader cursor at the end of a line -/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std Kernel.ingest

/-- A suffix cursor measures exactly the bytes already consumed, excluding any
delimiter at the cursor. The subtraction cannot wrap. -/
theorem exact_consumed_length {s : Slice Std.U8} {c : Exact} {pre : List Std.U8}
    (suffix : s.val = pre ++ c.rest.val) :
    (Std.Usize.wrapping_sub s.len c.rest.len).val = pre.length := by
  have bound : s.val.length < UScalar.size .Usize := by
    rw [UScalar.size]
    exact s.len.hBounds
  rw [suffix, List.length_append] at bound
  rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq]
  change (s.val.length + (UScalar.size .Usize - c.rest.val.length)) % _ = _
  rw [suffix, List.length_append, Nat.add_assoc, Nat.add_sub_of_le (by omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem max_cast : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
  rw [UScalar.cast_val_eq]
  have h : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  rw [h, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with hw | hw <;>
    simp [U32.max, U32.numBits, UScalarTy.numBits, hw]

/-- End of block and LF both permit a short record. Any other next byte
declines it, independently of the contents of the preceding bytes. -/
theorem exact_line_end_spec {s : Slice Std.U8} {c : Exact} {pre : List Std.U8}
    (suffix : s.val = pre ++ c.rest.val) :
    c.line_end s.len = .ok
      (if pre.length < U32.max ∧ (c.rest.val = [] ∨ c.rest.val.head? = some 10#u8)
       then some (Std.Usize.wrapping_sub s.len c.rest.len) else none) := by
  have cmp : (Std.Usize.wrapping_sub s.len c.rest.len < UScalar.cast .Usize core.num.U32.MAX) ↔
      pre.length < U32.max := by
    change (Std.Usize.wrapping_sub s.len c.rest.len).val < (UScalar.cast .Usize core.num.U32.MAX).val ↔ _
    rw [exact_consumed_length suffix, max_cast]
  rw [Exact.line_end, core.slice.Slice.first, Std.bind_ok]
  cases h : c.rest.val with
  | nil => simp only [List.head?_nil, lift, Std.bind_ok, core.bool.Bool.then_some,
      decide_eq_true_eq, cmp, true_or, and_true]
  | cons b bs =>
    simp only [List.head?_cons, List.cons_ne_nil, false_or, Option.some.injEq]
    split
    · simp only [lift, Std.bind_ok, core.bool.Bool.then_some, decide_eq_true_eq, cmp]
      split
      · rename_i short
        rw [ite_eq_left ⟨short, rfl⟩]
      · rename_i long
        rw [ite_eq_right (fun h => long h.1)]
    · rename_i ne
      rw [ite_eq_right (fun h => ne h.2)]

private theorem drop_lf {c : Exact} {tail : List Std.U8} (lf : c.rest.val = 10#u8 :: tail) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      c.rest { start := 1#usize } = .ok (c.rest.drop 1#usize) := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨1#usize⟩ c.rest = _
  have bound : 1 ≤ c.rest.val.length := by simp [lf]
  exact ite_eq_left bound

/-- A rejected candidate preserves the exact cursor. An accepted LF sets
the continuation flag, even if dropping it leaves an empty suffix. -/
theorem exact_end_of_line_spec {s : Slice Std.U8} {c : Exact} {pre : List Std.U8}
    (suffix : s.val = pre ++ c.rest.val) :
    c.end_of_line s.len = .ok
      (if pre.length < U32.max ∧ (c.rest.val = [] ∨ c.rest.val.head? = some 10#u8)
       then if c.rest.val = [] then (some false, c) else (some true, ⟨c.rest.drop 1#usize⟩)
       else (none, c)) := by
  rw [Exact.end_of_line, exact_line_end_spec suffix]
  split
  · rename_i h
    rw [Std.bind_ok]
    rcases h.2 with empty | lf
    · simp only [core.slice.Slice.first, empty, List.head?_nil, Std.bind_ok, ↓reduceIte]
    · obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp lf
      simp only [core.slice.Slice.first, eq, List.head?_cons, Std.bind_ok,
        List.cons_ne_nil, ↓reduceIte, drop_lf eq]
      split
      · rfl
      · rename_i ne
        exact False.elim (ne rfl)
  · rw [Std.bind_ok]

private theorem at_first_line {pre rest : List Std.U8} (clean : 10#u8 ∉ pre) :
    (rest = [] ∨ rest.head? = some 10#u8) ↔
      pre.length = (pre ++ rest).idxOf 10#u8 := by
  rw [List.idxOf_append, ite_eq_right clean]
  cases rest with
  | nil => simp
  | cons b bs =>
    rw [List.idxOf_cons]
    by_cases h : b = 10#u8
    · simp [h]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte,
        List.cons_ne_nil, List.head?_cons, Option.some.injEq, h, false_or, false_iff]
      omega

/-- With no LF in the consumed prefix, the exact cursor accepts precisely the
short first line computed by the general reader. Both readers then advance to
the same suffix, including a pending empty line after a delimiter. -/
theorem exact_line_split_spec {s : Slice Std.U8} {c : Exact} {pre : List Std.U8}
    (suffix : s.val = pre ++ c.rest.val) (clean : 10#u8 ∉ pre) :
    ∃ (n : Std.Usize) (line : Slice Std.U8),
      Kernel.parse.line_len s = .ok n ∧ n.val = s.val.idxOf 10#u8 ∧ n.val = line.val.length ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        s { «end» := n } = .ok line ∧ line.val = s.val.take n.val ∧
      (((pre ≠ line.val ∨ U32.max ≤ n.val) ∧ c.line_end s.len = .ok none ∧
          c.end_of_line s.len = .ok (none, c)) ∨
       (pre = line.val ∧ n.val < U32.max ∧ c.line_end s.len = .ok (some n) ∧
        ((n = s.len ∧ c.rest.val = [] ∧ c.end_of_line s.len = .ok (some false, c) ∧
          s.val.splitOn 10#u8 = [pre]) ∨
         (n ≠ s.len ∧ (Std.Usize.wrapping_add n 1#usize).val = n.val + 1 ∧
          ∃ rest : Slice Std.U8,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
            s { start := Std.Usize.wrapping_add n 1#usize } = .ok rest ∧
          c.rest.val = 10#u8 :: rest.val ∧ c.end_of_line s.len = .ok (some true, ⟨rest⟩) ∧
          rest.val.length < s.val.length ∧ s.val.splitOn 10#u8 = pre :: rest.val.splitOn 10#u8)))) := by
  obtain ⟨n, line, scan, idx, _, take, val, len, _, cases⟩ := line_split_spec s
  refine ⟨n, line, scan, idx, len.symm, take, val, ?_⟩
  have boundary := at_first_line (rest := c.rest.val) clean
  rw [← suffix, ← idx] at boundary
  rw [exact_line_end_spec suffix, exact_end_of_line_spec suffix]
  split
  · rename_i ok
    have size := boundary.mp ok.2
    have same : pre = line.val := by rw [val, suffix, ← size, List.take_left]
    have offset : Std.Usize.wrapping_sub s.len c.rest.len = n :=
      UScalar.eq_of_val_eq ((exact_consumed_length suffix).trans size)
    refine .inr ⟨same, size ▸ ok.1, by rw [offset], ?_⟩
    rcases cases with ⟨done, full, lines⟩ | ⟨more, _, _, step, rest, range, _, dec, eq, lines⟩
    · have empty : c.rest.val = [] := by
        rw [← full, ← same] at suffix
        exact List.append_cancel_left (suffix.symm.trans (List.append_nil pre).symm)
      exact .inl ⟨done, empty, by rw [ite_eq_left empty], by rw [lines, same]⟩
    · have lf : c.rest.val = 10#u8 :: rest.val := by
        rw [suffix, ← same] at eq
        exact List.append_cancel_left eq
      have drop : c.rest.drop 1#usize = rest := by
        apply Slice.ext
        rw [Slice.drop, Slice.from_val, lf]
        rfl
      refine .inr ⟨more, step, rest, range, lf, ?_, dec, by rw [lines, same]⟩
      rw [ite_eq_right (by rw [lf]; simp), drop]
  · rename_i reject
    refine .inl ⟨?_, rfl, rfl⟩
    by_cases same : pre = line.val
    · have size : pre.length = n.val := by rw [same, len]
      exact .inr (Nat.le_of_not_gt fun lt => reject ⟨size.symm ▸ lt, boundary.mpr size⟩)
    · exact .inl same

end LeapRefinement.Reader
