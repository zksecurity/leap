module

public import Kernel

/-! # Exact LF scanning and block framing for the extracted reader -/

@[expose] public section

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std

private theorem next_offset {s : Slice Std.U8} {i : Std.Usize} (h : i.val < s.val.length) :
    (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  have bound := s.len.hBounds
  change s.val.length < 2 ^ UScalarTy.Usize.numBits at bound
  rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size, Nat.mod_eq_of_lt]
  · rfl
  · have one : (1#usize).val = 1 := rfl
    omega

/-- Starting at a valid cursor, the extracted loop returns the absolute offset of
the first remaining LF, or the end of the slice if there is none. -/
theorem line_len_loop_spec (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.val.length) :
    ∃ n : Std.Usize, Kernel.parse.line_len_loop s i = .ok n ∧
      n.val = i.val + (s.val.drop i.val).idxOf 10#u8 := by
  generalize he : s.val.length - i.val = rem
  induction rem generalizing i with
  | zero =>
    have h : ¬ i < s.len := by
      change ¬ i.val < s.val.length
      omega
    refine ⟨i, ?_, ?_⟩
    · rw [Kernel.parse.line_len_loop.eq_def]
      simp only [ite_eq_right h, Std.bind_ok]
    · rw [List.drop_eq_nil_of_le (by omega), List.idxOf_nil, Nat.add_zero]
  | succ rem ih =>
    have lt : i.val < s.val.length := by omega
    have test : i < s.len := lt
    have get : Slice.index_usize s i = .ok s.val[i.val] := by
      rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt]
      rfl
    rw [Kernel.parse.line_len_loop.eq_def, List.drop_eq_getElem_cons lt, List.idxOf_cons]
    simp only [ite_eq_left test, get, Std.bind_ok]
    cases stop : (s.val[i.val] == 10#u8) with
    | true =>
      refine ⟨i, ?_, rfl⟩
      simp only [bne, stop, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    | false =>
      have step := next_offset (s := s) (i := i) lt
      obtain ⟨n, run, index⟩ := ih (Std.Usize.wrapping_add i 1#usize) (by omega) (by omega)
      refine ⟨n, ?_, ?_⟩
      · simpa only [bne, stop, Bool.not_false, ↓reduceIte, lift, Std.bind_ok] using run
      · rw [step] at index
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- No line-length or platform restriction is needed to find the first delimiter. -/
theorem line_len_spec (s : Slice Std.U8) :
    ∃ n : Std.Usize, Kernel.parse.line_len s = .ok n ∧ n.val = s.val.idxOf 10#u8 := by
  obtain ⟨n, run, index⟩ := line_len_loop_spec s 0#usize (Nat.zero_le _)
  refine ⟨n, run, ?_⟩
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] using index

private theorem prefix_range (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ line : Slice Std.U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        s { «end» := n } = .ok line ∧ line.val = s.val.take n.val := by
  change ∃ line, core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ s = .ok line ∧ _
  have bound : n.val ≤ s.length := h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  split
  · refine ⟨_, rfl, ?_⟩
    rw [Slice.from_val]
    rfl
  · contradiction

private theorem suffix_range (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      s { start := n } = .ok (s.drop n) := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨n⟩ s = _
  exact ite_eq_left h

private theorem previous_offset (i : Std.Usize) (h : 0 < i.val) :
    (Std.Usize.wrapping_sub i 1#usize).val = i.val - 1 := by
  have bound : i.val < UScalar.size .Usize := by rw [UScalar.size]; exact i.hBounds
  rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, show (1#usize).val = 1 from rfl,
    show i.val + (UScalar.size .Usize - 1) = i.val - 1 + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Remove at most one final LF. A delivered block always presents at least one line. -/
def stripFinalLF (xs : List Std.U8) : List Std.U8 :=
  if xs.getLast? = some 10#u8 then xs.dropLast else xs

/-- The two tests at entry to `consume_block`, including the empty slice. -/
theorem last_lf_test (s : Slice Std.U8) :
    core.slice.Slice.last s = .ok s.val.getLast? ∧
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) s.val.getLast? (some 10#u8) =
      .ok (decide (s.val.getLast? = some 10#u8)) := by
  refine ⟨rfl, ?_⟩
  cases s.val.getLast? with
  | none => rfl
  | some b =>
    change Result.ok (decide (b = 10#u8)) = _
    simp

/-- The range branch after rewriting the two calls in `last_lf_test`. -/
theorem strip_final_lf_spec (s : Slice Std.U8) :
    ∃ rest : Slice Std.U8,
      (if decide (s.val.getLast? = some 10#u8) then
        Std.bind (lift (Std.Usize.wrapping_sub s.len 1#usize)) fun n =>
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
          s { «end» := n }
      else Result.ok s) = .ok rest ∧ rest.val = stripFinalLF s.val := by
  simp only [decide_eq_true_eq, stripFinalLF]
  split <;> rename_i h
  · have pos : 0 < s.len.val := by
      obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp h
      change 0 < s.val.length
      simp [eq]
    have sub := previous_offset s.len pos
    change (Std.Usize.wrapping_sub s.len 1#usize).val = s.val.length - 1 at sub
    obtain ⟨rest, run, val⟩ := prefix_range s (Std.Usize.wrapping_sub s.len 1#usize) (by omega)
    refine ⟨rest, ?_, by rw [val, sub, List.dropLast_eq_take]⟩
    simpa only [lift, Std.bind_ok] using run
  · exact ⟨s, rfl, rfl⟩

private theorem no_lf_before (xs : List Std.U8) : 10#u8 ∉ xs.take (xs.idxOf 10#u8) := by
  intro mem
  have eq := List.idxOf_append_of_mem (l₂ := xs.drop (xs.idxOf 10#u8)) mem
  rw [List.take_append_drop] at eq
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [← eq, List.length_take] at lt
  omega

/-- After a delimiter even an empty suffix contributes one pending line.
Without a delimiter the current line exhausts the suffix. -/
theorem line_split_spec (s : Slice Std.U8) :
    ∃ (n : Std.Usize) (line : Slice Std.U8),
      Kernel.parse.line_len s = .ok n ∧ n.val = s.val.idxOf 10#u8 ∧
      n.val ≤ s.val.length ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        s { «end» := n } = .ok line ∧
      line.val = s.val.take n.val ∧ line.val.length = n.val ∧ 10#u8 ∉ line.val ∧
      ((n = s.len ∧ line = s ∧ s.val.splitOn 10#u8 = [line.val]) ∨
       (n ≠ s.len ∧ n.val < s.val.length ∧ s.val[n.val]? = some 10#u8 ∧
        (Std.Usize.wrapping_add n 1#usize).val = n.val + 1 ∧
        ∃ rest : Slice Std.U8,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
            s { start := Std.Usize.wrapping_add n 1#usize } = .ok rest ∧
          rest.val = s.val.drop (n.val + 1) ∧ rest.val.length < s.val.length ∧
          s.val = line.val ++ 10#u8 :: rest.val ∧
          s.val.splitOn 10#u8 = line.val :: rest.val.splitOn 10#u8)) := by
  obtain ⟨n, scan, idx⟩ := line_len_spec s
  have bound : n.val ≤ s.val.length := idx ▸ List.idxOf_le_length
  obtain ⟨line, take, val⟩ := prefix_range s n bound
  have len : line.val.length = n.val := by rw [val, List.length_take, Nat.min_eq_left bound]
  have clean : 10#u8 ∉ line.val := by rw [val, idx]; exact no_lf_before _
  refine ⟨n, line, scan, idx, bound, take, val, len, clean, ?_⟩
  rcases Nat.eq_or_lt_of_le bound with eq | lt
  · have full : line = s := Slice.ext _ _ (by rw [val, eq, List.take_length])
    exact .inl ⟨UScalar.eq_of_val_eq eq, full, by rw [← full, List.splitOn_eq_singleton clean]⟩
  · have lf : s.val[n.val] = 10#u8 := by
      simp only [idx] at lt ⊢
      exact List.getElem_idxOf lt
    have step := next_offset (s := s) (i := n) lt
    let rest := s.drop (Std.Usize.wrapping_add n 1#usize)
    have drop : rest.val = s.val.drop (n.val + 1) := by
      unfold rest Slice.drop
      rw [Slice.from_val, step]
    have dec : rest.val.length < s.val.length := by rw [drop, List.length_drop]; omega
    have decomp : s.val = line.val ++ 10#u8 :: rest.val := by
      have split := List.take_append_drop n.val s.val
      rw [List.drop_eq_getElem_cons lt, lf, ← val, ← drop] at split
      exact split.symm
    have ne : n ≠ s.len := fun h => (Nat.ne_of_lt lt) (congrArg UScalar.val h)
    refine .inr ⟨ne, lt, by rw [List.getElem?_eq_getElem lt, lf], step, rest,
      suffix_range s _ (by omega), drop, dec, decomp, ?_⟩
    rw [decomp, List.splitOn_append_cons_self_of_not_mem clean]

end LeapRefinement.Reader
