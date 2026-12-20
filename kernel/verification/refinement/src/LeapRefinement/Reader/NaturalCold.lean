module

public import LeapRefinement.Reader.NaturalDigits

/-! # The bounded bytewise decimal scan -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

private abbrev It := core.iter.adapters.take.Take (core.slice.iter.Iter Std.U8)

private abbrev pull := core.iter.adapters.take.IteratorTake.next
  (core.iter.traits.iterator.IteratorSliceIter Std.U8)

private theorem decrement (q : Std.Usize) (pos : q.val ≠ 0) :
    ∃ r : Std.Usize, q - 1#usize = Result.ok r ∧ r.val + 1 = q.val := by
  change ∃ r, UScalar.sub q 1#usize = .ok r ∧ _
  have lt : ¬ q.val < (1#usize).val := Nat.not_lt.mpr (Nat.pos_of_ne_zero pos)
  rw [UScalar.sub, ite_eq_right lt]
  refine ⟨_, rfl, ?_⟩
  change (q.val - 1) % 2 ^ UScalarTy.Usize.numBits + 1 = _
  have := q.hBounds
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pull_next (s : Slice Std.U8) (k : Nat) (q : Std.Usize) (pos : q.val ≠ 0) :
    ∃ r : Std.Usize, r.val + 1 = q.val ∧
      pull ⟨⟨s, k⟩, q⟩ = .ok (s.val[k]?, ⟨⟨s, if k < s.val.length then k + 1 else k⟩, r⟩) := by
  obtain ⟨r, sub, val⟩ := decrement q pos
  refine ⟨r, val, ?_⟩
  simp only [pull, core.iter.adapters.take.IteratorTake.next, pos, ↓reduceIte, sub, Std.bind_ok,
    core.slice.iter.IteratorSliceIter.next]
  by_cases h : k < s.val.length
  · have lt : k < s.len.val := h
    simp only [h, lt, ↓reduceDIte, ↓reduceIte, Std.bind_ok, List.getElem?_eq_getElem h]
    rfl
  · have ge : ¬ k < s.len.val := h
    simp only [h, ge, ↓reduceDIte, ↓reduceIte, Std.bind_ok, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem loop_stop (n : Std.U64) (len : Std.Usize) {it next : It}
    (h : pull it = .ok (none, next)) :
    bytewise_natural_loop n len it = .ok (n, len) := by
  unfold pull at h
  simp only [bytewise_natural_loop.eq_def n len it, h, Std.bind_ok, uncurry]

private theorem loop_byte (n : Std.U64) (len : Std.Usize) {it next : It} {b : Std.U8}
    (h : pull it = .ok (some b, next)) :
    bytewise_natural_loop n len it =
      if core.num.U8.wrapping_sub b 48#u8 > 9#u8 then .ok (n, len)
      else bytewise_natural_loop (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n 10#u64)
        (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub b 48#u8)))
        (Std.Usize.wrapping_add len 1#usize) next := by
  unfold pull at h
  rw [bytewise_natural_loop.eq_def, h, Std.bind_ok]
  by_cases test : core.num.U8.wrapping_sub b 48#u8 > 9#u8 <;>
    simp only [lift, uncurry, Std.bind_ok, test, ↓reduceIte]

private theorem next_length {len : Std.Usize} (h : len.val < 20) :
    (Std.Usize.wrapping_add len 1#usize).val = len.val + 1 := by
  rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size]
  have bound := (20#usize).hBounds
  change 20 < 2 ^ UScalarTy.Usize.numBits at bound
  change (len.val + 1) % _ = _
  rw [Nat.mod_eq_of_lt (by omega)]

private def Scan (xs : List Std.U8) (v : Std.U64) (i : Std.Usize) : Prop :=
  ∃ ds rest, xs = ds ++ rest ∧ ds.length = i.val ∧ Digits ds ∧
    v.val = natOfDigitBytes ds % 2^64 ∧ (i.val < 20 → Stop rest)

private theorem loop_scan (s : Slice Std.U8) (v : Std.U64) (i : Std.Usize)
    (ds rest : List Std.U8) (n : Std.U64) (len q : Std.Usize)
    (eq : s.val = ds ++ rest) (size : ds.length = len.val)
    (good : Digits ds) (acc : n.val = natOfDigitBytes ds % 2^64)
    (quota : len.val + q.val = 20)
    (run : bytewise_natural_loop n len ⟨⟨s, ds.length⟩, q⟩ = .ok (v, i)) : Scan s.val v i := by
  induction rest generalizing ds n len q with
  | nil =>
    have endAt : s.val[ds.length]? = none := by rw [eq, List.append_nil, List.getElem?_eq_none le_rfl]
    have stop : bytewise_natural_loop n len ⟨⟨s, ds.length⟩, q⟩ = .ok (n, len) := by
      by_cases z : q.val = 0
      · apply loop_stop (next := ⟨⟨s, ds.length⟩, q⟩)
        simp only [pull, core.iter.adapters.take.IteratorTake.next, z, ↓reduceIte]
      · obtain ⟨_, _, step⟩ := pull_next s ds.length q z
        rw [endAt] at step
        exact loop_stop n len step
    rw [stop] at run
    cases Result.ok_injective run
    exact ⟨ds, [], eq, size, good, acc, by simp [Stop]⟩
  | cons b tail ih =>
    by_cases z : q.val = 0
    · have step : pull ⟨⟨s, ds.length⟩, q⟩ = .ok (none, ⟨⟨s, ds.length⟩, q⟩) := by
        simp only [pull, core.iter.adapters.take.IteratorTake.next, z, ↓reduceIte]
      rw [loop_stop n len step] at run
      cases Result.ok_injective run
      exact ⟨ds, b :: tail, eq, size, good, acc, by omega⟩
    obtain ⟨r, rv, step⟩ := pull_next s ds.length q z
    have read : s.val[ds.length]? = some b := by
      rw [eq, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    have lt : ds.length < s.val.length := by simp [eq]
    rw [read, ite_eq_left lt] at step
    rw [loop_byte n len step] at run
    split at run
    · rename_i h
      cases Result.ok_injective run
      exact ⟨ds, b :: tail, eq, size, good, acc, by simp [Stop, (nondigit_iff b).mp h]⟩
    · rename_i h
      have digit := of_not_not ((nondigit_iff b).not.mp h)
      have incr := next_length (len := len) (by omega)
      refine ih (ds ++ [b]) (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n 10#u64)
        (core.convert.num.FromU64U8.from (core.num.U8.wrapping_sub b 48#u8)))
        (Std.Usize.wrapping_add len 1#usize) r (by simpa using eq) (by simp [size, incr]) ?_ ?_ (by omega) ?_
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact good x hx
        · rwa [List.mem_singleton.mp hx]
      · rw [decimal_step _ digit, decimal_snoc, acc, ← Nat.mod_add_mod, Nat.mod_mul_mod,
          Nat.mod_add_mod]
      · simpa only [List.length_append, List.length_singleton] using run

private theorem accepted_count (s : Slice Std.U8) {v : Std.U64} {i : Std.Usize}
    (run : bytewise_natural s = .ok (some (v, i))) :
    Scan s.val v i ∧ 1 ≤ i.val ∧ i.val ≤ 19 := by
  simp only [bytewise_natural, core.slice.Slice.iter, Std.bind_ok,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default] at run
  obtain ⟨⟨a, k⟩, loop, tail⟩ := bind_eq_ok run
  simp only [uncurry, core.ops.range.RangeInclusive.new, Std.bind_ok,
    core.ops.range.RangeInclusive.contains, liftFun2,
    core.cmp.impls.PartialOrdUsize.le, decide_eq_true_eq] at tail
  split at tail
  · rename_i lo
    simp only [Std.bind_ok, core.bool.Bool.then_some, decide_eq_true_eq] at tail
    split at tail
    · rename_i hi
      cases Result.ok_injective tail
      exact ⟨loop_scan s v i [] s.val 0#u64 0#usize 20#usize rfl rfl (by simp [Digits]) rfl rfl loop, lo, hi⟩
    · cases Result.ok_injective tail
  · simp [core.bool.Bool.then_some] at tail

private theorem cold_tail {s rest : Slice Std.U8} {v n : Std.U64} {i : Std.Usize}
    (scan : bytewise_natural s = .ok (some (n, i)))
    (nz : 1 < i.val → s.val.head? ≠ some 48#u8)
    (tail : Std.bind (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i })
      (fun r => Result.ok (some (n, r))) = .ok (some (v, rest))) :
    Hit s.val v rest.val := by
  obtain ⟨r, take, ok⟩ := bind_eq_ok tail
  cases Result.ok_injective ok
  obtain ⟨⟨ds, xs, eq, len, digits, val, stop⟩, lo, hi⟩ := accepted_count s scan
  have ne : ds ≠ [] := by intro h; rw [h] at len; simp at len; omega
  have drop : rest.val = xs := by rw [drop_spec take, eq, ← len, List.drop_left]
  have first : s.val.head? = ds.head? := by
    rw [eq]
    cases ds with
    | nil => contradiction
    | cons => rfl
  have small := Nat.lt_of_lt_of_le (decimal_bound digits)
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show ds.length ≤ 19 by omega))
  rw [drop]
  exact ⟨ds, eq, ⟨ne, digits, fun h => first ▸ nz (by omega)⟩, by omega,
    val.trans (Nat.mod_eq_of_lt (by omega)), stop (by omega)⟩

theorem cold_sound {s rest : Slice Std.U8} {v : Std.U64}
    (run : natural_cold s = .ok (some (v, rest))) : Hit s.val v rest.val := by
  rw [natural_cold] at run
  obtain ⟨o, scan, tail⟩ := bind_eq_ok run
  rcases o with _ | ⟨n, i⟩
  · cases Result.ok_injective tail
  dsimp only [uncurry] at tail
  split at tail
  · obtain ⟨b, get, eq⟩ := bind_eq_ok tail
    split at eq
    · cases Result.ok_injective eq
    · rename_i ne
      refine cold_tail scan ?_ eq
      intro _ zero
      have idx : s[0#usize]? = some 48#u8 := by rw [List.head?_eq_getElem?] at zero; exact zero
      rw [Slice.index_usize, idx] at get
      exact ne (Result.ok_injective get).symm
  · rename_i small
    exact cold_tail scan (fun h => False.elim (small h)) tail

end LeapRefinement.Reader.ExactNat
