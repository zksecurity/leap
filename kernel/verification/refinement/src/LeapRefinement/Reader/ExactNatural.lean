module

public import LeapRefinement.Reader.NaturalFast
public import LeapRefinement.Reader.NaturalCold

/-! # Soundness of the extracted exact natural reader -/

@[expose] public section

namespace LeapRefinement.Reader.ExactNat

open Aeneas Aeneas.Std Kernel.ingest Leap.Refinement.Fixpoint

private theorem window {s bytes : Slice Std.U8}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      s { «end» := 9#usize } = .ok (some bytes)) : bytes.val = s.val.take 9 := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨9#usize⟩ s = _ at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.get at h
  split at h
  · cases Option.some.inj (Result.ok_injective h)
    rw [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]
    rfl
  · cases Result.ok_injective h

private theorem octet {bytes s : Slice Std.U8} {a : Std.Array Std.U8 8#usize}
    {r : core.result.Result (Std.Array Std.U8 8#usize) core.array.TryFromSliceError}
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      bytes { «end» := 8#usize } = .ok s)
    (copy : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = .ok r)
    (unwrap : core.result.Result.unwrap core.fmt.DebugTryFromSliceError r = .ok a) :
    a.val = bytes.val.take 8 := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨8#usize⟩ bytes = _ at cut
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at cut
  split at cut
  · cases Result.ok_injective cut
    unfold core.array.TryFromArrayCopySlice.try_from at copy
    split at copy
    · cases Result.ok_injective copy
      simp only [core.result.Result.unwrap] at unwrap
      cases Result.ok_injective unwrap
      rw [Array.from_val, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]
      rfl
    · cases Result.ok_injective copy
      simp [core.result.Result.unwrap] at unwrap
  · simp at cut

private theorem at_run {s bytes : Slice Std.U8} {r : Std.Usize} {b : Std.U8}
    (eq : bytes.val = s.val.take 9) (idx : Slice.index_usize bytes r = .ok b) :
    s.val[r.val]? = some b := by
  rw [Slice.index_usize, Slice.getElem?_Usize_eq, eq, List.getElem?_take] at idx
  split at idx
  · simp at idx
  · rename_i atByte
    cases Result.ok_injective idx
    split at atByte
    · exact atByte
    · contradiction

private def Normal (c : Exact) : Option Std.U64 × Exact → Prop
  | (none, c') => c' = c
  | (some n, c') => Hit c.rest.val n c'.rest.val

private theorem sound {c : Exact} {out : Option Std.U64 × Exact}
    (h : Exact.natural c = .ok out) : Normal c out := by
  rw [Exact.natural] at h
  obtain ⟨o, first, h⟩ := bind_eq_ok h
  obtain ⟨s, path, finish⟩ := bind_eq_ok h
  suffices valid : (match s with
    | .inl _ => True
    | .inr p => Normal c p) by
    cases s with
    | inr p =>
      cases Result.ok_injective finish
      exact valid
    | inl =>
      obtain ⟨o', cold, last⟩ := bind_eq_ok finish
      rcases o' with _ | ⟨n, rest⟩
      · cases Result.ok_injective last
        exact rfl
      · cases Result.ok_injective last
        exact cold_sound cold
  cases o with
  | none =>
    cases Result.ok_injective path
    trivial
  | some bytes =>
    obtain ⟨part, cut, path⟩ := bind_eq_ok path
    obtain ⟨r, copy, path⟩ := bind_eq_ok path
    obtain ⟨a, unwrap, path⟩ := bind_eq_ok path
    have eq := window first
    have arr := octet cut copy unwrap
    rw [eq, List.take_take, Nat.min_eq_left (by decide : 8 ≤ 9)] at arr
    simp only [lift, Std.bind_ok] at path
    obtain ⟨k, run, path⟩ := bind_eq_ok path
    split at path
    · cases Result.ok_injective path
      exact rfl
    · rename_i nz
      obtain ⟨test, check, path⟩ := bind_eq_ok path
      cases test with
      | inr p =>
        cases Result.ok_injective path
        split at check
        · split at check
          · cases Result.ok_injective check
            exact rfl
          · cases Result.ok_injective check
        · cases Result.ok_injective check
      | inl u =>
        have p := packed arr run nz (by
          intro many zero
          rw [ite_eq_left many, ite_eq_left zero] at check
          cases Result.ok_injective check)
        obtain ⟨b, idx, path⟩ := bind_eq_ok path
        have atRun := at_run eq idx
        split at path
        · rename_i bad
          obtain ⟨n, value, path⟩ := bind_eq_ok path
          obtain ⟨rest, drop, last⟩ := bind_eq_ok path
          cases Result.ok_injective last
          dsimp only [Normal]
          rw [drop_spec drop]
          exact p.short atRun ((nondigit_iff b).mp bad) value
        · rename_i good
          obtain ⟨o', get, path⟩ := bind_eq_ok path
          cases o' with
          | none =>
            cases Result.ok_injective path
            trivial
          | some b9 =>
            dsimp only at path
            split at path
            · rename_i bad
              obtain ⟨v, value, path⟩ := bind_eq_ok path
              obtain ⟨rest, drop, last⟩ := bind_eq_ok path
              cases Result.ok_injective last
              have atNine : c.rest.val[9]? = some b9 := Result.ok_injective get
              have d := not_not.mp ((nondigit_iff b).not.mp good)
              dsimp only [Normal]
              rw [drop_spec drop]
              exact p.nine atRun d atNine ((nondigit_iff b9).mp bad) value
            · cases Result.ok_injective path
              trivial

end LeapRefinement.Reader.ExactNat

namespace LeapRefinement.Reader

open Aeneas Aeneas.Std Kernel.ingest

/-- A hit consumes the maximal canonical digit run. The next byte is left to the caller. -/
theorem exact_natural_spec {c c' : Exact} {n : Std.U64}
    (hit : Exact.natural c = .ok (some n, c')) :
    ∃ ds, c.rest.val = ds ++ c'.rest.val ∧ CanonicalNatDigits ds ∧
      1 ≤ ds.length ∧ ds.length ≤ 19 ∧ n.val = natOfDigitBytes ds ∧ 10#u8 ∉ ds ∧
      ∀ b, c'.rest.val.head? = some b → ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by
  have h : ExactNat.Hit c.rest.val n c'.rest.val := ExactNat.sound hit
  obtain ⟨ds, eq, canon, le, val, stop⟩ := h
  exact ⟨ds, eq, canon, List.length_pos_iff.mpr canon.1, le, val,
    fun mem => (by decide : ¬ 48 ≤ (10#u8).val) (canon.2.1 _ mem).1, stop⟩

/-- Every normal rejection leaves the original cursor intact. -/
theorem exact_natural_miss {c c' : Exact}
    (miss : Exact.natural c = .ok (none, c')) : c' = c :=
  ExactNat.sound miss

end LeapRefinement.Reader
