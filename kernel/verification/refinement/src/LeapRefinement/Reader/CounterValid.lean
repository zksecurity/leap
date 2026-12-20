module

public import LeapRefinement.Reader.CounterEncoder

/-! # Preservation of the decimal register invariant -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.ExactNat

private theorem halves (x : Std.U128) :
    (UScalar.cast .U64 x).val +
      2 ^ 64 * (UScalar.cast .U64 (UScalar.wrapping_shr_IScalar x 64#i32)).val = x.val := by
  rw [UScalar.cast_val_eq, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  have hi : (UScalar.wrapping_shr_IScalar x 64#i32).val = x.val / 2^64 := by
    change (x.bv >>> 64).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have bound : x.val / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]
    simpa only [UScalarTy.U128_numBits_eq] using x.hBounds
  rw [hi, Nat.mod_eq_of_lt bound, Nat.mod_add_div]

private theorem step_val (d : Std.Usize) (pos : 0 < d.val) (le : d.val ≤ 14) :
    (UScalar.wrapping_shl_UScalar 1#u128
      (Std.Usize.wrapping_mul 8#usize (Std.Usize.wrapping_sub d 1#usize))).val =
      256 ^ (d.val - 1) := by
  let i := Std.Usize.wrapping_mul 8#usize (Std.Usize.wrapping_sub d 1#usize)
  have lim : 128 < 2 ^ UScalarTy.Usize.numBits := (128#usize).hBounds
  have index : i.val = 8 * (d.val - 1) := by
    have low := pred_val pos
    unfold i
    rw [Std.Usize.wrapping_mul, UScalar.wrapping_mul_val_eq,
      UScalar.size, show (8#usize).val = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  change ((1#u128).bv <<< (i.val % UScalarTy.U128.numBits)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#u128).bv.toNat = 1 from rfl, UScalarTy.U128_numBits_eq,
    Nat.mod_eq_of_lt (by omega : i.val < 128),
    Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : i.val < 128)),
    index, Nat.pow_mul]

private theorem packed_length (d : Std.Usize) (le : d.val ≤ 14) :
    (UScalar.cast .U8 (Std.Usize.wrapping_add d 2#usize)).val = d.val + 2 := by
  have lim : 16 < 2 ^ UScalarTy.Usize.numBits := (16#usize).hBounds
  rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Std.Usize.wrapping_add,
    UScalar.wrapping_add_val_eq, UScalar.size, show (2#usize).val = 2 from rfl,
    Nat.mod_eq_of_lt (by omega : d.val + 2 < 2 ^ UScalarTy.Usize.numBits),
    Nat.mod_eq_of_lt (by omega)]

theorem encode_valid {n : Std.Usize} {dc : parse.DecimalCounter}
    (h : parse.DecimalCounter.encode n = .ok dc) : Valid dc := by
  rw [parse.DecimalCounter.encode] at h
  obtain ⟨⟨a,p⟩,hp,h⟩ := bind_eq_ok h
  obtain ⟨ds, writtenEq, good, pos, len, num⟩ := written hp
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, rem, h⟩ := bind_eq_ok h
  split at h
  · rename_i small
    let d := Std.Usize.wrapping_sub 20#usize p
    have le : d.val ≤ 14 := small
    have size : ds.length ≤ 14 := len ▸ le
    obtain ⟨⟨s,back⟩, cut, h⟩ := bind_eq_ok h
    obtain ⟨src, range, h⟩ := bind_eq_ok h
    obtain ⟨s', cp, h⟩ := bind_eq_ok h
    obtain ⟨_, u, h⟩ := bind_eq_ok h
    obtain ⟨_, v, h⟩ := bind_eq_ok h
    obtain ⟨_, l1, h⟩ := bind_eq_ok h
    obtain ⟨_, l2, h⟩ := bind_eq_ok h
    obtain ⟨_, l3, h⟩ := bind_eq_ok h
    obtain ⟨_, r1, h⟩ := bind_eq_ok h
    obtain ⟨_, r2, h⟩ := bind_eq_ok h
    obtain ⟨_, r3, h⟩ := bind_eq_ok h
    have srcEq := (written_slice range).trans writtenEq
    have layout := copy_prefix cut cp (by rw [srcEq, ← len]) (le.trans (by decide))
    rw [srcEq] at layout
    obtain ⟨tail, suffix⟩ := suffix_written layout len size u v
    have pair := read_pair l1 l2 l3 r1 r2 r3
    cases Result.ok_injective h
    refine .inr ⟨ds, good, pos, size, ?_, num.symm, rem_digit rem, ?_, tail, pair.trans suffix⟩
    · exact (packed_length d le).trans (congrArg (· + 2) len)
    · exact (halves _).trans ((step_val d (by unfold d; rw [len]; exact pos) le).trans (by unfold d; rw [len]))
  · cases Result.ok_injective h
    exact .inl rfl

/-- The arithmetic invariant for fast expression publication at a line boundary. -/
def Counts (m : parse.IndexMap) (dc : parse.DecimalCounter) : Prop :=
  Valid dc ∧ dc.value.val = L m

variable {m m' : parse.IndexMap} {dc dc' : parse.DecimalCounter}

theorem init_counts (b : Bounded m) {n : Std.Usize} (len : m.len = .ok n)
    (h : parse.DecimalCounter.new n = .ok dc) : Counts m dc :=
  ⟨encode_valid h, (new_tracks b len h).1⟩

theorem Counts.tracks (counts : Counts m dc) : Tracks m dc :=
  tracks_of_valid counts.1 counts.2

theorem bump_valid (room : dc.value.val < Usize.max) (valid : Valid dc)
    (run : dc.bump = .ok dc') : Valid dc' :=
  (bump_cases room valid run).elim id encode_valid

/-- A returning increment preserves the representation across an expression append. -/
theorem counts_succ (counts : Counts m dc) (room : L m < Usize.max)
    (size : L m' = L m + 1) (run : dc.bump = .ok dc') : Counts m' dc' := by
  have space := counts.2.trans_lt room
  exact ⟨bump_valid space counts.1 run, by rw [bump_value space run, counts.2, size]⟩

/-- Either compound matcher supplies room. The dense dispatch guard supplies the
strict sparse separation needed for the unguarded push. -/
theorem compound_push (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (counts : Counts m dc) (dense : m.sparse.contents.entries = [])
    {c c' : ingest.Exact} (hit : dc.match_digits c = .ok (some (), c') ∨
      ∃ more, dc.match_with_brace_eol c = .ok (some more, c'))
    {v : Std.U32} (push : m.push_fresh v = .ok m') (run : dc.bump = .ok dc') :
    L m < Usize.max ∧ Bounded m' ∧ Counts m' dc' ∧ L m' = L m + 1 ∧
      m'.sparse.contents.entries = [] ∧ m'.undo = m.undo := by
  have room := match_room w64 b counts.tracks hit
  obtain ⟨post, size, sp, undo⟩ := push_value w64 b room (clear_of_empty dense) push
  exact ⟨room, post, counts_succ counts room size run, size, by rw [sp, dense], undo⟩

end LeapRefinement.Reader.IndexBounds.Counter
