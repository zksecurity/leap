module

public import LeapRefinement.Reader.IndexPush

/-! # Decimal widths and saturation in the fast expression counter -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

private abbrev Buffer := Std.Array Std.U8 20#usize

theorem pred_val {i : Std.Usize} (pos : 0 < i.val) :
    (Std.Usize.wrapping_sub i 1#usize).val + 1 = i.val := by
  have bound : i.val < UScalar.size .Usize := by rw [UScalar.size]; exact i.hBounds
  rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq]
  change (i.val + (UScalar.size .Usize - 1)) % UScalar.size .Usize + 1 = _
  rw [show i.val + (UScalar.size .Usize - 1) = i.val - 1 + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem returns {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = .ok x := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem fits20 (n : Std.Usize) : n.val < 10 ^ (20#usize).val := by
  have ub : UScalarTy.Usize.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with hw | hw <;> simp [UScalarTy.numBits, hw]
  exact n.hBounds.trans_le ((Nat.pow_le_pow_right (by decide) ub).trans (by decide))

private theorem width (n : Std.Usize) (buf : Buffer) (v p : Std.Usize)
    (room : p.val ≤ 20) (fits : v.val < 10 ^ p.val) :
    ∃ out q, parse.DecimalCounter.encode_loop n buf v p = .ok (out, q) ∧
      q.val ≤ p.val ∧ v.val < 10 ^ (p.val - q.val) := by
  generalize hs : p.val = k
  induction k generalizing buf v p with
  | zero =>
    have stop : ¬ v > 0#usize := by
      change ¬ v.val > 0
      rw [hs, pow_zero] at fits
      omega
    refine ⟨buf, p, ?_, hs.le, ?_⟩
    · rw [parse.DecimalCounter.encode_loop.eq_def, ite_eq_right stop]
    · simpa only [hs, Nat.sub_self] using fits
  | succ k ih =>
    rw [parse.DecimalCounter.encode_loop.eq_def]
    split
    · rename_i gt
      let j := Std.Usize.wrapping_sub p 1#usize
      have step : j.val + 1 = p.val := pred_val (by omega)
      obtain ⟨i, hi⟩ := returns (UScalar.rem_spec v (y := 10#usize) (by decide))
      let b := Std.U8.wrapping_add 48#u8 (UScalar.cast .U8 i)
      have bound : j.val < buf.length := by
        have len : buf.val.length = 20 := buf.property
        change j.val < buf.val.length
        omega
      obtain ⟨a, ha⟩ := returns (Std.Array.update_spec buf j b bound)
      obtain ⟨x, hx, val⟩ := UScalar.div_spec v (y := 10#usize) (by decide)
      change x.val = v.val / 10 at val
      have small : x.val < 10 ^ j.val := by
        rw [val, Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ, step]
        exact fits
      obtain ⟨out, q, run, le, lo⟩ := ih a x j (by omega) small (by omega)
      refine ⟨out, q, ?_, by omega, ?_⟩
      · unfold b j at ha
        unfold j at run
        simp only [lift, Std.bind_ok, hi, hx, ha, run]
      · rw [show k + 1 - q.val = k - q.val + 1 by omega, pow_succ,
          ← Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← val]
        exact lo
    · rename_i ge
      have vz : v.val = 0 := Nat.eq_zero_of_not_pos ge
      exact ⟨buf, p, rfl, hs.le, by simp [vz]⟩

private theorem digits_bound {n p : Std.Usize} {a : Buffer}
    (h : (if n = 0#usize then do
            let a ← Std.Array.update (Std.Array.repeat 20#usize 0#u8) 19#usize 48#u8
            Result.ok (a, 19#usize)
          else parse.DecimalCounter.encode_loop n (Std.Array.repeat 20#usize 0#u8) n 20#usize) =
            .ok (a, p)) :
    n.val < 10 ^ (Std.Usize.wrapping_sub 20#usize p).val := by
  split at h
  · rename_i e
    rw [e]
    exact Nat.pow_pos (by decide)
  · obtain ⟨_, _, run, le, lo⟩ :=
      width n (Std.Array.repeat 20#usize 0#u8) n 20#usize (by decide) (fits20 n)
    cases Result.ok_injective (h.symm.trans run)
    have lim : (20#usize).val < UScalar.size .Usize := by
      rw [UScalar.size]
      exact (20#usize).hBounds
    rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq,
      show (20#usize).val + (UScalar.size .Usize - p.val) =
        (20#usize).val - p.val + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact lo

/-- A nonzero packed length requires at most fourteen decimal digits. -/
theorem encode_value {n : Std.Usize} {dc : parse.DecimalCounter}
    (h : parse.DecimalCounter.encode n = .ok dc) :
    dc.value = n ∧ (10 ^ 14 ≤ n.val → dc.len = 0#u8) := by
  rw [parse.DecimalCounter.encode] at h
  obtain ⟨⟨a,p⟩,hp,h⟩ := bind_eq_ok h
  have fits := digits_bound hp
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · rename_i small
    have limit : n.val < 10 ^ 14 :=
      fits.trans_le (Nat.pow_le_pow_right (by decide) small)
    iterate 11 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, fun large => False.elim (Nat.not_le.mpr limit large)⟩
  · cases Result.ok_injective h
    exact ⟨rfl, fun _ => rfl⟩

/-- Fifteen or more digits always give a returning cold counter, without any
precondition on the array conversions in the packed arm. -/
theorem wide_encode {n : Std.Usize} (large : 10 ^ 14 ≤ n.val) :
    ∃ dc, parse.DecimalCounter.encode n = .ok dc ∧ dc.value = n ∧ dc.len = 0#u8 := by
  have ne : n ≠ 0#usize := by
    intro eq
    rw [eq] at large
    exact (by decide : ¬ 10 ^ 14 ≤ (0#usize).val) large
  obtain ⟨out, p, run, _, _⟩ :=
    width n (Std.Array.repeat 20#usize 0#u8) n 20#usize (by decide) (fits20 n)
  have fits := digits_bound (n := n) (p := p) (a := out) (by rw [ite_eq_right ne, run])
  have skip : ¬ Std.Usize.wrapping_sub 20#usize p ≤ 14#usize := by
    intro small
    exact (Nat.not_le.mpr (fits.trans_le (Nat.pow_le_pow_right (by decide) small))) large
  obtain ⟨i, hi⟩ := returns (UScalar.rem_spec n (y := 10#usize) (by decide))
  rw [parse.DecimalCounter.encode]
  simp only [ne, ↓reduceIte, run, Std.bind_ok, hi, lift, uncurry, skip]
  exact ⟨_, rfl, rfl, rfl⟩

variable {m : parse.IndexMap} {dc dc' : parse.DecimalCounter}

/-- Cold counters always re-encode their successor, even when the last digit is below nine. -/
theorem bump_cold (cold : dc.len = 0#u8) :
    dc.bump = parse.DecimalCounter.encode (Std.Usize.wrapping_add dc.value 1#usize) := by
  by_cases small : dc.last_digit < 9#u8 <;>
    simp [parse.DecimalCounter.bump, cold, small, lift, Std.bind_ok]

/-- Every returning bump updates the same machine value, including both carry branches. -/
private theorem bump_machine (h : dc.bump = .ok dc') :
    dc'.value = Std.Usize.wrapping_add dc.value 1#usize := by
  by_cases cold : dc.len = 0#u8
  · rw [bump_cold cold] at h
    exact (encode_value h).1
  by_cases small : dc.last_digit < 9#u8
  · simp [parse.DecimalCounter.bump, cold, small, lift, Std.bind_ok] at h
    cases h
    rfl
  · simp [parse.DecimalCounter.bump, cold, small, lift, Std.bind_ok] at h
    obtain ⟨⟨lo, hi⟩, _, h⟩ := bind_eq_ok h
    by_cases zero : lo.val = 0
    · simp [zero] at h
      exact (encode_value h).1
    · simp [zero] at h
      cases h
      rfl

theorem bump_value (room : dc.value.val < Usize.max) (h : dc.bump = .ok dc') :
    dc'.value.val = dc.value.val + 1 := by
  rw [bump_machine h, succ_val room]

/-- A counter represents the current dense length. At fifteen digits and above the packed
comparison must be disabled. -/
def Tracks (m : parse.IndexMap) (dc : parse.DecimalCounter) : Prop :=
  dc.value.val = L m ∧ (10 ^ 14 ≤ L m → dc.len = 0#u8)

theorem new_tracks (b : Bounded m) {n : Std.Usize} (len : m.len = .ok n)
    (h : parse.DecimalCounter.new n = .ok dc) : Tracks m dc := by
  obtain ⟨val, cold⟩ := encode_value h
  rw [Tracks, val, ← len_value b len]
  exact ⟨rfl, cold⟩

private theorem decline (s : Slice Std.U8) :
    parse.match_digits_cold core.num.Usize.MAX s = .ok none := by
  rw [parse.match_digits_cold, ite_eq_left rfl]

/-- Both matching forms reject saturation without advancing the cursor, regardless of
the remaining bytes and the packed comparison words. -/
theorem saturated (w64 : System.Platform.numBits = 64) (t : Tracks m dc)
    (top : L m = Usize.max) (c : ingest.Exact) :
    dc.match_digits c = .ok (none, c) ∧ dc.match_with_brace_eol c = .ok (none, c) := by
  have cold := t.2 (by rw [top]; simp [Usize.max, Usize.numBits, w64])
  have val : dc.value = core.num.Usize.MAX := UScalar.eq_of_val_eq (t.1.trans top)
  constructor
  · simp [parse.DecimalCounter.match_digits, ingest.Exact.remaining, cold, val, decline, Std.bind_ok]
  · simp [parse.DecimalCounter.match_with_brace_eol, ingest.Exact.remaining, cold, val,
      parse.match_with_brace_eol_cold, decline, Std.bind_ok]

/-- Either matcher justifies headroom before the corresponding compound publishes. -/
theorem match_room (w64 : System.Platform.numBits = 64) (b : Bounded m) (t : Tracks m dc)
    {c c' : ingest.Exact}
    (hit : dc.match_digits c = .ok (some (), c') ∨
      ∃ more, dc.match_with_brace_eol c = .ok (some more, c')) :
    L m < Usize.max := by
  apply Nat.lt_of_le_of_ne b.2.1
  intro top
  obtain ⟨digits, brace⟩ := saturated w64 t top c
  rcases hit with h | ⟨_, h⟩
  · rw [digits] at h
    cases Result.ok_injective h
  · rw [brace] at h
    cases Result.ok_injective h

/-- A cold bump at or above the threshold stays cold. This includes the final
successful increment from MAX minus one to MAX. -/
theorem bump_wide (t : Tracks m dc) (wide : 10 ^ 14 ≤ L m) (room : L m < Usize.max) :
    ∃ next, dc.bump = .ok next ∧ next.value.val = L m + 1 ∧ next.len = 0#u8 := by
  have space : dc.value.val < Usize.max := t.1.trans_lt room
  have step : (Std.Usize.wrapping_add dc.value 1#usize).val = L m + 1 := by
    rw [succ_val space, t.1]
  obtain ⟨next, run, value, cold⟩ :=
    wide_encode (n := Std.Usize.wrapping_add dc.value 1#usize) (by omega)
  rw [bump_cold (t.2 wide)]
  exact ⟨next, run, by rw [value, step], cold⟩

end LeapRefinement.Reader.IndexBounds.Counter
