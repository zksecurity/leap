module

public import LeapRefinement.Reader.CounterCopy

/-! # The packed decimal counter invariant -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Counter

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.ExactNat

/-- The fields needed for bounding expression publication. Comparison masks do not
participate in increment or carry. -/
def Register (dc : parse.DecimalCounter) (ds : List Std.U8) : Prop :=
  Digits ds ∧ 0 < ds.length ∧ ds.length ≤ 14 ∧ dc.len.val = ds.length + 2 ∧
    dc.value.val = natOfDigitBytes ds ∧ dc.last_digit.val = dc.value.val % 10 ∧
    dc.step_lo.val + 2 ^ 64 * dc.step_hi.val = 256 ^ (ds.length - 1) ∧
    ∃ tail, bytes dc.expected_lo dc.expected_hi = ds ++ [125#u8, 10#u8] ++ tail

def Valid (dc : parse.DecimalCounter) : Prop := dc.len = 0#u8 ∨ ∃ ds, Register dc ds

variable {dc next : parse.DecimalCounter} {ds : List Std.U8}

theorem tracks_of_valid {m : parse.IndexMap} (valid : Valid dc) (key : dc.value.val = L m) :
    Tracks m dc := by
  refine ⟨key, fun large => ?_⟩
  rcases valid with cold | ⟨ds, good, _, len, _, value, _⟩
  · exact cold
  · rw [← key, value] at large
    exact False.elim (Nat.not_le.mpr ((decimal_bound good).trans_le
      (Nat.pow_le_pow_right (by decide) len)) large)

private theorem fast_update (warm : dc.len ≠ 0#u8) (small : dc.last_digit < 9#u8)
    (run : dc.bump = .ok next) :
    next = { dc with
      value := Std.Usize.wrapping_add dc.value 1#usize
      last_digit := Std.U8.wrapping_add dc.last_digit 1#u8
      expected_lo := core.num.U64.wrapping_add dc.expected_lo dc.step_lo
      expected_hi := core.num.U64.wrapping_add dc.expected_hi dc.step_hi } := by
  simp [parse.DecimalCounter.bump, small, warm, lift, Std.bind_ok] at run
  exact run.symm

private theorem fast_valid (room : dc.value.val < Usize.max) (reg : Register dc ds)
    (warm : dc.len ≠ 0#u8) (small : dc.last_digit < 9#u8) (run : dc.bump = .ok next) :
    Valid next := by
  obtain ⟨digits, pos, len, size, val, last, step, tail, eq⟩ := reg
  have succ := bump_value room run
  induction ds using List.reverseRecOn with
  | nil => simp at pos
  | append_singleton xs b _ =>
    have digit := digits b (by simp)
    unfold Digit at digit
    have low : dc.last_digit.val < 9 := small
    rw [decimal_snoc] at val
    have lt : b < 57#u8 := by change b.val < 57; omega
    have inc := nextByte_val lt
    have nextLast : next.last_digit.val = dc.last_digit.val + 1 := by
      rw [fast_update warm small run]
      exact nextByte_val (by change dc.last_digit.val < 57; omega)
    rw [List.length_append, List.length_singleton] at len size step
    rw [Nat.add_sub_cancel] at step
    rw [List.append_assoc, List.append_assoc, List.singleton_append] at eq
    refine .inr ⟨xs ++ [nextByte b], ?_, by simp, by simpa using len, ?_, ?_, ?_, ?_, tail, ?_⟩
    · intro x mem
      rcases List.mem_append.mp mem with l | r
      · exact digits x (List.mem_append_left _ l)
      · obtain rfl := List.mem_singleton.mp r
        unfold Digit
        have : b.val < 57 := lt
        omega
    · simp [fast_update warm small run, size]
    · rw [decimal_snoc]
      omega
    · omega
    · rw [fast_update warm small run, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      exact step
    · rw [fast_update warm small run]
      simpa using step_bytes inc eq step

private theorem carried (room : dc.value.val < Usize.max) (reg : Register dc ds)
    (big : ¬ dc.last_digit < 9#u8) (run : dc.bump = .ok next)
    {lo hi : Std.U64} (carry : parse.carry_ascii_pair dc.expected_lo dc.expected_hi dc.len = .ok (lo, hi))
    (nz : lo ≠ 0#u64)
    (eq : next = { dc with
      value := Std.Usize.wrapping_add dc.value 1#usize
      last_digit := 0#u8
      expected_lo := lo
      expected_hi := hi }) :
    Valid next := by
  obtain ⟨digits, pos, len, size, val, last, step, tail, view⟩ := reg
  obtain ⟨buf, i, layout, idx, loop⟩ := carry_start size pos carry
  rw [view, List.append_assoc] at layout
  obtain ⟨ds', out, good, width, inc⟩ := carry_loop digits layout idx loop nz
  have succ := bump_value room run
  have nine : ¬ dc.last_digit.val < 9 := big
  refine .inr ⟨ds', good, by omega, by omega, ?_, by omega, ?_, ?_, tail, ?_⟩
  · rw [eq, width]
    exact size
  · have zero : next.last_digit.val = 0 := by rw [eq]; rfl
    omega
  · rw [eq, width]
    exact step
  · rw [eq, List.append_assoc]
    exact out

/-- Bumping either preserves the register invariant directly or calls the extracted
encoder on the incremented value. The latter covers all nines and cold input. -/
theorem bump_cases (room : dc.value.val < Usize.max) (valid : Valid dc)
    (run : dc.bump = .ok next) :
    Valid next ∨ parse.DecimalCounter.encode (Std.Usize.wrapping_add dc.value 1#usize) = .ok next := by
  by_cases cold : dc.len = 0#u8
  · exact .inr ((bump_cold cold).symm.trans run)
  obtain ⟨ds, reg⟩ := valid.resolve_left cold
  by_cases small : dc.last_digit < 9#u8
  · exact .inl (fast_valid room reg cold small run)
  have path := run
  simp [parse.DecimalCounter.bump, cold, small, lift, Std.bind_ok] at path
  obtain ⟨⟨lo, hi⟩, carry, path⟩ := bind_eq_ok path
  by_cases zero : lo.val = 0
  · simp [zero] at path
    exact .inr path
  · simp [zero] at path
    have nz : lo ≠ 0#u64 := fun e => zero (by rw [e]; rfl)
    exact .inl (carried room reg small run carry nz path.symm)

end LeapRefinement.Reader.IndexBounds.Counter
