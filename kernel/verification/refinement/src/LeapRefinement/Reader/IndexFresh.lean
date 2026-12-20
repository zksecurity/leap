module

public import LeapRefinement.Reader.IndexLookup
public import LeapRefinement.Reader.ExactNatural

/-! # Room for exact decimal identifiers -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

theorem fresh_natural (w64 : System.Platform.numBits = 64) {m : parse.IndexMap} (b : Bounded m)
    {c c' : ingest.Exact} {n : Std.U64} (read : c.natural = .ok (some n, c'))
    (hit : m.fresh n = .ok (some ())) : L m < Usize.max ∧ ClearNext m := by
  obtain ⟨nil, key, _⟩ := fresh_absent w64 b hit
  obtain ⟨ds, _, canon, _, len, value, _, _⟩ := exact_natural_spec read
  have lim := (ExactNat.decimal_bound (xs := ds) canon.2.1).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 10) len)
  refine ⟨?_, clear_of_empty nil⟩
  rw [← key, value, show Usize.max = 2 ^ 64 - 1 by simp [Usize.max, Usize.numBits, w64]]
  exact lim.trans (by decide)

end LeapRefinement.Reader.IndexBounds
