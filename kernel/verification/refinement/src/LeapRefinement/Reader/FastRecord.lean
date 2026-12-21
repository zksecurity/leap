module

public import LeapRefinement.Reader.FastCompound
public import LeapRefinement.Reader.FastOther
public import LeapRefinement.Reader.FastPublish

/-! # The counter at a fast record boundary -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

/-- Each attempt preserves all index bounds, sparse and undo fields and
the correspondence between the decimal register and the expression length.
`TryOther` restarts on the original bytes. `Reject` returns a miss. -/
theorem record :
  System.Platform.numBits = 64 →
  ∀ (s : parse.Input) bytes dc dense deps hints buf o t dc' buf',
    Boundary s dense dc → s.fast_record bytes dc dense deps hints buf = .ok (o, t, dc', buf') →
    RecordPost s dense dc buf o t dc' buf' := by
  intro w s bytes dc dense deps hints buf o t dc' buf' b h
  rw [parse.Input.fast_record] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  rcases r with u | final
  · have same : u = s := by
      cases dense
      · cases Result.ok_injective hr; rfl
      obtain ⟨c, _, hr⟩ := bind_eq_ok hr
      obtain ⟨⟨step, seen, out⟩, run, hr⟩ := bind_eq_ok hr
      have spec := compound _ _ _ _ _ _ _ run
      cases step with
      | TryOther => cases Result.ok_injective hr; exact spec
      | Reject => cases Result.ok_injective hr
      | Committed more =>
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
    subst u
    obtain ⟨prev, before, h⟩ := bind_eq_ok h
    obtain ⟨⟨reply, state, tmp⟩, run, h⟩ := bind_eq_ok h
    have spec := other _ _ _ _ _ _ _ run
    cases reply with
    | none =>
      cases Result.ok_injective h
      obtain ⟨rfl, rfl⟩ := spec
      exact miss b
    | some p =>
      have pub := via_other w b.1 spec
      obtain ⟨curr, len, h⟩ := bind_eq_ok h
      have old := len_value b.1.2.2 before
      have new := len_value (after_one w b.1 pub).1.2.2 len
      split at h
      · rename_i ne
        obtain ⟨_, bump, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        apply incremented w b pub _ bump
        intro eq
        have same := UScalar.eq_of_val_eq (new.trans (eq.trans old.symm))
        simp [same] at ne
      · rename_i eq
        cases Result.ok_injective h
        have same : curr.val = prev.val := by simpa using eq
        exact unchanged w b pub (new.symm.trans (same.trans old))
  · cases Result.ok_injective h
    cases dense
    · cases Result.ok_injective hr
    obtain ⟨c, _, hr⟩ := bind_eq_ok hr
    obtain ⟨⟨step, seen, out⟩, run, hr⟩ := bind_eq_ok hr
    have spec := compound _ _ _ _ _ _ _ run
    cases step with
    | TryOther => cases Result.ok_injective hr
    | Reject =>
      cases Result.ok_injective hr
      have eq : t = s := spec
      subst t
      exact miss b
    | Committed more =>
      obtain ⟨_, bump, hr⟩ := bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
      obtain ⟨ns, lv, pushed, hit⟩ := spec
      have pub := via_compound w b (t := t) pushed hit
      have diff : L t.exprs ≠ L s.exprs := by rw [pub.2.2.2.2]; omega
      exact incremented w b (.inl ⟨pub, ns, lv⟩) diff bump

end LeapRefinement.Reader.IndexBounds.Fast
