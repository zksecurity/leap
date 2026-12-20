module

public import LeapRefinement.Reader.FastRecord

/-! # The trace of a returning fast loop -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

/-- The trace follows actual replies. The counter at the last boundary is hidden by the loop. -/
inductive Trace (dense deps hints : Bool) :
    parse.Input → String → Std.U64 → parse.DecimalCounter → Bytes →
    parse.Input → String → Std.U64 → Bytes → Bool → Prop where
  | miss {s buf n dc bytes} :
      Boundary s dense dc →
      s.fast_record bytes dc dense deps hints buf = .ok (none, s, dc, buf) →
      Trace dense deps hints s buf n dc bytes s buf n bytes false
  | last {s buf n dc bytes t buf' dc' next} :
      Boundary s dense dc →
      s.fast_record bytes dc dense deps hints buf = .ok (some (next, false), t, dc', buf') →
      RecordPost s dense dc buf (some (next, false)) t dc' buf' →
      Trace dense deps hints s buf n dc bytes t buf' (core.num.U64.wrapping_add n 1#u64) next true
  | more {s buf n dc bytes u tmp dc' next t buf' k rest done} :
      Boundary s dense dc →
      s.fast_record bytes dc dense deps hints buf = .ok (some (next, true), u, dc', tmp) →
      RecordPost s dense dc buf (some (next, true)) u dc' tmp →
      Trace dense deps hints u tmp (core.num.U64.wrapping_add n 1#u64) dc' next t buf' k rest done →
      Trace dense deps hints s buf n dc bytes t buf' k rest done

private theorem Stable.trans {a b c : parse.IndexMap} (x : Stable a b) (y : Stable b c) :
    Stable a c := ⟨x.1.trans y.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩

private theorem Frame.trans {s t u : parse.Input} (x : Frame s t) (y : Frame t u) : Frame s u :=
  ⟨x.1.trans y.1, x.2.1.trans y.2.1, x.2.2.trans y.2.2⟩

/-- A normal return records the fast prefix and either the terminal hit or
the pending slice on the next miss. The line count uses wrapping addition. -/
theorem loop :
  System.Platform.numBits = 64 →
  ∀ (s : parse.Input) start hints buf n dense deps dc bytes t buf' k rest done,
    Boundary s dense dc →
    s.fast_lines_block_loop start hints buf n dense deps dc bytes = .ok (t, buf', k, rest, done) →
    Trace dense deps hints s buf n dc bytes t buf' k rest done ∧ Live t ∧ Frame s t := by
  intro w
  partial_induct Kernel.parse.Input.fast_lines_block_loop
  intro _ ih s start hints buf n dense deps dc bytes t buf' k rest done b h
  obtain ⟨⟨o, u, dc', tmp⟩, run, h⟩ := bind_eq_ok h
  have post := record w _ _ _ _ _ _ _ _ _ _ _ b run
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ := post.2.2
    cases Result.ok_injective hr
    cases Result.ok_injective h
    exact ⟨.miss b run, b.1, Frame.refl _⟩
  | some p =>
    obtain ⟨next, more⟩ := p
    obtain ⟨_, add, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective add
    cases more
    · cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨.last b run post, post.1.1, post.2.1⟩
    · cases Result.ok_injective hr
      obtain ⟨tail, live, frame⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ post.1 h
      exact ⟨.more b run post tail, live, post.2.1.trans frame⟩

end LeapRefinement.Reader.IndexBounds.Fast
