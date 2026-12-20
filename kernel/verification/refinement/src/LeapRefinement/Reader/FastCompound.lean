module

public import LeapRefinement.Reader.FastFrame

/-! # Compound expression publication -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds.Fast

open Aeneas Aeneas.Std Kernel Counter Leap.Refinement.Fixpoint

/-- A compound commitment exposes a matching counter and exactly one expression
push. A failed lookahead may advance the cursor while returning the original input. -/
theorem compound :
  ∀ (s : parse.Input) c dc deps step t out,
    s.fast_compound c dc deps = .ok (step, t, out) →
      match step with
      | .Committed more =>
          t.names = s.names ∧ t.levels = s.levels ∧
          (∃ v, s.exprs.push_fresh v = .ok t.exprs) ∧
          (∃ a b, dc.match_digits a = .ok (some (), b) ∨
            dc.match_with_brace_eol a = .ok (some more, b))
      | .TryOther | .Reject => t = s := by
  intro s c dc deps step t out h
  rw [parse.Input.fast_compound] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨tag, _, h⟩ := bind_eq_ok h
  rcases tag with _ | i
  · cases Result.ok_injective h; rfl
  dsimp only at h
  split at h
  -- app checks both expression references after the brace matcher.
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | _), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | _), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | _), _⟩, matched, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨(_ | _), _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨(_ | _), _, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases deps
    · obtain ⟨_, push, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, rfl, ⟨_, push⟩, _, _, .inr matched⟩
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, push, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, ⟨_, push⟩, _, _, .inr matched⟩
  -- forallE checks the binder fields before the brace matcher.
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨_, _⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | _), _⟩, matched, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases deps
    · obtain ⟨_, push, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, rfl, ⟨_, push⟩, _, _, .inr matched⟩
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, push, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, ⟨_, push⟩, _, _, .inr matched⟩
  -- lam may still choose TryOther after its digit match.
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨flag, _, h⟩ := bind_eq_ok h
    cases flag
    case false => cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, matched, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨flag, _, h⟩ := bind_eq_ok h
    cases flag
    case true => cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨flag, _, h⟩ := bind_eq_ok h
    cases flag
    case true => cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨_, _⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    rcases bind_eq_ok h with ⟨⟨(_ | ⟨⟩), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    rcases bind_eq_ok h with ⟨⟨(_ | _), _⟩, _, h⟩
    · cases Result.ok_injective h; rfl
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases deps
    · obtain ⟨_, push, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, rfl, ⟨_, push⟩, _, _, .inl matched⟩
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, push, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, ⟨_, push⟩, _, _, .inl matched⟩
  · cases Result.ok_injective h; rfl

end LeapRefinement.Reader.IndexBounds.Fast
