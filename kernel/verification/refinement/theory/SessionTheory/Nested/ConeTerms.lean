module

public import SessionTheory.Nested.Cone

/-!
# Closure under copying and parameter specialization
-/

@[expose] public section

namespace Leap.SessionTheory.Nested
open Leap.EndStatement (RawUniv)

variable {Hd : Type} {D : Hd → Prop} {e out : DExpr Hd}

namespace InCone

theorem spine (h : InCone D e) :
    InCone D e.spine.1 ∧ ∀ x ∈ e.spine.2, InCone D x := by
  induction e <;> simp only [DExpr.spine, List.not_mem_nil, false_implies, implies_true,
    and_true] <;> try exact h
  case app ih _ =>
    refine ⟨(ih h.1).1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with ht | ht
    · exact (ih h.1).2 x ht
    · obtain rfl := List.mem_singleton.mp ht; exact h.2

theorem peel {k : Nat} (h : InCone D e) (hp : e.peelPis k = some out) :
    InCone D out := by
  induction k generalizing e with
  | zero => simp [DExpr.peelPis] at hp; subst e; exact h
  | succ k ih =>
    cases e <;> simp only [DExpr.peelPis, reduceCtorEq] at hp
    exact ih h.2 hp

theorem lift (h : InCone D e) (n k : Nat) : InCone D (e.lift n k) := by
  induction e generalizing k <;> simp only [DExpr.lift, InCone] at *
  case const => exact h
  case app ih ih' | lam ih ih' | pi ih ih' => exact ⟨ih h.1 _, ih' h.2 _⟩
  case letE ih ih' ih'' => exact ⟨ih h.1 _, ih' h.2.1 _, ih'' h.2.2 _⟩
  case proj ih => exact ⟨h.1, ih h.2 _⟩

theorem inst {ds : List (DExpr Hd)} (h : InCone D e)
    (hd : ∀ t ∈ ds, InCone D t) (k : Nat) : InCone D (e.instTerms ds k) := by
  induction e generalizing k <;> simp only [DExpr.instTerms, InCone] at *
  case bound =>
    split
    · trivial
    split
    · exact (hd _ (List.getElem_mem _)).lift _ _
    · trivial
  case const => exact h
  case app ih ih' | lam ih ih' | pi ih ih' => exact ⟨ih h.1 _, ih' h.2 _⟩
  case letE ih ih' ih'' => exact ⟨ih h.1 _, ih' h.2.1 _, ih'' h.2.2 _⟩
  case proj ih => exact ⟨h.1, ih h.2 _⟩

theorem abstractParam {np cb k : Nat} (h : InCone D e)
    (ha : e.abstractParam np cb k = some out) : InCone D out := by
  induction e generalizing k out <;>
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at ha
  case bound => split_ifs at ha <;> cases ha <;> trivial
  case app ih ih' | pi ih ih' | lam ih ih' =>
    obtain ⟨_, hx, _, hy, rfl⟩ := ha
    exact ⟨ih h.1 hx, ih' h.2 hy⟩
  case letE ih ih' ih'' =>
    obtain ⟨_, hx, _, hy, _, hz, rfl⟩ := ha
    exact ⟨ih h.1 hx, ih' h.2.1 hy, ih'' h.2.2 hz⟩
  case proj ih =>
    obtain ⟨_, hx, rfl⟩ := ha
    exact ⟨h.1, ih h.2 hx⟩
  all_goals subst out; exact h

theorem copy {ps : List Lean.Name} {ls : List RawUniv} (h : InCone D e)
    (hc : e.copyLevels ps ls = some out) : InCone D out := by
  induction e generalizing out <;>
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.map_eq_some_iff] at hc
  case sort | const => obtain ⟨_, _, rfl⟩ := hc; exact h
  case app ih ih' | pi ih ih' | lam ih ih' =>
    obtain ⟨_, hx, _, hy, rfl⟩ := hc
    exact ⟨ih h.1 hx, ih' h.2 hy⟩
  case letE ih ih' ih'' =>
    obtain ⟨_, hx, _, hy, _, hz, rfl⟩ := hc
    exact ⟨ih h.1 hx, ih' h.2.1 hy, ih'' h.2.2 hz⟩
  case proj ih =>
    obtain ⟨_, hx, rfl⟩ := hc
    exact ⟨h.1, ih h.2 hx⟩
  all_goals subst out; exact h

end InCone
end Leap.SessionTheory.Nested
