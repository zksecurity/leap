import Layered.Check.StageTrack
import Layered.Check.InstallFrame

/-!
# A clean context cache across `validate_all`

`inductive::validate_all` walks each revisited name's dependencies, keeping the input's core, captures the context
and validates the row, which writes only the terms. Every tracking predicate follows it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- A step that keeps the input's core keeps a tracking predicate. -/
theorem TrackPred.core {P : parse.Input → Prop} (hP : TrackPred P) {a b : parse.Input} (T : P a)
    (hc : InputInstallCoreEq b a) : P b := by
  exact hP.congr T hc.2.1 hc.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.1

/-- The rule loop of `validate_all` walks each rule's dependencies, keeping the input's core. -/
theorem validate_rules_trackP {rules : limits.Rules} {P : parse.Input → Prop} (hP : TrackPred P) {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules1 : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input rules n0 iter1 n1 decl i i1 i2 i3 rules1 b i4 i5 v i6 b1 b2 o =
        Result.ok res → P input → P (match res with | .inl x => x | .inr p => p.2) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h T
  obtain ⟨⟨o1, iter2⟩, -, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    exact T
  | some rule =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcd, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have T1 := hP.core T (check_dependencies_install_core hcd)
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      exact T1
    | Ok u => exact ih iter2 input1 res h2 T1

/-- `inductive::validate_all`'s loop (`inductive.rs:981-1000`) keeps every tracking predicate. -/
theorem validate_all_loop_trackP {rules : limits.Rules} {P : parse.Input → Prop} (hP : TrackPred P) :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp rules = Result.ok res → P inp → P res.2 := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h T
  obtain ⟨⟨o, it1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact T
  | some nm =>
    obtain ⟨m, -, h⟩ := bind_eq_ok h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      simp only at h
      obtain ⟨e1, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact T
    | Ok val =>
      simp only at h
      obtain ⟨declaration1, -, h⟩ := bind_eq_ok h
      obtain ⟨d, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, input1⟩, hcd, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have T1 := hP.core T (check_dependencies_install_core hcd)
      cases r1 with
      | Err _ =>
        simp only at h
        cases Result.ok_injective h
        exact T1
      | Ok _ =>
        simp only at h
        obtain ⟨d1, -, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        rcases s with ⟨input2, iter2⟩ | q
        · have T2 : P input2 := by
            generalize d1.kind = k at hs
            cases k with
            | Recursor i i1 i2 i3 rules b i4 =>
              obtain ⟨iter3, -, hs⟩ := bind_eq_ok hs
              obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
              have T3 := validate_rules_trackP hP _ _ _ hs1 T1
              rcases s1 with i5 | q'
              · cases Result.ok_injective hs
                exact T3
              · cases Result.ok_injective hs
            | _ =>
              simp only at hs
              cases Result.ok_injective hs
              exact T1
          simp only at h
          obtain ⟨context, _hc, h⟩ := bind_eq_ok h
          obtain ⟨c, -, h⟩ := bind_eq_ok h
          obtain ⟨d2, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r2, t⟩, -, h⟩ := bind_eq_ok h
          have T4 : P { input2 with t := t } := hP.congr T2 rfl rfl rfl rfl
          cases r2 with
          | Ok _ => exact ih _ _ _ h T4
          | Err _ =>
            cases Result.ok_injective h
            exact T4
        · have T2 : P q.2 := by
            generalize d1.kind = k at hs
            cases k with
            | Recursor i i1 i2 i3 rules b i4 =>
              obtain ⟨iter3, -, hs⟩ := bind_eq_ok hs
              obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
              have T3 := validate_rules_trackP hP _ _ _ hs1 T1
              rcases s1 with i5 | q'
              · cases Result.ok_injective hs
              · cases Result.ok_injective hs
                exact T3
            | _ =>
              simp only at hs
              cases Result.ok_injective hs
          simp only at h
          cases Result.ok_injective h
          exact T2
/-- `inductive::validate_all` keeps every tracking predicate. -/
theorem validate_all_trackP {rules : limits.Rules} {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all inp rules used = Result.ok (r, out)) (T : P inp) : P out := by
  unfold inductive.validate_all at h
  obtain ⟨it, -, h⟩ := bind_eq_ok h
  exact validate_all_loop_trackP hP _ _ _ h T

end Layered.Check
