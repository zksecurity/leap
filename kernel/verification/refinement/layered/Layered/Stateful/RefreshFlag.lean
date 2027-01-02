import Layered.Check.KnownResolutions
import Layered.Check.Iter

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Layered.Check

namespace Layered.Stateful

/-- Helper: `refresh_context` only passes `transaction_failed` through untouched on `.ok` runs. -/
theorem refresh_context_congr_failed_ok {s s' : parse.Input} {force : Bool} (b : Bool)
    (hcall : parse.views.Input.refresh_context s force = .ok s') :
    parse.views.Input.refresh_context { s with transaction_failed := b } force =
      .ok { s' with transaction_failed := b } := by
  have hloop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (arr res : Array (Option U32) 25#usize),
      parse.views.Input.refresh_context_loop it s arr = .ok res →
      parse.views.Input.refresh_context_loop it { s with transaction_failed := b } arr = .ok res := by
    intro it
    induction hlen : (sliceRest it.iter).length using Nat.strongRecOn generalizing it with
    | ind n ih =>
      intro arr res hl
      rw [parse.views.Input.refresh_context_loop] at hl ⊢
      obtain ⟨⟨o, it1⟩, hnext, hl⟩ := bind_eq_ok hl
      rw [hnext, bind_ok]
      simp only [Std.uncurry_apply_pair] at hl ⊢
      cases o with
      | none => exact hl
      | some idxText =>
        obtain ⟨idx, text⟩ := idxText
        simp only [Std.uncurry_apply_pair] at hl ⊢
        have hsp : parse.views.Input.spelling { s with transaction_failed := b } text =
            parse.views.Input.spelling s text := by
          unfold parse.views.Input.spelling parse.views.ModuleViews.visible parse.views.ModuleViews.includes; rfl
        obtain ⟨o1, ho1, hl⟩ := bind_eq_ok hl
        obtain ⟨arr1, harr1, hl⟩ := bind_eq_ok hl
        rw [hsp, ho1, bind_ok, harr1, bind_ok]
        have hlt : (sliceRest it1.iter).length < (sliceRest it.iter).length := by
          unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
          obtain ⟨⟨o0, iter1⟩, hn0, hnext⟩ := bind_eq_ok hnext
          cases o0 with
          | none =>
            have := (Prod.mk.inj (Result.ok_injective hnext)).1; cases this
          | some _ =>
            obtain ⟨_, _, hnext⟩ := bind_eq_ok hnext
            obtain ⟨_, hit1⟩ := Prod.mk.inj (Result.ok_injective hnext)
            subst hit1
            obtain ⟨ho0, hrest⟩ := slice_next_rest hn0
            cases hsr : sliceRest it.iter with
            | nil => rw [hsr] at ho0; cases ho0
            | cons _ tl => rw [hrest, hsr]; simp
        exact ih _ (by omega) it1 rfl arr1 res hl
  unfold parse.views.Input.refresh_context at hcall ⊢
  simp only [lift, bind_ok, Layered.Check.refreshed_mask_eq] at hcall ⊢
  obtain ⟨sl, hsl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  obtain ⟨names, hnames, hcall⟩ := bind_eq_ok hcall
  rw [hsl, bind_ok, hit, bind_ok, hloop it _ names hnames, bind_ok]
  cases force with
  | true =>
    simp only [↓reduceIte] at hcall ⊢
    obtain ⟨g1, hg1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨c, hc, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    rw [hg1, bind_ok, hc, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
    obtain ⟨eq, heq, hcall⟩ := bind_eq_ok hcall
    rw [heq, bind_ok]
    cases eq with
    | true =>
      simp only [↓reduceIte] at hcall ⊢
      cases Result.ok_injective hcall; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      obtain ⟨g1, hg1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨c, hc, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
      rw [hg1, bind_ok, hc, bind_ok]

end Layered.Stateful
