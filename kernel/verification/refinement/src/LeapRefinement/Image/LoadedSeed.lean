module

public import LeapRefinement.Image.FreezeThaw

/-!
# The native verdicts a loaded input starts with

An input that `Input::new` returns has an empty base verdict map and an empty pool of checking
stores (`input_new_seed`). An input `from_image` returns over a loaded image is such an input with
its terms, environment and declaration count replaced (`from_image_seed`), so a byte load starts
with no native verdict, as a fresh input does.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.Refinement.Models

theorem input_new_seed {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input} {enabled : Bool} (h : Kernel.parse.Input.new threads enabled = Result.ok input) :
    (∀ m yes, (m, yes) ∉ input.base_verdicts.2.contents.entries) ∧ input.stores.val = [] := by
  unfold Kernel.parse.Input.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨hm, ehm, h⟩ := bind_eq_ok h
  obtain ⟨_, arc, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new] at arc
  cases Result.ok_injective arc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have hin := Result.ok_injective h
  subst hin
  obtain ⟨_, hdef, em, _⟩ := hashMap_default_spec (K := U32) (V := Bool)
    Kernel.rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (s0 := ()) rfl
  cases Result.ok_injective (hdef.symm.trans ehm)
  refine ⟨fun m yes hm => ?_, rfl⟩
  rw [em] at hm
  cases hm

theorem from_image_seed {img : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    {enabled : Bool} (h : Kernel.snapshot.thaw.from_image img threads enabled = Result.ok (.Ok input)) :
    (∀ m yes, (m, yes) ∉ input.base_verdicts.2.contents.entries) ∧ input.stores.val = [] := by
  unfold Kernel.snapshot.thaw.from_image at h
  iterate 50 obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  swap
  · cases Result.ok_injective h
  iterate 32 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨input0, e_input, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨input1, e_input1, hfin⟩ := bind_eq_ok h
  have hin := Result.ok_injective hfin
  simp only [core.result.Result.Ok.injEq] at hin
  subst hin
  obtain ⟨_, _, rfl⟩ := refresh_context_shape e_input1
  obtain ⟨h1, h2⟩ := input_new_seed e_input
  exact ⟨h1, h2⟩

/-- An input `thaw` returns starts from `Input::new`: its pool of checking stores is empty. -/
theorem thaw_seed {base : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : Kernel.parse.Input} (h : Kernel.snapshot.thaw.thaw' base threads = Result.ok inp) :
    inp.stores.val = [] := by
  unfold Kernel.snapshot.thaw.thaw' at h
  iterate 10 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨input0, hnew, h⟩ := bind_eq_ok h
  iterate 15 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨input1, hv, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, hfin⟩ := bind_eq_ok h
  obtain ⟨_, _, rfl⟩ := refresh_context_shape hfin
  unfold Kernel.parse.Input.thaw_views at hv
  obtain ⟨_, _, hv⟩ := bind_eq_ok hv
  cases Result.ok_injective hv
  exact (input_new_seed hnew).2

end Leap.Image
