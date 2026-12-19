import Layered.Check.ModuleBinds
import Layered.Check.ModuleEncoder

/-! # The registered entries selected for direct artifact imports -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val vec_push_val)

namespace Layered.Check.ModuleCodec

/-- A direct reference selects the installed registry entry by caller module
index and compares the recorded digest and toolchain. -/
def DirectImportAt (input : parse.Input) (toolchain : Array U8 32#usize)
    (request : parse.artifact.manifest.Import) (entry : alloc.sync.Arc parse.artifact.Installed) : Prop :=
  moduleMapGet input.views.artifacts request.module = Result.ok (some entry) ∧
  (alloc.sync.Arc.deref entry).hash = request.hash ∧
  (alloc.sync.Arc.deref entry).toolchain = toolchain

theorem installed_import_at {input : parse.Input} {request : parse.artifact.manifest.Import}
    {toolchain : Array U8 32#usize} {entry : alloc.sync.Arc parse.artifact.Installed}
    (call : parse.artifact.installed_import input request toolchain = Result.ok (.Ok entry)) :
    DirectImportAt input toolchain request entry := by
  unfold parse.artifact.installed_import at call
  obtain ⟨selected, registry, call⟩ := bind_eq_ok call
  cases selected with
  | none =>
    simp only [core.option.Option.ok_or, bind_ok] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | some installed =>
    simp only [core.option.Option.ok_or, lift, bind_ok] at call
    rw [u8_array_ne, bind_ok] at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · rename_i acceptedHash
      have hashAt : (alloc.sync.Arc.deref installed).hash = request.hash := by simpa using acceptedHash
      rw [u8_array_ne, bind_ok] at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · rename_i acceptedToolchain
        have toolchainAt : (alloc.sync.Arc.deref installed).toolchain = toolchain := by
          simpa using acceptedToolchain
        simp only [alloc.sync.Arc.clone] at call
        cases core.result.Result.Ok.inj (Result.ok_injective call)
        exact ⟨registry, hashAt, toolchainAt⟩

private theorem resolved_imports_loop {input : parse.Input} {arg : parse.artifact.Module} :
    ∀ modules direct i out,
      parse.artifact.ResolvedImports.new_loop arg.imports input arg.index arg.toolchain modules direct i =
        Result.ok (.Ok out) →
      ∃ entries : List (alloc.sync.Arc parse.artifact.Installed),
        out.modules.val = modules.val ++ entries ∧
        out.direct.val = direct.val ++ (arg.imports.val.drop i.val).map (·.module) ∧
        List.Forall₂ (DirectImportAt input arg.toolchain) (arg.imports.val.drop i.val) entries := by
  partial_induct parse.artifact.ResolvedImports.new_loop
  intro loop ih modules direct i out call
  dsimp only at call
  split at call
  · obtain ⟨request, indexed, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    · obtain ⟨selected, resolved, call⟩ := bind_eq_ok call
      cases selected with
      | Err _ => cases Result.ok_injective call
      | Ok entry =>
        obtain ⟨nextModules, modulePushed, call⟩ := bind_eq_ok call
        obtain ⟨nextDirect, directPushed, call⟩ := bind_eq_ok call
        simp only [lift, bind_ok] at call
        obtain ⟨entries, moduleAt, directAt, ordered⟩ := ih _ _ _ _ call
        obtain ⟨bound, member⟩ := slice_index_val indexed
        have next := usize_wrapping_succ_val i bound arg.imports.property
        have remaining : arg.imports.val.drop i.val =
            request :: arg.imports.val.drop (i.wrapping_add 1#usize).val := by
          rw [next, List.drop_eq_getElem_cons bound, member]
        refine ⟨entry :: entries, ?_, ?_, ?_⟩
        · rw [moduleAt, vec_push_val modulePushed, List.append_assoc, List.singleton_append]
        · rw [directAt, vec_push_val directPushed, remaining, List.map_cons, List.append_assoc, List.singleton_append]
        · rw [remaining]
          exact .cons (installed_import_at resolved) ordered
  · rename_i done
    cases Result.ok_injective call
    have past : arg.imports.val.length ≤ i.val := by
      simpa only [Slice.len_val] using Nat.le_of_not_gt done
    refine ⟨[], by simp, ?_, ?_⟩
    · simp only [List.drop_eq_nil_of_le past, List.map_nil, List.append_nil]
    · rw [List.drop_eq_nil_of_le past]
      exact .nil

/-- The selected direct imports are in the same order as the caller's
requests. Each entry is read from the predecessor registry. -/
theorem resolve_imports_at {input : parse.Input} {arg : parse.artifact.Module}
    {out : parse.artifact.ResolvedImports}
    (call : arg.resolve_imports input = Result.ok (.Ok out)) :
    out.direct.val = arg.imports.val.map (·.module) ∧
    List.Forall₂ (DirectImportAt input arg.toolchain) arg.imports.val out.modules.val := by
  unfold parse.artifact.Module.resolve_imports parse.artifact.ResolvedImports.new at call
  obtain ⟨entries, modulesAt, directAt, ordered⟩ := resolved_imports_loop _ _ _ _ call
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.from_val, show (0#usize).val = 0 from rfl,
    List.drop_zero, List.nil_append] at modulesAt directAt ordered
  exact ⟨directAt, modulesAt.symm ▸ ordered⟩

end Layered.Check.ModuleCodec
