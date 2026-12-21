import Layered.Stateful.Module
import LeapRefinement.Reader.SessionArtifactLifecycle
import LeapRefinement.Reader.SessionArtifactImport

/-!
# Host Artifact Draw Invariants (`beginModuleArtifactDraw`, `importModuleArtifactDraw`)

Specializes the step-parametric Reader artifact lifecycle and import proofs to the host
draw-explicit wrappers `Layered.Stateful.beginModuleArtifactDraw` and
`Layered.Stateful.importModuleArtifactDraw` with two independent checkpoint-owner draws
`draw₁ draw₂ : Option Std.U64` (no `DrawOwner`, ordering, equality, or success assumption).
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open LeapRefinement.Reader
open LeapRefinement.Reader.SessionIndexRollback
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

private theorem checkpointWithDraw_artifact_inv_mad (w64 : System.Platform.numBits = 64)
    (draw : Option Std.U64) {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : checkpointWithDraw draw self = .ok (r, self')) :
    CheckpointArtifactPost self self' r bs niBs snaps := by
  unfold checkpointWithDraw at h
  rcases bind_eq_ok h with ⟨⟨r_fl, self1⟩, hfl, h⟩
  refine parse_transaction_flush_checkpoint_artifact_inv w64 hinv hfl ?_ ?_
  · intro e he
    rw [he] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro hok
    rw [hok] at h
    exact ⟨draw, h⟩

private theorem openModuleArtifactDraw_eq_with_mad (draw₁ draw₂ : Option Std.U64)
    (self : Kernel.parse.Input) (module : Kernel.parse.artifact.Module)
    (imports : Kernel.parse.artifact.ResolvedImports) :
    openModuleArtifactDraw draw₁ draw₂ self module imports =
      openModuleArtifactWith (checkpointWithDraw draw₁) (checkpointWithDraw draw₂)
        self module imports := rfl

private theorem openModuleArtifactDraw_artifact_inv_mad (w64 : System.Platform.numBits = 64)
    {draw₁ draw₂ : Option Std.U64}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {imports : Kernel.parse.artifact.ResolvedImports}
    {r : core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : openModuleArtifactDraw draw₁ draw₂ self module imports = .ok (r, self')) :
    OpenModuleArtifactPost self self' r bs niBs snaps := by
  rw [openModuleArtifactDraw_eq_with_mad] at h
  exact parse_artifact_open_module_artifact_with_inv w64
    (fun hinv' h' => checkpointWithDraw_artifact_inv_mad w64 draw₁ hinv' h')
    (fun hinv' h' => checkpointWithDraw_artifact_inv_mad w64 draw₂ hinv' h')
    hinv h

/-- Normal-return `SessionArtifactInv` preservation across host `beginModuleArtifactDraw` with
two independent checkpoint-owner draws `draw₁ draw₂ : Option Std.U64` (covering `some`/`some`,
`some`/`none`, `none`/`some`, and `none`/`none` with no `DrawOwner`, order, equality, or success
premise), matching `OpenModuleArtifactPost` verbatim across `Ok` and all `0`/`1`/`2`-frame `Err`
exits. -/
theorem beginModuleArtifactDraw_artifact_inv (w64 : System.Platform.numBits = 64)
    {draw₁ draw₂ : Option Std.U64}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {r : core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : beginModuleArtifactDraw draw₁ draw₂ self module = .ok (r, self')) :
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.env.written = self.env.written ∧
    (∀ mcp, r = .Ok mcp →
      mcp.publication.names.val = sessionArenaLen self.env.names ∧
      mcp.module.names.val = sessionArenaLen self.env.names ∧
      0 < mcp.publication.names.val ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none ∧
      SessionArtifactInv self'
        (bs ++ [mcp.publication.names.val, mcp.module.names.val])
        (niBs ++ [mcp.publication.names.val, mcp.module.names.val])
        ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                         (L self.names, logicalGet self.names)],
         snaps.levels ++ [(L self.levels, logicalGet self.levels),
                          (L self.levels, logicalGet self.levels)],
         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                         (L self.exprs, logicalGet self.exprs)]⟩ ∧
      ∀ idx v, logicalGet self.names idx = some v → v.val < mcp.publication.names.val) ∧
    (∀ e, r = .Err e →
      SessionArtifactInv self' bs niBs snaps ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                          (L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels),
                           (L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                          (L self.exprs, logicalGet self.exprs)]⟩)) := by
  unfold beginModuleArtifactDraw at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, (fun _ hok => by cases hok), fun _ _ => Or.inl hinv⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨r1, _, h⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, (fun _ hok => by cases hok), fun _ _ => Or.inl hinv⟩
    | Ok val =>
      exact openModuleArtifactDraw_artifact_inv_mad w64 hinv h

private theorem importHashedArtifactDraw_eq_with_mad {H : Type _}
    (SectionHasherInst : Kernel.parse.artifact.SectionHasher H)
    (draw₁ draw₂ : Option Std.U64)
    (self : Kernel.parse.Input) (module : Kernel.parse.artifact.Module)
    (bytes : Slice Std.U8) (expected_hash : Array Std.U8 32#usize) (hasher : H) :
    importHashedArtifactDraw SectionHasherInst draw₁ draw₂ self module bytes
        expected_hash hasher =
      importHashedArtifactWith SectionHasherInst (openModuleArtifactDraw draw₁ draw₂)
        self module bytes expected_hash hasher := rfl

private theorem importHashedArtifactDraw_artifact_inv_mad (w64 : System.Platform.numBits = 64)
    {H : Type _} {SectionHasherInst : Kernel.parse.artifact.SectionHasher H}
    {draw₁ draw₂ : Option Std.U64}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {bytes : Slice Std.U8}
    {expected_hash : Array Std.U8 32#usize}
    {hasher : H}
    {r : core.result.Result Kernel.parse.artifact.manifest.Provenance
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : importHashedArtifactDraw SectionHasherInst draw₁ draw₂ self module bytes
      expected_hash hasher = .ok (r, self')) :
    (self.env.written = none → self'.env.written = none) ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ prov, r = .Ok prov →
      SessionArtifactInv self' bs niBs snaps ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs snaps ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                          (L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels),
                           (L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                          (L self.exprs, logicalGet self.exprs)]⟩)) := by
  rw [importHashedArtifactDraw_eq_with_mad] at h
  exact parse_artifact_import_hashed_artifact_with_inv w64
    (fun hinv' h' => openModuleArtifactDraw_artifact_inv_mad w64 hinv' h') hinv h

/-- Normal-return `SessionArtifactInv` preservation across host `importModuleArtifactDraw` with
two independent checkpoint-owner draws `draw₁ draw₂ : Option Std.U64` (covering `some`/`some`,
`some`/`none`, `none`/`some`, and `none`/`none` with no `DrawOwner`, order, equality, or success
premise), matching `parse_artifact_io_import_module_artifact_inv` verbatim across `Ok` and all
`0`/`1`/`2`-frame `Err` exits. -/
theorem importModuleArtifactDraw_artifact_inv (w64 : System.Platform.numBits = 64)
    {draw₁ draw₂ : Option Std.U64}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {bytes : Slice Std.U8}
    {expected_hash : Array Std.U8 32#usize}
    {r : core.result.Result Kernel.parse.artifact.manifest.Provenance
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : importModuleArtifactDraw draw₁ draw₂ self module bytes expected_hash = .ok (r, self')) :
    (self.env.written = none → self'.env.written = none) ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ prov, r = .Ok prov →
      SessionArtifactInv self' bs niBs snaps ∧
      self'.clique = self.clique ∧
      self'.env.compact_name_intern = none) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs snaps ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∨
      (self'.env.compact_name_intern = none ∧
       SessionArtifactInv self'
         (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
         ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                          (L self.names, logicalGet self.names)],
          snaps.levels ++ [(L self.levels, logicalGet self.levels),
                           (L self.levels, logicalGet self.levels)],
          snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                          (L self.exprs, logicalGet self.exprs)]⟩)) :=
  importHashedArtifactDraw_artifact_inv_mad w64 hinv h

end Layered.Stateful
