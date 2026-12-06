import Layered.Check.M4Views
import Layered.Check.FootprintRustBridge

/-!
# M4 Part I (Step 5): Native Module Artifacts — Checkpoints, Writer Fidelity, and Non-Order-Preserving Replay

Implements Step 5 of `ideas/m4-entry-points-and-footprint.md` Part I over the transparent
extracted artifact functions in `Kernel/Funs.lean`:

1. **`ModuleViews` transaction framing & general `M4InputCoupled` rollback bridge:**
   - `views_clear_view_spec`, `views_begin_spec`, `views_commit_spec`, `views_rollback_general`,
     `views_rollback_no_mod`, `ViewsJournaled`, `ViewsAgrees`,
   - `m4_input_rollback_coupled`: lifts `Transaction.lean`'s rollback restoration to full
     `M4InputCoupled`, `WorldAgreesC`, `EnvJournaled`, and `ViewsJournaled` restoration WITHOUT
     requiring `inp.context = inpC.context`, idle `pending` / `pending_batch`, or unpoisoned state,
     and handling BOTH `cp.views.current = none` and nested active-view rollback
     `cp.views.current = some cur` (re-establishing `SelectWinner` routing),
   - `rollback_module_artifact_coupled`: exact two-stage rollback (`checkpoint.module`, then
     `checkpoint.publication`) restoring the pre-`begin_module_artifact` state and popping both
     `EnvJournaled` and `ViewsJournaled` frames,
   - `commit_artifact_checkpoint_frame`, `commit_artifact_checkpoint_coupled`, and
     `commit_artifact_checkpoint_nonempty_coupled`.
2. **Coupled in-view operations (`context`, `declare`, `flush`, `checkpoint`, `commit_checkpoint`):**
   - `m4_views_context_coupled`: proves `parse.views.Input.context` refreshes `context_reset = true`
     back to `context_reset = false` with `ContextSynced`, `WorldAgreesC`, and `ViewsJournaled`,
   - `m4_declare_safe_in_view_coupled`, `m4_flush_idle_coupled`, `m4_flush_nonempty_coupled`
     (arbitrary non-empty `inp.jobs.val`), `m4_flush_err_coupled` (deriving poisoned `M4InputCoupled`
     directly), `m4_checkpoint_coupled`, `m4_commit_checkpoint_coupled`, and
     `m4_commit_checkpoint_nonempty_coupled`,
   - end-to-end chains `m4_nonempty_in_view_declare_flush_commit_chain` and
     `m4_nonempty_flush_err_poisoned_and_rollback_recovery`.
3. **Artifact entry & registration (`open_module_artifact`, `begin_module_artifact`,
   `commit_hashed_artifact`, `import_hashed_artifact`):**
   - `views_insert_artifact_coupled`, `views_take_installed_blocks_coupled`,
     `enter_module_view_views_journaled`,
   - `open_module_artifact_frame` / `open_module_artifact_coupled`,
     `begin_module_artifact_frame` / `begin_module_artifact_coupled`,
   - `commit_hashed_artifact_frame` / `commit_hashed_artifact_coupled` /
     `commit_hashed_artifact_nonempty_coupled`, and
     `import_hashed_artifact_frame` / `import_hashed_artifact_coupled` (all exposing
     `mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed)` directly
     on `inp'`).
4. **`parse.artifact.encode` specification & Theorem II.A/II.B writer-slice fidelity:**
   - `encode_rows_and_hash_spec`: proves `rows.declarations.val = (blocks.val.map (·.val)).flatten`,
     `addresses.val.length = rows.declarations.val.length`, `SectionHasher.hash` match, AND that
     every `th ∈ rows.declarations.val` is installed in `input.env` (`env.Environment.get`),
   - `commit_hashed_artifact_writer_slice_sound`: ties `commit_hashed_artifact` + `encode` directly
     to a `RustRawTrace (RustRawState.ofNew inp₀) S₁` agreeing with `self1.env`, deriving
     `S₁.toRawState.W.decl th = some (declInfo d)` for every `th ∈ rows.declarations.val` and
     delivering `rust_input_footprint_sound_and_consistent` (model + logical consistency) and
     `footprint_target_entry_and_body`.
5. **`parse.artifact.replay` specification & non-order-preserving replay transport:**
   - `replay_steps_spec`, `replay_delta_envMap_sound`, `replayBindingTableAt_spec` (with injective
     `φ : U32 → U32` proving `BindingTableMapAt`), `replayRuleSet`, `replayTarget`, and
     `import_hashed_artifact_coupled` constructing `T_after` and deriving `M4InputCoupled inp' T_after`
     from `ArtifactReplayCodecPremise`, plus `replay_swap_independent_modules`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-! ### 1. `ModuleViews` Transaction Helpers & General `M4InputCoupled` Rollback Bridge -/

/-- `ModuleViews.clear_view` resets both `local` and `minted` to empty in-memory maps (`len = 0`,
`flat = none`, and every lookup `none`) while keeping `current`, `partial_definitions`, `owner`,
`copies`, `copy_of`, `modules`, `artifacts`, `closures`, `base`, `identities`, and
`declaration_rows` unchanged. -/
theorem views_clear_view_spec {v v' : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.clear_view v = Result.ok v') :
    v'.current = v.current ∧
    v'.partial_definitions = v.partial_definitions ∧
    v'.owner = v.owner ∧
    v'.copies = v.copies ∧
    v'.copy_of = v.copy_of ∧
    v'.modules = v.modules ∧
    v'.artifacts = v.artifacts ∧
    v'.closures = v.closures ∧
    v'.base = v.base ∧
    v'.identities = v.identities ∧
    v'.declaration_rows = v.declaration_rows ∧
    v'.ordinals_by_name = v.ordinals_by_name ∧
    v'.names = v.names ∧
    v'.parents = v.parents ∧
    v'.repeated = v.repeated ∧
    mapLenU32 v'.«local» = Result.ok 0#usize ∧
    (∀ d, mapGetU32 v'.«local» d = Result.ok none) ∧
    v'.«local».flat = none ∧
    mapLenU32 v'.minted = Result.ok 0#usize ∧
    (∀ c, mapGetU32 v'.minted c = Result.ok none) := by
  unfold parse.views.ModuleViews.clear_view at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      map_default_len_zero hm, map_default_get_none hm, map_default_flat_none hm,
      map_default_len_zero hm, map_default_get_none hm⟩
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    split at h1
    · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        map_default_len_zero hm, map_default_get_none hm, map_default_flat_none hm,
        map_default_len_zero hm, map_default_get_none hm⟩
    · obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
      cases Result.ok_injective h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        map_default_len_zero hm, map_default_get_none hm, map_default_flat_none hm,
        map_default_len_zero hm, map_default_get_none hm⟩

/-- Lookup in a `storage.Map U32 (U32 × U32)` (e.g., `ModuleViews.declaration_rows`). -/
noncomputable abbrev mapGetU32Pair (m : storage.Map U32 (U32 × U32)) (k : U32) : Result (Option (U32 × U32)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m k

/-- Lookup helper for `views.artifacts` (`storage.Map U32 (Arc Installed)`). -/
noncomputable abbrev mapGetInstalled (m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) (k : U32) :
    Result (Option (alloc.sync.Arc parse.artifact.Installed)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m k

/-- Lookup-level agreement of two `ModuleViews` on their journaled maps and `Base` tables. -/
def ViewsAgrees (v₁ v₂ : parse.views.ModuleViews) : Prop :=
  (∀ k, mapGetU32 v₁.modules k = mapGetU32 v₂.modules k) ∧
  (∀ k, mapGetU32 v₁.owner k = mapGetU32 v₂.owner k) ∧
  (∀ k, mapGetU32Vec v₁.copies k = mapGetU32Vec v₂.copies k) ∧
  (∀ k, mapGetU32 v₁.copy_of k = mapGetU32 v₂.copy_of k) ∧
  (∀ k, mapGetU32Pair v₁.declaration_rows k = mapGetU32Pair v₂.declaration_rows k) ∧
  (∀ k, mapGetInstalled v₁.artifacts k = mapGetInstalled v₂.artifacts k) ∧
  v₁.closures = v₂.closures ∧
  v₁.identities = v₂.identities ∧
  v₁.base = v₂.base

theorem ViewsAgrees.refl (v : parse.views.ModuleViews) : ViewsAgrees v v :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

theorem ViewsAgrees.symm {a b : parse.views.ModuleViews} (h : ViewsAgrees a b) : ViewsAgrees b a :=
  ⟨fun k => (h.1 k).symm, fun k => (h.2.1 k).symm, fun k => (h.2.2.1 k).symm,
   fun k => (h.2.2.2.1 k).symm, fun k => (h.2.2.2.2.1 k).symm, fun k => (h.2.2.2.2.2.1 k).symm,
   h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.symm⟩

theorem ViewsAgrees.trans {a b c : parse.views.ModuleViews} (h1 : ViewsAgrees a b) (h2 : ViewsAgrees b c) :
    ViewsAgrees a c :=
  ⟨fun k => (h1.1 k).trans (h2.1 k), fun k => (h1.2.1 k).trans (h2.2.1 k),
   fun k => (h1.2.2.1 k).trans (h2.2.2.1 k), fun k => (h1.2.2.2.1 k).trans (h2.2.2.2.1 k),
   fun k => (h1.2.2.2.2.1 k).trans (h2.2.2.2.2.1 k), fun k => (h1.2.2.2.2.2.1 k).trans (h2.2.2.2.2.2.1 k),
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

/-- Pairwise base/flat extension relation between two `ModuleViews` snapshots in a journal stack. -/
def ViewsSnapRel (a b : parse.views.ModuleViews) : Prop :=
  b.modules.flat = a.modules.flat ∧
  b.ordinals_by_name.flat = a.ordinals_by_name.flat ∧
  b.artifacts.flat = a.artifacts.flat ∧
  b.owner.flat = a.owner.flat ∧
  b.declaration_rows.flat = a.declaration_rows.flat ∧
  b.copies.flat = a.copies.flat ∧
  b.copy_of.flat = a.copy_of.flat ∧
  BaseExtends a.closures b.closures ∧
  BaseExtends a.identities b.identities ∧
  BaseExtends a.names b.names ∧
  BaseExtends a.parents b.parents ∧
  BaseExtends a.repeated b.repeated

theorem ViewsSnapRel.trans {a b c : parse.views.ModuleViews}
    (h1 : ViewsSnapRel a b) (h2 : ViewsSnapRel b c) : ViewsSnapRel a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `BaseLenWF` on all 5 `storage.Base` fields of `ModuleViews`, with the 4 module-indexed bases
in lockstep (`identities.len = names.len = parents.len = closures.len`). -/
def ViewsBaseLenWF (v : parse.views.ModuleViews) : Prop :=
  BaseLenWF v.closures ∧ BaseLenWF v.identities ∧ BaseLenWF v.names ∧
  BaseLenWF v.parents ∧ BaseLenWF v.repeated ∧
  v.identities.len = v.closures.len ∧ v.names.len = v.closures.len ∧ v.parents.len = v.closures.len

/-- Journaling invariant on `ModuleViews` mirroring `EnvJournaled`: the 7 journaled `storage.Map`s
are `Journaled` against `vsnaps`, the snapshot stack + current `v` are pairwise `ViewsSnapRel`,
and every snapshot satisfies `ViewsBaseLenWF`. -/
def ViewsJournaled (v : parse.views.ModuleViews) (vsnaps : List parse.views.ModuleViews) : Prop :=
  Journaled v.modules (vsnaps.map (fun s => mapSnap s.modules)) ∧
  Journaled v.ordinals_by_name (vsnaps.map (fun s => mapSnap s.ordinals_by_name)) ∧
  Journaled v.artifacts (vsnaps.map (fun s => mapSnap s.artifacts)) ∧
  Journaled v.owner (vsnaps.map (fun s => mapSnap s.owner)) ∧
  Journaled v.declaration_rows (vsnaps.map (fun s => mapSnap s.declaration_rows)) ∧
  Journaled v.copies (vsnaps.map (fun s => mapSnap s.copies)) ∧
  Journaled v.copy_of (vsnaps.map (fun s => mapSnap s.copy_of)) ∧
  (vsnaps ++ [v]).Pairwise ViewsSnapRel ∧
  (∀ s ∈ vsnaps, ViewsBaseLenWF s) ∧
  ViewsBaseLenWF v

private theorem map_get_undo_irrel {V : Type} {m0 m1 : storage.Map U32 V}
    (hloc : m1.«local» = m0.«local») (hfl : m1.flat = m0.flat) (hrem : m1.removed = m0.removed)
    (k : U32) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) m1 k =
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) m0 k := by
  unfold storage.Map.get
  rw [hloc, hfl, hrem]
  congr 1; funext o
  cases o with
  | some _ => rfl
  | none =>
    dsimp only
    split
    · rfl
    · congr 1; funext b1
      split
      · rfl
      · exact get_base_flat _ _ _ _ _ _ _ hfl k

/-- `ModuleViews.begin` preserves `current`, `local`, `minted`, `partial_definitions`, `closures`,
`base`, `identities`, all 7 map lookups (`ViewsAgrees`), records `mk` fields from `v`, and pushes
`v` onto `ViewsJournaled`. -/
theorem views_begin_spec {v v' : parse.views.ModuleViews} {mk : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mk, v')) :
    mk.current = v.current ∧ mk.closures = v.closures.len ∧ mk.repeated = v.repeated.len ∧
    mk.base = v.base ∧
    v'.current = v.current ∧ v'.«local» = v.«local» ∧ v'.minted = v.minted ∧
    v'.partial_definitions = v.partial_definitions ∧
    v'.owner.flat = v.owner.flat ∧ v'.copies.flat = v.copies.flat ∧
    v'.closures = v.closures ∧ v'.base = v.base ∧ v'.identities = v.identities ∧
    ViewsAgrees v' v ∧
    (∀ vsnaps, ViewsJournaled v vsnaps → ViewsJournaled v' (vsnaps ++ [v])) := by
  unfold parse.views.ModuleViews.begin at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨m5, hm5, h⟩ := bind_eq_ok h
  obtain ⟨m6, hm6, h⟩ := bind_eq_ok h
  obtain ⟨iclo, hiclo, h⟩ := bind_eq_ok h
  obtain ⟨irep, hirep, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold storage.Base.impl.len at hiclo hirep
  cases Result.ok_injective hiclo
  cases Result.ok_injective hirep
  have hBeginGet : ∀ {V : Type} {m0 m0' : storage.Map U32 V},
      storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash m0 = Result.ok m0' →
      m0'.flat = m0.flat ∧
      ∀ k, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0' k =
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0 k := by
    intro V m0 m0' hbg
    unfold storage.Map.begin at hbg
    cases hu : m0.undo with
    | none =>
      rw [hu] at hbg; cases Result.ok_injective hbg
      exact ⟨rfl, fun k => by apply map_get_undo_irrel <;> rfl⟩
    | some _ =>
      rw [hu] at hbg; obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg; cases Result.ok_injective hbg
      exact ⟨rfl, fun k => by apply map_get_undo_irrel <;> rfl⟩
  obtain ⟨hf0, hg0⟩ := hBeginGet hm
  obtain ⟨hf2, hg2⟩ := hBeginGet hm2
  obtain ⟨hf3, hg3⟩ := hBeginGet hm3
  obtain ⟨hf4, hg4⟩ := hBeginGet hm4
  obtain ⟨hf5, hg5⟩ := hBeginGet hm5
  obtain ⟨hf6, hg6⟩ := hBeginGet hm6
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf3, hf5, rfl, rfl, rfl,
    ⟨hg0, hg3, hg5, hg6, hg4, hg2, rfl, rfl, rfl⟩,
    fun vsnaps hj => ?_⟩
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hj
  obtain ⟨j0', fl0⟩ := journaled_begin _ _ _ j0 hm
  obtain ⟨j1', fl1⟩ := journaled_begin _ _ _ j1 hm1
  obtain ⟨j2', fl2⟩ := journaled_begin _ _ _ j2 hm2
  obtain ⟨j3', fl3⟩ := journaled_begin _ _ _ j3 hm3
  obtain ⟨j4', fl4⟩ := journaled_begin _ _ _ j4 hm4
  obtain ⟨j5', fl5⟩ := journaled_begin _ _ _ j5 hm5
  obtain ⟨j6', fl6⟩ := journaled_begin _ _ _ j6 hm6
  let vNext : parse.views.ModuleViews :=
    { v with
      modules := m, ordinals_by_name := m1, owner := m3,
      artifacts := m2, declaration_rows := m4, copies := m5, copy_of := m6 }
  have hRel : ViewsSnapRel v vNext :=
    ⟨fl0.2, fl1.2, fl2.2, fl3.2, fl4.2, fl5.2, fl6.2,
      BaseExtends.refl hbwf.1, BaseExtends.refl hbwf.2.1, BaseExtends.refl hbwf.2.2.1,
      BaseExtends.refl hbwf.2.2.2.1, BaseExtends.refl hbwf.2.2.2.2.1⟩
  refine ⟨by simpa using j0', by simpa using j1', by simpa using j2', by simpa using j3',
    by simpa using j4', by simpa using j5', by simpa using j6', ?_, ?_, hbwf⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    rcases List.mem_append.mp ha with ha0 | ha1
    · exact ((List.pairwise_append.mp hpw).2.2 a ha0 v (List.mem_singleton_self _)).trans hRel
    · simp only [List.mem_singleton] at ha1; subst ha1; exact hRel
  · intro s hs
    rcases List.mem_append.mp hs with hs0 | hs1
    · exact hsw s hs0
    · simp only [List.mem_singleton] at hs1; subst hs1; exact hbwf

/-- `ModuleViews.commit` handles BOTH closing a view (`mark.current = none ∧ v.current.isSome`,
clearing `current := none` and emptying `local` & `minted`) AND nested/outer commits (keeping
`current`, `local`, `minted` unchanged), while always preserving `partial_definitions`, `closures`,
`base`, `identities`, all journaled map lookups (`ViewsAgrees`, including `artifacts`!), and
popping the innermost frame of `ViewsJournaled`. -/
theorem views_commit_spec {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.commit v mark = Result.ok v') :
    v'.partial_definitions = v.partial_definitions ∧
    ViewsAgrees v' v ∧
    (mark.current = none →
      v'.current = none ∧
      (v.current = none → v'.«local» = v.«local» ∧ v'.minted = v.minted) ∧
      (v.current.isSome = true →
        mapLenU32 v'.«local» = Result.ok 0#usize ∧
        (∀ d, mapGetU32 v'.«local» d = Result.ok none) ∧
        v'.«local».flat = none ∧
        mapLenU32 v'.minted = Result.ok 0#usize ∧
        ∀ c, mapGetU32 v'.minted c = Result.ok none)) ∧
    (mark.current.isSome = true →
      v'.current = v.current ∧ v'.«local» = v.«local» ∧ v'.minted = v.minted) ∧
    (∀ vsnaps v0, ViewsJournaled v (vsnaps ++ [v0]) → ViewsJournaled v' vsnaps) := by
  have hCommitGet : ∀ {V : Type} {m0 m0' : storage.Map U32 V},
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash m0 = Result.ok m0' →
      ∀ k, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0' k =
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0 k := by
    intro V m0 m0' hcm k
    unfold storage.Map.commit at hcm
    obtain ⟨_, -, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, -, hcm⟩ := bind_eq_ok hcm
    obtain ⟨⟨o1, v1⟩, -, hcm⟩ := bind_eq_ok hcm
    change (if core.option.Option.is_none o1 = true then _ else _) = _ at hcm
    cases ho : core.option.Option.is_none o1 <;> rw [ho] at hcm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcm
      cases Result.ok_injective hcm; apply map_get_undo_irrel <;> rfl
    · simp only [↓reduceIte] at hcm
      cases Result.ok_injective hcm; apply map_get_undo_irrel <;> rfl
  unfold parse.views.ModuleViews.commit at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨m5, hm5, h⟩ := bind_eq_ok h
  obtain ⟨m6, hm6, h⟩ := bind_eq_ok h
  have hg0 := hCommitGet hm
  have hg2 := hCommitGet hm2
  have hg3 := hCommitGet hm3
  have hg4 := hCommitGet hm4
  have hg5 := hCommitGet hm5
  have hg6 := hCommitGet hm6
  have hPopJ : ∀ (vOut : parse.views.ModuleViews),
      vOut.modules = m → vOut.ordinals_by_name = m1 → vOut.artifacts = m2 →
      vOut.owner = m3 → vOut.declaration_rows = m4 → vOut.copies = m5 → vOut.copy_of = m6 →
      vOut.closures = v.closures → vOut.identities = v.identities → vOut.names = v.names →
      vOut.parents = v.parents → vOut.repeated = v.repeated →
      ∀ vsnaps v0, ViewsJournaled v (vsnaps ++ [v0]) → ViewsJournaled vOut vsnaps := by
    intro vOut e0 e1 e2 e3 e4 e5 e6 b0 b1 b2 b3 b4 vsnaps v0 hj
    obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hj
    simp only [List.map_append, List.map_singleton] at j0 j1 j2 j3 j4 j5 j6
    obtain ⟨j0', _, f0⟩ := journaled_commit _ _ _ j0 hm
    obtain ⟨j1', _, f1⟩ := journaled_commit _ _ _ j1 hm1
    obtain ⟨j2', _, f2⟩ := journaled_commit _ _ _ j2 hm2
    obtain ⟨j3', _, f3⟩ := journaled_commit _ _ _ j3 hm3
    obtain ⟨j4', _, f4⟩ := journaled_commit _ _ _ j4 hm4
    obtain ⟨j5', _, f5⟩ := journaled_commit _ _ _ j5 hm5
    obtain ⟨j6', _, f6⟩ := journaled_commit _ _ _ j6 hm6
    have hRel : ViewsSnapRel v vOut :=
      ⟨by rw [e0, f0], by rw [e1, f1], by rw [e2, f2], by rw [e3, f3],
       by rw [e4, f4], by rw [e5, f5], by rw [e6, f6],
       by rw [b0]; exact BaseExtends.refl hbwf.1, by rw [b1]; exact BaseExtends.refl hbwf.2.1,
       by rw [b2]; exact BaseExtends.refl hbwf.2.2.1, by rw [b3]; exact BaseExtends.refl hbwf.2.2.2.1,
       by rw [b4]; exact BaseExtends.refl hbwf.2.2.2.2.1⟩
    rw [List.pairwise_append] at hpw
    have hpwSnaps : vsnaps.Pairwise ViewsSnapRel := (List.pairwise_append.mp hpw.1).1
    refine ⟨by rw [e0]; exact j0', by rw [e1]; exact j1', by rw [e2]; exact j2',
      by rw [e3]; exact j3', by rw [e4]; exact j4', by rw [e5]; exact j5', by rw [e6]; exact j6',
      ?_, fun s hs => hsw s (List.mem_append_left _ hs),
      by unfold ViewsBaseLenWF at hbwf ⊢; rw [b0, b1, b2, b3, b4]; exact hbwf⟩
    rw [List.pairwise_append]
    refine ⟨hpwSnaps, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    exact (hpw.2.2 a (List.mem_append_left _ ha) v (List.mem_singleton_self _)).trans hRel
  by_cases hmCur : core.option.Option.is_none mark.current = true
  · simp only [hmCur, ↓reduceIte] at h
    have hmNone : mark.current = none := by
      cases hc : mark.current with | none => rfl | some _ => simp [hc, core.option.Option.is_none] at hmCur
    by_cases hv : core.option.Option.is_some v.current = true
    · simp only [hv, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨hcur, hpd, how, hcop, hco, hmod, hart, hcl, hba, hid, hdr, hord, hnm, hpar, hrep,
        hloc, hlocG, hlocF, hmint, hmintG⟩ := views_clear_view_spec h
      refine ⟨hpd,
        ⟨fun k => by rw [hmod]; exact hg0 k, fun k => by rw [how]; exact hg3 k,
         fun k => by rw [hcop]; exact hg5 k, fun k => by rw [hco]; exact hg6 k,
         fun k => by rw [hdr]; exact hg4 k, fun k => by rw [hart]; exact hg2 k,
         hcl, hid, hba⟩,
        (fun _ => ⟨hcur, (fun hvn => by rw [hvn] at hv; cases hv),
          fun _ => ⟨hloc, hlocG, hlocF, hmint, hmintG⟩⟩),
        (fun hms => by rw [hmNone] at hms; cases hms),
        hPopJ v' hmod hord hart how hdr hcop hco hcl hid hnm hpar hrep⟩
    · have hvF : core.option.Option.is_some v.current = false := by
        cases hc : core.option.Option.is_some v.current <;> simp_all
      have hvn : v.current = none := by
        cases hc : v.current with
        | none => rfl
        | some _ => simp [hc, core.option.Option.is_some] at hvF
      simp only [hvF, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨rfl, ⟨hg0, hg3, hg5, hg6, hg4, hg2, rfl, rfl, rfl⟩,
        (fun _ => ⟨hvn, fun _ => ⟨rfl, rfl⟩, (fun hvs => by rw [hvn] at hvs; cases hvs)⟩),
        (fun hms => by rw [hmNone] at hms; cases hms),
        hPopJ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · have hmF : core.option.Option.is_none mark.current = false := by
      cases hc : core.option.Option.is_none mark.current <;> simp_all
    simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨rfl, ⟨hg0, hg3, hg5, hg6, hg4, hg2, rfl, rfl, rfl⟩,
      (fun hmn => by rw [hmn] at hmF; cases hmF),
      fun _ => ⟨rfl, rfl, rfl⟩,
      hPopJ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- **General `ModuleViews.rollback` specification (with `ViewsJournaled` restoration):**
handles BOTH:
1. rollback to a mark outside a view (`mark.current = none`): leaves `v'.current = none`,
   `v'.partial_definitions.val = []`, and empty in-memory `local` and `minted`,
2. nested active-view rollback (`mark.current = some cur`): keeps `v'.current = some cur` and
   `v'.partial_definitions = v.partial_definitions`, clears `minted`, and runs `select_all` so
   every routed `(d, c)` in `v'.local` is a `SelectWinner v' t ev d c` (with `local.flat = none`),
AND when `ViewsJournaled v (vsnaps ++ [v0])` holds with matching `mark`, proves `ViewsJournaled v' vsnaps`
and `ViewsAgrees v' v0` (exact restoration of `modules`, `owner`, `copies`, `copy_of`,
`declaration_rows`, `artifacts`, `closures`, `identities`, `base`)! -/
theorem views_rollback_general {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v') :
    v'.current = mark.current ∧
    v'.«local».flat = none ∧
    (mark.current = none →
      v'.partial_definitions.val = [] ∧
      mapLenU32 v'.«local» = Result.ok 0#usize ∧
      (∀ d, mapGetU32 v'.«local» d = Result.ok none) ∧
      mapLenU32 v'.minted = Result.ok 0#usize ∧
      ∀ c, mapGetU32 v'.minted c = Result.ok none) ∧
    (∀ cur, mark.current = some cur →
      ∃ self1,
        self1.current = some cur ∧
        self1.partial_definitions = v.partial_definitions ∧
        self1.«local».flat = none ∧
        mapLenU32 self1.minted = Result.ok 0#usize ∧
        (∀ c, mapGetU32 self1.minted c = Result.ok none) ∧
        parse.views.ModuleViews.select_all self1 t ev = Result.ok (.Ok (), v') ∧
        v'.partial_definitions = v.partial_definitions ∧
        mapLenU32 v'.minted = Result.ok 0#usize ∧
        (∀ c, mapGetU32 v'.minted c = Result.ok none) ∧
        (∀ d c, mapGetU32 v'.«local» d = Result.ok (some c) →
          c ≠ d ∧ SelectWinner v' t ev d c) ∧
        (∀ vsnaps v0, ViewsJournaled v (vsnaps ++ [v0]) →
          mark.closures = v0.closures.len → mark.repeated = v0.repeated.len → mark.base = v0.base →
          ViewsAgrees self1 v0)) ∧
    (∀ vsnaps v0, ViewsJournaled v (vsnaps ++ [v0]) →
      mark.closures = v0.closures.len → mark.repeated = v0.repeated.len → mark.base = v0.base →
      ViewsJournaled v' vsnaps ∧ ViewsAgrees v' v0) := by
  unfold parse.views.ModuleViews.rollback at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨m5, hm5, h⟩ := bind_eq_ok h
  obtain ⟨m6, hm6, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨v1, v2⟩, hv12, h⟩ := bind_eq_ok h
  obtain ⟨self1, hcv, h⟩ := bind_eq_ok h
  obtain ⟨hcur1, hpd1, how1, hcop1, hco1, hmod1, hart1, hcl1, hba1, hid1, hdr1, hord1, hnm1,
    hpar1, hrep1, hloc1, hlocG1, hlocF1, hmint1, hmintG1⟩ := views_clear_view_spec hcv
  have hRbJ : ∀ (vOut : parse.views.ModuleViews),
      vOut.modules = m → vOut.ordinals_by_name = m1 → vOut.artifacts = m2 →
      vOut.owner = m3 → vOut.declaration_rows = m4 → vOut.copies = m5 → vOut.copy_of = m6 →
      vOut.closures = b → vOut.identities = b1 → vOut.names = b2 →
      vOut.parents = b3 → vOut.repeated = b4 → vOut.base = mark.base →
      ∀ vsnaps v0, ViewsJournaled v (vsnaps ++ [v0]) →
        mark.closures = v0.closures.len → mark.repeated = v0.repeated.len → mark.base = v0.base →
        ViewsJournaled vOut vsnaps ∧ ViewsAgrees vOut v0 := by
    intro vOut e0 e1 e2 e3 e4 e5 e6 eb0 eb1 eb2 eb3 eb4 eba vsnaps v0 hj hmc hmr hmb
    obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, _⟩ := hj
    simp only [List.map_append, List.map_singleton] at j0 j1 j2 j3 j4 j5 j6
    obtain ⟨j0', s0, f0⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 j0 hm
    obtain ⟨j1', s1, f1⟩ := journaled_rollback _ _ _ _ lawfulKey_arcStr j1 hm1
    obtain ⟨j2', s2, f2⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 j2 hm2
    obtain ⟨j3', s3, f3⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 j3 hm3
    obtain ⟨j4', s4, f4⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 j4 hm4
    obtain ⟨j5', s5, f5⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 j5 hm5
    obtain ⟨j6', s6, f6⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 j6 hm6
    have hv0W : ViewsBaseLenWF v0 := hsw v0 (List.mem_append_right _ (List.mem_singleton_self _))
    have hRel0 : ViewsSnapRel v0 v :=
      (List.pairwise_append.mp hpw).2.2 v0 (List.mem_append_right _ (List.mem_singleton_self _))
        v (List.mem_singleton_self _)
    have hbb0 : b = v0.closures := base_truncate_restore hRel0.2.2.2.2.2.2.2.1 (hmc ▸ hb)
    have hbb1 : b1 = v0.identities := base_truncate_restore hRel0.2.2.2.2.2.2.2.2.1 ((hv0W.2.2.2.2.2.1.trans hmc.symm) ▸ hb1)
    have hbb2 : b2 = v0.names := base_truncate_restore hRel0.2.2.2.2.2.2.2.2.2.1 ((hv0W.2.2.2.2.2.2.1.trans hmc.symm) ▸ hb2)
    have hbb3 : b3 = v0.parents := base_truncate_restore hRel0.2.2.2.2.2.2.2.2.2.2.1 ((hv0W.2.2.2.2.2.2.2.trans hmc.symm) ▸ hb3)
    have hbb4 : b4 = v0.repeated := base_truncate_restore hRel0.2.2.2.2.2.2.2.2.2.2.2 (hmr ▸ hb4)
    have hf0Eq : vOut.modules.flat = v0.modules.flat := by rw [e0, f0, hRel0.1]
    have hf1Eq : vOut.ordinals_by_name.flat = v0.ordinals_by_name.flat := by rw [e1, f1, hRel0.2.1]
    have hf2Eq : vOut.artifacts.flat = v0.artifacts.flat := by rw [e2, f2, hRel0.2.2.1]
    have hf3Eq : vOut.owner.flat = v0.owner.flat := by rw [e3, f3, hRel0.2.2.2.1]
    have hf4Eq : vOut.declaration_rows.flat = v0.declaration_rows.flat := by rw [e4, f4, hRel0.2.2.2.2.1]
    have hf5Eq : vOut.copies.flat = v0.copies.flat := by rw [e5, f5, hRel0.2.2.2.2.2.1]
    have hf6Eq : vOut.copy_of.flat = v0.copy_of.flat := by rw [e6, f6, hRel0.2.2.2.2.2.2.1]
    have hpw0 : (vsnaps ++ [v0]).Pairwise ViewsSnapRel := (List.pairwise_append.mp hpw).1
    have hRelOut : ViewsSnapRel v0 vOut :=
      ⟨hf0Eq, hf1Eq, hf2Eq, hf3Eq, hf4Eq, hf5Eq, hf6Eq,
       by rw [eb0, hbb0]; exact BaseExtends.refl hv0W.1,
       by rw [eb1, hbb1]; exact BaseExtends.refl hv0W.2.1,
       by rw [eb2, hbb2]; exact BaseExtends.refl hv0W.2.2.1,
       by rw [eb3, hbb3]; exact BaseExtends.refl hv0W.2.2.2.1,
       by rw [eb4, hbb4]; exact BaseExtends.refl hv0W.2.2.2.2.1⟩
    refine ⟨⟨by rw [e0]; exact j0', by rw [e1]; exact j1', by rw [e2]; exact j2',
      by rw [e3]; exact j3', by rw [e4]; exact j4', by rw [e5]; exact j5', by rw [e6]; exact j6',
      ?_, fun s hs => hsw s (List.mem_append_left _ hs),
      by unfold ViewsBaseLenWF at hv0W ⊢; rw [eb0, eb1, eb2, eb3, eb4, hbb0, hbb1, hbb2, hbb3, hbb4]; exact hv0W⟩,
      ⟨fun k => by rw [e0]; exact map_get_snap _ _ _ _ _ _ (fun _ => rfl) lawfulEq_u32 (congrArg Prod.fst s0) (f0.trans hRel0.1) k,
       fun k => by rw [e3]; exact map_get_snap _ _ _ _ _ _ (fun _ => rfl) lawfulEq_u32 (congrArg Prod.fst s3) (f3.trans hRel0.2.2.2.1) k,
       fun k => by rw [e5]; exact map_get_snap _ _ _ _ _ _ (fun _ => rfl) lawfulEq_u32 (congrArg Prod.fst s5) (f5.trans hRel0.2.2.2.2.2.1) k,
       fun k => by rw [e6]; exact map_get_snap _ _ _ _ _ _ (fun _ => rfl) lawfulEq_u32 (congrArg Prod.fst s6) (f6.trans hRel0.2.2.2.2.2.2.1) k,
       fun k => by rw [e4]; exact map_get_snap _ _ _ _ _ _ (fun _ => rfl) lawfulEq_u32 (congrArg Prod.fst s4) (f4.trans hRel0.2.2.2.2.1) k,
       fun k => by rw [e2]; exact map_get_snap _ _ _ _ _ _ (fun _ => rfl) lawfulEq_u32 (congrArg Prod.fst s2) (f2.trans hRel0.2.2.1) k,
       eb0.trans hbb0, eb1.trans hbb1, eba.trans hmb⟩⟩
    rw [List.pairwise_append] at hpw0 ⊢
    refine ⟨hpw0.1, List.pairwise_singleton _ _, fun a ha b0 hb0 => ?_⟩
    simp only [List.mem_singleton] at hb0; subst hb0
    exact (hpw0.2.2 a ha v0 (List.mem_singleton_self _)).trans hRelOut
  cases hmCur : mark.current with
  | none =>
    have hv2Empty : v2.val = [] := by
      simp only [hmCur, core.option.Option.is_none, Option.isNone, ↓reduceIte] at hv12
      obtain ⟨_, -, hv12⟩ := bind_eq_ok hv12
      obtain ⟨v4, hv4, hv12⟩ := bind_eq_ok hv12
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hv12)
      unfold alloc.vec.Vec.clear at hv4
      cases Result.ok_injective hv4; rfl
    have hcurNone : self1.current = none := hcur1.trans hmCur
    have hs : core.option.Option.is_some self1.current = false := by rw [hcurNone]; rfl
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hcurNone, hlocF1, fun _ => ⟨by rw [hpd1]; exact hv2Empty, hloc1, hlocG1, hmint1, hmintG1⟩,
      (fun _ hc => by cases hc),
      hRbJ v' hmod1 hord1 hart1 how1 hdr1 hcop1 hco1 hcl1 hid1 hnm1 hpar1 hrep1 hba1⟩
  | some cur =>
    have hv2Eq : v2 = v.partial_definitions := by
      simp only [hmCur, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at hv12
      exact (Prod.mk.inj (Result.ok_injective hv12)).2.symm
    have hcurSome : self1.current = some cur := hcur1.trans hmCur
    have hs : core.option.Option.is_some self1.current = true := by rw [hcurSome]; rfl
    simp only [hs, ↓reduceIte] at h
    obtain ⟨⟨rSel, self2⟩, hsel, h⟩ := bind_eq_ok h
    unfold core.result.Result.expect at h
    cases rSel with
    | Err _ =>
      obtain ⟨_, hfail, _⟩ := bind_eq_ok h
      simp at hfail
    | Ok u =>
      cases u
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hself2Eq, _, hSelOk⟩ := select_all_views_frame hsel
      obtain ⟨hFlat2, hWin⟩ := hSelOk rfl
      have hcur2 : v'.current = some cur := by rw [hself2Eq]; exact hcurSome
      have hpd2 : v'.partial_definitions = v.partial_definitions := by
        rw [hself2Eq, hpd1]; exact hv2Eq
      have hmint2 : mapLenU32 v'.minted = Result.ok 0#usize := by rw [hself2Eq]; exact hmint1
      have hmintG2 : ∀ c, mapGetU32 v'.minted c = Result.ok none := fun c => by
        rw [hself2Eq]; exact hmintG1 c
      refine ⟨hcur2, hFlat2, (fun hc => by cases hc), fun cur' hcurEq => ?_,
        hRbJ v' (by rw [hself2Eq]; exact hmod1) (by rw [hself2Eq]; exact hord1)
          (by rw [hself2Eq]; exact hart1) (by rw [hself2Eq]; exact how1)
          (by rw [hself2Eq]; exact hdr1) (by rw [hself2Eq]; exact hcop1)
          (by rw [hself2Eq]; exact hco1) (by rw [hself2Eq]; exact hcl1)
          (by rw [hself2Eq]; exact hid1) (by rw [hself2Eq]; exact hnm1)
          (by rw [hself2Eq]; exact hpar1) (by rw [hself2Eq]; exact hrep1)
          (by rw [hself2Eq]; exact hba1)⟩
      cases Option.some.inj hcurEq
      refine ⟨self1, hcurSome, hpd1.trans hv2Eq, hlocF1, hmint1, hmintG1, hsel, hpd2, hmint2, hmintG2,
        (fun d c hl => by
          have hw := hWin d c hl
          refine ⟨hw.1, ?_⟩
          unfold SelectWinner parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hw ⊢
          rw [hself2Eq]; exact hw.2),
        fun vsnaps v0 hj hmc hmr hmb =>
          (hRbJ self1 hmod1 hord1 hart1 how1 hdr1 hcop1 hco1 hcl1 hid1 hnm1 hpar1 hrep1 hba1
            vsnaps v0 hj hmc hmr hmb).2⟩

/-- `ModuleViews.rollback` to a mark taken outside a view (`mark.current = none`) leaves no active
view (`v'.current = none`), empties `partial_definitions`, and resets `local` and `minted` to empty. -/
theorem views_rollback_no_mod {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark}
    (hm : mark.current = none)
    (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v') :
    v'.current = none ∧
    v'.partial_definitions.val = [] ∧
    mapLenU32 v'.«local» = Result.ok 0#usize ∧
    (∀ d, mapGetU32 v'.«local» d = Result.ok none) ∧
    v'.«local».flat = none ∧
    mapLenU32 v'.minted = Result.ok 0#usize ∧
    (∀ c, mapGetU32 v'.minted c = Result.ok none) := by
  obtain ⟨hcur, hFlat, hNone, _, _⟩ := views_rollback_general h
  obtain ⟨hpd, hloc, hlocG, hmint, hmintG⟩ := hNone hm
  exact ⟨hcur.trans hm, hpd, hloc, hlocG, hFlat, hmint, hmintG⟩

/-- True storage law for `settle_batch`'s `Result::map_err` diagnostic error importer
(`parse.rs:2031-2034`, `error.rs:366-384`):
- on `.Ok ()`, the error-import closure does not run (`r = .Ok ()` and `t' = t`);
- on `.Err e`, `err.import(&mut self.t)` only appends re-interned diagnostic terms/levels into `t`,
  preserving `StoreOK`, `LevelArenaWF`, `InstOK` and extending `arenaVals` as prefixes (`<+:`). -/
def MapErrTermsExtendsLaw : Prop :=
  MapErrOkLaw ∧
  ∀ (r : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (t : parse.Input.settle_batch.closure)
    (r' : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (t' : parse.Input.settle_batch.closure),
    core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (r', t') →
    (r' = .Ok () → r = .Ok () ∧ t' = t) ∧
    (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaVals t.scope.nodes <+: arenaVals t'.scope.nodes ∧
      arenaVals t.scope.«meta» <+: arenaVals t'.scope.«meta» ∧
      arenaVals t.u.levels <+: arenaVals t'.u.levels)

theorem MapErrTermsExtendsLaw.toMapErrOk (h : MapErrTermsExtendsLaw) : MapErrOkLaw :=
  h.1

theorem MapErrTermsExtendsLaw.toOkPair (h : MapErrTermsExtendsLaw) :
    ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t :=
  fun r t t' hm => (h.2 r t (.Ok ()) t' hm).1 rfl

private theorem transaction_ready_spec (inp : parse.Input)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.transaction_ready inp = Result.ok r) :
    (inp.transaction_failed = true → ∃ e, r = .Err e) ∧
    (r = .Ok () → inp.transaction_failed = false) := by
  unfold parse.transaction.Input.transaction_ready at h
  cases htf : inp.transaction_failed with
  | false =>
    simp only [htf, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fun hc => by cases hc), fun _ => rfl⟩
  | true =>
    simp only [htf, ↓reduceIte] at h
    obtain ⟨e, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ => ⟨e, rfl⟩, fun hc => by cases hc⟩

private theorem recheck_frame_fields {inp inp' : parse.Input} {batch : parse.PendingBatch}
    {seen : Slice Bool} {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (h : parse.Input.recheck inp batch seen before = Result.ok (o, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.env = inp.env ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch := by
  unfold parse.Input.recheck at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, _⟩, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ =>
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Err _ =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem recheck_terms_preserves (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {batch : parse.PendingBatch}
    {seen : Slice Bool} {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (h : parse.Input.recheck inp batch seen before = Result.ok (o, inp')) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels := by
  unfold parse.Input.recheck at h
  obtain ⟨t, hfr, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨terms, lease⟩, t1⟩, hfk, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, _⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o0 back hg => hArc x o0 back hg) hfr
  obtain ⟨_, _, _, hok1, hlw1, hinst1, _, _, _, hcn1, hcm1, hcl1, _⟩ :=
    terms_fork_leased_ok hokF hlwF hinstF hfk
  have finishRetire : ∀ {t2 : term.Terms}, term.Terms.retire t1 lease = Result.ok t2 →
      StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
      arenaVals t2.scope.nodes = arenaVals inp.t.scope.nodes ∧
      arenaVals t2.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
      arenaVals t2.u.levels = arenaVals inp.t.u.levels := by
    intro t2 hret
    obtain ⟨hok2, hlw2, hinst2, _, _, hcn2, hcm2, hcl2⟩ := terms_retire_ok hok1 hlw1 hinst1 hret
    exact ⟨hok2, hlw2, hinst2,
      arenaVals_eq_of_cells hok.terms.nodesWF hok2.terms.nodesWF (fun k => (hcn2 k).trans ((hcn1 k).trans (hcnF k))),
      arenaVals_eq_of_cells hok.terms.metasWF hok2.terms.metasWF (fun k => (hcm2 k).trans ((hcm1 k).trans (hcmF k))),
      arenaVals_eq_of_cells hlw.mem hlw2.mem (fun k => (hcl2 k).trans ((hcl1 k).trans (hclF k)))⟩
  cases r with
  | Ok _ =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t2, hret, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact finishRetire hret
  | Err _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t2, hret, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact finishRetire hret

private theorem settle_batch_loop_terms_preserves (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms) (b : Bool)
      (v : alloc.vec.Vec nbe.Store) (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store) (seen' : alloc.vec.Vec Bool)
      (earliest' panic1' : Option (Usize × (error_ast.Error error.Diagnostic))),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 =
        Result.ok (t', b', v', seen', earliest', panic1') →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
      arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧
      arenaVals t'.u.levels = arenaVals t.u.levels := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' earliest' panic1' hok hlw hinst h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, _⟩ := hinj
    exact ⟨hok, hlw, hinst, rfl, rfl, rfl⟩
  | some d =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t1, hret, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hlw1, hinst1, _, _, hcn1, hcm1, hcl1⟩ := terms_retire_ok hok hlw hinst hret
    obtain ⟨⟨_, _, _, _, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨hok', hlw', hinst', hN', hM', hL'⟩ :=
      ih iter1 t1 _ _ _ _ _ t' b' v' seen' earliest' panic1' hok1 hlw1 hinst1 h
    exact ⟨hok', hlw', hinst',
      hN'.trans (arenaVals_eq_of_cells hok.terms.nodesWF hok1.terms.nodesWF hcn1),
      hM'.trans (arenaVals_eq_of_cells hok.terms.metasWF hok1.terms.metasWF hcm1),
      hL'.trans (arenaVals_eq_of_cells hlw.mem hlw1.mem hcl1)⟩

private theorem release_batch_frame_fields {inp inp' : parse.Input} {batch : parse.PendingBatch}
    (h : parse.Input.release_batch inp batch = Result.ok inp') :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.t = inp.t ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    env.Environment.retire_snapshot inp.env batch.snapshot = Result.ok inp'.env := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩

/-- `parse.Input.finish` preserves term-store invariants, extends `arenaVals` as prefixes (`<+:`),
and preserves `EnvJournaled`, `InMemoryArenaWF`, and `views` / `root` / `context` / `generations` /
`transaction` even when `inp.pending` and `inp.pending_batch` are non-empty and workers return
`.Err` or panic (and `err.import(&mut self.t)` appends diagnostic terms/levels into `t`). -/
private theorem finish_any_result_preserves (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsExtendsLaw)
    {inp inp' : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    arenaVals inp.t.scope.nodes <+: arenaVals inp'.t.scope.nodes ∧
    arenaVals inp.t.scope.«meta» <+: arenaVals inp'.t.scope.«meta» ∧
    arenaVals inp.t.u.levels <+: arenaVals inp'.t.u.levels ∧
    InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, self0⟩, hsb, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hsb
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hsb
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨_, v1⟩, htake, hsb⟩ := bind_eq_ok hsb
  have hv1Empty : v1.val = [] := by
    unfold core.mem.take at htake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
    rfl
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨t1, _, _, _, _, _⟩, hloop, hsb⟩ := bind_eq_ok hsb
  obtain ⟨hok1, hlw1, hinst1, hN1, hM1, hL1⟩ :=
    settle_batch_loop_terms_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok hlw hinst hloop
  obtain ⟨⟨self1, batch1, verdict⟩, hbr, hsb⟩ := bind_eq_ok hsb
  have h1 : self1.root = inp.root ∧ self1.context = inp.context ∧ self1.generations = inp.generations ∧
      self1.views = inp.views ∧ self1.transaction = inp.transaction ∧
      self1.env = inp.env ∧ self1.pending.val = [] ∧ self1.pending_batch = none ∧
      StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
      arenaVals self1.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
      arenaVals self1.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
      arenaVals self1.t.u.levels = arenaVals inp.t.u.levels := by
    split at hbr
    · split at hbr
      · iterate 3 obtain ⟨_, -, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
      · obtain ⟨⟨self2, _, _⟩, hbr2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        split at hbr2
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
        · split at hbr2
          · split at hbr2
            · obtain ⟨⟨_, self3⟩, hrec, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨_, -, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              obtain ⟨hr, hc, hg, hv, ht, hev, hp3, hpb3⟩ := recheck_frame_fields hrec
              obtain ⟨hok3, hlw3, hinst3, hN3, hM3, hL3⟩ :=
                recheck_terms_preserves hArc hok1 hlw1 hinst1 hrec
              exact ⟨hr, hc, hg, hv, ht, hev, by rw [hp3]; exact hv1Empty, hpb3,
                hok3, hlw3, hinst3, hN3.trans hN1, hM3.trans hM1, hL3.trans hL1⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
  obtain ⟨hr1, hc1, hg1, hv1, ht1, hev1, hp1, hpb1, hokS1, hlwS1, hinstS1, hNS1, hMS1, hLS1⟩ := h1
  cases batch1 with
  | none =>
    obtain ⟨⟨_, c⟩, hme, hsb⟩ := bind_eq_ok hsb
    obtain ⟨hokC, hlwC, hinstC, hNC, hMC, hLC⟩ := (hMapErr.2 verdict self1.t _ c hme).2 hokS1 hlwS1 hinstS1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
    exact ⟨hr1, hc1, hg1, hv1, ht1, hp1, hpb1, hokC, hlwC, hinstC,
      by rw [← hNS1]; exact hNC, by rw [← hMS1]; exact hMC, by rw [← hLS1]; exact hLC,
      by rw [hev1]; exact hwfN, by rw [hev1]; exact hwfK, fun _ hj => by rw [hev1]; exact hj⟩
  | some batch2 =>
    obtain ⟨self2, hrel, hsb⟩ := bind_eq_ok hsb
    obtain ⟨⟨_, c⟩, hme, hsb⟩ := bind_eq_ok hsb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
    obtain ⟨hr2, hc2, hg2, hv2, ht2, htt2, hp2, hpb2, hret⟩ := release_batch_frame_fields hrel
    obtain ⟨hokC, hlwC, hinstC, hNC, hMC, hLC⟩ :=
      (hMapErr.2 verdict self2.t _ c hme).2 (by rw [htt2]; exact hokS1) (by rw [htt2]; exact hlwS1)
        (by rw [htt2]; exact hinstS1)
    rw [hev1] at hret
    have hretEnv : InMemoryArenaWF self2.env.names ∧ InMemoryArenaWF self2.env.name_keys ∧
        ∀ snaps, EnvJournaled inp.env snaps → EnvJournaled self2.env snaps := by
      obtain ⟨hdec, hnm, hni, _, _, _, _, _, hcn, hck⟩ := retire_snapshot_framing hret
      unfold env.Environment.retire_snapshot at hret
      obtain ⟨a, ha, hret⟩ := bind_eq_ok hret
      obtain ⟨a1, ha1, hret⟩ := bind_eq_ok hret
      obtain ⟨_, -, hret⟩ := bind_eq_ok hret
      obtain ⟨_, -, hret⟩ := bind_eq_ok hret
      have hretEq := Result.ok_injective hret
      have hwfRet : ∀ {α : Type} {ar ar' : verified_arena.Arena α} {l : verified_arena.ArenaLease},
          InMemoryArenaWF ar → verified_arena.Arena.retire ar l = Result.ok ar' →
          InMemoryArenaWF ar' ∧ arenaVals ar' = arenaVals ar := by
        intro α ar ar' l hwf hr0
        unfold verified_arena.Arena.retire at hr0
        obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
        obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
        cases Result.ok_injective hr0
        exact ⟨⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩, rfl⟩
      obtain ⟨hwN', hvN'⟩ := hwfRet hwfN ha
      obtain ⟨hwK', hvK'⟩ := hwfRet hwfK ha1
      refine ⟨by rw [← hretEq]; exact hwN', by rw [← hretEq]; exact hwK', fun snaps hj => ?_⟩
      obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hj
      rw [← hretEq]
      refine ⟨j1, j2, j3, j4, j5, j6, ?_⟩
      rw [List.pairwise_append] at j7 ⊢
      refine ⟨j7.1, List.pairwise_singleton _ _, fun e he e' he' => ?_⟩
      simp only [List.mem_singleton] at he'
      subst he'
      obtain ⟨h1, h2⟩ := j7.2.2 e he inp.env (List.mem_singleton_self _)
      exact ⟨by dsimp only; rw [hvN']; exact h1, by dsimp only; rw [hvK']; exact h2⟩
    exact ⟨hr2.trans hr1, hc2.trans hc1, hg2.trans hg1, hv2.trans hv1, ht2.trans ht1,
      by rw [hp2]; exact hp1, hpb2.trans hpb1,
      hokC, hlwC, hinstC,
      by rw [← hNS1, ← htt2]; exact hNC, by rw [← hMS1, ← htt2]; exact hMC,
      by rw [← hLS1, ← htt2]; exact hLC,
      hretEnv.1, hretEnv.2.1, hretEnv.2.2⟩

private theorem settle_batch_frame_fields {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.settle_batch inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.settle_batch at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hbr, h⟩ := bind_eq_ok h
  have h1 : self1.root = inp.root ∧ self1.context = inp.context ∧ self1.generations = inp.generations ∧
      self1.views = inp.views ∧ self1.transaction = inp.transaction := by
    split at hbr
    · split at hbr
      · iterate 3 obtain ⟨_, -, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨⟨self2, _, _⟩, hbr2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        split at hbr2
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · split at hbr2
          · split at hbr2
            · obtain ⟨⟨_, self3⟩, hrec, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨_, -, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              obtain ⟨hr, hc, hg, hv, ht, _, _, _⟩ := recheck_frame_fields hrec
              exact ⟨hr, hc, hg, hv, ht⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases batch1 with
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | some batch2 =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hr2, hc2, hg2, hv2, ht2, _, _, _, _⟩ := release_batch_frame_fields hrel
    exact ⟨hr2.trans h1.1, hc2.trans h1.2.1, hg2.trans h1.2.2.1, hv2.trans h1.2.2.2.1, ht2.trans h1.2.2.2.2⟩

private theorem finish_frame_fields {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.finish at h
  obtain ⟨⟨_, self1⟩, hsb, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hr, hc, hg, hv, ht⟩ := settle_batch_frame_fields hsb
  exact ⟨hr, hc, hg, hv, ht⟩

private theorem join_abandoned_loop_frame_fields :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (inp inp' : parse.Input),
      parse.Input.join_abandoned_loop iter inp = Result.ok inp' →
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter inp inp' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | some _ =>
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, store, _, _, _⟩, -, h⟩ := bind_eq_ok h
    cases store with
    | none =>
      have ⟨hv, ht⟩ := ih iter1 _ inp' h
      exact ⟨hv, ht⟩
    | some _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have ⟨hv, ht⟩ := ih iter1 _ inp' h
      exact ⟨hv, ht⟩

private theorem dispatch_loop_frame_fields {W T1 : Type}
    (i1 : core.ops.function.FnOnce W Unit (((core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))) × nbe.Store × Bool × Bool × (alloc.vec.Vec (Usize × Usize))) × Bool))
    (i2 : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W) :
    ∀ (iter : core.ops.range.Range Usize) (inp inp' : parse.Input) (work : T1)
      (dispatched : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String),
      parse.Input.dispatch_loop i1 i2 iter inp work dispatched = Result.ok (r, inp') →
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp inp' work dispatched r h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl⟩
  | some _ =>
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨rr, -, h⟩ := bind_eq_ok h
    cases rr with
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have ⟨hv, ht⟩ := ih iter1 _ inp' _ _ r h
      exact ⟨hv, ht⟩
    | Err _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨self1, hj, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold parse.Input.join_abandoned at hj
      obtain ⟨it, -, hj⟩ := bind_eq_ok hj
      have ⟨hv, ht⟩ := join_abandoned_loop_frame_fields it _ self1 hj
      exact ⟨hv, ht⟩

private theorem submit_jobs_frame_fields {inp inp' : parse.Input} {budget : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.submit_jobs inp budget = Result.ok (r, inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.submit_jobs at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
  iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, disp⟩, hdisp, h⟩ := bind_eq_ok h
  have h1 : self1.views = inp.views ∧ self1.transaction = inp.transaction := by
    split at hdisp
    · obtain ⟨⟨_, self2⟩, hd, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      unfold parse.Input.dispatch at hd
      have ⟨hv, ht⟩ := dispatch_loop_frame_fields _ _ _ _ self2 _ _ _ hd
      exact ⟨hv, ht⟩
    · iterate 3 obtain ⟨_, -, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨⟨_, self2⟩, hd, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      unfold parse.Input.dispatch at hd
      have ⟨hv, ht⟩ := dispatch_loop_frame_fields _ _ _ _ self2 _ _ _ hd
      exact ⟨hv, ht⟩
  cases disp with
  | Ok _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | Err _ =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, _, _, hv2, ht2, _, _, _, _⟩ := release_batch_frame_fields hrel
    exact ⟨hv2.trans h1.1, ht2.trans h1.2⟩

private theorem submit_frame_fields {inp inp' : parse.Input} {budget : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.submit inp budget = Result.ok (r, inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have h1 := finish_frame_fields hfin
  cases r0 with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
  | Ok _ =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
    | false =>
      obtain ⟨⟨_, self2⟩, hsub, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hv2, ht2⟩ := submit_jobs_frame_fields hsub
      exact ⟨hv2.trans h1.2.2.2.1, ht2.trans h1.2.2.2.2⟩

private theorem flush_frame_fields {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush inp = Result.ok (r, inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, -, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl⟩
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨hv1, ht1⟩ := submit_frame_fields hsub
    obtain ⟨⟨r2, c⟩, hand, h⟩ := bind_eq_ok h
    have h2 : c.views = self1.views ∧ c.transaction = self1.transaction := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand
      obtain ⟨⟨_, _, _⟩, hinner, hand⟩ := bind_eq_ok hand
      cases r1 with
      | Err _ =>
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
        exact ⟨rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, c2⟩, hcall, hinner⟩ := bind_eq_ok hinner
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
        obtain ⟨⟨_, s2⟩, hfin2, hcall⟩ := bind_eq_ok hcall
        have hf2 := finish_frame_fields hfin2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
        exact ⟨hf2.2.2.2.1, hf2.2.2.2.2⟩
    obtain ⟨res, -, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨h2.1.trans hv1, h2.2.trans ht1⟩
    | false =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨h2.1.trans hv1, h2.2.trans ht1⟩

/-- `parse.transaction.Input.rollback` leaves `inp` completely unchanged on `.Err e`. -/
theorem input_rollback_err_unchanged {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {e : error_ast.Error error.Diagnostic}
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Err e, inp')) :
    inp' = inp := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | Ok _ =>
    iterate 16 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- Extra physical fields preserved/reset by a successful `parse.transaction.Input.rollback`
(including `inp'.context_reset = true`!). -/
theorem input_rollback_extra_fields {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    inp'.root = inp.root ∧
    inp'.context = inp.context ∧
    inp'.context_reset = true ∧
    inp'.generations = inp.generations ∧
    inp'.stores.val = [] ∧
    (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') ∧
    FingerprintsValidFor inp' inp'.fingerprints := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨⟨_, self1⟩, hfin, h⟩ := bind_eq_ok h
    obtain ⟨hroot1, hctx1, hgen1, _, _⟩ := finish_frame_fields hfin
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨self2, hclr, h⟩ := bind_eq_ok h
    have hClrSpec : self2.root = self1.root ∧ self2.context = self1.context ∧
        self2.context_reset = true ∧ self2.generations = self1.generations ∧
        self2.stores.val = [] ∧ (∀ W' ev', StoreInv W' Ghost.init self2.checks ev') := by
      unfold parse.transaction.Input.clear_checking_stores at hclr
      obtain ⟨sv, hsv, hclr⟩ := bind_eq_ok hclr
      obtain ⟨sc, hsc, hclr⟩ := bind_eq_ok hclr
      cases Result.ok_injective hclr
      have hsvE : sv.val = [] := by unfold alloc.vec.Vec.clear at hsv; cases Result.ok_injective hsv; rfl
      exact ⟨rfl, rfl, rfl, rfl, hsvE, fun W' ev' => (store_default_inv hsc).1⟩
    obtain ⟨hs2Root, hs2Ctx, hs2Cr, hs2Gen, hStE, hChk⟩ := hClrSpec
    obtain ⟨t, -, h⟩ := bind_eq_ok h
    obtain ⟨t1, -, h⟩ := bind_eq_ok h
    obtain ⟨self3, hff, h⟩ := bind_eq_ok h
    have hffSpec : self3.root = self2.root ∧ self3.context = self2.context ∧
        self3.context_reset = self2.context_reset ∧ self3.generations = self2.generations ∧
        self3.stores = self2.stores ∧ self3.checks = self2.checks ∧
        ∀ f0, self3.fingerprints = f0 → ∀ inp0 : parse.Input, FingerprintsValidFor inp0 f0 := by
      unfold declaration.identical.Input.forget_fingerprints at hff
      obtain ⟨f, hf, hff⟩ := bind_eq_ok hff
      cases Result.ok_injective hff
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun f0 hf0 inp0 => hf0 ▸ FingerprintsValidFor.empty hf⟩
    obtain ⟨hs3Root, hs3Ctx, hs3Cr, hs3Gen, hs3St, hs3Chk, hs3Fp⟩ := hffSpec
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨im, -, h⟩ := bind_eq_ok h
    obtain ⟨im1, -, h⟩ := bind_eq_ok h
    obtain ⟨im2, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨iter, v1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v2, -, h⟩ := bind_eq_ok h
    obtain ⟨v3, -, h⟩ := bind_eq_ok h
    obtain ⟨v4, -, h⟩ := bind_eq_ok h
    obtain ⟨v5, -, h⟩ := bind_eq_ok h
    obtain ⟨mv, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hs3Root.trans (hs2Root.trans hroot1), hs3Ctx.trans (hs2Ctx.trans hctx1),
      hs3Cr.trans hs2Cr, hs3Gen.trans (hs2Gen.trans hgen1),
      by dsimp only; rw [hs3St]; exact hStE,
      by dsimp only; rw [hs3Chk]; exact hChk,
      hs3Fp _ rfl _⟩

/-- **Headline Theorem (General `M4InputCoupled` Rollback Soundness):**
restores full `M4InputCoupled`, `WorldAgreesC`, `EnvJournaled`, and `ViewsJournaled` on
`parse.transaction.Input.rollback`:
- uses true `MapErrTermsExtendsLaw` (supporting `err.import(&mut self.t)` prefix growth during
  failing worker settlement before `Terms::rewind`),
- uses the strengthened `EffectiveCtx` (so `hCWA` is achievable both when `inpC.context_reset = false`
  and when `inpC.context_reset = true`, and inductively composable across chains of rollbacks!),
- uses `ViewsJournaled` to derive `owner`/`includes`/`modules`/`copies`/`copy_of`/`artifacts`
  restoration on `inp'` with ZERO output assumptions on `inp'`,
- works even when `inp.pending` and `inp.pending_batch` are non-empty and workers fail or panic,
- handles BOTH `cp.views.current = none` and nested active-view rollback `cp.views.current = some cur`. -/
theorem m4_input_rollback_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsExtendsLaw)
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {v0 : parse.views.ModuleViews}
    {vsnaps : List parse.views.ModuleViews} {T : M4Target} {hE₀ : EnvWF T.base.E}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hCC : inpC.env.checking_cache = none)
    (hCCoupled : M4InputCoupled inpC T)
    (hCNotFail : inpC.transaction_failed = false)
    (hCJobsEmpty : inpC.jobs.val = [])
    (hCPbNone : inpC.pending_batch = none)
    (hCSync : inpC.context_reset = false → ContextSynced inpC)
    (hCWA : ∃ ctxC, EffectiveCtx inpC ctxC ∧
      WorldAgreesC (staticWorld inpC.t inpC.env ctxC ctxC.known) T.base.g T.base.K
        (T.toLogicalWorld inpC hE₀))
    (hrootEq : inp.root = inpC.root)
    (hliveInp : inp.context.live = false)
    (hgenLeInp : inp.context.generation.val ≤ inp.generations.val)
    (hgenGe : inpC.generations.val ≤ inp.generations.val)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names)
    (hvj : ViewsJournaled inp.views (vsnaps ++ [v0])) (hvag0 : ViewsAgrees inpC.views v0)
    (hcpCur : cp.views.current = inpC.views.current)
    (hcpClo : cp.views.closures = v0.closures.len)
    (hcpRep : cp.views.repeated = v0.repeated.len)
    (hcpBase : cp.views.base = v0.base)
    -- Pure pre-state condition for nested active-view rollback (vacuous when `cp.views.current = none`):
    (hActive : ∀ cur, cp.views.current = some cur →
      inp.views.partial_definitions = inpC.views.partial_definitions ∧
      ∀ (i : Nat) text, synthetic.SPELLINGS.val[i]? = some text →
        ∀ n, nameGet inpC.env text = Result.ok (some n) →
          mapGetU32 inpC.views.«local» n = Result.ok none ∧
          mapGetU32Vec inpC.views.copies n = Result.ok none)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    M4InputCoupled inp' T ∧
    (∃ ctx', EffectiveCtx inp' ctx' ∧
      WorldAgreesC (staticWorld inp'.t inp'.env ctx' ctx'.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) ∧
    EnvJournaled inp'.env snaps ∧
    EnvAgrees inp'.env inpC.env ∧
    ViewsJournaled inp'.views vsnaps ∧
    ViewsAgrees inp'.views inpC.views ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.views.current = cp.views.current ∧
    inp'.context_reset = true ∧
    (cp.views.current = none → inp'.views.partial_definitions.val = []) ∧
    (∀ cur, cp.views.current = some cur →
      ∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
        c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
    inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
    inp'.env.checking_cache = none ∧
    arenaVals inp'.t.scope.nodes = arenaVals inpC.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inpC.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels := by
  obtain ⟨rowsC, ctxC, hrootC, hokC, hlwC, hinstC, hntC, hEffC, _, _, hEC, hknOKC, hPmcC, hVrcC, _,
    _, _, _, _, _, hCovC⟩ := hCCoupled
  simp only [hCNotFail, ↓reduceIte] at hCovC
  obtain ⟨ctxW, hEffW, hWAW⟩ := hCWA
  have hWA0 : WorldAgreesC (staticWorld inpC.t inpC.env ctxC ctxC.known) T.base.g T.base.K
      (T.toLogicalWorld inpC hE₀) := by
    rw [effectiveCtx_staticWorld_unique hEffC hEffW]; exact hWAW
  have hCore : StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      arenaVals inp'.t.scope.nodes = arenaVals inpC.t.scope.nodes ∧
      arenaVals inp'.t.scope.«meta» = arenaVals inpC.t.scope.«meta» ∧
      arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels ∧
      EnvJournaled inp'.env snaps ∧ EnvAgrees inp'.env e0 ∧
      InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
      inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views := by
    have hrb := h
    unfold parse.transaction.Input.rollback at hrb
    obtain ⟨r, -, hrb⟩ := bind_eq_ok hrb
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hrb)).1
    | Ok _ =>
      obtain ⟨⟨_, self1⟩, hfin, hrb⟩ := bind_eq_ok hrb
      obtain ⟨_, _, _, hvw1, _, hp1, hpb1, hok1, hlw1, hinst1, hN1, hM1, hL1, hwfN1, hwfK1, hj1⟩ :=
        finish_any_result_preserves hArc hMapErr hok hlw hinst hwfN hwfK hfin
      obtain ⟨v, hv, hrb⟩ := bind_eq_ok hrb
      have hvE : v.val = [] := by unfold alloc.vec.Vec.clear at hv; cases Result.ok_injective hv; rfl
      obtain ⟨self2, hcl, hrb⟩ := bind_eq_ok hrb
      obtain ⟨t, hfr, hrb⟩ := bind_eq_ok hrb
      obtain ⟨t1, hrw, hrb⟩ := bind_eq_ok hrb
      obtain ⟨self3, hff, hrb⟩ := bind_eq_ok hrb
      obtain ⟨e, he, hrb⟩ := bind_eq_ok hrb
      obtain ⟨im, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨im1, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨im2, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨⟨iter, v1⟩, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v2, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v3, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v4, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v5, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨mv, hmv, hrb⟩ := bind_eq_ok hrb
      obtain ⟨-, hev⟩ := Prod.mk.inj (Result.ok_injective hrb)
      have hclF : self2.t = self1.t ∧ self2.env = self1.env ∧ self2.views = self1.views ∧
          self2.pending = self1.pending ∧ self2.pending_batch = self1.pending_batch ∧ self2.jobs = v := by
        unfold parse.transaction.Input.clear_checking_stores at hcl
        obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
        obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
        cases Result.ok_injective hcl
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hffF : self3.t = t1 ∧ self3.env = self2.env ∧ self3.views = self2.views ∧
          self3.pending = self2.pending ∧ self3.pending_batch = self2.pending_batch ∧ self3.jobs = self2.jobs := by
        unfold declaration.identical.Input.forget_fingerprints at hff
        obtain ⟨_, -, hff⟩ := bind_eq_ok hff
        cases Result.ok_injective hff
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hevF : inp'.t = t1 ∧ inp'.env = e ∧ inp'.views = mv ∧
          inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
          inp'.pending = self3.pending ∧ inp'.pending_batch = self3.pending_batch ∧ inp'.jobs = self3.jobs := by
        rw [← hev]
        exact ⟨hffF.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hclF.1] at hfr
      rw [hffF.2.1, hclF.2.1] at he
      rw [hffF.1, hffF.2.2.1, hclF.2.2.1] at hmv
      obtain ⟨hmN, hmL⟩ := terms_checkpoint_spec hcp
      have hn0 : cp.names.val = (arenaVals e0.names).length := by
        rw [hn, ← arenaVals_length hntC.1, hag0.2.2.2.2.2.2.1]
      have hnk0 : cp.names.val = (arenaVals e0.name_keys).length := by
        rw [hn, hntC.2.2.1, ← arenaVals_length hntC.2.1, hag0.2.2.2.2.2.2.2]
      obtain ⟨hokF, hlwF, -, hcnF, hcmF, hclF', -⟩ :=
        terms_freeze_ok hok1 hlw1 hinst1 (fun x o0 back hg => hArc x o0 back hg) hfr
      have hvN := arenaVals_eq_of_cells hok1.terms.nodesWF hokF.terms.nodesWF hcnF
      have hvM := arenaVals_eq_of_cells hok1.terms.metasWF hokF.terms.metasWF hcmF
      have hvL := arenaVals_eq_of_cells hlw1.mem hlwF.mem hclF'
      obtain ⟨hok', hlw', hinst', hN, hM, hL⟩ := terms_rewind_restores hArc hokC hlwC hokF hlwF
        (by rw [hvN]; exact hpN.trans hN1) (by rw [hvM]; exact hpM.trans hM1)
        (by rw [hvL]; exact hpL.trans hL1) hmN hmL hrw
      obtain ⟨hj', hag, hwN', hwK', hC⟩ :=
        env_rollback_journaled hArc (hj1 _ hj) hwfN1 hwfK1 hn0 hnk0 he
      have hmv' : parse.views.ModuleViews.rollback inp.views t1 e cp.views = Result.ok mv := by
        rw [← hvw1]; exact hmv
      exact ⟨by rw [hevF.1]; exact hok', by rw [hevF.1]; exact hlw', by rw [hevF.1]; exact hinst',
        by rw [hevF.1]; exact hN, by rw [hevF.1]; exact hM, by rw [hevF.1]; exact hL,
        by rw [hevF.2.1]; exact hj', by rw [hevF.2.1]; exact hag,
        by rw [hevF.2.1]; exact hwN', by rw [hevF.2.1]; exact hwK', by rw [hevF.2.1]; exact hC,
        hevF.2.2.2.1, hevF.2.2.2.2.1,
        by rw [hevF.2.2.2.2.2.1, hffF.2.2.2.1, hclF.2.2.2.1]; exact hp1,
        by rw [hevF.2.2.2.2.2.2.1, hffF.2.2.2.2.1, hclF.2.2.2.2.1]; exact hpb1,
        by rw [hevF.2.2.2.2.2.2.2, hffF.2.2.2.2.2, hclF.2.2.2.2.2]; exact hvE,
        by rw [hevF.1, hevF.2.1, hevF.2.2.1]; exact hmv'⟩
  obtain ⟨hok', hlw', hinst', hN, hM, hL, hj', hag', hwN', hwK', hcc', htx', htf', hp', hpb', hjb', hvw'⟩ := hCore
  have hagC : EnvAgrees inp'.env inpC.env := hag'.trans hag0.symm
  have hcN := arenaCell_agree hokC.terms.nodesWF hok'.terms.nodesWF hN
  have hcM := arenaCell_agree hokC.terms.metasWF hok'.terms.metasWF hM
  have hcL := arenaCell_agree hlwC.mem hlw'.mem hL
  have hlL := arenaLen_agree hlwC.mem hlw'.mem hL
  have hE' : EnvOK inp'.t inp'.env ctxC rowsC := hEC.agree hcN hlL hagC (.inl hcc') hwN'
  have hnt' : NameTablesOK inp'.env := NameTablesOK.agree hntC hagC hwN' hwK'
  obtain ⟨hroot', hctx', hcr', hgen', hst', hchk', hfp'⟩ := input_rollback_extra_fields h
  obtain ⟨hcur', hLocFlat', hRbNone, hRbSome, hRbVJ⟩ := views_rollback_general hvw'
  obtain ⟨hvj', hvag0'⟩ := hRbVJ vsnaps v0 hvj hcpClo hcpRep hcpBase
  have hvagC : ViewsAgrees inp'.views inpC.views := hvag0'.trans hvag0.symm
  have hcurEqC : inp'.views.current = inpC.views.current := hcur'.trans hcpCur
  have hTot' : ViewsMapsTotal inp' :=
    ⟨hLocFlat',
     fun text => by rw [nameGet_agree hagC text]; exact hVrcC.2.2.2.1 text,
     fun n => by rw [hvagC.2.1 n]; exact hVrcC.2.2.2.2.1 n,
     fun cur hc => by rw [hvagC.2.2.2.2.2.2.1]; exact hVrcC.2.2.2.2.2.1 cur (hcurEqC.symm.trans hc),
     by rw [hvagC.2.2.2.2.2.2.1]; exact hVrcC.2.2.2.2.2.2⟩
  have hSpEqC : ∀ (i : Nat) text, synthetic.SPELLINGS.val[i]? = some text →
      parse.views.Input.spelling inp' text = parse.views.Input.spelling inpC text := by
    intro i text ht0
    unfold parse.views.Input.spelling env.Environment.impl.name_map env.Environment.impl.decls
    simp only [alloc.sync.Arc.deref, bind_ok]
    have hng : storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
        Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str) inp'.env.name_map text =
        storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
        Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str) inpC.env.name_map text :=
      nameGet_agree hagC text
    rw [hng]
    obtain ⟨oG, hoG⟩ := hVrcC.2.2.2.1 text
    simp only [nameGet, alloc.sync.Arc.deref] at hoG
    simp only [hoG, bind_ok]
    cases oG with
    | none => rfl
    | some val =>
      have hLocNone : mapGetU32 inp'.views.«local» val = Result.ok none ∧
          mapGetU32 inpC.views.«local» val = Result.ok none := by
        cases hcv : cp.views.current with
        | none =>
          exact ⟨(hRbNone hcv).2.2.1 val, (hVrcC.1 (hcpCur.symm.trans hcv)).2.1 val⟩
        | some cur =>
          obtain ⟨_, hUnsh⟩ := hActive cur hcv
          obtain ⟨hCLoc, hCCop⟩ := hUnsh i text ht0 val hoG
          have h1 : mapGetU32 inp'.views.«local» val = Result.ok none := by
            obtain ⟨o', ho'⟩ := mapGetU32_total_of_flat_none hLocFlat' val
            cases o' with
            | none => exact ho'
            | some c =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, hWin, _⟩ := hRbSome cur hcv
              obtain ⟨_, copies, hcp', _, _, _⟩ := hWin val c ho'
              rw [hvagC.2.2.1 val] at hcp'
              have := Result.ok_injective (hcp'.symm.trans hCCop); cases this
          exact ⟨h1, hCLoc⟩
      have hvc1 := visible_constant_eq_of_local_none hLocNone.1
      have hvc2 := visible_constant_eq_of_local_none hLocNone.2
      dsimp only
      rw [hvc1, hvc2, bind_ok, bind_ok]
      simp only [↓reduceIte]
      have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          inp'.env.decls val =
          storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          inpC.env.decls val := by
        unfold storage.Map.contains_key
        have hm1 := hE'.table.map val; have hm2 := hEC.table.map val
        unfold Leap.EndStatement.lookupDeclInMap at hm1 hm2
        rw [hm1, hm2]
      have hvisEq : parse.views.ModuleViews.visible inp'.views val =
          parse.views.ModuleViews.visible inpC.views val := by
        unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes
        rw [hcurEqC, hvagC.2.2.2.2.2.2.1]
        cases inpC.views.current with
        | none => rfl
        | some cur =>
          have howEq := hvagC.2.1 val
          unfold mapGetU32 at howEq; rw [howEq]
      rw [hck, hvisEq]
  have hCtxSpC : SpellingNames inpC ctxC.names ∧
      synthetic.Context.new ctxC.generation ctxC.names = Result.ok ctxC := by
    cases hcrC : inpC.context_reset with
    | true => exact hEffC.2.2.2 hcrC
    | false =>
      have hcEq := hEffC.2.2.1 hcrC
      rw [hcEq]
      exact hCSync hcrC
  have hEff' : EffectiveCtx inp' ctxC :=
    EffectiveCtx.of_reset hcr' (by rw [hgen']; exact Nat.le_trans hEffC.2.1 hgenGe)
      (fun i text ht0 => let ⟨o, ho, hsp⟩ := hCtxSpC.1 i text ht0; ⟨o, ho, (hSpEqC i text ht0).trans hsp⟩)
      hCtxSpC.2
  have hW : staticWorld inp'.t inp'.env ctxC ctxC.known = staticWorld inpC.t inpC.env ctxC ctxC.known :=
    staticWorld_agree hokC hok' hlwC hlw' hcN hcM hcL hagC hcc' hCC hEC.table hntC.1 hwN' hntC.2.1 hwK'
  have hknOK' : KnownOK inp'.env ctxC ctxC.known := by
    intro o s hm
    exact (resolve_congr (fun k => nameGet_agree hagC k) ctxC s).trans (hknOKC o s hm)
  have hPmcVrc : PartialMaskCoherent inp' rowsC ∧ ViewRoutingCoherent inp' rowsC := by
    cases hcv : cp.views.current with
    | none =>
      obtain ⟨hpd', hloc', hlocG', hmint', hmintG'⟩ := hRbNone hcv
      refine ⟨⟨fun _ => hpd', by rw [hpd']; exact .nil, (fun orig hm => by rw [hpd'] at hm; cases hm)⟩,
        ⟨fun _ => ⟨hloc', hlocG', hmint', hmintG'⟩, (fun _ hc => by rw [hcur', hcv] at hc; cases hc), hTot'⟩⟩
    | some cur =>
      obtain ⟨self1, hcur1, hpd1, hlocF1, hmint1, hmintG1, hsel, hpd', hmint', hmintG', hWin, hSelfAg⟩ :=
        hRbSome cur hcv
      obtain ⟨hpdEq, _⟩ := hActive cur hcv
      have hpdC : inp'.views.partial_definitions = inpC.views.partial_definitions := hpd'.trans hpdEq
      have hPmc' : PartialMaskCoherent inp' rowsC := by
        refine ⟨(fun h0 => by rw [hcur', hcv] at h0; cases h0), (by rw [hpdC]; exact hPmcC.2.1), ?_⟩
        intro orig hmem
        rw [hpdC] at hmem
        obtain ⟨hp, hrok, ⟨cur0, owner, hcurC, howC, hne, hincC, modIdx, disp, hmodC, hdispC⟩, hmask⟩ :=
          hPmcC.2.2 orig hmem
        have hcurEq : cur0 = cur := Option.some.inj (hcurC.symm.trans (hcpCur.symm.trans hcv))
        subst hcurEq
        have hxN : ArenaExtends inpC.t.scope.nodes inp'.t.scope.nodes := fun k v hv => by
          rw [congrFun hcN k]; exact hv
        have hxNm : ArenaExtends inpC.env.names inp'.env.names := fun k v hv => by
          have hcn := arenaCell_agree hntC.1 hwN' hagC.2.2.2.2.2.2.1
          rw [congrFun hcn k]; exact hv
        have hrok' : DeclRowOK inp'.t inp'.env orig :=
          DeclRowOK.mono hrok hxN (by omega) hxNm hntC.1 hwN'
        refine ⟨hp, hrok', ⟨cur0, owner, hcur'.trans hcv,
          (hvagC.2.1 orig.name).trans howC, hne,
          by unfold parse.views.ModuleViews.includes at hincC ⊢; rw [hvagC.2.2.2.2.2.2.1]; exact hincC,
          modIdx, disp, (hvagC.1 modIdx).trans hmodC, ?_⟩, hmask⟩
        rcases hdispC with rfl | ⟨copies, hcp0, hcm0⟩
        · exact .inl rfl
        · exact .inr ⟨copies, (hvagC.2.2.1 disp).trans hcp0, hcm0⟩
      have hVrc' : ViewRoutingCoherent inp' rowsC := by
        have hSelfAgC : ViewsAgrees self1 inpC.views := (hSelfAg vsnaps v0 hvj hcpClo hcpRep hcpBase).trans hvag0.symm
        have hSelfTot : ViewsMapsTotal { inp' with views := self1 } :=
          ⟨hlocF1,
           fun text => by rw [nameGet_agree hagC text]; exact hVrcC.2.2.2.1 text,
           fun n => by rw [hSelfAgC.2.1 n]; exact hVrcC.2.2.2.2.1 n,
           fun c0 hc0 => by
             rw [hSelfAgC.2.2.2.2.2.2.1]
             exact hVrcC.2.2.2.2.2.1 c0 ((hcpCur.symm.trans hcv).trans (hcur1.symm.trans hc0)),
           by rw [hSelfAgC.2.2.2.2.2.2.1]; exact hVrcC.2.2.2.2.2.2⟩
        exact select_all_viewRoutingCoherent (inp := { inp' with views := self1 })
          (rows := rowsC) (by dsimp only; rw [hcur1]; simp) (fun c => hmintG1 c) hSelfTot hsel
      exact ⟨hPmc', hVrc'⟩
  have hC' : M4InputCoupled inp' T := by
    refine ⟨rowsC, ctxC, hroot'.trans (hrootEq.trans hrootC), hok', hlw', hinst', hnt',
      hEff', by rw [hctx']; exact hliveInp, by rw [hctx', hgen']; exact hgenLeInp,
      hE', hknOK', hPmcVrc.1, hPmcVrc.2, hfp',
      by unfold PendingBatchOK; rw [hpb']; exact hp',
      (fun _ s hs => by rw [hst'] at hs; cases hs), hchk',
      (fun job hj0 => by rw [hjb'] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1), ?_⟩
    simp only [htf', ↓reduceIte]
    intro n d hr hu hp0
    rcases hCovC n d hr hu hp0 with hres | ⟨job, hjm, _⟩ | ⟨_, hpb0, _⟩
    · exact .inl hres
    · rw [hCJobsEmpty] at hjm; cases hjm
    · rw [hCPbNone] at hpb0; cases hpb0
  have hWA' : WorldAgreesC (staticWorld inp'.t inp'.env ctxC ctxC.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) := by
    have hLEq : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inpC hE₀ := by
      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld
      rw [hcN, hcL]
    rw [hW, hLEq]; exact hWA0
  exact ⟨hC', ⟨ctxC, hEff', hWA'⟩, hj', hagC, hvj', hvagC, hp', hpb', hjb', hcur', hcr',
    fun h0 => (hRbNone h0).1,
    (fun cur hcur => by obtain ⟨_, _, _, _, _, _, _, _, _, _, hWin, _⟩ := hRbSome cur hcur; exact hWin),
    htx', htf', hcc', hN, hM, hL⟩

/-- **Headline Theorem (`parse.artifact.Input.rollback_module_artifact` Soundness):**
exact two-stage rollback of a module artifact (`checkpoint.module`, then `checkpoint.publication`),
restoring the pre-`begin_module_artifact` `M4InputCoupled` state, `WorldAgreesC`, and popping both
environment and views journal frames (`snaps ++ [ePub, eMod] → snaps`). -/
theorem rollback_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsExtendsLaw)
    {inp inpPub inpMod inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {ePub eMod : env.Environment} {snaps : List env.Environment}
    {vPub vMod : parse.views.ModuleViews} {vsnaps : List parse.views.ModuleViews}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hliveInp : inp.context.live = false)
    (hgenLeInp : inp.context.generation.val ≤ inp.generations.val)
    -- Module checkpoint premises (`inpMod`):
    (hModCC : inpMod.env.checking_cache = none)
    (hModCoupled : M4InputCoupled inpMod T)
    (hModNotFail : inpMod.transaction_failed = false)
    (hModJobsEmpty : inpMod.jobs.val = [])
    (hModPbNone : inpMod.pending_batch = none)
    (hModSync : inpMod.context_reset = false → ContextSynced inpMod)
    (hModWA : ∃ ctxM, EffectiveCtx inpMod ctxM ∧
      WorldAgreesC (staticWorld inpMod.t inpMod.env ctxM ctxM.known) T.base.g T.base.K
        (T.toLogicalWorld inpMod hE₀))
    (hModRoot : inp.root = inpMod.root)
    (hModGen : inpMod.generations.val ≤ inp.generations.val)
    (hpNMod : arenaVals inpMod.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpMMod : arenaVals inpMod.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpLMod : arenaVals inpMod.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcpMod : term.Terms.checkpoint inpMod.t = Result.ok cp.module.terms)
    (hagMod : EnvAgrees inpMod.env eMod) (hnMod : cp.module.names.val = arenaLen inpMod.env.names)
    (hvagMod : ViewsAgrees inpMod.views vMod)
    (hNoModMod : cp.module.views.current = none)
    (hModCurNone : inpMod.views.current = none)
    (hModClo : cp.module.views.closures = vMod.closures.len)
    (hModRep : cp.module.views.repeated = vMod.repeated.len)
    (hModBase : cp.module.views.base = vMod.base)
    -- Publication checkpoint premises (`inpPub`):
    (hPubCC : inpPub.env.checking_cache = none)
    (hPubCoupled : M4InputCoupled inpPub T)
    (hPubNotFail : inpPub.transaction_failed = false)
    (hPubJobsEmpty : inpPub.jobs.val = [])
    (hPubPbNone : inpPub.pending_batch = none)
    (hPubSync : inpPub.context_reset = false → ContextSynced inpPub)
    (hPubWA : ∃ ctxP, EffectiveCtx inpPub ctxP ∧
      WorldAgreesC (staticWorld inpPub.t inpPub.env ctxP ctxP.known) T.base.g T.base.K
        (T.toLogicalWorld inpPub hE₀))
    (hPubRoot : inpMod.root = inpPub.root)
    (hPubGen : inpPub.generations.val ≤ inpMod.generations.val)
    (hpNPub : arenaVals inpPub.t.scope.nodes <+: arenaVals inpMod.t.scope.nodes)
    (hpMPub : arenaVals inpPub.t.scope.«meta» <+: arenaVals inpMod.t.scope.«meta»)
    (hpLPub : arenaVals inpPub.t.u.levels <+: arenaVals inpMod.t.u.levels)
    (hcpPub : term.Terms.checkpoint inpPub.t = Result.ok cp.publication.terms)
    (hagPub : EnvAgrees inpPub.env ePub) (hnPub : cp.publication.names.val = arenaLen inpPub.env.names)
    (hvagPub : ViewsAgrees inpPub.views vPub)
    (hNoModPub : cp.publication.views.current = none)
    (hPubCurNone : inpPub.views.current = none)
    (hPubClo : cp.publication.views.closures = vPub.closures.len)
    (hPubRep : cp.publication.views.repeated = vPub.repeated.len)
    (hPubBase : cp.publication.views.base = vPub.base)
    -- Journals hold both frames:
    (hj : EnvJournaled inp.env ((snaps ++ [ePub]) ++ [eMod]))
    (hvj : ViewsJournaled inp.views ((vsnaps ++ [vPub]) ++ [vMod]))
    (h : parse.artifact.Input.rollback_module_artifact inp cp = Result.ok (r, inp')) :
    (r = .Ok () →
      M4InputCoupled inp' T ∧
      (∃ ctxP, EffectiveCtx inp' ctxP ∧
        WorldAgreesC (staticWorld inp'.t inp'.env ctxP ctxP.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE₀)) ∧
      EnvJournaled inp'.env snaps ∧
      EnvAgrees inp'.env inpPub.env ∧
      ViewsJournaled inp'.views vsnaps ∧
      ViewsAgrees inp'.views inpPub.views ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.views.current = none ∧ inp'.views.partial_definitions.val = [] ∧
      inp'.context_reset = true ∧
      inp'.transaction = cp.publication.parent ∧ inp'.transaction_failed = false) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (M4InputCoupled inp' T ∧
       (∃ ctxM, EffectiveCtx inp' ctxM ∧
         WorldAgreesC (staticWorld inp'.t inp'.env ctxM ctxM.known) T.base.g T.base.K
           (T.toLogicalWorld inp' hE₀)) ∧
       EnvJournaled inp'.env (snaps ++ [ePub]) ∧
       ViewsJournaled inp'.views (vsnaps ++ [vPub]) ∧
       inp'.transaction = cp.module.parent ∧ inp'.transaction_failed = false)) := by
  unfold parse.artifact.Input.rollback_module_artifact at h
  obtain ⟨⟨r1, self1⟩, hrb1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have heq := input_rollback_err_unchanged hrb1
    exact ⟨(fun hc => by cases hc), fun _ _ => .inl heq⟩
  | Ok _ =>
    obtain ⟨hC1, hWA1, hj1, _, hvj1, _, _, _, _, _, _, _, _, htx1, htf1, _, hN1, hM1, hL1⟩ :=
      m4_input_rollback_coupled hArc hMapErr hok hlw hinst hwfN hwfK
        hModCC hModCoupled hModNotFail hModJobsEmpty hModPbNone hModSync hModWA hModRoot
        hliveInp hgenLeInp hModGen hpNMod hpMMod hpLMod hcpMod hj hagMod hnMod
        hvj hvagMod (hNoModMod.trans hModCurNone.symm) hModClo hModRep hModBase
        (fun _ hc => by rw [hNoModMod] at hc; cases hc) hrb1
    obtain ⟨hroot1, hctx1, _, hgen1, _, _, _⟩ := input_rollback_extra_fields hrb1
    cases r with
    | Err e2 =>
      have heq := input_rollback_err_unchanged h
      subst self1
      exact ⟨(fun hc => by cases hc), fun _ _ => .inr ⟨hC1, hWA1, hj1, hvj1, htx1, htf1⟩⟩
    | Ok _ =>
      obtain ⟨_, _, _, hok1, hlw1, hinst1, hnt1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC1
      obtain ⟨hC2, hWA2, hj2, hag2, hvj2, hvag2, hp2, hpb2, hjb2, hcur2, hcr2, hpd2, _, htx2, htf2, _, _, _, _⟩ :=
        m4_input_rollback_coupled hArc hMapErr hok1 hlw1 hinst1 hnt1.1 hnt1.2.1
          hPubCC hPubCoupled hPubNotFail hPubJobsEmpty hPubPbNone hPubSync hPubWA
          (hroot1.trans (hModRoot.trans hPubRoot))
          (by rw [hctx1]; exact hliveInp) (by rw [hctx1, hgen1]; exact hgenLeInp)
          (Nat.le_trans hPubGen (by rw [hgen1]; exact hModGen))
          (by rw [hN1]; exact hpNPub) (by rw [hM1]; exact hpMPub) (by rw [hL1]; exact hpLPub)
          hcpPub hj1 hagPub hnPub
          hvj1 hvagPub (hNoModPub.trans hPubCurNone.symm) hPubClo hPubRep hPubBase
          (fun _ hc => by rw [hNoModPub] at hc; cases hc) h
      exact ⟨fun _ => ⟨hC2, hWA2, hj2, hag2, hvj2, hvag2, hp2, hpb2, hjb2, hcur2.trans hNoModPub,
        hpd2 hNoModPub, hcr2, htx2, htf2⟩,
        fun _ hc => by cases hc⟩

/-! ### 2. Coupled In-View Operations (`context`, `flush`, `install`, `declare`, `checkpoint`, `commit_checkpoint`) -/

private theorem views_context_loop_ok_m4 (self : parse.Input) {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK self.t self.env ctx rows) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names1 : Array (Option U32) 120#usize),
      (∀ (i : Nat) n, names.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n)) →
      (∀ (i : Nat) (text : Str), i < iter.count.val →
        synthetic.SPELLINGS.val[i]? = some text →
        ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling self text = Result.ok o) →
      iter.count.val + (sliceRest iter.iter).length = 120 →
      (∀ (k : Nat) text, (sliceRest iter.iter)[k]? = some text →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some text) →
      parse.views.Input.context_loop iter self names = Result.ok names1 →
      (∀ (i : Nat) n, names1.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n)) ∧
      SpellingNames self names1 := by
  partial_induct parse.views.Input.context_loop
  intro loop ih iter names names1 hInv hSp hSum hIter h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  cases o0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hrestNil : sliceRest iter.iter = [] := by
      obtain ⟨h1, _⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rfl
      | cons _ _ => rw [hsr] at h1; cases h1
    have hcnt120 : iter.count.val = 120 := by rw [hrestNil] at hSum; simpa using hSum
    refine ⟨hInv, fun i text hti => ?_⟩
    have hilt : i < 120 := by
      have hlen : synthetic.SPELLINGS.val.length = 120 := synthetic.SPELLINGS.property
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hti; cases hti
    exact hSp i text (by omega) hti
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hrest : sliceRest iter.iter = text :: sliceRest it1 := by
      obtain ⟨h1, h2⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rw [hsr] at h1; cases h1
      | cons hd tl =>
        rw [hsr] at h1 h2; cases Option.some.inj h1; exact congrArg (text :: ·) h2.symm
    have hc1Val : c1.val = iter.count.val + 1 := by
      have ha := UScalar.add_equiv iter.count 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hc1] at ha; simp only [Result.match.ok] at ha; omega
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have haVal : a.val = names.val.set iter.count.val o1 := by
      unfold Array.update at ha
      split at ha
      · simp at ha
      · cases Result.ok_injective ha; simp
    have ht0 : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
      have := hIter 0 text (by rw [hrest]; rfl)
      simpa using this
    have hcntLt : iter.count.val < names.val.length := by
      have hlen : names.val.length = 120 := names.property
      rw [hrest, List.length_cons] at hSum; omega
    have hInvA : ∀ (i : Nat) n, a.val[i]? = some (some n) →
        ∃ t, synthetic.SPELLINGS.val[i]? = some t ∧ nameGet self.env t = Result.ok (some n) := by
      intro i n hi
      rw [haVal] at hi
      by_cases heq : i = iter.count.val
      · subst heq
        rw [List.getElem?_set_self hcntLt] at hi
        have ho1Eq : o1 = some n := Option.some.inj hi
        rw [ho1Eq] at ho1
        exact ⟨text, ht0, ((input_spelling_iff hE text n).mp ho1).1⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hi
        exact hInv i n hi
    have hSpA : ∀ (i : Nat) (t : Str), i < c1.val →
        synthetic.SPELLINGS.val[i]? = some t →
        ∃ o, a.val[i]? = some o ∧ parse.views.Input.spelling self t = Result.ok o := by
      intro i t hi hti
      rw [haVal]
      by_cases heq : i = iter.count.val
      · subst heq
        rw [List.getElem?_set_self hcntLt]
        have hteq : t = text := Option.some.inj (hti.symm.trans ht0)
        subst hteq
        exact ⟨o1, rfl, ho1⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hSp i t (by omega) hti
    have hSum1 : c1.val + (sliceRest it1).length = 120 := by
      rw [hrest, List.length_cons] at hSum; omega
    have hIter1 : ∀ k t, (sliceRest it1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hk
      have := hIter (k + 1) t (by rw [hrest]; exact hk)
      simpa [hc1Val, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ih _ a names1 hInvA hSpA hSum1 hIter1 h

/-- **Headline Theorem (`parse.views.Input.context` Soundness):**
works unconditionally on any `M4InputCoupled inp T` (inside or outside an active module view,
poisoned or unpoisoned, `context_reset = true` or `false`): refreshes `inp'.context_reset = false`
with `inp'.context = ctxArc`, preserves `M4InputCoupled inp' T`, `EnvJournaled`, `ViewsJournaled`,
synchronizes `ContextSynced inp'` whenever `inp.context_reset = true ∨ ContextSynced inp`, and
preserves `WorldAgreesC` from any `EffectiveCtx inp ctx0` to `inp'.context` with zero extra
side-hypotheses when `inp.context_reset = true`! -/
theorem m4_views_context_coupled {inp inp' : parse.Input} {ctxArc : alloc.sync.Arc synthetic.Context}
    {T : M4Target}
    (hC : M4InputCoupled inp T)
    (h : parse.views.Input.context inp = Result.ok (ctxArc, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.root = inp.root ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    inp'.jobs = inp.jobs ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
    inp'.fingerprints = inp.fingerprints ∧
    inp'.context = ctxArc ∧
    inp'.context_reset = false ∧
    inp.generations.val ≤ inp'.generations.val ∧
    M4InputCoupled inp' T ∧
    ((inp.context_reset = true ∨ ContextSynced inp) → ContextSynced inp') ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx0 : synthetic.Context},
      EffectiveCtx inp ctx0 →
      (inp.context_reset = true ∨ ContextSynced inp) →
      WorldAgreesC (staticWorld inp.t inp.env ctx0 ctx0.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  unfold parse.views.Input.context at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    have hcrF : inp.context_reset = false ∧ p = (inp.context, inp) := by
      split at hs
      · cases Result.ok_injective hs
      · split at hs
        · cases Result.ok_injective hs
        · simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
          exact ⟨by cases hcr : inp.context_reset <;> simp_all, (Sum.inr.inj (Result.ok_injective hs)).symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hcrF, hpEq⟩ := hcrF
    rcases p with ⟨c0, i0⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpEq
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcrF, Nat.le_refl _,
      ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
       hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩,
      fun h0 => h0.resolve_left (by rw [hcrF]; decide),
      fun _ hj => hj, fun _ hvj => hvj, fun hEff0 _ hWA => ?_⟩
    rw [← hEff0.2.2.1 hcrF]; exact hWA
  | inl _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨hit0, hiter0, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨names1, hloop, h⟩ := bind_eq_ok h
    have hLoopOut :
        (∀ (i : Nat) n, names1.val[i]? = some (some n) →
          ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet inp.env text = Result.ok (some n)) ∧
        SpellingNames inp names1 := by
      unfold core.slice.Slice.iter at hiter0
      cases Result.ok_injective hiter0
      unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
      cases Result.ok_injective hiter
      refine views_context_loop_ok_m4 inp hE _ (Array.repeat 120#usize none) names1 ?_ ?_ ?_ ?_ hloop
      · intro i n hi
        rw [Array.repeat_val, List.getElem?_replicate] at hi
        split at hi <;> cases hi
      · intro i _ hi _; simp at hi
      · simp [sliceRest, Array.to_slice]
      · intro k t hkt; simpa [sliceRest, Array.to_slice] using hkt
    obtain ⟨hNames1, hSpNames1⟩ := hLoopOut
    have mkNew : ∀ (i1 : U64) (c : synthetic.Context),
        inp.generations + 1#u64 = Result.ok i1 →
        synthetic.Context.new i1 names1 = Result.ok c →
        let inp1 : parse.Input := { inp with
          context := c,
          context_source := (inp.env.synthetic_installs, inp.views.current, inp.views.generation),
          context_reset := false,
          generations := i1 }
        inp.generations.val ≤ i1.val ∧ M4InputCoupled inp1 T ∧ ContextSynced inp1 ∧
        (∀ {hE₀ : EnvWF T.base.E} {ctx0 : synthetic.Context},
          EffectiveCtx inp ctx0 →
          (inp.context_reset = true ∨ ContextSynced inp) →
          WorldAgreesC (staticWorld inp.t inp.env ctx0 ctx0.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp1.t inp1.env inp1.context inp1.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp1 hE₀)) := by
      intro i1 c hi1 hc
      have hlt : inp.generations.val < i1.val := by
        have ha := UScalar.add_equiv inp.generations 1#u64
        have h1 : (1#u64).val = 1 := rfl
        rw [hi1] at ha; simp only [Result.match.ok] at ha; omega
      obtain ⟨hcl, hcgen, hcn, hck⟩ := knownOK_of_context_new_framing (ev := inp.env) hc
      have hResGet : ∀ text n, synthetic.resolve inp.env c text = Result.ok (some n) →
          nameGet inp.env text = Result.ok (some n) := by
        intro text n hres
        unfold synthetic.resolve at hres
        obtain ⟨o, ho, hres⟩ := bind_eq_ok hres
        rw [hcl] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        cases o with
        | none => unfold core.option.Option.and_then at hres; cases Result.ok_injective hres
        | some idx =>
          unfold core.option.Option.and_then
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at hres
          dsimp only at hres
          rw [hcn] at hres
          have hget : names1.val[idx.val]? = some (some n) := by
            unfold Array.index_usize at hres
            split at hres
            · simp at hres
            · rename_i v hv; cases Result.ok_injective hres; exact hv
          obtain ⟨text', ht', hng⟩ := hNames1 idx.val n hget
          have hpos := synthetic_position_some_framing ho
          rw [hpos] at ht'; cases Option.some.inj ht'; exact hng
      have hEc : EnvOK inp.t inp.env c rows :=
        { hE with reservedNamed := fun text n _ hres => hnt.2.2.2.2.2.1 text n (hResGet text n hres) }
      have hJobUp : ∀ job, JobRowOK inp rows job →
          JobRowOK { inp with
            context := c,
            context_source := (inp.env.synthetic_installs, inp.views.current, inp.views.generation),
            context_reset := false, generations := i1 } rows job := fun job hj0 => by
        obtain ⟨a1, a2, a3, a4, a5, _, a7, a8⟩ := hj0
        exact ⟨a1, a2, a3, a4, Nat.le_trans a5 (Nat.le_of_lt hlt),
          (fun hgenEq => by
            dsimp only at hgenEq; rw [hcgen] at hgenEq
            have hv := congrArg UScalar.val hgenEq; omega), a7, a8⟩
      have hPbUp : PendingBatchOK { inp with
            context := c,
            context_source := (inp.env.synthetic_installs, inp.views.current, inp.views.generation),
            context_reset := false, generations := i1 } rows := by
        unfold PendingBatchOK at hNoPb ⊢
        dsimp only
        cases hpb0 : inp.pending_batch with
        | none => simp only [hpb0] at hNoPb; exact hNoPb
        | some batch =>
          simp only [hpb0] at hNoPb
          exact ⟨fun j hj => hJobUp j (hNoPb.1 j hj), hNoPb.2⟩
      have hSync1 : ContextSynced { inp with
            context := c,
            context_source := (inp.env.synthetic_installs, inp.views.current, inp.views.generation),
            context_reset := false, generations := i1 } := by
        refine ⟨?_, by dsimp only; rw [hcgen, hcn]; exact hc⟩
        dsimp only; rw [hcn]
        exact spellingNames_congr (fun text => by
          unfold parse.views.Input.spelling parse.views.Input.visible_constant; rfl) hSpNames1
      refine ⟨Nat.le_of_lt hlt, ⟨rows, c, hrt, hok, hlw, hinst, hnt,
        EffectiveCtx.of_eq rfl hcl (by rw [hcgen]), hcl, by rw [hcgen], hEc, hck,
        hPmc, hVrc, hFp.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
        hPbUp, ?_, hChkInv, fun job hj => hJobUp job (hJobsInv job hj), hJobsUniq, hCov⟩,
        hSync1, fun {hE₀} {ctx0} hEff0 hSyncOr hWA => ?_⟩
      · intro htf0 s hsm
        rcases hStores htf0 s hsm with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
        · exact .inl hNone
        · exact .inr ⟨ctx', G, a1, a2, Nat.le_trans a3 (Nat.le_of_lt hlt),
            (fun hgenEq => by
              dsimp only at hgenEq; rw [hcgen] at hgenEq
              have hv := congrArg UScalar.val hgenEq; omega),
            a5, a6, a7, a8, a9⟩
      · have hCtx0Sp : SpellingNames inp ctx0.names ∧
            synthetic.Context.new ctx0.generation ctx0.names = Result.ok ctx0 := by
          cases hcr0 : inp.context_reset with
          | true => exact hEff0.2.2.2 hcr0
          | false =>
            have hcEq := hEff0.2.2.1 hcr0
            rw [hcEq]
            exact hSyncOr.resolve_left (by rw [hcr0]; decide)
        have hnEq : ctx0.names = names1 := spellingNames_unique hCtx0Sp.1 hSpNames1
        have hNew0 : synthetic.Context.new ctx0.generation names1 = Result.ok ctx0 := hnEq ▸ hCtx0Sp.2
        obtain ⟨hl1, hl2, _, _, hkEq⟩ := context_new_fields_det hc hNew0
        have hW : staticWorld inp.t inp.env c c.known = staticWorld inp.t inp.env ctx0 ctx0.known :=
          staticWorld_eq_of_context_names_eq hl1 hl2 (hcn.trans hnEq.symm) hkEq
        simpa [M4Target.toLogicalWorld, M1Target.toLogicalWorld, hW] using hWA
    by_cases hcr : inp.context_reset = true
    · simp only [hcr, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hle, hC', hSy', hWA'⟩ := mkNew i1 c hi1 hc
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hle, hC',
        fun _ => hSy', fun _ hj => hj, fun _ hvj => hvj, hWA'⟩
    · have hcrF : inp.context_reset = false := Bool.eq_false_iff.mpr hcr
      simp only [hcrF, Bool.false_eq_true, ↓reduceIte, alloc.sync.Arc.deref] at h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte, alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
          ⟨rows, ctx, hrt, hok, hlw, hinst, hnt,
           ⟨hEff.1, hEff.2.1, fun _ => hEff.2.2.1 hcrF, fun hc => by cases hc⟩,
           hlive, hgenLe, hE, hknOK, hPmc, hVrc,
           hFp.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
           hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩,
          fun h0 => h0.resolve_left hcr,
          fun _ hj => hj, fun _ hvj => hvj, fun hEff0 _ hWA => ?_⟩
        dsimp only
        rw [← hEff0.2.2.1 hcrF]; exact hWA
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
        simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hle, hC', hSy', hWA'⟩ := mkNew i1 c1 hi1 hc1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hle, hC',
          fun _ => hSy', fun _ hj => hj, fun _ hvj => hvj, hWA'⟩

private theorem finish_extra_fields_any {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.context_reset = inp.context_reset ∧
    inp'.generations = inp.generations ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.checks = inp.checks ∧ inp'.fingerprints = inp.fingerprints ∧
    inp'.jobs = inp.jobs ∧ inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
    inp'.env.decls = inp.env.decls ∧ inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧ inp'.env.checking_cache = inp.env.checking_cache := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, s1⟩, hsb, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hsb
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hsb
  iterate 3 obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨_, v1⟩, htake, hsb⟩ := bind_eq_ok hsb
  have hv1E : v1.val = [] := by
    unfold core.mem.take at htake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective htake); rfl
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨self1, batch1, _⟩, hbr, hsb⟩ := bind_eq_ok hsb
  have h1 : self1.root = inp.root ∧ self1.context = inp.context ∧ self1.context_reset = inp.context_reset ∧
      self1.generations = inp.generations ∧ self1.views = inp.views ∧
      self1.transaction = inp.transaction ∧ self1.transaction_failed = true ∧
      self1.checks = inp.checks ∧ self1.fingerprints = inp.fingerprints ∧
      self1.jobs = inp.jobs ∧ self1.pending.val = [] ∧ self1.pending_batch = none ∧
      self1.env = inp.env := by
    split at hbr
    · split at hbr
      · iterate 3 obtain ⟨_, -, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
      · obtain ⟨⟨self2, _, _⟩, hbr2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        split at hbr2
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
        · split at hbr2
          · split at hbr2
            · obtain ⟨⟨_, self3⟩, hrec, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨_, -, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              unfold parse.Input.recheck at hrec
              iterate 5 obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
              obtain ⟨⟨rRec, _⟩, -, hrec⟩ := bind_eq_ok hrec
              cases rRec with
              | Ok _ =>
                iterate 3 obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hrec)
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
              | Err _ =>
                iterate 2 obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hrec)
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1E, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, _, e8, e9, e10, e11, e12, e13⟩ := h1
  cases batch1 with
  | none =>
    obtain ⟨⟨_, _⟩, -, hsb⟩ := bind_eq_ok hsb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
    exact ⟨e1, e2, e3, e4, e5, e6, rfl, e8, e9, e10, e11, e12,
      congrArg env.Environment.decls e13, congrArg env.Environment.name_map e13,
      congrArg env.Environment.name_intern e13, congrArg env.Environment.checking_cache e13⟩
  | some batch2 =>
    obtain ⟨self2, hrel, hsb⟩ := bind_eq_ok hsb
    obtain ⟨⟨_, _⟩, -, hsb⟩ := bind_eq_ok hsb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
    unfold parse.Input.release_batch at hrel
    obtain ⟨_, -, hrel⟩ := bind_eq_ok hrel
    obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
    cases Result.ok_injective hrel
    obtain ⟨hdec, hnm, hni, hcc, _⟩ := retire_snapshot_framing hret
    rw [e13] at hdec hnm hni hcc
    exact ⟨e1, e2, e3, e4, e5, e6, rfl, e8, e9, e10, e11, e12, hdec, hnm, hni, hcc⟩

private theorem submit_jobs_any_preserves (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {sb : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (h : parse.Input.submit_jobs inp sb = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.context_reset = inp.context_reset ∧
    inp'.generations = inp.generations ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.checks = inp.checks ∧ inp'.fingerprints = inp.fingerprints ∧
    inp'.jobs.val = [] ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
    InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
    EnvAgrees inp'.env inp.env ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ e, r = .Err e → inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch) ∧
    (r = .Ok () → ∃ batch, inp'.pending_batch = some batch ∧ batch.jobs.val = inp.jobs.val) := by
  have hDisp : ∀ {F G : Type} (instF : core.ops.function.FnOnce F Unit _)
      (instG : core.ops.function.FnMut G (Usize × term.Terms × nbe.Store) F)
      (s s' : parse.Input) (w : Usize) (g : G) (res : _),
      StoreOK s.t.u.levels s.t.scope → LevelArenaWF s.t.u.levels → InstOK s.t →
      parse.Input.dispatch instF instG s w g = Result.ok (res, s') →
      s'.root = s.root ∧ s'.context = s.context ∧ s'.context_reset = s.context_reset ∧
      s'.generations = s.generations ∧ s'.views = s.views ∧
      s'.transaction = s.transaction ∧ s'.transaction_failed = s.transaction_failed ∧
      s'.checks = s.checks ∧ s'.fingerprints = s.fingerprints ∧
      s'.jobs = s.jobs ∧ s'.pending = s.pending ∧ s'.pending_batch = s.pending_batch ∧
      s'.env = s.env ∧
      StoreOK s'.t.u.levels s'.t.scope ∧ LevelArenaWF s'.t.u.levels ∧ InstOK s'.t ∧
      arenaVals s'.t.scope.nodes = arenaVals s.t.scope.nodes ∧
      arenaVals s'.t.scope.«meta» = arenaVals s.t.scope.«meta» ∧
      arenaVals s'.t.u.levels = arenaVals s.t.u.levels := by
    intro F G instF instG s s' w g res hokS hlwS hinstS hd
    unfold parse.Input.dispatch at hd
    have hJoinAban : ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (sa sb : parse.Input),
        StoreOK sa.t.u.levels sa.t.scope → LevelArenaWF sa.t.u.levels → InstOK sa.t →
        parse.Input.join_abandoned_loop iter sa = Result.ok sb →
        sb.root = sa.root ∧ sb.context = sa.context ∧ sb.context_reset = sa.context_reset ∧
        sb.generations = sa.generations ∧ sb.views = sa.views ∧
        sb.transaction = sa.transaction ∧ sb.transaction_failed = sa.transaction_failed ∧
        sb.checks = sa.checks ∧ sb.fingerprints = sa.fingerprints ∧
        sb.jobs = sa.jobs ∧ sb.pending = sa.pending ∧ sb.pending_batch = sa.pending_batch ∧
        sb.env = sa.env ∧
        StoreOK sb.t.u.levels sb.t.scope ∧ LevelArenaWF sb.t.u.levels ∧ InstOK sb.t ∧
        arenaVals sb.t.scope.nodes = arenaVals sa.t.scope.nodes ∧
        arenaVals sb.t.scope.«meta» = arenaVals sa.t.scope.«meta» ∧
        arenaVals sb.t.u.levels = arenaVals sa.t.u.levels := by
      partial_induct parse.Input.join_abandoned_loop
      intro l2 ih2 iter sa sb hoka hlwa hinsta hl2
      dsimp only at hl2
      obtain ⟨⟨o2, it2⟩, -, hl2⟩ := bind_eq_ok hl2
      cases o2 with
      | none => cases Result.ok_injective hl2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hoka, hlwa, hinsta, rfl, rfl, rfl⟩
      | some d2 =>
        obtain ⟨_, -, hl2⟩ := bind_eq_ok hl2
        obtain ⟨_, -, hl2⟩ := bind_eq_ok hl2
        obtain ⟨t1, hret2, hl2⟩ := bind_eq_ok hl2
        obtain ⟨⟨_, oSt, _, _, _⟩, -, hl2⟩ := bind_eq_ok hl2
        obtain ⟨hokb, hlwb, hinstb, _, _, hcnb, hcmb, hclb⟩ := terms_retire_ok hoka hlwa hinsta hret2
        have hvNb := arenaVals_eq_of_cells hoka.terms.nodesWF hokb.terms.nodesWF hcnb
        have hvMb := arenaVals_eq_of_cells hoka.terms.metasWF hokb.terms.metasWF hcmb
        have hvLb := arenaVals_eq_of_cells hlwa.mem hlwb.mem hclb
        cases oSt with
        | none =>
          obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
            ih2 it2 _ sb hokb hlwb hinstb hl2
          exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
            b17.trans hvNb, b18.trans hvMb, b19.trans hvLb⟩
        | some _ =>
          obtain ⟨_, -, hl2⟩ := bind_eq_ok hl2
          obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
            ih2 it2 _ sb hokb hlwb hinstb hl2
          exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
            b17.trans hvNb, b18.trans hvMb, b19.trans hvLb⟩
    have hLoop : ∀ (iter : core.ops.range.Range Usize) (s0 : parse.Input) (g0 : G)
        (v : alloc.vec.Vec parse.Dispatched) (res0 : _) (sOut : parse.Input),
        StoreOK s0.t.u.levels s0.t.scope → LevelArenaWF s0.t.u.levels → InstOK s0.t →
        parse.Input.dispatch_loop instF instG iter s0 g0 v = Result.ok (res0, sOut) →
        sOut.root = s0.root ∧ sOut.context = s0.context ∧ sOut.context_reset = s0.context_reset ∧
        sOut.generations = s0.generations ∧ sOut.views = s0.views ∧
        sOut.transaction = s0.transaction ∧ sOut.transaction_failed = s0.transaction_failed ∧
        sOut.checks = s0.checks ∧ sOut.fingerprints = s0.fingerprints ∧
        sOut.jobs = s0.jobs ∧ sOut.pending = s0.pending ∧ sOut.pending_batch = s0.pending_batch ∧
        sOut.env = s0.env ∧
        StoreOK sOut.t.u.levels sOut.t.scope ∧ LevelArenaWF sOut.t.u.levels ∧ InstOK sOut.t ∧
        arenaVals sOut.t.scope.nodes = arenaVals s0.t.scope.nodes ∧
        arenaVals sOut.t.scope.«meta» = arenaVals s0.t.scope.«meta» ∧
        arenaVals sOut.t.u.levels = arenaVals s0.t.u.levels := by
      partial_induct parse.Input.dispatch_loop
      intro loop ih iter s0 g0 v res0 sOut hok0 hlw0 hinst0 hl
      dsimp only at hl
      obtain ⟨⟨o, iter1⟩, -, hl⟩ := bind_eq_ok hl
      cases o with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok0, hlw0, hinst0, rfl, rfl, rfl⟩
      | some wid =>
        obtain ⟨⟨⟨fork, lease⟩, t1⟩, hfk, hl⟩ := bind_eq_ok hl
        obtain ⟨⟨o1, st1⟩, -, hl⟩ := bind_eq_ok hl
        obtain ⟨store, -, hl⟩ := bind_eq_ok hl
        obtain ⟨⟨f, g1⟩, -, hl⟩ := bind_eq_ok hl
        obtain ⟨r0, -, hl⟩ := bind_eq_ok hl
        have hfkS := terms_fork_leased_ok hok0 hlw0 hinst0 hfk
        have hok1 := hfkS.2.2.2.1
        have hlw1 := hfkS.2.2.2.2.1
        have hinst1 := hfkS.2.2.2.2.2.1
        have hcn1 := hfkS.2.2.2.2.2.2.2.2.2.1
        have hcm1 := hfkS.2.2.2.2.2.2.2.2.2.2.1
        have hcl1 := hfkS.2.2.2.2.2.2.2.2.2.2.2.1
        have hvN1 := arenaVals_eq_of_cells hok0.terms.nodesWF hok1.terms.nodesWF hcn1
        have hvM1 := arenaVals_eq_of_cells hok0.terms.metasWF hok1.terms.metasWF hcm1
        have hvL1 := arenaVals_eq_of_cells hlw0.mem hlw1.mem hcl1
        cases r0 with
        | Ok hnd =>
          obtain ⟨v1, -, hl⟩ := bind_eq_ok hl
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
            ih iter1 { s0 with t := t1, stores := st1 } g1 v1 res0 sOut hok1 hlw1 hinst1 hl
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17.trans hvN1, a18.trans hvM1, a19.trans hvL1⟩
        | Err e =>
          obtain ⟨t2, hret, hl⟩ := bind_eq_ok hl
          obtain ⟨hok2, hlw2, hinst2, _, _, hcn2, hcm2, hcl2⟩ := terms_retire_ok hok1 hlw1 hinst1 hret
          have hvN2 := arenaVals_eq_of_cells hok1.terms.nodesWF hok2.terms.nodesWF hcn2
          have hvM2 := arenaVals_eq_of_cells hok1.terms.metasWF hok2.terms.metasWF hcm2
          have hvL2 := arenaVals_eq_of_cells hlw1.mem hlw2.mem hcl2
          obtain ⟨sAb, hAb, hl⟩ := bind_eq_ok hl
          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
          unfold parse.Input.join_abandoned at hAb
          obtain ⟨it, -, hAb⟩ := bind_eq_ok hAb
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
            hJoinAban it { s0 with t := t2, stores := st1 } sAb hok2 hlw2 hinst2 hAb
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17.trans (hvN2.trans hvN1), a18.trans (hvM2.trans hvM1), a19.trans (hvL2.trans hvL1)⟩
    exact hLoop { start := 0#usize, «end» := w } s g _ res s' hokS hlwS hinstS hd
  unfold parse.Input.submit_jobs at h
  obtain ⟨tF, hfr, h⟩ := bind_eq_ok h
  obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, _⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o0 back hg => hArc x o0 back hg) hfr
  have hvNF := arenaVals_eq_of_cells hok.terms.nodesWF hokF.terms.nodesWF hcnF
  have hvMF := arenaVals_eq_of_cells hok.terms.metasWF hokF.terms.metasWF hcmF
  have hvLF := arenaVals_eq_of_cells hlw.mem hlwF.mem hclF
  obtain ⟨⟨vJobs, vEmpty⟩, htakeJ, h⟩ := bind_eq_ok h
  have hTakeJ : vJobs = inp.jobs ∧ vEmpty.val = [] := by
    unfold core.mem.take at htakeJ
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htakeJ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htakeJ); exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hvEmpty⟩ := hTakeJ
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨graph, dg⟩, -, hG⟩ := bind_eq_ok h
  obtain ⟨⟨v3, dg1, order⟩, hord, hAfterOrd⟩ := bind_eq_ok hG
  have hv3Eq : v3 = vEmpty := by
    split at hord
    · obtain ⟨_, -, hord⟩ := bind_eq_ok hord
      simp only [alloc.vec.Vec.deref_mut] at hord
      obtain ⟨_, -, hord⟩ := bind_eq_ok hord
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hord); rfl
    · obtain ⟨_, -, hord⟩ := bind_eq_ok hord
      obtain ⟨_, -, hord⟩ := bind_eq_ok hord
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hord); rfl
  subst v3
  obtain ⟨⟨⟨env1, snap⟩, eSnap⟩, hsnap, h⟩ := bind_eq_ok hAfterOrd
  have hSnapEnv : InMemoryArenaWF eSnap.names ∧ InMemoryArenaWF eSnap.name_keys ∧
      EnvAgrees eSnap inp.env ∧ eSnap.checking_cache = inp.env.checking_cache ∧
      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled eSnap snaps) := by
    unfold env.Environment.snapshot_for_checking at hsnap
    obtain ⟨⟨b0, a0⟩, hfrN, hsnap⟩ := bind_eq_ok hsnap
    obtain ⟨_, hb0, hsnap⟩ := bind_eq_ok hsnap
    rw [Layered.Terms.massert_ok hb0] at hfrN
    obtain ⟨⟨b1, a1⟩, hfrK, hsnap⟩ := bind_eq_ok hsnap
    obtain ⟨_, hb1, hsnap⟩ := bind_eq_ok hsnap
    rw [Layered.Terms.massert_ok hb1] at hfrK
    obtain ⟨_, -, hsnap⟩ := bind_eq_ok hsnap
    simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.new, bind_ok] at hsnap
    obtain ⟨⟨_, aN⟩, haN, hsnap⟩ := bind_eq_ok hsnap
    obtain ⟨⟨_, aK⟩, haK, hsnap⟩ := bind_eq_ok hsnap
    iterate 3 obtain ⟨_, -, hsnap⟩ := bind_eq_ok hsnap
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsnap)
    have hForkLeasedWF : ∀ {α : Type} {ar ar' : verified_arena.Arena α} {f},
        InMemoryArenaWF ar → verified_arena.Arena.fork_leased ar = Result.ok (f, ar') →
        InMemoryArenaWF ar' ∧ arenaVals ar' = arenaVals ar := by
      intro α ar ar' f hwf hfk0
      unfold verified_arena.Arena.fork_leased at hfk0
      iterate 5 obtain ⟨_, -, hfk0⟩ := bind_eq_ok hfk0
      simp only [lift, alloc.sync.Arc.clone, bind_ok] at hfk0
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfk0)
      exact ⟨⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩, rfl⟩
    obtain ⟨hwN0, hvN0⟩ := arena_freeze_vals hArc hwfN hfrN
    obtain ⟨hwK0, hvK0⟩ := arena_freeze_vals hArc hwfK hfrK
    obtain ⟨hwN1, hvN1⟩ := hForkLeasedWF hwN0 haN
    obtain ⟨hwK1, hvK1⟩ := hForkLeasedWF hwK0 haK
    refine ⟨hwN1, hwK1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hvN1.trans hvN0, hvK1.trans hvK0⟩, rfl, fun snaps hj => ?_⟩
    exact hj.congr_vals rfl rfl rfl (hvN1.trans hvN0) (hvK1.trans hvK0)
  obtain ⟨hwNS, hwKS, hagS, hccS, hjS⟩ := hSnapEnv
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨workers, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, dispatched⟩, hdisp, h⟩ := bind_eq_ok h
  have hSelf1 : self1.root = inp.root ∧ self1.context = inp.context ∧ self1.context_reset = inp.context_reset ∧
      self1.generations = inp.generations ∧ self1.views = inp.views ∧
      self1.transaction = inp.transaction ∧ self1.transaction_failed = inp.transaction_failed ∧
      self1.checks = inp.checks ∧ self1.fingerprints = inp.fingerprints ∧
      self1.jobs.val = [] ∧ self1.pending = inp.pending ∧ self1.pending_batch = inp.pending_batch ∧
      self1.env = eSnap ∧
      StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
      arenaVals self1.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
      arenaVals self1.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
      arenaVals self1.t.u.levels = arenaVals inp.t.u.levels := by
    split at hdisp
    · obtain ⟨⟨d1, s2⟩, hd1, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
        hDisp _ _ _ _ _ _ _ hokF hlwF hinstF hd1
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by rw [a10]; exact hvEmpty, a11, a12, a13,
        a14, a15, a16, a17.trans hvNF, a18.trans hvMF, a19.trans hvLF⟩
    · iterate 2 obtain ⟨_, -, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨⟨d1, s2⟩, hd1, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
        hDisp _ _ _ _ _ _ _ hokF hlwF hinstF hd1
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by rw [a10]; exact hvEmpty, a11, a12, a13,
        a14, a15, a16, a17.trans hvNF, a18.trans hvMF, a19.trans hvLF⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ := hSelf1
  cases dispatched with
  | Ok dispatched1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s14, s15, s16, s17, s18, s19,
      by rw [s13]; exact hwNS, by rw [s13]; exact hwKS, by rw [s13]; exact hagS,
      by rw [s13]; exact hccS, fun snaps hj => by rw [s13]; exact hjS snaps hj,
      (fun _ hc => by cases hc), fun _ => ⟨_, rfl, rfl⟩⟩
  | Err e1 =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨e2, -, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold parse.Input.release_batch at hrel
    obtain ⟨_, -, hrel⟩ := bind_eq_ok hrel
    obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
    cases Result.ok_injective hrel
    have hRetEnv : InMemoryArenaWF eRet.names ∧ InMemoryArenaWF eRet.name_keys ∧
        EnvAgrees eRet self1.env ∧ eRet.checking_cache = self1.env.checking_cache ∧
        (∀ snaps, EnvJournaled self1.env snaps → EnvJournaled eRet snaps) := by
      unfold env.Environment.retire_snapshot at hret
      obtain ⟨aN, haN, hret⟩ := bind_eq_ok hret
      obtain ⟨aK, haK, hret⟩ := bind_eq_ok hret
      obtain ⟨_, -, hret⟩ := bind_eq_ok hret
      obtain ⟨_, -, hret⟩ := bind_eq_ok hret
      cases Result.ok_injective hret
      have hwfRet : ∀ {α : Type} {ar ar' : verified_arena.Arena α} {l},
          InMemoryArenaWF ar → verified_arena.Arena.retire ar l = Result.ok ar' →
          InMemoryArenaWF ar' ∧ arenaVals ar' = arenaVals ar := by
        intro α ar ar' l hwf hr0
        unfold verified_arena.Arena.retire at hr0
        obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
        obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
        cases Result.ok_injective hr0
        exact ⟨⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩, rfl⟩
      obtain ⟨hwN2, hvN2⟩ := hwfRet (by rw [s13]; exact hwNS) haN
      obtain ⟨hwK2, hvK2⟩ := hwfRet (by rw [s13]; exact hwKS) haK
      exact ⟨hwN2, hwK2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hvN2, hvK2⟩, rfl,
        fun snaps hj => hj.congr_vals rfl rfl rfl hvN2 hvK2⟩
    obtain ⟨hwNR, hwKR, hagR, hccR, hjR⟩ := hRetEnv
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s14, s15, s16, s17, s18, s19,
      hwNR, hwKR, hagR.trans (by rw [s13]; exact hagS),
      hccR.trans (by rw [s13]; exact hccS),
      fun snaps hj => hjR snaps (by rw [s13]; exact hjS snaps hj),
      (fun _ _ => ⟨s11, s12⟩), fun hc => by cases hc⟩

private theorem arenaExtends_of_prefix {α : Type} {a b : verified_arena.Arena α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b)
    (hp : arenaVals a <+: arenaVals b) : ArenaExtends a b := by
  intro k v hv
  have h1 := (arenaCell_eq_vals hwa k).symm.trans hv
  have hlt : k < (arenaVals a).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1; cases h1
  obtain ⟨t, ht⟩ := hp
  rw [arenaCell_eq_vals hwb k, ← ht, List.getElem?_append_left hlt]; exact h1

/-- Generalization of `staticWorld_agree` allowing `ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache`
(so both `begin_transaction`, which clears `checking_cache`, and `commit_transaction`, which preserves it,
yield an identical `staticWorld` regardless of whether `ev.checking_cache` is `none`). -/
private theorem staticWorld_agree_gen {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hcN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels)
    (hE : EnvAgrees ev' ev)
    (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache)
    (hrows : EnvRows ev rows)
    (hwN : InMemoryArenaWF ev.names) (hwN' : InMemoryArenaWF ev'.names)
    (hwK : InMemoryArenaWF ev.name_keys) (hwK' : InMemoryArenaWF ev'.name_keys) :
    staticWorld t' ev' ctx kn = staticWorld t ev ctx kn := by
  have hidx := arena_index_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcM := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  have hget : ∀ q, nameGet ev' q = nameGet ev q := nameGet_agree hE
  have hauth : ∀ n, (NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n) := fun n =>
    ⟨NativeMatch.mono (arenaExtends_of_cells fun k => (congrFun hcN k).symm)
        (arenaExtends_of_cells fun k => (congrFun hcL k).symm)
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => (congrFun hcK k).symm))
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => (congrFun hcM k).symm))
        (fun text m h => (resolve_congr hget ctx text).symm.trans h)
        (fun m d h => (lookupDeclInMap_agree hE m).symm.trans h),
     NativeMatch.mono (arenaExtends_of_cells fun k => congrFun hcN k)
        (arenaExtends_of_cells fun k => congrFun hcL k)
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => congrFun hcK k))
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => congrFun hcM k))
        (fun text m h => (resolve_congr hget ctx text).trans h)
        (fun m d h => (lookupDeclInMap_agree hE m).trans h)⟩
  have hrows' := hrows.agree hE hc
  have hdecl : ∀ n d, env.Environment.get ev' n = Result.ok (.Ok d) ↔
      env.Environment.get ev n = Result.ok (.Ok d) := fun n d => by
    rw [env_get_rows hrows', env_get_rows hrows]
  classical
  unfold staticWorld
  rw [hcN, hcL]
  congr 1
  · funext n
    refine dite_exists_congr (fun d => ⟨fun h => ?_, fun h => ?_⟩) declInfo
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v => cases Result.ok_injective h; exact bind_ok_of ((hdecl n d).mp hr) rfl
      | Err e => obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v => cases Result.ok_injective h; exact bind_ok_of ((hdecl n d).mpr hr) rfl
      | Err e => obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  · funext n
    exact dite_exists_congr (fun op => exists_congr fun s => by
      simp only [env.Environment.impl.names, lift, bind_ok]
      constructor
      · intro ⟨h1, h2⟩
        obtain ⟨a, ha, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
        rw [hidx] at ha; exact ⟨by rw [ha, bind_ok], h2⟩
      · intro ⟨h1, h2⟩
        obtain ⟨a, ha, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
        rw [← hidx] at ha; exact ⟨by rw [ha, bind_ok], h2⟩) id
  · funext n
    apply propext
    constructor
    · rintro ⟨⟨op, s, h1, h2⟩, ha⟩
      simp only [env.Environment.impl.names, lift, bind_ok] at h1
      obtain ⟨a, ha1, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
      rw [hidx] at ha1
      exact ⟨⟨op, a.deref, by simp only [env.Environment.impl.names, lift, bind_ok, ha1], h2⟩, (hauth n).mp ha⟩
    · rintro ⟨⟨op, s, h1, h2⟩, ha⟩
      simp only [env.Environment.impl.names, lift, bind_ok] at h1
      obtain ⟨a, ha1, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
      rw [← hidx] at ha1
      exact ⟨⟨op, a.deref, by simp only [env.Environment.impl.names, lift, bind_ok, ha1], h2⟩, (hauth n).mpr ha⟩

/-- **Headline Theorem (Non-Empty In-View `parse.Input.flush` Metalean Soundness — `.Ok ()`):**
works for **arbitrary non-empty `inp.jobs.val`** BOTH inside and outside an active module view!
Composes `flush_metalean_sound`, `FlushBatchAdmit.run`, and `flush_journaled` to advance
`T → T₁ := ⟨T₁_base, T.isRoot⟩` with `EnvWF T₁.base.E`, full `M4InputCoupled inp' T₁`,
`WorldAgreesC`, `EnvJournaled`, and `ViewsJournaled`! -/
theorem m4_flush_nonempty_coupled
    (hPool : ∀ {α F : Type} (inst : core.ops.function.FnOnce F Unit (α × Bool))
      (f : F) (h : parse.checkers.Handle α) (res : α),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {T : M4Target} {T₁_base : M1Target}
    {hE₀ : EnvWF T.base.E}
    {gOf : synthetic.Context → GenContextC}
    (hNoPb : inp.pending_batch = none)
    (hNoReset : inp.context_reset = false)
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (admit : FlushBatchAdmit inp' gOf inp.jobs.val T.base T₁_base)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    let T₁ : M4Target := ⟨T₁_base, T.isRoot⟩
    ∃ (hE₁ : EnvWF T₁.base.E),
      inp.transaction_failed = false ∧
      inp'.transaction_failed = false ∧
      inp'.jobs.val = [] ∧ inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
      inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.context_reset = false ∧ inp'.generations = inp.generations ∧
      inp'.env.checking_cache = inp.env.checking_cache ∧
      M4InputCoupled inp' T₁ ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp' hE₁) ∧
      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) ∧
      (∀ n occ, T.base.B.resolve n = some occ → T₁.base.B.resolve n = some occ) ∧
      (∀ job ∈ inp.jobs.val, ∃ occ, T₁.base.B.resolve job.decl.name = some occ) := by
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    hPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  have hctxEq : ctx = inp.context := hEff.2.2.1 hNoReset
  subst hctxEq
  have htfInp : inp.transaction_failed = false := by
    have hfl := h
    unfold parse.Input.flush at hfl
    obtain ⟨rdy, hrdy, hfl⟩ := bind_eq_ok hfl
    cases rdy with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl)).1
    | Ok _ => exact (transaction_ready_spec inp hrdy).2 rfl
  have hFlush := flush_metalean_sound hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
    hok hlw hinst hnt.flush hE hNoPb (hStores htfInp)
    (fun job hj => (hJobsInv job hj).1)
    hJobsKindOrName
    (fun job hj => ⟨(hJobsInv job hj).2.2.2.1, (hJobsInv job hj).2.2.2.2.1, (hJobsInv job hj).2.2.2.2.2.1⟩)
    (fun job hj => (hJobsInv job hj).2.2.2.2.2.2.1)
    (fun job hj => (hJobsInv job hj).2.2.2.2.2.2.2)
    hJobsUniq hJobsWorld h
  obtain ⟨_, htf', hjb', hp', hpb', hvw', htx', hctx', hgen', hchk',
    hok', hlw', hinst', hcN', hcM', hcL', hd', hnm', hni', hcc', hcNm', hcK', hntF', hE', hStores', hSound⟩ := hFlush
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  -- Extract `root`, `context_reset`, `fingerprints` unchanged across `flush`:
  have hExtra : inp'.root = inp.root ∧ inp'.context_reset = inp.context_reset ∧
      inp'.fingerprints = inp.fingerprints := by
    obtain ⟨_, _, _, _, _, _, _, _, inp1, inp2, hfin1, hMid, hfin2⟩ := flush_ok hMapErr1 h
    obtain ⟨r1, _, cr1, _, _, _, _, _, fp1, _⟩ := finish_extra_fields_any hfin1
    obtain ⟨r2, _, cr2, _, _, _, _, _, fp2, _⟩ := finish_extra_fields_any hfin2
    rcases hMid with ⟨_, rfl⟩ | ⟨_, _, _, hsub⟩
    · exact ⟨r2.trans r1, cr2.trans cr1, fp2.trans fp1⟩
    · obtain ⟨rM, _, crM, _, _, _, _, _, fpM, _⟩ :=
        submit_jobs_any_preserves hArc
          (by obtain ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1; exact h1)
          (by obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1; exact h1)
          (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1; exact h1)
          (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1; exact h1.1)
          (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE hfin1; exact h1.2.1)
          hsub
      exact ⟨r2.trans (rM.trans r1), cr2.trans (crM.trans cr1), fp2.trans (fpM.trans fp1)⟩
  obtain ⟨hrt', hcr', hfp'⟩ := hExtra
  have hnt' : NameTablesOK inp'.env :=
    NameTablesOK.of_flush hntF' hnt hni' hcK'
  have hag' : EnvAgrees inp'.env inp.env :=
    ⟨by rw [hd'], by rw [hd'], by rw [hnm'], by rw [hnm'], by rw [hni'], by rw [hni'],
     arenaVals_eq_of_cells hnt.1 hnt'.1 hcNm', arenaVals_eq_of_cells hnt.2.1 hnt'.2.1 hcK'⟩
  have hW_eq : ∀ (c : synthetic.Context),
      staticWorld inp'.t inp'.env c c.known = staticWorld inp.t inp.env c c.known := fun c =>
    staticWorld_agree_gen (funext hcN') (funext hcL') hag' (.inr hcc') hE.table hnt.1 hnt'.1 hnt.2.1 hnt'.2.1
  have hWA' : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.base.toLogicalWorld inp' hE₀) := by
    have hL : T.base.toLogicalWorld inp' hE₀ = T.base.toLogicalWorld inp hE₀ := by
      unfold M1Target.toLogicalWorld; rw [funext hcN', funext hcL']
    rw [hctx', hW_eq inp.context, hL]; exact hWA
  have hJobsGkm' : ∀ job ∈ inp.jobs.val,
      GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context) := by
    intro job hj; rw [hW_eq job.context]; exact (hJobsWorld job hj).2
  have hJobsSound' : ∀ job ∈ inp.jobs.val,
      DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
        (gOf job.context) job.decl job.value job.«theorem» := by
    intro job hj
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
    exact hSound idx hidx
  rcases admit.run hE₀ hWA' hJobsGkm' hJobsSound' with ⟨hE₁, st, _, hResMono, hJobCov⟩
  have hWA₁ := st.preserves hWA'
  have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := fun o s hm => by
    rw [hctx'] at hm ⊢
    exact (resolve_congr (fun k => nameGet_agree hag' k) inp.context s).trans (hknOK o s hm)
  have hFpa : FingerprintsAgree inp inp' := by
    refine ⟨fun k v hv => ?_, fun k v hv => ?_, fun k v hv => ?_, fun q d hd => ?_⟩
    · rw [arena_try_get_eq_append _ hok.terms.nodesWF, ← arenaCell_eq_append hok.terms.nodesWF] at hv
      rw [arena_try_get_eq_append _ hok'.terms.nodesWF, ← arenaCell_eq_append hok'.terms.nodesWF, hcN']
      exact hv
    · rw [arena_index_agree hlw.mem hlw'.mem (arenaVals_eq_of_cells hlw.mem hlw'.mem hcL')]; exact hv
    · unfold env.Environment.name_key at hv ⊢
      simp only [lift, bind_ok] at hv ⊢
      rw [arena_index_agree hnt.2.1 hnt'.2.1 hag'.2.2.2.2.2.2.2]; exact hv
    · rw [declaration_identity_congr q hd' (congrArg parse.views.ModuleViews.declaration_rows hvw')
        (congrArg parse.views.ModuleViews.owner hvw') (congrArg parse.views.ModuleViews.base hvw')
        (congrArg parse.views.ModuleViews.identities hvw')]; exact hd
  have hPmc' : PartialMaskCoherent inp' rows := by
    refine ⟨fun h0 => by rw [hvw']; exact hPmc.1 (by rw [hvw'] at h0; exact h0),
      by rw [hvw']; exact hPmc.2.1, fun orig horig => ?_⟩
    rw [hvw'] at horig
    obtain ⟨hp0, hrok, hown, hmask⟩ := hPmc.2.2 orig horig
    have hLenL : arenaLen inp.t.u.levels ≤ arenaLen inp'.t.u.levels := by
      have h1 := arenaVals_eq_of_cells hlw.mem hlw'.mem hcL'
      rw [← arenaVals_length hlw.mem, ← arenaVals_length hlw'.mem, h1]
    have hrok' : DeclRowOK inp'.t inp'.env orig :=
      DeclRowOK.mono hrok (fun k v hv => by rw [hcN' k]; exact hv) hLenL
        (fun k v hv => by rw [hcNm' k]; exact hv) hnt.1 hnt'.1
    exact ⟨hp0, hrok', by rw [hvw']; exact hown, hmask⟩
  have hVrc' : ViewRoutingCoherent inp' rows := by
    refine ⟨fun h0 => by rw [hvw']; exact hVrc.1 (by rw [hvw'] at h0; exact h0),
      fun cur hc => by
        have hc0 : inp.views.current = some cur := by rw [hvw'] at hc; exact hc
        refine ⟨fun d x hl => ?_, fun x d hm => ?_⟩
        · rw [hvw'] at hl
          rcases (hVrc.2.1 cur hc0).1 d x hl with ⟨hne, hv, cp0, hcp0, hcm0⟩ | hm
          · exact .inl ⟨hne, by unfold ViewVisible at hv ⊢; rw [hvw']; exact hv, cp0, by rw [hvw']; exact hcp0, hcm0⟩
          · exact .inr (by rw [hvw']; exact hm)
        · rw [hvw'] at hm
          obtain ⟨hl, hst⟩ := (hVrc.2.1 cur hc0).2 x d hm
          refine ⟨by rw [hvw']; exact hl, ?_⟩
          rcases hst with hr | ⟨hne, how, hco, cp0, hcp0, hcm0⟩
          · exact .inl hr
          · exact .inr ⟨hne, by rw [hvw']; exact how, by rw [hvw']; exact hco, cp0, by rw [hvw']; exact hcp0, hcm0⟩,
      ⟨by rw [hvw']; exact hVrc.2.2.1,
       fun text => by rw [nameGet_agree hag' text]; exact hVrc.2.2.2.1 text,
       fun n => by rw [hvw']; exact hVrc.2.2.2.2.1 n,
       fun cur hc => by rw [hvw']; exact hVrc.2.2.2.2.2.1 cur (by rw [hvw'] at hc; exact hc),
       by rw [hvw']; exact hVrc.2.2.2.2.2.2⟩⟩
  have hC₁ : M4InputCoupled inp' ⟨T₁_base, T.isRoot⟩ := by
    refine ⟨rows, inp'.context, hrt'.trans hrt, hok', hlw', hinst', hnt',
      EffectiveCtx.of_eq (hcr'.trans hNoReset) (by rw [hctx']; exact hlive) (by rw [hctx', hgen']; exact hgenLe),
      by rw [hctx']; exact hlive, by rw [hctx', hgen']; exact hgenLe, hE', hknOK',
      hPmc', hVrc', by rw [hfp']; exact hFp.mono hFpa,
      by unfold PendingBatchOK; rw [hpb']; exact hp',
      fun _ => hStores', by rw [hchk']; exact hChkInv,
      (fun job hj => by rw [hjb'] at hj; cases hj),
      (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1), ?_⟩
    simp only [htf', ↓reduceIte]
    simp only [htfInp, ↓reduceIte] at hCov
    intro n d hr hu hp0
    rcases hCov n d hr hu hp0 with ⟨occ, hocc⟩ | ⟨job, hjm, hjn⟩ | ⟨_, hpb0, _⟩
    · exact .inl ⟨occ, hResMono n occ hocc⟩
    · subst hjn; exact .inl (hJobCov job hjm)
    · rw [hNoPb] at hpb0; cases hpb0
  exact ⟨hE₁, htfInp, htf', hjb', hp', hpb', hvw', htx', hrt', hctx', hcr'.trans hNoReset, hgen',
    hcc', hC₁, hWA₁,
    fun snaps hje => (flush_journaled hPool (fun x o back hg => hArc x o back hg) hMapErrOk
      hok hlw hinst hnt hE hje h).1,
    fun vsnaps hvj => by rw [hvw']; exact hvj,
    hResMono, hJobCov⟩

private theorem finish_env_vals_any {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    arenaVals inp'.env.names = arenaVals inp.env.names ∧
    arenaVals inp'.env.name_keys = arenaVals inp.env.name_keys := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, s0⟩, hsb0, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hsb0
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hsb0
  iterate 6 obtain ⟨_, -, hsb0⟩ := bind_eq_ok hsb0
  obtain ⟨⟨sA, bA, _⟩, hbrA, hsb0⟩ := bind_eq_ok hsb0
  have heA : sA.env = inp.env := by
    split at hbrA
    · split at hbrA
      · iterate 3 obtain ⟨_, -, hbrA⟩ := bind_eq_ok hbrA
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrA); rfl
      · obtain ⟨⟨sB, _, _⟩, hbrB, hbrA⟩ := bind_eq_ok hbrA
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrA)
        split at hbrB
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrB); rfl
        · split at hbrB
          · split at hbrB
            · obtain ⟨⟨_, sC⟩, hrec, hbrB⟩ := bind_eq_ok hbrB
              obtain ⟨_, -, hbrB⟩ := bind_eq_ok hbrB
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrB)
              exact (recheck_frame_fields hrec).2.2.2.2.2.1
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrB); rfl
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrB); rfl
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbrA); rfl
  cases bA with
  | none =>
    obtain ⟨⟨_, _⟩, -, hsb0⟩ := bind_eq_ok hsb0
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb0)
    rw [heA]; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨sR, hrelR, hsb0⟩ := bind_eq_ok hsb0
    obtain ⟨⟨_, _⟩, -, hsb0⟩ := bind_eq_ok hsb0
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb0)
    unfold parse.Input.release_batch at hrelR
    obtain ⟨_, -, hrelR⟩ := bind_eq_ok hrelR
    obtain ⟨eR, hretR, hrelR⟩ := bind_eq_ok hrelR
    cases Result.ok_injective hrelR
    unfold env.Environment.retire_snapshot at hretR
    obtain ⟨aN, haN, hretR⟩ := bind_eq_ok hretR
    obtain ⟨aK, haK, hretR⟩ := bind_eq_ok hretR
    iterate 2 obtain ⟨_, -, hretR⟩ := bind_eq_ok hretR
    cases Result.ok_injective hretR
    have hvRet : ∀ {α : Type} {ar ar' : verified_arena.Arena α} {l},
        verified_arena.Arena.retire ar l = Result.ok ar' → arenaVals ar' = arenaVals ar := by
      intro α ar ar' l hr0; unfold verified_arena.Arena.retire at hr0
      iterate 2 obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
      cases Result.ok_injective hr0; rfl
    rw [heA] at haN haK; exact ⟨hvRet haN, hvRet haK⟩

private theorem submit_any_err_preserves (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsExtendsLaw)
    {inp self1 : parse.Input} {sb : Usize}
    {r1 : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (hwN : InMemoryArenaWF inp.env.names) (hwK : InMemoryArenaWF inp.env.name_keys)
    (hsub : parse.Input.submit inp sb = Result.ok (r1, self1)) :
    self1.root = inp.root ∧ self1.context = inp.context ∧ self1.context_reset = inp.context_reset ∧
    self1.generations = inp.generations ∧ self1.views = inp.views ∧
    self1.transaction = inp.transaction ∧ self1.checks = inp.checks ∧
    self1.fingerprints = inp.fingerprints ∧
    StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
    arenaVals inp.t.scope.nodes <+: arenaVals self1.t.scope.nodes ∧
    arenaVals inp.t.scope.«meta» <+: arenaVals self1.t.scope.«meta» ∧
    arenaVals inp.t.u.levels <+: arenaVals self1.t.u.levels ∧
    InMemoryArenaWF self1.env.names ∧ InMemoryArenaWF self1.env.name_keys ∧
    EnvAgrees self1.env inp.env ∧ self1.env.checking_cache = inp.env.checking_cache ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled self1.env snaps) ∧
    ((r1 = .Ok () → self1.jobs.val = []) ∧
     (∀ e1, r1 = .Err e1 → self1.pending.val = [] ∧ self1.pending_batch = none ∧
       (self1.jobs = inp.jobs ∨ self1.jobs.val = []))) := by
  unfold parse.Input.submit at hsub
  obtain ⟨⟨r0, s1⟩, hfin1, hsub⟩ := bind_eq_ok hsub
  obtain ⟨_, _, _, _, _, hp1, hpb1, hok1, hlw1, hinst1, hpN1, hpM1, hpL1, hwN1, hwK1, hj1⟩ :=
    finish_any_result_preserves hArc hMapErr hok hlw hinst hwN hwK hfin1
  obtain ⟨fr1, fc1, fcr1, fg1, fv1, ftx1, _, fchk1, ffp1, fjb1, _, _, fdec1, fnm1, fni1, fcc1⟩ :=
    finish_extra_fields_any hfin1
  have hag1 : EnvAgrees s1.env inp.env := by
    have hretV := finish_env_vals_any hfin1
    exact ⟨by rw [fdec1], by rw [fdec1], by rw [fnm1], by rw [fnm1], by rw [fni1], by rw [fni1],
      hretV.1, hretV.2⟩
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
    exact ⟨fr1, fc1, fcr1, fg1, fv1, ftx1, fchk1, ffp1, hok1, hlw1, hinst1, hpN1, hpM1, hpL1,
      hwN1, hwK1, hag1, fcc1, hj1, (fun hc => by cases hc), fun _ _ => ⟨hp1, hpb1, .inl fjb1⟩⟩
  | Ok _ =>
    obtain ⟨bEmp, hbEmp, hsub⟩ := bind_eq_ok hsub
    cases bEmp with
    | true =>
      simp only [↓reduceIte] at hsub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
      have hjEmp : s1.jobs.val = [] := by
        unfold alloc.vec.Vec.is_empty at hbEmp
        cases hjs : s1.jobs.val with
        | nil => rfl
        | cons _ _ => simp [hjs] at hbEmp
      exact ⟨fr1, fc1, fcr1, fg1, fv1, ftx1, fchk1, ffp1, hok1, hlw1, hinst1, hpN1, hpM1, hpL1,
        hwN1, hwK1, hag1, fcc1, hj1, (fun _ => hjEmp), fun _ hc => by cases hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hsub
      obtain ⟨⟨rJ, s2⟩, hsj, hsub⟩ := bind_eq_ok hsub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
      let s1' : parse.Input := { s1 with transaction_failed := true }
      have hsj' : parse.Input.submit_jobs s1' sb = Result.ok (rJ, s2) := hsj
      obtain ⟨sr1, sc1, scr1, sg1, sv1, stx1, _, schk1, sfp1, sjb1, hok2, hlw2, hinst2,
        hvN2, hvM2, hvL2, hwN2, hwK2, hag2, scc2, hj2, hErr2, _⟩ :=
        submit_jobs_any_preserves hArc (inp := s1') hok1 hlw1 hinst1 hwN1 hwK1 hsj'
      refine ⟨sr1.trans fr1, sc1.trans fc1, scr1.trans fcr1, sg1.trans fg1, sv1.trans fv1,
        stx1.trans ftx1, schk1.trans fchk1, sfp1.trans ffp1, hok2, hlw2, hinst2,
        by rw [hvN2]; exact hpN1, by rw [hvM2]; exact hpM1, by rw [hvL2]; exact hpL1,
        hwN2, hwK2, hag2.trans hag1, scc2.trans fcc1, fun snaps hj => hj2 snaps (hj1 snaps hj),
        (fun _ => sjb1), fun e1 he1 => ?_⟩
      obtain ⟨hpe, hpbe⟩ := hErr2 e1 he1
      exact ⟨by rw [hpe]; exact hp1, hpbe.trans hpb1, .inr sjb1⟩

/-- **Headline Theorem (`parse.Input.flush` `.Err e` Poisoned-State Derivation):**
when `parse.Input.flush inp = Result.ok (.Err e, inp')` inside an active transaction
(`inp.transaction.isSome = true`), proves that `inp'.transaction_failed = true` and **derives**
the poisoned branch of `M4InputCoupled inp' T` directly (retaining all settled rows of `T.base.B`
inside `inp'.env` while preserving `arenaVals <+:`, `EnvJournaled`, and `ViewsJournaled` so a
subsequent `rollback` recovers the clean checkpoint state!). -/
theorem m4_flush_err_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsExtendsLaw)
    {inp inp' : parse.Input} {T : M4Target} {e : error_ast.Error error.Diagnostic}
    (_hTx : inp.transaction.isSome = true)
    (hC : M4InputCoupled inp T)
    (hRetained : ∀ {_hE₀ : EnvWF T.base.E} {ctx0 : synthetic.Context},
      EffectiveCtx inp ctx0 →
      (inp.transaction_failed = false →
        ∀ n occ, T.base.B.resolve n = some occ →
          ∃ d, env.Environment.get inp.env n = Result.ok (.Ok d) ∧
            d.unsafe_ = false ∧ d.«partial» = false))
    (hE₀ : EnvWF T.base.E)
    (h : parse.Input.flush inp = Result.ok (.Err e, inp')) :
    inp'.transaction_failed = true ∧
    M4InputCoupled inp' T ∧
    inp'.root = inp.root ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    arenaVals inp.t.scope.nodes <+: arenaVals inp'.t.scope.nodes ∧
    arenaVals inp.t.scope.«meta» <+: arenaVals inp'.t.scope.«meta» ∧
    arenaVals inp.t.u.levels <+: arenaVals inp'.t.u.levels ∧
    EnvAgrees inp'.env inp.env ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) := by
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    hPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  have hBuildPoisoned : ∀ (c : parse.Input),
      c.transaction_failed = true →
      c.root = inp.root → c.context = inp.context → c.context_reset = inp.context_reset →
      c.generations = inp.generations → c.views = inp.views → c.transaction = inp.transaction →
      c.checks = inp.checks → c.fingerprints = inp.fingerprints →
      StoreOK c.t.u.levels c.t.scope → LevelArenaWF c.t.u.levels → InstOK c.t →
      arenaVals inp.t.scope.nodes <+: arenaVals c.t.scope.nodes →
      arenaVals inp.t.scope.«meta» <+: arenaVals c.t.scope.«meta» →
      arenaVals inp.t.u.levels <+: arenaVals c.t.u.levels →
      InMemoryArenaWF c.env.names → InMemoryArenaWF c.env.name_keys →
      EnvAgrees c.env inp.env → c.env.checking_cache = inp.env.checking_cache →
      (c.pending.val = [] ∧ c.pending_batch = none) →
      (c.jobs = inp.jobs ∨ c.jobs.val = []) →
      inp.transaction_failed = false →
      M4InputCoupled c T := by
    intro c htfC hrtC hctxC hcrC hgenC hvwC _ hchkC hfpC hokC hlwC hinstC hpN hpM hpL hwNC hwKC
      hagC hccC ⟨hpC, hpbC⟩ hjbC htf0
    have hntC : NameTablesOK c.env := NameTablesOK.agree hnt hagC hwNC hwKC
    have hxN : ArenaExtends inp.t.scope.nodes c.t.scope.nodes :=
      arenaExtends_of_prefix hok.terms.nodesWF hokC.terms.nodesWF hpN
    have hxL : ArenaExtends inp.t.u.levels c.t.u.levels :=
      arenaExtends_of_prefix hlw.mem hlwC.mem hpL
    have hLenL : arenaLen inp.t.u.levels ≤ arenaLen c.t.u.levels := by
      rw [← arenaVals_length hlw.mem, ← arenaVals_length hlwC.mem]; exact List.IsPrefix.length_le hpL
    have hxNm : ArenaExtends inp.env.names c.env.names :=
      arenaExtends_of_prefix hnt.1 hwNC (by rw [hagC.2.2.2.2.2.2.1])
    have hxK : ArenaExtends inp.env.name_keys c.env.name_keys :=
      arenaExtends_of_prefix hnt.2.1 hwKC (by rw [hagC.2.2.2.2.2.2.2])
    have hEnvLift : ∀ c0, EnvOK inp.t inp.env c0 rows → EnvOK c.t c.env c0 rows := fun c0 hE0 => by
      have hE1 : EnvOK c.t inp.env c0 rows :=
        { hE0 with
          tyClosed := fun n d hr => termClosed_mono (hE0.tyClosed n d hr) hxN
          valueClosed := fun n d v hi hr hk => termClosed_mono (hE0.valueClosed n d v hi hr hk) hxN
          rhsClosed := fun n d np ni nm nmin rs k ind r hr hk hm =>
            termClosed_mono (hE0.rhsClosed n d np ni nm nmin rs k ind r hr hk hm) hxN
          resLevel := fun n d np ni ct rec rf ns al res idx hr hk =>
            Nat.lt_of_lt_of_le (hE0.resLevel n d np ni ct rec rf ns al res idx hr hk) hLenL }
      exact hE1.agree rfl rfl hagC (.inr hccC) hwNC
    have hEC : EnvOK c.t c.env ctx rows := hEnvLift ctx hE
    have hknC : KnownOK c.env ctx ctx.known := fun o s hm =>
      (resolve_congr (fun k => nameGet_agree hagC k) ctx s).trans (hknOK o s hm)
    have hSpEq : ∀ text, parse.views.Input.spelling c text = parse.views.Input.spelling inp text := fun text => by
      unfold parse.views.Input.spelling
      have hng := nameGet_agree hagC text
      unfold nameGet at hng
      unfold env.Environment.impl.name_map
      simp only [alloc.sync.Arc.deref, bind_ok] at hng ⊢
      rw [hng]
      congr 1; funext o
      cases o with
      | none => rfl
      | some val =>
        have hvcEq : parse.views.Input.visible_constant c val = parse.views.Input.visible_constant inp val := by
          unfold parse.views.Input.visible_constant; rw [hvwC]
        dsimp only
        rw [hvcEq]
        congr 1; funext vis
        split
        · have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) c.env.decls val =
              storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) inp.env.decls val := by
            unfold storage.Map.contains_key
            have hdm := lookupDeclInMap_agree hagC val
            unfold Leap.EndStatement.lookupDeclInMap at hdm; rw [hdm]
          simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
          rw [hck, hvwC]
        · rfl
    have hEffC : EffectiveCtx c ctx :=
      ⟨hEff.1, by rw [hgenC]; exact hEff.2.1,
       fun h0 => (hEff.2.2.1 (by rw [← hcrC]; exact h0)).trans hctxC.symm,
       fun h0 => let ⟨hsp, hnw⟩ := hEff.2.2.2 (by rw [← hcrC]; exact h0); ⟨spellingNames_congr hSpEq hsp, hnw⟩⟩
    have hPmcC : PartialMaskCoherent c rows := by
      refine ⟨fun h0 => by rw [hvwC]; exact hPmc.1 (by rw [hvwC] at h0; exact h0),
        by rw [hvwC]; exact hPmc.2.1, fun orig horig => ?_⟩
      rw [hvwC] at horig
      obtain ⟨hp0, hrok, hown, hmask⟩ := hPmc.2.2 orig horig
      exact ⟨hp0, DeclRowOK.mono hrok hxN hLenL hxNm hnt.1 hwNC, by rw [hvwC]; exact hown, hmask⟩
    have hVrcC : ViewRoutingCoherent c rows := by
      refine ⟨fun h0 => by rw [hvwC]; exact hVrc.1 (by rw [hvwC] at h0; exact h0),
        fun cur hc => by
          have hc0 : inp.views.current = some cur := by rw [hvwC] at hc; exact hc
          refine ⟨fun d x hl => ?_, fun x d hm => ?_⟩
          · rw [hvwC] at hl
            rcases (hVrc.2.1 cur hc0).1 d x hl with ⟨hne, hv, cp0, hcp0, hcm0⟩ | hm
            · exact .inl ⟨hne, by unfold ViewVisible at hv ⊢; rw [hvwC]; exact hv, cp0, by rw [hvwC]; exact hcp0, hcm0⟩
            · exact .inr (by rw [hvwC]; exact hm)
          · rw [hvwC] at hm
            obtain ⟨hl, hst⟩ := (hVrc.2.1 cur hc0).2 x d hm
            refine ⟨by rw [hvwC]; exact hl, ?_⟩
            rcases hst with hr | ⟨hne, how, hco, cp0, hcp0, hcm0⟩
            · exact .inl hr
            · exact .inr ⟨hne, by rw [hvwC]; exact how, by rw [hvwC]; exact hco, cp0, by rw [hvwC]; exact hcp0, hcm0⟩,
        ⟨by rw [hvwC]; exact hVrc.2.2.1,
         fun text => by rw [nameGet_agree hagC text]; exact hVrc.2.2.2.1 text,
         fun n => by rw [hvwC]; exact hVrc.2.2.2.2.1 n,
         fun cur hc => by rw [hvwC]; exact hVrc.2.2.2.2.2.1 cur (by rw [hvwC] at hc; exact hc),
         by rw [hvwC]; exact hVrc.2.2.2.2.2.2⟩⟩
    have hFpaC : FingerprintsAgree inp c :=
      FingerprintsAgree.of_arenaExtends hxN hxL hxK hok.terms.nodesWF hokC.terms.nodesWF
        hlw.mem hlwC.mem hnt.2.1 hwKC fun q d hd => by
          unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key at hd ⊢
          simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
          have hdm := lookupDeclInMap_agree hagC q
          unfold Leap.EndStatement.lookupDeclInMap at hdm
          rw [hdm, hvwC]; exact hd
    have hRet := hRetained (_hE₀ := hE₀) hEff htf0
    let rows_clean : U32 → Option env.Decl := fun n => if (T.base.B.resolve n).isSome then rows n else none
    refine M4InputCoupled.poisoned_of_clean_extend (rows_clean := rows_clean) (rows' := rows)
      htfC (fun n d hrc => by dsimp only [rows_clean] at hrc; split at hrc <;> [exact hrc; cases hrc])
      (fun n d hrc _ _ => by
        dsimp only [rows_clean] at hrc
        cases hres : T.base.B.resolve n with
        | none => simp [hres] at hrc
        | some occ => exact ⟨occ, rfl⟩)
      (fun n occ hres => by
        obtain ⟨d, hget, hu, hp0⟩ := hRet n occ hres
        have hrow := (env_get_rows hE.table n d).mp hget
        exact ⟨d, by dsimp only [rows_clean]; simp [hres, hrow], hu, hp0⟩)
      (hrtC.trans hrt) hokC hlwC hinstC hntC hEffC
      (by rw [hctxC]; exact hlive) (by rw [hctxC, hgenC]; exact hgenLe) hEC hknC hPmcC hVrcC
      (by rw [hfpC]; exact hFp.mono hFpaC)
      (by unfold PendingBatchOK; rw [hpbC]; exact hpC)
      (by rw [hchkC]; exact hChkInv) ?_ ?_
    · rcases hjbC with hjbEq | hjbNil
      · intro job hj; rw [hjbEq] at hj
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
        exact ⟨a1, a2, a3, a4, by rw [hgenC]; exact a5, by rw [hctxC]; exact a6,
          fun o s hm => (resolve_congr (fun k => nameGet_agree hagC k) job.context s).trans (a7 o s hm),
          hEnvLift job.context a8⟩
      · intro job hj; rw [hjbNil] at hj; cases hj
    · rcases hjbC with hjbEq | hjbNil
      · rw [hjbEq]; exact hJobsUniq
      · intro j1 hj1; rw [hjbNil] at hj1; cases hj1
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  cases rdy with
  | Err e0 =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have htfT : inp.transaction_failed = true := by
      unfold parse.transaction.Input.transaction_ready at hrdy
      cases h0 : inp.transaction_failed with
      | false => rw [h0] at hrdy; cases Result.ok_injective hrdy
      | true => rfl
    exact ⟨htfT,
      ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
       hPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
      EnvAgrees.refl _, fun _ hj => hj, fun _ hvj => hvj⟩
  | Ok _ =>
    have htf0 : inp.transaction_failed = false := (transaction_ready_spec inp hrdy).2 rfl
    obtain ⟨sb, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c⟩, hand, h⟩ := bind_eq_ok h
    obtain ⟨res, hres, h⟩ := bind_eq_ok h
    have hTxRes : inp' = { c with transaction_failed := true } ∧ c.transaction = inp.transaction →
        inp'.transaction_failed = true := fun ⟨heq, _⟩ => by rw [heq]
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, hok1, hlw1, hinst1, hpN1, hpM1, hpL1,
      hwN1, hwK1, hag1, hcc1, hj1, hSubOk, hSubErr⟩ :=
      submit_any_err_preserves hArc hMapErr hok hlw hinst hnt.1 hnt.2.1 hsub
    -- Unfold `and_then` (`r2`, `c`)
    have hCState : c.root = inp.root ∧ c.context = inp.context ∧ c.context_reset = inp.context_reset ∧
        c.generations = inp.generations ∧ c.views = inp.views ∧
        c.transaction = inp.transaction ∧ c.checks = inp.checks ∧ c.fingerprints = inp.fingerprints ∧
        StoreOK c.t.u.levels c.t.scope ∧ LevelArenaWF c.t.u.levels ∧ InstOK c.t ∧
        arenaVals inp.t.scope.nodes <+: arenaVals c.t.scope.nodes ∧
        arenaVals inp.t.scope.«meta» <+: arenaVals c.t.scope.«meta» ∧
        arenaVals inp.t.u.levels <+: arenaVals c.t.u.levels ∧
        InMemoryArenaWF c.env.names ∧ InMemoryArenaWF c.env.name_keys ∧
        EnvAgrees c.env inp.env ∧ c.env.checking_cache = inp.env.checking_cache ∧
        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled c.env snaps) ∧
        c.pending.val = [] ∧ c.pending_batch = none ∧
        (c.jobs = inp.jobs ∨ c.jobs.val = []) := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand
      obtain ⟨⟨_, _, _⟩, hinner, hand⟩ := bind_eq_ok hand
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
        obtain ⟨hp1, hpb1, hjb1⟩ := hSubErr e1 rfl
        exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, hok1, hlw1, hinst1, hpN1, hpM1, hpL1,
          hwN1, hwK1, hag1, hcc1, hj1, hp1, hpb1, hjb1⟩
      | Ok _ =>
        obtain ⟨⟨_, c2⟩, hcall, hinner⟩ := bind_eq_ok hinner
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
        obtain ⟨⟨_, s2'⟩, hf2, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
        obtain ⟨_, _, _, _, _, hp2, hpb2, hok2, hlw2, hinst2, hpN2, hpM2, hpL2, hwN2, hwK2, hj2⟩ :=
          finish_any_result_preserves hArc hMapErr hok1 hlw1 hinst1 hwN1 hwK1 hf2
        obtain ⟨fr2, fc2, fcr2, fg2, fv2, ftx2, _, fchk2, ffp2, fjb2, _, _, fdec2, fnm2, fni2, fcc2⟩ :=
          finish_extra_fields_any hf2
        have hag2 : EnvAgrees s2'.env self1.env := by
          have hretV := finish_env_vals_any hf2
          exact ⟨by rw [fdec2], by rw [fdec2], by rw [fnm2], by rw [fnm2], by rw [fni2], by rw [fni2],
            hretV.1, hretV.2⟩
        exact ⟨fr2.trans s1, fc2.trans s2, fcr2.trans s3, fg2.trans s4, fv2.trans s5, ftx2.trans s6,
          fchk2.trans s7, ffp2.trans s8, hok2, hlw2, hinst2,
          hpN1.trans hpN2, hpM1.trans hpM2, hpL1.trans hpL2, hwN2, hwK2, hag2.trans hag1,
          fcc2.trans hcc1, fun snaps hj => hj2 snaps (hj1 snaps hj), hp2, hpb2,
          .inr (by rw [fjb2]; exact hSubOk rfl)⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, hokC, hlwC, hinstC, hpNC, hpMC, hpLC,
      hwNC, hwKC, hagC, hccC, hjC, hpC, hpbC, hjbC⟩ := hCState
    -- `transaction_result c res = ok (.Err e, inp')` sets `transaction_failed := true`:
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨bErr, hbErr, h⟩ := bind_eq_ok h
    have hResErr : res = .Err e := by
      cases bErr with
      | true =>
        simp only [↓reduceIte] at h
        exact (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact (Prod.mk.inj (Result.ok_injective h)).1
    have hbErrT : bErr = true := by
      rw [hResErr] at hbErr
      unfold core.result.Result.is_err at hbErr
      exact (Result.ok_injective hbErr).symm
    rw [hbErrT] at h
    simp only [↓reduceIte] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl,
      hBuildPoisoned { c with transaction_failed := true } rfl c1 c2 c3 c4 c5 c6 c7 c8
        hokC hlwC hinstC hpNC hpMC hpLC hwNC hwKC hagC hccC ⟨hpC, hpbC⟩ hjbC htf0,
      c1, c2, c3, c4, c5, c6, hpNC, hpMC, hpLC, hagC, hjC, fun _ hvj => by rw [c5]; exact hvj⟩

/-- **Coupled In-View `parse.Input.flush` on an Idle Input:**
works BOTH inside and outside an active module view (`inp.views` is untouched!), preserving
`M4InputCoupled`, `WorldAgreesC`, `EnvJournaled`, and `ViewsJournaled`. -/
theorem m4_flush_idle_coupled (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {T : M4Target}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.root = inp.root ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
    M4InputCoupled inp' T ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨ht, he, hjb', hp', hpb', hv, htx, htf'⟩ := flush_idle hMapErr hMapErrOk hj hp hpb h
  have hExtra : inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
      inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.fingerprints = inp.fingerprints := by
    have hfl := h
    unfold parse.Input.flush at hfl
    obtain ⟨rdy, -, hfl⟩ := bind_eq_ok hfl
    cases rdy with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl)).1
    | Ok _ =>
      obtain ⟨_, -, hfl⟩ := bind_eq_ok hfl
      obtain ⟨⟨r1, self1⟩, hsub, hfl⟩ := bind_eq_ok hfl
      have hFinExtra : ∀ {a b : parse.Input} {r0},
          a.pending.val = [] → a.pending_batch = none → parse.Input.finish a = Result.ok (r0, b) →
          b.root = a.root ∧ b.context = a.context ∧ b.context_reset = a.context_reset ∧
          b.generations = a.generations ∧ b.stores = a.stores ∧ b.checks = a.checks ∧
          b.fingerprints = a.fingerprints := by
        intro a b r0 hap hapb hfa
        unfold parse.Input.finish at hfa
        simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfa
        obtain ⟨⟨_, s0⟩, hsb, hfa⟩ := bind_eq_ok hfa
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfa)
        unfold parse.Input.settle_batch at hsb
        simp only [core.option.Option.take, hapb, Aeneas.Std.uncurry_apply_pair,
          core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hsb
        obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
        obtain ⟨⟨v, _⟩, htk, hsb⟩ := bind_eq_ok hsb
        unfold core.mem.take at htk
        simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htk
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htk)
        obtain ⟨it, hit, hsb⟩ := bind_eq_ok hsb
        unfold alloc.vec.IntoIteratorVec.into_iter at hit
        cases Result.ok_injective hit
        obtain ⟨⟨_, _, _, _, _, _⟩, hlp, hsb⟩ := bind_eq_ok hsb
        cases settle_batch_loop_empty none _ _ _ _ _ _ _ _ hlp hap
        obtain ⟨⟨s2, b2, _⟩, hm, hsb⟩ := bind_eq_ok hsb
        iterate 3 obtain ⟨_, -, hm⟩ := bind_eq_ok hm
        have hmInj := Result.ok_injective hm
        simp only [Prod.mk.injEq] at hmInj
        obtain ⟨rfl, rfl, rfl⟩ := hmInj
        obtain ⟨⟨_, _⟩, -, hsb⟩ := bind_eq_ok hsb
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hSubExtra : self1.root = inp.root ∧ self1.context = inp.context ∧
          self1.context_reset = inp.context_reset ∧ self1.generations = inp.generations ∧
          self1.stores = inp.stores ∧ self1.checks = inp.checks ∧
          self1.fingerprints = inp.fingerprints ∧
          self1.pending.val = [] ∧ self1.pending_batch = none := by
        unfold parse.Input.submit at hsub
        obtain ⟨⟨r0, s1⟩, hf1, hsub⟩ := bind_eq_ok hsub
        obtain ⟨_, _, hp1, hpb1, _, hj1, _⟩ := finish_idle hMapErr hp hpb hf1
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hFinExtra hp hpb hf1
        cases r0 with
        | Err _ =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
          exact ⟨a1, a2, a3, a4, a5, a6, a7, hp1, hpb1⟩
        | Ok _ =>
          obtain ⟨b0, hb0, hsub⟩ := bind_eq_ok hsub
          have hb0T : b0 = true := by
            unfold alloc.vec.Vec.is_empty at hb0
            rw [hj1, hj] at hb0; exact (Result.ok_injective hb0).symm
          rw [hb0T] at hsub; simp only [↓reduceIte] at hsub
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
          exact ⟨a1, a2, a3, a4, a5, a6, a7, hp1, hpb1⟩
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, hp1, hpb1⟩ := hSubExtra
      obtain ⟨⟨r2, c⟩, hand, hfl⟩ := bind_eq_ok hfl
      have hCExtra : c.root = self1.root ∧ c.context = self1.context ∧
          c.context_reset = self1.context_reset ∧ c.generations = self1.generations ∧
          c.stores = self1.stores ∧ c.checks = self1.checks ∧ c.fingerprints = self1.fingerprints := by
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand
        obtain ⟨⟨_, _, _⟩, hinner, hand⟩ := bind_eq_ok hand
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, c2⟩, hcall, hinner⟩ := bind_eq_ok hinner
          unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
          obtain ⟨⟨_, s2⟩, hf2, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
          exact hFinExtra hp1 hpb1 hf2
      obtain ⟨_, -, hfl⟩ := bind_eq_ok hfl
      unfold parse.transaction.Input.transaction_result at hfl
      obtain ⟨b0, -, hfl⟩ := bind_eq_ok hfl
      cases b0 with
      | true =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfl)
        exact ⟨hCExtra.1.trans e1, hCExtra.2.1.trans e2, hCExtra.2.2.1.trans e3,
          hCExtra.2.2.2.1.trans e4, hCExtra.2.2.2.2.1.trans e5, hCExtra.2.2.2.2.2.1.trans e6,
          hCExtra.2.2.2.2.2.2.trans e7⟩
      | false =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfl)
        exact ⟨hCExtra.1.trans e1, hCExtra.2.1.trans e2, hCExtra.2.2.1.trans e3,
          hCExtra.2.2.2.1.trans e4, hCExtra.2.2.2.2.1.trans e5, hCExtra.2.2.2.2.2.1.trans e6,
          hCExtra.2.2.2.2.2.2.trans e7⟩
  obtain ⟨hrt, hctx, hcr, hgen, hst, hchk, hfp⟩ := hExtra
  have htfInp : inp.transaction_failed = false := by
    have hfl := h
    unfold parse.Input.flush at hfl
    obtain ⟨rdy, hrdy, hfl⟩ := bind_eq_ok hfl
    cases rdy with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl)).1
    | Ok _ => exact (transaction_ready_spec inp hrdy).2 rfl
  have hC' : M4InputCoupled inp' T := by
    refine m4_coupled_reframe hC hrt ht he hctx hgen
      (fun ctx0 hEff0 =>
        ⟨hEff0.1, by rw [hgen]; exact hEff0.2.1,
         fun h0 => (hEff0.2.2.1 (by rw [← hcr]; exact h0)).trans hctx.symm,
         fun h0 => let ⟨hsp, hnw⟩ := hEff0.2.2.2 (by rw [← hcr]; exact h0)
           ⟨spellingNames_congr (fun text => by
              unfold parse.views.Input.spelling parse.views.Input.visible_constant; rw [he, hv]) hsp, hnw⟩⟩)
      (htf'.trans htfInp.symm)
      (congrArg parse.views.ModuleViews.current hv)
      (congrArg parse.views.ModuleViews.«local» hv)
      (congrArg parse.views.ModuleViews.minted hv)
      (congrArg parse.views.ModuleViews.copies hv)
      (congrArg parse.views.ModuleViews.copy_of hv)
      (congrArg parse.views.ModuleViews.partial_definitions hv)
      (fun n hn => by unfold ViewVisible at hn ⊢; rw [hv]; exact hn)
      (fun q ow ho => by rw [hv]; exact ho)
      (fun hTot => ⟨by rw [hv]; exact hTot.1, fun text => by rw [he]; exact hTot.2.1 text,
        fun n => by rw [hv]; exact hTot.2.2.1 n,
        fun cur hc => by rw [hv]; exact hTot.2.2.2.1 cur (by rw [hv] at hc; exact hc),
        by rw [hv]; exact hTot.2.2.2.2⟩)
      (fun orig _ cur owner modIdx _ how hinc hmod => by rw [hv]; exact ⟨how, hinc, hmod⟩)
      (fun hf => by
        rw [hfp]
        exact hf.mono ⟨fun _ _ hx => by rw [ht]; exact hx, fun _ _ hx => by rw [ht]; exact hx,
          fun _ _ hx => by rw [he]; exact hx,
          fun q d hd => by rw [declaration_identity_congr q (congrArg env.Environment.decls he)
            (congrArg parse.views.ModuleViews.declaration_rows hv)
            (congrArg parse.views.ModuleViews.owner hv)
            (congrArg parse.views.ModuleViews.base hv)
            (congrArg parse.views.ModuleViews.identities hv)]; exact hd⟩)
      (alloc.vec.Vec.ext _ _ (hp'.trans hp.symm))
      (hpb'.trans hpb.symm) hst hchk ?_
    exact alloc.vec.Vec.ext _ _ (hjb'.trans hj.symm)
  exact ⟨ht, he, hv, htx, htf', hp', hpb', hjb', hrt, hctx, hcr, hgen, hC',
    fun _ hje => by rw [he]; exact hje,
    fun _ hvj => by rw [hv]; exact hvj,
    fun {hE₀} {ctx} hWA => by
      have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
        unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [ht]
      rw [ht, he, hL]; exact hWA⟩

/-! #### In-View Declaration Installation & Registration (`ModuleViews.register`, `register_installed`, `install`, `declare`) -/

/-- `parse.views.ModuleViews.register` preserves `ViewsJournaled`, `PartialMaskCoherent` (for any
freshly installed `n` outside `partial_definitions`), and Rust-faithful `ViewRoutingCoherent`
(upgrading minted entries `(n, display)` cleanly to installed copies with `owner[n] = cur`,
`copy_of[n] = display`, `n ∈ copies[display]`, `local[display] = n`!). -/
theorem m4_views_register_spec {inp : parse.Input} {n display : U32}
    {mv : parse.views.ModuleViews} {rows : U32 → Option env.Decl}
    (hcur : ∀ cur, inp.views.current = some cur →
      parse.views.ModuleViews.includes inp.views cur cur = Result.ok true)
    (hFreshPmc : ∀ orig ∈ inp.views.partial_definitions.val, orig.name ≠ n)
    (hMintMatch : ∀ d0, mapGetU32 inp.views.minted n = Result.ok (some d0) → d0 = display ∧ n ≠ display)
    (hMintDisp : ∀ c, mapGetU32 inp.views.minted c = Result.ok (some display) → c = n)
    (hVrcPre :
      (inp.views.current = none →
        mapLenU32 inp.views.«local» = Result.ok 0#usize ∧
        (∀ d, mapGetU32 inp.views.«local» d = Result.ok none) ∧
        mapLenU32 inp.views.minted = Result.ok 0#usize ∧
        ∀ c, mapGetU32 inp.views.minted c = Result.ok none) ∧
      (∀ cur, inp.views.current = some cur →
        (∀ d c, mapGetU32 inp.views.«local» d = Result.ok (some c) →
          (c ≠ d ∧ ViewVisible inp c ∧
            ∃ copies, mapGetU32Vec inp.views.copies d = Result.ok (some copies) ∧ c ∈ copies.val) ∨
          mapGetU32 inp.views.minted c = Result.ok (some d)) ∧
        (∀ c d, mapGetU32 inp.views.minted c = Result.ok (some d) →
          mapGetU32 inp.views.«local» d = Result.ok (some c) ∧
          (c = n ∨ rows c = none ∨
            (c ≠ d ∧ mapGetU32 inp.views.owner c = Result.ok (some cur) ∧
             mapGetU32 inp.views.copy_of c = Result.ok (some d) ∧
             ∃ copies, mapGetU32Vec inp.views.copies d = Result.ok (some copies) ∧ c ∈ copies.val)))) ∧
      ViewsMapsTotal inp)
    (hPmc : PartialMaskCoherent inp rows)
    (hReg : parse.views.ModuleViews.register inp.views n display inp.env = Result.ok mv) :
    let inp' := { inp with views := mv }
    mv.current = inp.views.current ∧
    mv.partial_definitions = inp.views.partial_definitions ∧
    mv.minted = inp.views.minted ∧
    mv.closures = inp.views.closures ∧
    mv.modules = inp.views.modules ∧
    mv.identities = inp.views.identities ∧
    mv.base = inp.views.base ∧
    (∀ q, q ≠ n → mapGetU32 mv.owner q = mapGetU32 inp.views.owner q) ∧
    (∀ q, q ≠ n → mapGetU32Pair mv.declaration_rows q = mapGetU32Pair inp.views.declaration_rows q) ∧
    (∀ cur, inp.views.current = some cur → mapGetU32 mv.owner n = Result.ok (some cur)) ∧
    PartialMaskCoherent inp' rows ∧
    ViewRoutingCoherent inp' rows ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled mv vsnaps) := by
  dsimp only
  unfold parse.views.ModuleViews.register at hReg
  cases hcv : inp.views.current with
  | none =>
    rw [hcv] at hReg; cases Result.ok_injective hReg
    refine ⟨hcv, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      (fun _ hc => by cases hc), hPmc,
      ⟨hVrcPre.1, (fun _ hc => by dsimp only at hc; rw [hcv] at hc; cases hc), hVrcPre.2.2⟩, fun _ hj => hj⟩
  | some cur =>
    rw [hcv] at hReg
    obtain ⟨mOw, hmOw, hReg⟩ := bind_eq_ok hReg
    simp only [lift, bind_ok] at hReg
    obtain ⟨oId, -, hReg⟩ := bind_eq_ok hReg
    obtain ⟨⟨mDr, i1⟩, hDr, hReg⟩ := bind_eq_ok hReg
    have hOwGet : ∀ q, mapGetU32 mOw q = if q = n then Result.ok (some cur) else mapGetU32 inp.views.owner q := fun q => by
      unfold mapGetU32
      simpa using map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        (B := core.borrow.Borrow.Blanket U32) (f := id) core.clone.CloneU32
        lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hmOw q
    have hDrInfo : (∀ q, q ≠ n → mapGetU32Pair mDr q = mapGetU32Pair inp.views.declaration_rows q) ∧
        (∀ sn, Journaled inp.views.declaration_rows sn → Journaled mDr sn ∧ mDr.flat = inp.views.declaration_rows.flat) := by
      split at hDr
      · obtain ⟨m2, hm2, hDr⟩ := bind_eq_ok hDr
        obtain ⟨_, -, hDr⟩ := bind_eq_ok hDr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hDr)
        refine ⟨fun q hqn => ?_, fun sn hj => journaled_insert _ _ _ _ ⟨lawfulEq_u32, fun _ => rfl⟩ hj hm2⟩
        unfold mapGetU32Pair
        have hg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (B := core.borrow.Borrow.Blanket U32) (f := id) core.clone.CloneU32
          lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hm2 q
        simpa [hqn] using hg
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hDr)
        exact ⟨fun _ _ => rfl, fun _ hj => ⟨hj, rfl⟩⟩
    have hVisMono : ∀ (vOut : parse.views.ModuleViews),
        vOut.current = some cur → vOut.owner = mOw → vOut.closures = inp.views.closures →
        (∀ x, ViewVisible inp x → ViewVisible { inp with views := vOut } x) ∧
        ViewVisible { inp with views := vOut } n := by
      intro vOut hvc hvo hvcl
      have hIncCur : parse.views.ModuleViews.includes vOut cur cur = Result.ok true := by
        unfold parse.views.ModuleViews.includes; rw [hvcl]; exact hcur cur hcv
      refine ⟨fun x hx => ?_, ?_⟩
      · unfold ViewVisible parse.views.ModuleViews.visible at hx ⊢
        rw [hvc, hvo]; rw [hcv] at hx
        by_cases hxn : x = n
        · subst hxn
          have ho : mapGetU32 mOw x = Result.ok (some cur) := by rw [hOwGet]; simp
          unfold mapGetU32 at ho; dsimp only; rw [ho, bind_ok]; exact hIncCur
        · have ho : mapGetU32 mOw x = mapGetU32 inp.views.owner x := by rw [hOwGet]; simp [hxn]
          unfold mapGetU32 at ho; dsimp only; rw [ho]
          unfold parse.views.ModuleViews.includes at hx ⊢; rw [hvcl]; exact hx
      · unfold ViewVisible parse.views.ModuleViews.visible
        rw [hvc, hvo]
        have ho : mapGetU32 mOw n = Result.ok (some cur) := by rw [hOwGet]; simp
        unfold mapGetU32 at ho; dsimp only; rw [ho, bind_ok]; exact hIncCur
    have hBuildPmc : ∀ (vOut : parse.views.ModuleViews),
        vOut.current = some cur → vOut.partial_definitions = inp.views.partial_definitions →
        vOut.owner = mOw → vOut.closures = inp.views.closures → vOut.modules = inp.views.modules →
        (∀ d0 copies, mapGetU32Vec inp.views.copies d0 = Result.ok (some copies) →
          ∃ copies', mapGetU32Vec vOut.copies d0 = Result.ok (some copies') ∧ ∀ x ∈ copies.val, x ∈ copies'.val) →
        PartialMaskCoherent { inp with views := vOut } rows := by
      intro vOut hvc hvpd hvo hvcl hvmod hCopGrow
      refine ⟨(fun h0 => by dsimp only at h0; rw [hvc] at h0; cases h0),
        by dsimp only; rw [hvpd]; exact hPmc.2.1, fun orig horig => ?_⟩
      dsimp only at horig; rw [hvpd] at horig
      obtain ⟨hp0, hrok, ⟨c0, ow, hc0, how0, hne, hinc, modIdx, disp, hmod0, hdisp0⟩, hmask⟩ :=
        hPmc.2.2 orig horig
      have hcEq : c0 = cur := Option.some.inj (hc0.symm.trans hcv)
      subst c0
      have hneN : orig.name ≠ n := hFreshPmc orig horig
      refine ⟨hp0, hrok, ⟨cur, ow, hvc, by dsimp only; rw [hvo, hOwGet]; simp only [hneN, ↓reduceIte]; exact how0,
        hne, by unfold parse.views.ModuleViews.includes at hinc ⊢; rw [hvcl]; exact hinc,
        modIdx, disp, by dsimp only; rw [hvmod]; exact hmod0, ?_⟩, hmask⟩
      rcases hdisp0 with rfl | ⟨copies, hcp0, hcm0⟩
      · exact .inl rfl
      · obtain ⟨copies', hcp', hsub⟩ := hCopGrow disp copies hcp0
        exact .inr ⟨copies', hcp', hsub orig.name hcm0⟩
    have hBuildVJ : ∀ (vOut : parse.views.ModuleViews),
        vOut.modules = inp.views.modules → vOut.ordinals_by_name = inp.views.ordinals_by_name →
        vOut.artifacts = inp.views.artifacts → vOut.owner = mOw → vOut.declaration_rows = mDr →
        vOut.closures = inp.views.closures → vOut.identities = inp.views.identities →
        vOut.names = inp.views.names → vOut.parents = inp.views.parents →
        (∀ sn, Journaled inp.views.copies sn → Journaled vOut.copies sn ∧ vOut.copies.flat = inp.views.copies.flat) →
        (∀ sn, Journaled inp.views.copy_of sn → Journaled vOut.copy_of sn ∧ vOut.copy_of.flat = inp.views.copy_of.flat) →
        (BaseLenWF inp.views.repeated → BaseExtends inp.views.repeated vOut.repeated) →
        ∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled vOut vsnaps := by
      intro vOut h0 h1 h2 h3 h4 h5 h6 h7 h8 hCopJ hCoJ hRepExt vsnaps hj
      obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hj
      obtain ⟨j3', fl3⟩ := journaled_insert _ _ _ _ ⟨lawfulEq_u32, fun _ => rfl⟩ j3 hmOw
      obtain ⟨j4', fl4⟩ := hDrInfo.2 _ j4
      obtain ⟨j5', fl5⟩ := hCopJ _ j5
      obtain ⟨j6', fl6⟩ := hCoJ _ j6
      have hRep := hRepExt hbwf.2.2.2.2.1
      have hRel : ViewsSnapRel inp.views vOut :=
        ⟨by rw [h0], by rw [h1], by rw [h2], by rw [h3]; exact fl3, by rw [h4]; exact fl4, fl5, fl6,
         by rw [h5]; exact BaseExtends.refl hbwf.1, by rw [h6]; exact BaseExtends.refl hbwf.2.1,
         by rw [h7]; exact BaseExtends.refl hbwf.2.2.1, by rw [h8]; exact BaseExtends.refl hbwf.2.2.2.1, hRep⟩
      have hbwf' : ViewsBaseLenWF vOut :=
        ⟨by rw [h5]; exact hbwf.1, by rw [h6]; exact hbwf.2.1, by rw [h7]; exact hbwf.2.2.1,
         by rw [h8]; exact hbwf.2.2.2.1, hRep.2.1, by rw [h6, h5]; exact hbwf.2.2.2.2.2.1,
         by rw [h7, h5]; exact hbwf.2.2.2.2.2.2.1, by rw [h8, h5]; exact hbwf.2.2.2.2.2.2.2⟩
      refine ⟨by rw [h0]; exact j0, by rw [h1]; exact j1, by rw [h2]; exact j2,
        by rw [h3]; exact j3', by rw [h4]; exact j4', j5', j6', ?_, hsw, hbwf'⟩
      rw [List.pairwise_append] at hpw ⊢
      refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      exact (hpw.2.2 a ha inp.views (List.mem_singleton_self _)).trans hRel
    have hOwTot : ∀ q, ∃ o, mapGetU32 mOw q = Result.ok o := fun q => by
      rw [hOwGet]; split; exact ⟨some cur, rfl⟩; exact hVrcPre.2.2.2.2.1 q
    by_cases hdn : display = n
    · simp only [hdn, ↓reduceIte] at hReg
      have hNotMint : ∀ d0, mapGetU32 inp.views.minted n = Result.ok (some d0) → False := fun d0 hm =>
        (hMintMatch d0 hm).2 hdn.symm
      obtain ⟨o1, ho1, hReg⟩ := bind_eq_ok hReg
      have hNoCopUpdate : ∀ (mCop : storage.Map U32 (alloc.vec.Vec U32)),
          (∀ d0 copies, mapGetU32Vec inp.views.copies d0 = Result.ok (some copies) →
            ∃ copies', mapGetU32Vec mCop d0 = Result.ok (some copies') ∧ ∀ x ∈ copies.val, x ∈ copies'.val) →
          (∀ sn, Journaled inp.views.copies sn → Journaled mCop sn ∧ mCop.flat = inp.views.copies.flat) →
          let vOut := { inp.views with owner := mOw, declaration_rows := mDr, next_row := i1, copies := mCop }
          vOut.current = some cur ∧ vOut.partial_definitions = inp.views.partial_definitions ∧
          vOut.minted = inp.views.minted ∧ vOut.closures = inp.views.closures ∧
          vOut.modules = inp.views.modules ∧ vOut.identities = inp.views.identities ∧
          vOut.base = inp.views.base ∧
          (∀ q, q ≠ n → mapGetU32 vOut.owner q = mapGetU32 inp.views.owner q) ∧
          (∀ q, q ≠ n → mapGetU32Pair vOut.declaration_rows q = mapGetU32Pair inp.views.declaration_rows q) ∧
          (∀ c0, some cur = some c0 → mapGetU32 vOut.owner n = Result.ok (some c0)) ∧
          PartialMaskCoherent { inp with views := vOut } rows ∧
          ViewRoutingCoherent { inp with views := vOut } rows ∧
          (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled vOut vsnaps) := by
        intro mCop hCopGrow hCopJ
        let vOut := { inp.views with owner := mOw, declaration_rows := mDr, next_row := i1, copies := mCop }
        have hVM := hVisMono vOut hcv rfl rfl
        refine ⟨hcv, rfl, rfl, rfl, rfl, rfl, rfl,
          (fun q hqn => by dsimp only [vOut]; rw [hOwGet]; simp only [hqn, ↓reduceIte]),
          hDrInfo.1,
          (fun c0 hc0 => by cases Option.some.inj hc0; dsimp only [vOut]; rw [hOwGet]; simp),
          hBuildPmc vOut hcv rfl rfl rfl rfl hCopGrow,
          ⟨(fun h0 => by dsimp only [vOut] at h0; rw [hcv] at h0; cases h0),
           (fun c0 hc0 => by
             cases Option.some.inj (hc0.symm.trans hcv)
             refine ⟨fun d c hl => ?_, fun c d hm => ?_⟩
             · rcases (hVrcPre.2.1 cur hcv).1 d c hl with ⟨hne, hv, cp0, hcp0, hcm0⟩ | hm
               · obtain ⟨cp', hcp', hsub⟩ := hCopGrow d cp0 hcp0
                 exact .inl ⟨hne, hVM.1 c hv, cp', hcp', hsub c hcm0⟩
               · exact .inr hm
             · obtain ⟨hl, hst⟩ := (hVrcPre.2.1 cur hcv).2 c d hm
               refine ⟨hl, ?_⟩
               rcases hst with rfl | hr | ⟨hne, how0, hco0, cp0, hcp0, hcm0⟩
               · exact (hNotMint d hm).elim
               · exact .inl hr
               · have hcn : c ≠ n := fun heq => hNotMint d (heq ▸ hm)
                 obtain ⟨cp', hcp', hsub⟩ := hCopGrow d cp0 hcp0
                 exact .inr ⟨hne, by dsimp only [vOut]; rw [hOwGet]; simp only [hcn, ↓reduceIte]; exact how0,
                   hco0, cp', hcp', hsub c hcm0⟩),
           ⟨hVrcPre.2.2.1, hVrcPre.2.2.2.1, hOwTot, hVrcPre.2.2.2.2.2.1, hVrcPre.2.2.2.2.2.2⟩⟩,
          hBuildVJ vOut rfl rfl rfl rfl rfl rfl rfl rfl rfl hCopJ (fun _ hj => ⟨hj, rfl⟩) BaseExtends.refl⟩
      cases o1 with
      | none =>
        cases Result.ok_injective hReg
        have hres := hNoCopUpdate inp.views.copies (fun _ c h => ⟨c, h, fun _ hx => hx⟩) (fun _ hj => ⟨hj, rfl⟩)
        dsimp only at hres; rw [hcv] at hres; exact hres
      | some copies =>
        obtain ⟨copies1, hcl1, hReg⟩ := bind_eq_ok hReg
        obtain ⟨b1, -, hReg⟩ := bind_eq_ok hReg
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hReg; cases Result.ok_injective hReg
          have hres := hNoCopUpdate inp.views.copies (fun _ c h => ⟨c, h, fun _ hx => hx⟩) (fun _ hj => ⟨hj, rfl⟩)
          dsimp only at hres; rw [hcv] at hres; exact hres
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hReg
          obtain ⟨copies2, hpush, hReg⟩ := bind_eq_ok hReg
          obtain ⟨m2, hm2, hReg⟩ := bind_eq_ok hReg
          cases Result.ok_injective hReg
          have hclVal : copies1.val = copies.val := by
            unfold alloc.vec.CloneVec.clone at hcl1
            obtain ⟨s, hs, hcl1⟩ := bind_eq_ok hcl1
            cases Result.ok_injective hcl1
            have hsp := Slice.clone_spec (s := copies.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
            rw [hs, WP.spec_ok] at hsp
            exact congrArg Slice.val hsp.symm
          have hpushVal := vec_push_val_eq_m4 hpush
          have hres := hNoCopUpdate m2 (fun d0 cp0 hcp0 => by
            have hg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
              U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
              (B := core.borrow.Borrow.Blanket U32) (f := id) core.clone.CloneU32
              lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hm2 d0
            by_cases hd0 : d0 = n
            · subst hd0
              have hcpEq : cp0 = copies := Option.some.inj (Result.ok_injective (hcp0.symm.trans ho1))
              subst hcpEq
              exact ⟨copies2, by unfold mapGetU32Vec; simpa using hg,
                fun x hx => by rw [hpushVal, hclVal]; exact List.mem_append_left _ hx⟩
            · exact ⟨cp0, by
                unfold mapGetU32Vec
                have hg' : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
                    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
                    (core.borrow.Borrow.Blanket U32) m2 d0 =
                    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
                    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
                    (core.borrow.Borrow.Blanket U32) inp.views.copies d0 := by
                  simpa [hd0] using hg
                exact hg'.trans hcp0, fun _ hx => hx⟩)
            (fun _ hj => journaled_insert _ _ _ _ lawfulKey_u32 hj hm2)
          dsimp only at hres; rw [hcv] at hres; exact hres
    · simp only [hdn, ↓reduceIte] at hReg
      obtain ⟨o1, ho1, hReg⟩ := bind_eq_ok hReg
      obtain ⟨⟨bRep, copies⟩, hRepStep, hReg⟩ := bind_eq_ok hReg
      obtain ⟨copies1, hpush, hReg⟩ := bind_eq_ok hReg
      obtain ⟨mCop, hmCop, hReg⟩ := bind_eq_ok hReg
      obtain ⟨mCo, hmCo, hReg⟩ := bind_eq_ok hReg
      obtain ⟨o2, ho2, hReg⟩ := bind_eq_ok hReg
      obtain ⟨b2, hb2, hReg⟩ := bind_eq_ok hReg
      have hpushVal := vec_push_val_eq_m4 hpush
      have hRepAndCop : (BaseLenWF inp.views.repeated → BaseExtends inp.views.repeated bRep) ∧
          (∀ cp0, mapGetU32Vec inp.views.copies display = Result.ok (some cp0) →
            ∀ x ∈ cp0.val, x ∈ copies.val) := by
        cases o1 with
        | none =>
          obtain ⟨b2', hb2', hRepStep⟩ := bind_eq_ok hRepStep
          iterate 2 obtain ⟨_, -, hRepStep⟩ := bind_eq_ok hRepStep
          obtain ⟨_, -, hRepStep⟩ := bind_eq_ok hRepStep
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hRepStep)
          refine ⟨fun hwf => (base_push_extends_and_index hwf hb2').1,
            fun cp0 hcp0 => by have := Result.ok_injective (hcp0.symm.trans ho1); cases this⟩
        | some cpOrig =>
          obtain ⟨cpCl, hcl, hRepStep⟩ := bind_eq_ok hRepStep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hRepStep)
          have hclEq : cpCl.val = cpOrig.val := by
            unfold alloc.vec.CloneVec.clone at hcl
            obtain ⟨s, hs, hcl⟩ := bind_eq_ok hcl
            cases Result.ok_injective hcl
            have hsp := Slice.clone_spec (s := cpOrig.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
            rw [hs, WP.spec_ok] at hsp
            exact congrArg Slice.val hsp.symm
          exact ⟨BaseExtends.refl, fun cp0 hcp0 x hx => by
            have := Option.some.inj (Result.ok_injective (hcp0.symm.trans ho1))
            rw [hclEq, ← this]; exact hx⟩
      have hCopGet : ∀ q, mapGetU32Vec mCop q =
          if q = display then Result.ok (some copies1) else mapGetU32Vec inp.views.copies q := fun q => by
        unfold mapGetU32Vec
        simpa using map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (B := core.borrow.Borrow.Blanket U32) (f := id) core.clone.CloneU32
          lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hmCop q
      have hCoGet : ∀ q, mapGetU32 mCo q =
          if q = n then Result.ok (some display) else mapGetU32 inp.views.copy_of q := fun q => by
        unfold mapGetU32
        simpa using map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (B := core.borrow.Borrow.Blanket U32) (f := id) core.clone.CloneU32
          lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hmCo q
      have hCopGrow : ∀ d0 cp0, mapGetU32Vec inp.views.copies d0 = Result.ok (some cp0) →
          ∃ cp', mapGetU32Vec mCop d0 = Result.ok (some cp') ∧ ∀ x ∈ cp0.val, x ∈ cp'.val := by
        intro d0 cp0 hcp0
        by_cases hd0 : d0 = display
        · subst hd0
          exact ⟨copies1, by rw [hCopGet]; simp,
            fun x hx => by rw [hpushVal]; exact List.mem_append_left _ (hRepAndCop.2 cp0 hcp0 x hx)⟩
        · exact ⟨cp0, by rw [hCopGet]; simp only [hd0, ↓reduceIte]; exact hcp0, fun _ hx => hx⟩
      have hnInCop : n ∈ copies1.val := by rw [hpushVal]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have hFinish : ∀ (mLoc : storage.Map U32 U32) (genOut : U64),
          mLoc.flat = none →
          mapGetU32 mLoc display = Result.ok (some n) →
          (∀ d0, d0 ≠ display → mapGetU32 mLoc d0 = mapGetU32 inp.views.«local» d0) →
          let vOut :=
            { inp.views with
              owner := mOw, declaration_rows := mDr, next_row := i1,
              copies := mCop, copy_of := mCo, repeated := bRep, «local» := mLoc, generation := genOut }
          vOut.current = some cur ∧ vOut.partial_definitions = inp.views.partial_definitions ∧
          vOut.minted = inp.views.minted ∧ vOut.closures = inp.views.closures ∧
          vOut.modules = inp.views.modules ∧ vOut.identities = inp.views.identities ∧
          vOut.base = inp.views.base ∧
          (∀ q, q ≠ n → mapGetU32 vOut.owner q = mapGetU32 inp.views.owner q) ∧
          (∀ q, q ≠ n → mapGetU32Pair vOut.declaration_rows q = mapGetU32Pair inp.views.declaration_rows q) ∧
          (∀ c0, some cur = some c0 → mapGetU32 vOut.owner n = Result.ok (some c0)) ∧
          PartialMaskCoherent { inp with views := vOut } rows ∧
          ViewRoutingCoherent { inp with views := vOut } rows ∧
          (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled vOut vsnaps) := by
        intro mLoc genOut hLocFlat hLocDisp hLocOther
        let vOut :=
          { inp.views with
            owner := mOw, declaration_rows := mDr, next_row := i1,
            copies := mCop, copy_of := mCo, repeated := bRep, «local» := mLoc, generation := genOut }
        have hVM := hVisMono vOut hcv rfl rfl
        refine ⟨hcv, rfl, rfl, rfl, rfl, rfl, rfl,
          (fun q hqn => by dsimp only [vOut]; rw [hOwGet]; simp only [hqn, ↓reduceIte]),
          hDrInfo.1,
          (fun c0 hc0 => by cases Option.some.inj hc0; dsimp only [vOut]; rw [hOwGet]; simp),
          hBuildPmc vOut hcv rfl rfl rfl rfl hCopGrow,
          ⟨(fun h0 => by dsimp only [vOut] at h0; rw [hcv] at h0; cases h0),
           (fun c0 hc0 => by
             cases Option.some.inj (hc0.symm.trans hcv)
             refine ⟨fun d c hl => ?_, fun c d hm => ?_⟩
             · by_cases hd0 : d = display
               · subst hd0
                 have hcn : c = n := Option.some.inj (Result.ok_injective (hl.symm.trans hLocDisp))
                 subst hcn
                 exact .inl ⟨Ne.symm hdn, hVM.2, copies1, by dsimp only [vOut]; rw [hCopGet]; simp, hnInCop⟩
               · rw [hLocOther d hd0] at hl
                 rcases (hVrcPre.2.1 cur hcv).1 d c hl with ⟨hne, hv, cp0, hcp0, hcm0⟩ | hm
                 · obtain ⟨cp', hcp', hsub⟩ := hCopGrow d cp0 hcp0
                   exact .inl ⟨hne, hVM.1 c hv, cp', hcp', hsub c hcm0⟩
                 · exact .inr hm
             · by_cases hcn : c = n
               · subst hcn
                 obtain ⟨hdEq, hne⟩ := hMintMatch d hm
                 subst hdEq
                 exact ⟨hLocDisp, .inr ⟨hne, by dsimp only [vOut]; rw [hOwGet]; simp,
                   by dsimp only [vOut]; rw [hCoGet]; simp, copies1,
                   by dsimp only [vOut]; rw [hCopGet]; simp, hnInCop⟩⟩
               · obtain ⟨hl, hst⟩ := (hVrcPre.2.1 cur hcv).2 c d hm
                 have hdNe : d ≠ display := fun heq => hcn (hMintDisp c (heq ▸ hm))
                 refine ⟨(hLocOther d hdNe).trans hl, ?_⟩
                 rcases hst with rfl | hr | ⟨hne, how0, hco0, cp0, hcp0, hcm0⟩
                 · exact (hcn rfl).elim
                 · exact .inl hr
                 · obtain ⟨cp', hcp', hsub⟩ := hCopGrow d cp0 hcp0
                   exact .inr ⟨hne, by dsimp only [vOut]; rw [hOwGet]; simp only [hcn, ↓reduceIte]; exact how0,
                     by dsimp only [vOut]; rw [hCoGet]; simp only [hcn, ↓reduceIte]; exact hco0,
                     cp', hcp', hsub c hcm0⟩),
           ⟨hLocFlat, hVrcPre.2.2.2.1, hOwTot, hVrcPre.2.2.2.2.2.1, hVrcPre.2.2.2.2.2.2⟩⟩,
          hBuildVJ vOut rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ hj => journaled_insert _ _ _ _ lawfulKey_u32 hj hmCop)
            (fun _ hj => journaled_insert _ _ _ _ lawfulKey_u32 hj hmCo) hRepAndCop.1⟩
      cases b2 with
      | true =>
        simp only [↓reduceIte] at hReg
        obtain ⟨mLoc, hmLoc, hReg⟩ := bind_eq_ok hReg
        obtain ⟨genOut, -, hReg⟩ := bind_eq_ok hReg
        cases Result.ok_injective hReg
        have hLocGet : ∀ q, mapGetU32 mLoc q =
            if q = display then Result.ok (some n) else mapGetU32 inp.views.«local» q := fun q => by
          unfold mapGetU32
          simpa using map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
            U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
            (B := core.borrow.Borrow.Blanket U32) (f := id) core.clone.CloneU32
            lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hmLoc q
        have hLocFlat : mLoc.flat = none := (map_insert_flat hmLoc).trans hVrcPre.2.2.1
        have hres := hFinish mLoc genOut hLocFlat (by rw [hLocGet]; simp)
          (fun d0 hd0 => by rw [hLocGet]; simp only [hd0, ↓reduceIte])
        dsimp only at hres; rw [hcv] at hres; exact hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hReg
        cases Result.ok_injective hReg
        have ho2Eq : o2 = some n := by
          unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
            core.option.Option.Insts.CoreCmpPartialEqOption at hb2
          dsimp only at hb2
          unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb2
          cases o2 with
          | none => simp at hb2
          | some x =>
            simp only [core.cmp.PartialEqU32] at hb2
            by_cases hxn : x = n
            · subst hxn; rfl
            · simp [hxn] at hb2
        rw [ho2Eq] at ho2
        have hres := hFinish inp.views.«local» inp.views.generation hVrcPre.2.2.1 ho2 (fun _ _ => rfl)
        dsimp only at hres; rw [hcv] at hres; exact hres

private def InputM4Extra (a b : parse.Input) : Prop :=
  a.root = b.root ∧ a.context_reset = b.context_reset ∧ a.fingerprints = b.fingerprints

private theorem InputM4Extra.refl (a : parse.Input) : InputM4Extra a a := ⟨rfl, rfl, rfl⟩
private theorem InputM4Extra.trans {a b c : parse.Input} (h1 : InputM4Extra a b) (h2 : InputM4Extra b c) :
    InputM4Extra a c := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem string_literal_support_m4_extra {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : InputM4Extra self' self := by
  unfold parse.Input.string_literal_support at h; unwind h
  all_goals (cases Result.ok_injective h; exact InputM4Extra.refl _)

private theorem mark_dependency_m4_extra {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) : InputM4Extra self' self := by
  unfold parse.Input.mark_dependency at h; unwind h
  all_goals (cases Result.ok_injective h; exact InputM4Extra.refl _)

private theorem check_dependencies_for_loop_m4_extra :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res →
      InputM4Extra res.2.1 self := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h using [string_literal_support_m4_extra]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem check_dependencies_for_loop_m4_extra' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res) :
    InputM4Extra res.2.1 self := check_dependencies_for_loop_m4_extra _ _ _ _ _ h

private theorem check_dependencies_loop_m4_extra :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res →
      InputM4Extra res.2.1 self := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h using [string_literal_support_m4_extra]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem check_dependencies_loop_m4_extra' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) :
    InputM4Extra res.2.1 self := check_dependencies_loop_m4_extra _ _ _ h

private theorem check_dependencies_for_m4_extra {self self' : parse.Input} {e job_idx : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e job_idx = Result.ok (r, self')) :
    InputInstallCoreEq self' self ∧
    self'.root = self.root ∧ self'.context_reset = self.context_reset ∧
    self'.fingerprints = self.fingerprints := by
  refine ⟨check_dependencies_for_install_core h, ?_⟩
  unfold parse.Input.check_dependencies_for parse.Input.check_dependencies_for_loop at h
  unwind h using [check_dependencies_for_loop_m4_extra']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true, not_true_eq_false])

private theorem check_dependencies_m4_extra {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) :
    InputInstallCoreEq self' self ∧
    self'.root = self.root ∧ self'.context_reset = self.context_reset ∧
    self'.fingerprints = self.fingerprints := by
  refine ⟨check_dependencies_install_core h, ?_⟩
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_for
    parse.Input.check_dependencies_loop parse.Input.check_dependencies_for_loop at h
  unwind h using [mark_dependency_m4_extra, check_dependencies_loop_m4_extra', check_dependencies_for_loop_m4_extra']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true, not_true_eq_false])

private theorem level_param_bit_m4_extra {self self' : parse.Input} {nm : U32} {o : Option U64}
    (h : parse.Input.level_param_bit self nm = Result.ok (o, self')) : InputM4Extra self' self := by
  unfold parse.Input.level_param_bit at h; unwind h
  all_goals (cases Result.ok_injective h; exact InputM4Extra.refl _)

private theorem level_mask_loop_m4_extra :
    ∀ (iter : core.ops.range.Range Usize) (i i' : parse.Input),
      parse.Input.level_mask_loop iter i = Result.ok i' → InputM4Extra i' i := by
  partial_induct parse.Input.level_mask_loop
  intro loop ih iter i i' h
  unwind h using [level_param_bit_m4_extra]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem level_mask_loop_m4_extra' {iter : core.ops.range.Range Usize} {i i' : parse.Input}
    (h : parse.Input.level_mask_loop iter i = Result.ok i') : InputM4Extra i' i :=
  level_mask_loop_m4_extra iter i i' h

private theorem level_mask_m4_extra {self self' : parse.Input} {l : U32} {m : U64}
    (h : parse.Input.level_mask self l = Result.ok (m, self')) : InputM4Extra self' self := by
  unfold parse.Input.level_mask at h
  unwind h using [level_mask_loop_m4_extra']
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem params_within_fast_l00_m4_extra :
    ∀ (i : parse.Input) (root : U32) (decl_mask : U64) (mask_id : U8) (nodes_len : Usize)
      (root_id : U8) (out : parse.Input × Bool × Bool),
      parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id nodes_len root_id = Result.ok out →
      InputM4Extra out.1 i := by
  partial_induct parse.Input.params_within_fast_loop0_loop0
  intro loop ih i root decl_mask mask_id nodes_len root_id out h
  unwind h using [level_mask_m4_extra]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])
    | (have h1 := ih _ _ _ _ _ _ _ h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem params_within_fast_l00_m4_extra' {i : parse.Input} {root : U32}
    {decl_mask : U64} {mask_id : U8} {nodes_len : Usize} {root_id : U8}
    {out : parse.Input × Bool × Bool}
    (h : parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id nodes_len root_id = Result.ok out) :
    InputM4Extra out.1 i := params_within_fast_l00_m4_extra _ _ _ _ _ _ _ h

private theorem params_within_fast_l01_m4_extra :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))) (i i' : parse.Input),
      parse.Input.params_within_fast_loop0_loop1 iter i = Result.ok i' → InputM4Extra i' i := by
  partial_induct parse.Input.params_within_fast_loop0_loop1
  intro loop ih iter i i' h; unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputM4Extra.refl _)
    | (have h1 := ih _ _ _ h; exact h1)

private theorem params_within_fast_l01_m4_extra'
    {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))} {i i' : parse.Input}
    (h : parse.Input.params_within_fast_loop0_loop1 iter i = Result.ok i') : InputM4Extra i' i :=
  params_within_fast_l01_m4_extra iter i i' h

private theorem params_within_fast_l0_m4_extra (params : Slice U32) (root : U32) :
    ∀ (iter : core.slice.iter.Iter U32) (self : parse.Input) (decl_mask : U64) (out : Bool × parse.Input),
      parse.Input.params_within_fast_loop0 params iter self root decl_mask = Result.ok out →
      InputM4Extra out.2 self := by
  partial_induct parse.Input.params_within_fast_loop0
  intro loop ih iter self decl_mask out h
  unwind h using [level_param_bit_m4_extra, level_mask_m4_extra,
    params_within_fast_l00_m4_extra', params_within_fast_l01_m4_extra']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem params_within_fast_m4_extra {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) : InputM4Extra self' self := by
  unfold parse.Input.params_within_fast at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact params_within_fast_l0_m4_extra params root _ self 0#u64 (b, self') h

private theorem check_uninterpreted_expr_loop0_m4_extra (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      InputM4Extra (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res hl
  unwind hl using [string_literal_support_m4_extra, check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective hl; clear_steps; simp_all only [litOut, ueOut, InputM4Extra, and_true])
    | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [litOut, ueOut, InputM4Extra, and_true])

private theorem check_uninterpreted_expr_m4_extra {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    InputM4Extra self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputM4Extra.refl _)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_m4_extra params scope root rejects_unsafe _ _ _ _ _ ‹_›)

private theorem check_universe_scope_m4_extra {self self' : parse.Input} {e : U32}
    {ps : Slice U32} {nm : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_universe_scope self e ps nm = Result.ok (r, self')) :
    InputInstallCoreEq self' self ∧
    self'.root = self.root ∧ self'.context_reset = self.context_reset ∧
    self'.fingerprints = self.fingerprints := by
  refine ⟨check_universe_scope_install_core h, ?_⟩
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_m4_extra, check_uninterpreted_expr_m4_extra]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputM4Extra, and_true])

private theorem env_insert_arc_tables_m4 {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : env.Environment.insert_arc ev d = Result.ok (r, ev')) :
    ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
    ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
  have hPut : ∀ {a b : env.Environment} {d0 : alloc.sync.Arc env.Decl},
      env.Environment.put a d0 = Result.ok b →
      b.names = a.names ∧ b.name_map = a.name_map ∧
      b.name_keys = a.name_keys ∧ b.name_intern = a.name_intern := by
    intro a b d0 hp
    unfold env.Environment.put at hp
    cases hw : a.written with
    | none =>
      rw [hw] at hp
      obtain ⟨⟨m, back⟩, hm, hp⟩ := bind_eq_ok hp
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hp
      obtain ⟨m1, -, hp⟩ := bind_eq_ok hp
      cases Result.ok_injective hp
      unfold env.Environment.decls_mut alloc.sync.Arc.make_mut at hm
      obtain ⟨⟨_, _⟩, -, hm⟩ := bind_eq_ok hm
      simp only [bind_ok] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      rw [hw] at hp
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hp
      obtain ⟨_, -, hp⟩ := bind_eq_ok hp
      obtain ⟨⟨m, back⟩, hm, hp⟩ := bind_eq_ok hp
      obtain ⟨m1, -, hp⟩ := bind_eq_ok hp
      cases Result.ok_injective hp
      unfold env.Environment.decls_mut alloc.sync.Arc.make_mut at hm
      obtain ⟨⟨_, _⟩, -, hm⟩ := bind_eq_ok hm
      simp only [bind_ok] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
      exact ⟨rfl, rfl, rfl, rfl⟩
  unfold env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨ev1, hp, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨h1, h2, h3, h4⟩ := hPut hp
        exact ⟨h1, h2, h3, h4⟩
      | false =>
        obtain ⟨ev1, hp, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨h1, h2, h3, h4⟩ := hPut hp
        exact ⟨h1, h2, h3, h4⟩

private theorem submit_jobs_stores_sub {a b : parse.Input} {sb : Usize}
    (hsj : parse.Input.submit_jobs a sb = Result.ok (.Ok (), b)) :
    ∀ s ∈ b.stores.val, s ∈ a.stores.val := by
  have hDSub : ∀ {W T1 : Type} (instF : core.ops.function.FnOnce W Unit _)
      (instG : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W)
      (a0 b0 : parse.Input) (w : Usize) (g : T1) (dOut : alloc.vec.Vec parse.Dispatched),
      parse.Input.dispatch instF instG a0 w g = Result.ok (.Ok dOut, b0) →
      ∀ s ∈ b0.stores.val, s ∈ a0.stores.val := by
    intro W T1 instF instG a0 b0 w g dOut hd
    unfold parse.Input.dispatch at hd
    have hLSub : ∀ (iter : core.ops.range.Range Usize) (s0 : parse.Input) (g0 : T1)
        (v : alloc.vec.Vec parse.Dispatched) (dOut0 : alloc.vec.Vec parse.Dispatched) (sOut : parse.Input),
        parse.Input.dispatch_loop instF instG iter s0 g0 v = Result.ok (.Ok dOut0, sOut) →
        ∀ s ∈ sOut.stores.val, s ∈ s0.stores.val := by
      partial_induct parse.Input.dispatch_loop
      intro loop ih iter s0 g0 v dOut0 sOut hl
      dsimp only at hl
      obtain ⟨⟨o, iter1⟩, -, hl⟩ := bind_eq_ok hl
      cases o with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hl); exact fun _ h => h
      | some _ =>
        obtain ⟨⟨_, _⟩, -, hl⟩ := bind_eq_ok hl
        obtain ⟨⟨_, st1⟩, hpop, hl⟩ := bind_eq_ok hl
        have hPopSub : ∀ s ∈ st1.val, s ∈ s0.stores.val := by
          unfold alloc.vec.Vec.pop at hpop
          simp only [Result.ok.injEq, Prod.mk.injEq] at hpop
          rw [← hpop.2]
          intro s hs
          rw [alloc.vec.Vec.from_val] at hs
          exact List.mem_of_mem_take hs
        iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
        obtain ⟨r0, -, hl⟩ := bind_eq_ok hl
        cases r0 with
        | Ok _ =>
          obtain ⟨v1, -, hl⟩ := bind_eq_ok hl
          exact fun s hs => hPopSub s (ih iter1 _ _ v1 dOut0 sOut hl s hs)
        | Err _ =>
          iterate 3 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
          cases (Prod.mk.inj (Result.ok_injective hl)).1
    exact hLSub { start := 0#usize, «end» := w } a0 g _ dOut b0 hd
  unfold parse.Input.submit_jobs at hsj
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hsj
  iterate 7 obtain ⟨_, -, hsj⟩ := bind_eq_ok hsj
  obtain ⟨⟨s1', d1'⟩, hd1', hsj⟩ := bind_eq_ok hsj
  cases d1' with
  | Err _ =>
    iterate 2 obtain ⟨_, -, hsj⟩ := bind_eq_ok hsj
    cases (Prod.mk.inj (Result.ok_injective hsj)).1
  | Ok dOut =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsj)
    split at hd1'
    · obtain ⟨⟨_, _⟩, hd2', hd1'⟩ := bind_eq_ok hd1'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hd1')
      have hsub := hDSub _ _ _ _ _ _ _ hd2'
      exact hsub
    · iterate 2 obtain ⟨_, -, hd1'⟩ := bind_eq_ok hd1'
      obtain ⟨⟨_, _⟩, hd2', hd1'⟩ := bind_eq_ok hd1'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hd1')
      have hsub := hDSub _ _ _ _ _ _ _ hd2'
      exact hsub

/-- **Coupled In-View `parse.Input.install` Step (Safe Declarations):**
handles safe `Axiom`, `Definition`, `Theorem`, or `Opaque` declarations (`d.unsafe_ = false`,
`d.partial = false`, `fingerprinted = false`) BOTH outside and inside an active module view!
Supports BOTH the queued-job path (`defer_submit = true ∨ jobs.len + 1 < BATCH`) AND the
in-flight batch path (`defer_submit = false ∧ jobs.len + 1 ≥ BATCH ∧ pending_batch = none`,
inhabiting `PendingBatchOK inp' rows'`!). -/
theorem m4_install_safe_in_view_step (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (_hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fpFlag : Bool}
    {T : M4Target}
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hNoBatchOrIdle : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val ∨
      (inp.pending.val = [] ∧ inp.pending_batch = none))
    (hC : M4InputCoupled inp T)
    (hNotFail : inp.transaction_failed = false)
    (h : parse.Input.install inp d value thm fpFlag = Result.ok (.Ok (), inp')) :
    ∃ (rows : U32 → Option env.Decl) (d1 : env.Decl) (ctx' : synthetic.Context) (lim : limits.Limits),
      let rows' := Function.update rows d.name (some d1)
      rows d.name = none ∧
      d1.name = d.name ∧ d1.params = d.params ∧ d1.ty = d.ty ∧ d1.kind = d.kind ∧
      d1.unsafe_ = false ∧ d1.«partial» = false ∧
      inp'.root = inp.root ∧ inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false ∧
      inp'.context_reset = false ∧ inp.generations.val ≤ inp'.generations.val ∧
      FingerprintsValidFor inp inp'.fingerprints ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
      arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
      arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
      arenaVals inp'.env.name_keys = arenaVals inp.env.name_keys ∧
      (∀ q di, parse.views.Input.declaration_identity inp q = Result.ok (some di) →
        parse.views.Input.declaration_identity inp' q = Result.ok (some di)) ∧
      NameTablesOK inp'.env ∧
      EffectiveCtx inp' ctx' ∧ inp'.context.live = false ∧
      inp'.context.generation.val ≤ inp'.generations.val ∧
      EnvOK inp'.t inp'.env ctx' rows' ∧ KnownOK inp'.env ctx' ctx'.known ∧
      PartialMaskCoherent inp' rows' ∧
      FingerprintsValidFor inp' inp'.fingerprints ∧
      PendingBatchOK inp' rows' ∧
      (∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows' s) ∧
      (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') ∧
      (∀ job ∈ inp'.jobs.val, JobRowOK inp' rows' job) ∧
      (∀ j1 ∈ inp'.jobs.val, ∀ j2 ∈ inp'.jobs.val,
        j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
      (∀ n d0, rows' n = some d0 → d0.unsafe_ = false → d0.«partial» = false →
        (∃ occ, T.base.B.resolve n = some occ) ∨
        (∃ job ∈ inp'.jobs.val, job.decl.name = n) ∨
        (∃ batch, inp'.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n)) ∧
      ((inp'.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inp'.context }] ∧
        inp'.pending_batch = inp.pending_batch) ∨
       (inp'.jobs.val = [] ∧ ∃ batch, inp'.pending_batch = some batch ∧
        batch.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inp'.context }])) ∧
      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) ∧
      (∀ orig ∈ inp'.views.partial_definitions.val, orig.name ≠ d.name) ∧
      (∀ cur, inp'.views.current = some cur →
        (∀ d0 c, mapGetU32 inp'.views.«local» d0 = Result.ok (some c) →
          (c ≠ d0 ∧ ViewVisible inp' c ∧
            ∃ copies, mapGetU32Vec inp'.views.copies d0 = Result.ok (some copies) ∧ c ∈ copies.val) ∨
          mapGetU32 inp'.views.minted c = Result.ok (some d0)) ∧
        (∀ c d0, mapGetU32 inp'.views.minted c = Result.ok (some d0) →
          mapGetU32 inp'.views.«local» d0 = Result.ok (some c) ∧
          (c = d.name ∨ rows' c = none ∨
            (c ≠ d0 ∧ mapGetU32 inp'.views.owner c = Result.ok (some cur) ∧
             mapGetU32 inp'.views.copy_of c = Result.ok (some d0) ∧
             ∃ copies, mapGetU32Vec inp'.views.copies d0 = Result.ok (some copies) ∧ c ∈ copies.val)))) ∧
      (inp'.views.current = none →
        mapLenU32 inp'.views.«local» = Result.ok 0#usize ∧
        (∀ d0, mapGetU32 inp'.views.«local» d0 = Result.ok none) ∧
        mapLenU32 inp'.views.minted = Result.ok 0#usize ∧
        ∀ c, mapGetU32 inp'.views.minted c = Result.ok none) ∧
      ViewsMapsTotal inp' ∧
      (mapGetU32 inp.views.minted d.name = Result.ok none → M4InputCoupled inp' T) := by
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    hPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  have hC0 : M4InputCoupled inp T :=
    ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
     hPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨b0, _, h⟩ := bind_eq_ok h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h; iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h; iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          have hTyClosed : TermClosed inp.t d.ty := check_closed_ok hok hr1
          obtain ⟨sVal, hsVal, hAfterVal⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            have hErr : ∃ e, p.1 = .Err e := by
              cases value with
              | none => cases Result.ok_injective hsVal
              | some v =>
                obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Ok _ => cases Result.ok_injective hsVal
                | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
            obtain ⟨_, hpe⟩ := hErr
            have hp1 := (Prod.mk.inj (Result.ok_injective hAfterVal)).1
            rw [hpe] at hp1; cases hp1
          | inl value1 =>
            have hValInfo : value1 = value ∧ ∀ v, value = some v → TermClosed inp.t v := by
              cases value with
              | none => cases Sum.inl.inj (Result.ok_injective hsVal); exact ⟨rfl, fun _ hc => by cases hc⟩
              | some v =>
                obtain ⟨r2, hr2, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Err _ => cases Result.ok_injective hsVal
                | Ok _ =>
                  cases Sum.inl.inj (Result.ok_injective hsVal)
                  exact ⟨rfl, fun _ hv => by cases Option.some.inj hv; exact check_closed_ok hok hr2⟩
            obtain ⟨hValEq, hValClosed⟩ := hValInfo
            subst value1
            dsimp only at hAfterVal
            obtain ⟨unint, hunint, h⟩ := bind_eq_ok hAfterVal
            have hunintF : unint = false := by
              simp only [hSafe.1, hSafe.2, Bool.false_eq_true, ↓reduceIte] at hunint
              exact (Result.ok_injective hunint).symm
            subst hunintF
            obtain ⟨s1, hs1, hAfterS1⟩ := bind_eq_ok h
            have hS1All : match s1 with
                | Sum.inr p => ∃ e, p.1 = .Err e
                | Sum.inl (self1, k1, value2) =>
                    InputInstallCoreEq self1 inp ∧ self1.root = inp.root ∧
                    self1.context_reset = inp.context_reset ∧ self1.fingerprints = inp.fingerprints ∧
                    k1 = d.kind ∧ value2 = value := by
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              obtain ⟨s2, hs2, hEq⟩ := bind_eq_ok hs1
              have hsEq : s2 = s1 := by cases s2 <;> exact Result.ok_injective hEq
              subst hsEq
              have hKindEq : ∀ k b2,
                  (match d.kind with
                    | env.Kind.Axiom => Result.ok (env.Kind.Axiom, false)
                    | env.Kind.Definition _ _ => Result.ok (d.kind, true)
                    | env.Kind.Opaque => Result.ok (env.Kind.Opaque, false)
                    | _ => Result.ok (d.kind, false)) = Result.ok (k, b2) → k = d.kind := fun k b2 hkb => by
                rcases hKind with hk | ⟨_, _, hk, _⟩ | hk <;>
                · rw [hk] at hkb ⊢; exact (Prod.mk.inj (Result.ok_injective hkb)).1.symm
              split at hs2
              · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨_, _, _⟩, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r2, sA⟩, hd2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCA, hrA, hcrA, hfpA⟩ := check_dependencies_for_m4_extra hd2
                have hCA' : InputInstallCoreEq sA inp := hCA.trans ⟨rfl, rfl, rfl, rfl, InputOuterEq.refl _⟩
                cases r2 with
                | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                | Ok _ =>
                  obtain ⟨⟨r3, sB⟩, hu3, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨hCB, hrB, hcrB, hfpB⟩ := check_universe_scope_m4_extra hu3
                  have hCB' := hCB.trans hCA'
                  cases r3 with
                  | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                  | Ok _ =>
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    have hs4Eq : s4 = s2 := by cases s4 <;> exact Result.ok_injective hs2
                    subst hs4Eq
                    cases value with
                    | none =>
                      cases Result.ok_injective hs4
                      exact ⟨hCB', hrB.trans hrA, hcrB.trans hcrA, hfpB.trans hfpA, rfl, rfl⟩
                    | some v2 =>
                      obtain ⟨⟨r4, sC⟩, hd4, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨hCC, hrC, hcrC, hfpC⟩ := check_dependencies_for_m4_extra hd4
                      have hCC' := hCC.trans hCB'
                      cases r4 with
                      | Err e => cases Result.ok_injective hs4; exact ⟨e, rfl⟩
                      | Ok _ =>
                        obtain ⟨⟨k, b2⟩, hkb, hs4⟩ := bind_eq_ok hs4
                        have hk := hKindEq k b2 hkb
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs4
                          exact ⟨hCC', hrC.trans (hrB.trans hrA), hcrC.trans (hcrB.trans hcrA),
                            hfpC.trans (hfpB.trans hfpA), hk, rfl⟩
                        | true =>
                          obtain ⟨⟨r5, sD⟩, hu5, hs4⟩ := bind_eq_ok hs4
                          obtain ⟨hCD, hrD, hcrD, hfpD⟩ := check_universe_scope_m4_extra hu5
                          cases r5 with
                          | Err e => cases Result.ok_injective hs4; exact ⟨e, rfl⟩
                          | Ok _ =>
                            cases Result.ok_injective hs4
                            exact ⟨hCD.trans hCC', hrD.trans (hrC.trans (hrB.trans hrA)),
                              hcrD.trans (hcrC.trans (hcrB.trans hcrA)),
                              hfpD.trans (hfpC.trans (hfpB.trans hfpA)), hk, rfl⟩
              · obtain ⟨⟨r2, sA⟩, hd2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCA, hrA, hcrA, hfpA⟩ := check_dependencies_m4_extra hd2
                cases r2 with
                | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                | Ok _ =>
                  obtain ⟨⟨r3, sB⟩, hu3, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨hCB, hrB, hcrB, hfpB⟩ := check_universe_scope_m4_extra hu3
                  have hCB' := hCB.trans hCA
                  cases r3 with
                  | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                  | Ok _ =>
                    cases value with
                    | none =>
                      cases Result.ok_injective hs2
                      exact ⟨hCB', hrB.trans hrA, hcrB.trans hcrA, hfpB.trans hfpA, rfl, rfl⟩
                    | some v2 =>
                      obtain ⟨⟨r4, sC⟩, hd4, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨hCC, hrC, hcrC, hfpC⟩ := check_dependencies_m4_extra hd4
                      have hCC' := hCC.trans hCB'
                      cases r4 with
                      | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                      | Ok _ =>
                        obtain ⟨⟨k, b2⟩, hkb, hs2⟩ := bind_eq_ok hs2
                        have hk := hKindEq k b2 hkb
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs2
                          exact ⟨hCC', hrC.trans (hrB.trans hrA), hcrC.trans (hcrB.trans hcrA),
                            hfpC.trans (hfpB.trans hfpA), hk, rfl⟩
                        | true =>
                          obtain ⟨⟨r5, sD⟩, hu5, hs2⟩ := bind_eq_ok hs2
                          obtain ⟨hCD, hrD, hcrD, hfpD⟩ := check_universe_scope_m4_extra hu5
                          cases r5 with
                          | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                          | Ok _ =>
                            cases Result.ok_injective hs2
                            exact ⟨hCD.trans hCC', hrD.trans (hrC.trans (hrB.trans hrA)),
                              hcrD.trans (hcrC.trans (hcrB.trans hcrA)),
                              hfpD.trans (hfpC.trans (hfpB.trans hfpA)), hk, rfl⟩
            cases s1 with
            | inr p =>
              obtain ⟨_, hpe⟩ := hS1All
              have hp1 := (Prod.mk.inj (Result.ok_injective hAfterS1)).1
              rw [hpe] at hp1; cases hp1
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              obtain ⟨hCore1, hrt1, hcr1, hfp1, rfl, rfl⟩ := hS1All
              obtain ⟨ht1, he1, hchk1, hdef1, hjb1, hpd1, hpb1, hst1, hvw1, htx1, htf1, hctx1, hgen1, _⟩ := hCore1
              have hFpa1 : FingerprintsAgree inp self1 :=
                ⟨fun _ _ hx => by rw [ht1]; exact hx, fun _ _ hx => by rw [ht1]; exact hx,
                 fun _ _ hx => by rw [he1]; exact hx,
                 fun q dq hd => by rw [declaration_identity_congr q (congrArg env.Environment.decls he1)
                   (congrArg parse.views.ModuleViews.declaration_rows hvw1)
                   (congrArg parse.views.ModuleViews.owner hvw1)
                   (congrArg parse.views.ModuleViews.base hvw1)
                   (congrArg parse.views.ModuleViews.identities hvw1)]; exact hd⟩
              have hFpa1Sym : FingerprintsAgree self1 inp :=
                ⟨fun _ _ hx => by rw [← ht1]; exact hx, fun _ _ hx => by rw [← ht1]; exact hx,
                 fun _ _ hx => by rw [← he1]; exact hx,
                 fun q dq hd => by rw [declaration_identity_congr q (congrArg env.Environment.decls he1.symm)
                   (congrArg parse.views.ModuleViews.declaration_rows hvw1.symm)
                   (congrArg parse.views.ModuleViews.owner hvw1.symm)
                   (congrArg parse.views.ModuleViews.base hvw1.symm)
                   (congrArg parse.views.ModuleViews.identities hvw1.symm)]; exact hd⟩
              have hFp1Valid : FingerprintsValidFor self1 self1.fingerprints := by
                rw [hfp1]; exact hFp.mono hFpa1
              obtain ⟨_, -, h⟩ := bind_eq_ok hAfterS1
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
              have hS2 : match s2 with
                  | Sum.inr p => ∃ e, p.1 = .Err e
                  | Sum.inl (self2, _) =>
                      self2 = { self1 with fingerprints := self2.fingerprints } ∧
                      FingerprintsValidFor self1 self2.fingerprints := by
                split at hs2
                · split at hs2
                  · obtain ⟨value3, -, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                    have hS3 : match s3 with
                        | Sum.inr p => ∃ e, p.1 = .Err e
                        | Sum.inl (self2, _) =>
                            self2 = { self1 with fingerprints := self2.fingerprints } ∧
                            FingerprintsValidFor self1 self2.fingerprints := by
                      cases fpFlag with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                        cases Result.ok_injective hs3; exact ⟨rfl, hFp1Valid⟩
                      | true =>
                        simp only [↓reduceIte] at hs3
                        obtain ⟨⟨r2, self2⟩, hfpOf, hs3⟩ := bind_eq_ok hs3
                        obtain ⟨hEq2, hFp2, _⟩ := fingerprint_of_coupled (T := T) hfpOf
                        have hFp2V : FingerprintsValidFor self1 self2.fingerprints := by
                          have h1 := (hFp2 hFp1Valid).1
                          exact h1.mono ⟨fun _ _ hx => by rw [hEq2] at hx; exact hx,
                            fun _ _ hx => by rw [hEq2] at hx; exact hx,
                            fun _ _ hx => by rw [hEq2] at hx; exact hx,
                            fun q dq hd => by rw [hEq2] at hd; exact hd⟩
                        cases r2 with
                        | Err e => cases Result.ok_injective hs3; exact ⟨e, rfl⟩
                        | Ok _ => cases Result.ok_injective hs3; exact ⟨hEq2, hFp2V⟩
                    cases s3 with
                    | inr p => cases Result.ok_injective hs2; exact hS3
                    | inl p3 =>
                      simp only [lift, alloc.sync.Arc.new, bind_ok] at hs2
                      cases Result.ok_injective hs2; exact hS3
                  · cases Result.ok_injective hs2; exact ⟨rfl, hFp1Valid⟩
                · cases Result.ok_injective hs2; exact ⟨rfl, hFp1Valid⟩
              cases s2 with
              | inr p =>
                obtain ⟨_, hpe⟩ := hS2
                have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
                rw [hpe] at hp1; cases hp1
              | inl p2 =>
                rcases p2 with ⟨self2, idOpt⟩
                obtain ⟨hself2Eq, hFp2Self1⟩ := hS2
                have hFp2Inp : FingerprintsValidFor inp self2.fingerprints := hFp2Self1.mono hFpa1Sym
                have ht2 : self2.t = inp.t := by rw [hself2Eq]; exact ht1
                have he2 : self2.env = inp.env := by rw [hself2Eq]; exact he1
                have hchk2 : self2.checks = inp.checks := by rw [hself2Eq]; exact hchk1
                have hdef2 : self2.defer_submit = inp.defer_submit := by rw [hself2Eq]; exact hdef1
                have hjb2 : self2.jobs = inp.jobs := by rw [hself2Eq]; exact hjb1
                have hpd2 : self2.pending = inp.pending := by rw [hself2Eq]; exact hpd1
                have hpb2 : self2.pending_batch = inp.pending_batch := by rw [hself2Eq]; exact hpb1
                have hst2 : self2.stores = inp.stores := by rw [hself2Eq]; exact hst1
                have hvw2 : self2.views = inp.views := by rw [hself2Eq]; exact hvw1
                have htx2 : self2.transaction = inp.transaction := by rw [hself2Eq]; exact htx1
                have htf2 : self2.transaction_failed = inp.transaction_failed := by rw [hself2Eq]; exact htf1
                have hctx2 : self2.context = inp.context := by rw [hself2Eq]; exact hctx1
                have hgen2 : self2.generations = inp.generations := by rw [hself2Eq]; exact hgen1
                have hrt2 : self2.root = inp.root := by rw [hself2Eq]; exact hrt1
                have hcr2 : self2.context_reset = inp.context_reset := by rw [hself2Eq]; exact hcr1
                simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
                obtain ⟨dg, _, h⟩ := bind_eq_ok h
                simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
                obtain ⟨⟨ctxArc, self3⟩, hctx3, h⟩ := bind_eq_ok h
                obtain ⟨⟨r2, e4⟩, hins, h⟩ := bind_eq_ok h
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok _ =>
                  obtain ⟨lim, -, h⟩ := bind_eq_ok h
                  obtain ⟨vJobs, hvJobs, h⟩ := bind_eq_ok h
                  let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
                  -- Couple `{ self2 with dep_graph := dg }` to `T`, then apply `m4_views_context_coupled`:
                  have hCDg : M4InputCoupled { self2 with dep_graph := dg } T :=
                    m4_coupled_reframe hC0 hrt2 ht2 he2 hctx2 hgen2
                      (fun ctx0 hEff0 =>
                        ⟨hEff0.1, by rw [hgen2]; exact hEff0.2.1,
                         fun h0 => (hEff0.2.2.1 (by rw [← hcr2]; exact h0)).trans hctx2.symm,
                         fun h0 => let ⟨hsp, hnw⟩ := hEff0.2.2.2 (by rw [← hcr2]; exact h0)
                           ⟨spellingNames_congr (fun text => by
                              unfold parse.views.Input.spelling parse.views.Input.visible_constant; rw [he2, hvw2]) hsp, hnw⟩⟩)
                      htf2 (congrArg parse.views.ModuleViews.current hvw2)
                      (congrArg parse.views.ModuleViews.«local» hvw2)
                      (congrArg parse.views.ModuleViews.minted hvw2)
                      (congrArg parse.views.ModuleViews.copies hvw2)
                      (congrArg parse.views.ModuleViews.copy_of hvw2)
                      (congrArg parse.views.ModuleViews.partial_definitions hvw2)
                      (fun _ hv => by unfold ViewVisible at hv ⊢; rw [hvw2]; exact hv)
                      (fun _ _ ho => by rw [hvw2]; exact ho)
                      (fun hTot => ⟨by rw [hvw2]; exact hTot.1, fun text => by rw [he2]; exact hTot.2.1 text,
                        fun n => by rw [hvw2]; exact hTot.2.2.1 n,
                        fun cur hc => by rw [hvw2]; exact hTot.2.2.2.1 cur (by rw [hvw2] at hc; exact hc),
                        by rw [hvw2]; exact hTot.2.2.2.2⟩)
                      (fun _ _ _ _ _ _ ho hi hm => by rw [hvw2]; exact ⟨ho, hi, hm⟩)
                      (fun _ => hFp2Self1.mono ⟨fun _ _ hx => by rw [hself2Eq]; exact hx,
                        fun _ _ hx => by rw [hself2Eq]; exact hx,
                        fun _ _ hx => by rw [hself2Eq]; exact hx,
                        fun q dq hd => by rw [hself2Eq]; exact hd⟩)
                      hpd2 hpb2 hst2 hchk2 hjb2
                  obtain ⟨ht3, he3, hrt3, hvw3, htx3, htf3, hpd3, hpb3, hjb3, hst3, hchk3, hfp3,
                    hctxEq3, hcr3, hgenLe3, hC3, _, _, _, _⟩ := m4_views_context_coupled hCDg hctx3
                  have hDef3 : self3.defer_submit = self2.defer_submit := by
                    unfold parse.views.Input.context at hctx3
                    unwind hctx3
                    all_goals (cases Result.ok_injective hctx3; rfl)
                  obtain ⟨rows3, ctx3, _, hok3, hlw3, hinst3, hnt3, hEff3, hlive3, hgenLe3', hE3, hknOK3,
                    hPmc3, hVrc3, hFp3, hPb3, hStores3, hChkInv3, hJobsInv3, hJobsUniq3, hCov3⟩ := hC3
                  have hctx3Eq : ctx3 = self3.context := hEff3.2.2.1 hcr3
                  subst hctx3Eq
                  have hins' : env.Environment.insert self3.env d1 = Result.ok (.Ok (), e4) := by
                    unfold env.Environment.insert; simp only [lift, alloc.sync.Arc.new, bind_ok]; exact hins
                  have hNone3 : rows3 d.name = none := (env_insert_rows hE3.table hins').1
                  obtain ⟨he4N, he4NM, he4NK, he4NI⟩ := env_insert_arc_tables_m4 hins
                  have hnt4 : NameTablesOK e4 := hnt3.congr he4N he4NM he4NK he4NI
                  have hRowD1 : RowOK self3.t self3.env d1 := by
                    refine ⟨by rw [ht3, ht2]; exact hTyClosed, ?_, ?_, ?_, ?_, ?_, by rw [he3, he2]; exact hNamed, ?_⟩
                    · intro val hints hk
                      rcases hKind with hA | ⟨v, hi, hD, hveq⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk; rw [ht3, ht2]; exact hValClosed val hveq
                      · rw [hO] at hk; cases hk
                    · intro _ _ _ _ _ _ _ _ hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO <;> (first | rw [hA] at hk | rw [hD] at hk | rw [hO] at hk) <;> cases hk
                    · intro _ _ _ _ _ _ _ _ _ hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO <;> (first | rw [hA] at hk | rw [hD] at hk | rw [hO] at hk) <;> cases hk
                    · intro _ _ _ hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO <;> (first | rw [hA] at hk | rw [hD] at hk | rw [hO] at hk) <;> cases hk
                    · intro _ _ _; exact hSafe
                    · intro q hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO <;> (first | rw [hA] at hk | rw [hD] at hk | rw [hO] at hk) <;> cases hk
                  let rows' := Function.update rows3 d.name (some d1)
                  have hE4 : EnvOK self3.t e4 self3.context rows' := hE3.insert hins' hRowD1
                  have hknOK4 : KnownOK e4 self3.context self3.context.known := fun slot text hs => by
                    have h0 := hknOK3 slot text hs
                    unfold synthetic.resolve env.Environment.impl.name_map at h0 ⊢
                    rw [he4NM]; exact h0
                  have htf3F : self3.transaction_failed = false := htf3.trans (htf2.trans hNotFail)
                  let newJob : parse.Job := { decl := d1, value := value2, «theorem» := thm, limits := lim, context := self3.context }
                  let inpMid : parse.Input := { self3 with env := e4, jobs := vJobs }
                  have hvJobsVal : vJobs.val = inp.jobs.val ++ [newJob] := by
                    rw [vec_push_val_eq_m4 hvJobs, hjb3, hjb2]; dsimp only [newJob, d1]; rw [hctxEq3]
                  have hEnvLift4 : ∀ c0, EnvOK self3.t self3.env c0 rows3 → EnvOK self3.t e4 c0 rows' := fun c0 hE0 =>
                    hE0.insert hins' hRowD1
                  have hJobLift4 : ∀ job, JobRowOK self3 rows3 job → JobRowOK inpMid rows' job := fun job hj0 => by
                    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hj0
                    have hne : job.decl.name ≠ d.name := fun heq => by rw [heq, hNone3] at a3; cases a3
                    exact ⟨a1, a2, by dsimp only [rows']; rw [Function.update_of_ne hne]; exact a3,
                      a4, a5, a6, fun o s hm => by
                        have h0 := a7 o s hm; unfold synthetic.resolve env.Environment.impl.name_map at h0 ⊢
                        rw [he4NM]; exact h0, hEnvLift4 job.context a8⟩
                  have hNewJobOK : JobRowOK inpMid rows' newJob :=
                    ⟨hSafe.1, hSafe.2, by dsimp only [rows', newJob, d1]; simp, hlive3, hgenLe3',
                      fun _ => rfl, hknOK4, hE4⟩
                  have hJobsMid : ∀ job ∈ inpMid.jobs.val, JobRowOK inpMid rows' job := by
                    intro job hj
                    dsimp only [inpMid] at hj; rw [hvJobsVal, List.mem_append, List.mem_singleton] at hj
                    rcases hj with hj0 | rfl
                    · exact hJobLift4 job (hJobsInv3 job (by rw [hjb3, hjb2]; exact hj0))
                    · exact hNewJobOK
                  have hJobsUniqMid : ∀ j1 ∈ inpMid.jobs.val, ∀ j2 ∈ inpMid.jobs.val,
                      j1.context.generation = j2.context.generation → j1.context = j2.context := by
                    intro j1 hj1 j2 hj2 hge
                    dsimp only [inpMid] at hj1 hj2
                    rw [hvJobsVal, List.mem_append, List.mem_singleton] at hj1 hj2
                    rcases hj1 with h1 | rfl <;> rcases hj2 with h2 | rfl
                    · exact hJobsUniq3 j1 (by rw [hjb3, hjb2]; exact h1) j2 (by rw [hjb3, hjb2]; exact h2) hge
                    · exact (hJobsInv3 j1 (by rw [hjb3, hjb2]; exact h1)).2.2.2.2.2.1 hge
                    · exact ((hJobsInv3 j2 (by rw [hjb3, hjb2]; exact h2)).2.2.2.2.2.1 hge.symm).symm
                    · rfl
                  have hPbMid : PendingBatchOK inpMid rows' := by
                    unfold PendingBatchOK at hPb3 ⊢; dsimp only [inpMid]
                    cases hpb0 : self3.pending_batch with
                    | none => simp only [hpb0] at hPb3; exact hPb3
                    | some batch =>
                      simp only [hpb0] at hPb3
                      exact ⟨fun j hj => hJobLift4 j (hPb3.1 j hj), hPb3.2⟩
                  have hRowsSub4 : ∀ n d0, rows3 n = some d0 → rows' n = some d0 := fun n d0 hr => by
                    have hne : n ≠ d.name := fun heq => by rw [heq, hNone3] at hr; cases hr
                    dsimp only [rows']; rw [Function.update_of_ne hne]; exact hr
                  have hStoresMid : ∀ s ∈ inpMid.stores.val, StorePoolEntryOK inpMid rows' s := by
                    intro s hs
                    dsimp only [inpMid] at hs
                    rcases hStores3 htf3F s hs with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                    · exact .inl hNone
                    · have hWExt4 : WorldExtends (staticWorld self3.t self3.env ctx' ctx'.known)
                          (staticWorld self3.t e4 ctx' ctx'.known) := by
                        refine ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun n v hv => ?_, rfl, fun n op hop => ?_, fun n ha => ?_⟩
                        · dsimp only [staticWorld] at hv ⊢
                          split at hv
                          · rename_i h0
                            have ⟨d0, hd0⟩ := h0
                            obtain ⟨r0, hr0, hd0⟩ := bind_eq_ok hd0
                            cases r0 with
                            | Err _ => obtain ⟨_, _, hd0⟩ := bind_eq_ok hd0; cases Result.ok_injective hd0
                            | Ok dVal =>
                              have hd0Eq : dVal = d0 := core.result.Result.Ok.inj (Result.ok_injective hd0)
                              subst d0
                              have hr3 := (env_get_rows hE3.table n dVal).mp hr0
                              have hr4 := (env_get_rows hE4.table n dVal).mpr (hRowsSub4 n dVal hr3)
                              split
                              · rename_i h1
                                have hdEq0 : h0.choose = dVal := by
                                  obtain ⟨r', hr', h'⟩ := bind_eq_ok h0.choose_spec
                                  cases r' with
                                  | Err _ => obtain ⟨_, _, h'⟩ := bind_eq_ok h'; cases Result.ok_injective h'
                                  | Ok v' => cases core.result.Result.Ok.inj (Result.ok_injective h'); exact core.result.Result.Ok.inj (Result.ok_injective (hr'.symm.trans hr0))
                                have hdEq1 : h1.choose = dVal := by
                                  obtain ⟨r', hr', h'⟩ := bind_eq_ok h1.choose_spec
                                  cases r' with
                                  | Err _ => obtain ⟨_, _, h'⟩ := bind_eq_ok h'; cases Result.ok_injective h'
                                  | Ok v' => cases core.result.Result.Ok.inj (Result.ok_injective h'); exact core.result.Result.Ok.inj (Result.ok_injective (hr'.symm.trans hr4))
                                rw [hdEq0] at hv; rw [hdEq1]; exact hv
                              · rename_i hneg
                                exact (hneg ⟨dVal, by rw [hr4, bind_ok]⟩).elim
                          · cases hv
                        · dsimp only [staticWorld] at hop ⊢
                          unfold env.Environment.impl.names at hop ⊢
                          rw [he4N]; exact hop
                        · dsimp only [staticWorld] at ha ⊢
                          obtain ⟨⟨op, s0, hs0, hnat⟩, hnm⟩ := ha
                          refine ⟨⟨op, s0, by unfold env.Environment.impl.names at hs0 ⊢; rw [he4N]; exact hs0, hnat⟩,
                            NativeMatch.mono (fun _ _ h => h) (fun _ _ h => h)
                              (fun _ _ h => by rw [he4NK]; exact h) (fun _ _ h => by rw [he4N]; exact h)
                              (fun text m' hr => by unfold synthetic.resolve env.Environment.impl.name_map at hr ⊢; rw [he4NM]; exact hr)
                              (fun m' d0 hd0 => by
                                have hm3 := hE3.table.map m'; have hm4 := hE4.table.map m'
                                rw [hm3] at hd0; rw [hm4]
                                cases hr0 : rows3 m' with
                                | none => rw [hr0] at hd0; cases Result.ok_injective hd0
                                | some dV => rw [hr0] at hd0; rw [hRowsSub4 m' dV hr0]; exact hd0)
                              hnm⟩
                      refine .inr ⟨ctx', G, a1, a2, a3, a4, fun job hj => ?_,
                        (fun o s0 hm0 => by
                          have h0 := a6 o s0 hm0; unfold synthetic.resolve env.Environment.impl.name_map at h0 ⊢
                          rw [he4NM]; exact h0),
                        hEnvLift4 ctx' a7,
                        StoreInv.env_grow (a8.mono_world hWExt4) a7 (hEnvLift4 ctx' a7) hRowsSub4,
                        a9⟩
                      dsimp only [inpMid] at hj; rw [hvJobsVal, List.mem_append, List.mem_singleton] at hj
                      rcases hj with hj0 | rfl
                      · exact a5 job (by rw [hjb3, hjb2]; exact hj0)
                      · intro hge; exact (a4 hge.symm).symm
                  have hPmcMid : PartialMaskCoherent inpMid rows' ∧
                      (∀ orig ∈ inpMid.views.partial_definitions.val, orig.name ≠ d.name) := by
                    have hNe : ∀ orig ∈ self3.views.partial_definitions.val, orig.name ≠ d.name := by
                      intro orig horig heq
                      obtain ⟨_, _, _, masked, hmR, _⟩ := hPmc3.2.2 orig horig
                      rw [heq, hNone3] at hmR; cases hmR
                    refine ⟨⟨hPmc3.1, hPmc3.2.1, fun orig horig => ?_⟩, hNe⟩
                    obtain ⟨hp0, hrok, hown, masked, hmR, hmRest⟩ := hPmc3.2.2 orig horig
                    exact ⟨hp0, by unfold DeclRowOK at hrok ⊢; rw [he4N]; exact hrok, hown, masked,
                      by dsimp only [rows']; rw [Function.update_of_ne (hNe orig horig)]; exact hmR, hmRest⟩
                  have hIdStep3 : ∀ q di, parse.views.Input.declaration_identity self3 q = Result.ok (some di) →
                      parse.views.Input.declaration_identity inpMid q = Result.ok (some di) := by
                    intro q di hd
                    unfold parse.views.Input.declaration_identity at hd ⊢
                    dsimp only [inpMid]
                    obtain ⟨oDr, hoDr, hd⟩ := bind_eq_ok hd
                    rw [hoDr, bind_ok]
                    cases oDr with
                    | some p => exact hd
                    | none =>
                      obtain ⟨oOw, hoOw, hd⟩ := bind_eq_ok hd
                      rw [hoOw, bind_ok]
                      obtain ⟨s, hs, hd⟩ := bind_eq_ok hd
                      rw [hs, bind_ok]
                      cases s with
                      | inr o2 => exact hd
                      | inl _ =>
                        unfold env.Environment.impl.decls storage.Map.contains_key at hd ⊢
                        simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
                        have hm3 := hE3.table.map q; have hm4 := hE4.table.map q
                        unfold Leap.EndStatement.lookupDeclInMap at hm3 hm4
                        rw [hm3, bind_ok] at hd
                        cases hr0 : rows3 q with
                        | none => rw [hr0] at hd; simp at hd
                        | some dV =>
                          rw [hr0] at hd
                          rw [hm4, hRowsSub4 q dV hr0, bind_ok]; exact hd
                  have hFpMid : FingerprintsValidFor inpMid inpMid.fingerprints :=
                    hFp3.mono ⟨fun _ _ hx => hx, fun _ _ hx => hx,
                      fun _ _ hx => by unfold env.Environment.name_key at hx ⊢; rw [he4NK]; exact hx,
                      hIdStep3⟩
                  have hJMid : ∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inpMid.env snaps := fun snaps hj =>
                    env_insert_journaled (by rw [he3, he2]; exact hj) hins'
                  have hCovMid : ∀ n d0, rows' n = some d0 → d0.unsafe_ = false → d0.«partial» = false →
                      (∃ occ, T.base.B.resolve n = some occ) ∨
                      (∃ job ∈ inpMid.jobs.val, job.decl.name = n) ∨
                      (∃ batch, inpMid.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n) := by
                    intro n d0 hr hu hp0
                    by_cases hnd : n = d.name
                    · subst hnd; exact .inr (.inl ⟨newJob, by dsimp only [inpMid]; rw [hvJobsVal]; simp, rfl⟩)
                    · dsimp only [rows'] at hr; rw [Function.update_of_ne hnd] at hr
                      simp only [htf3F, ↓reduceIte] at hCov3
                      rcases hCov3 n d0 hr hu hp0 with h1 | ⟨j, hj, hjn⟩ | h3
                      · exact .inl h1
                      · exact .inr (.inl ⟨j, by dsimp only [inpMid]; rw [hvJobsVal]; exact List.mem_append_left _ (by rw [← hjb2, ← hjb3]; exact hj), hjn⟩)
                      · exact .inr (.inr h3)
                  have hPack : ∀ (out : parse.Input),
                      out.root = inpMid.root → out.views = inpMid.views →
                      out.transaction = inpMid.transaction → out.transaction_failed = false →
                      out.context = inpMid.context → out.context_reset = false →
                      out.generations = inpMid.generations → out.fingerprints = self2.fingerprints →
                      StoreOK out.t.u.levels out.t.scope → LevelArenaWF out.t.u.levels → InstOK out.t →
                      arenaVals out.t.scope.nodes = arenaVals inp.t.scope.nodes →
                      arenaVals out.t.scope.«meta» = arenaVals inp.t.scope.«meta» →
                      arenaVals out.t.u.levels = arenaVals inp.t.u.levels →
                      arenaVals out.env.name_keys = arenaVals inp.env.name_keys →
                      (∀ q di, parse.views.Input.declaration_identity inp q = Result.ok (some di) →
                        parse.views.Input.declaration_identity out q = Result.ok (some di)) →
                      NameTablesOK out.env → EnvOK out.t out.env out.context rows' →
                      KnownOK out.env out.context out.context.known →
                      PartialMaskCoherent out rows' →
                      FingerprintsValidFor out out.fingerprints →
                      PendingBatchOK out rows' →
                      (∀ s ∈ out.stores.val, StorePoolEntryOK out rows' s) →
                      (∀ W' ev', StoreInv W' Ghost.init out.checks ev') →
                      (∀ job ∈ out.jobs.val, JobRowOK out rows' job) →
                      (∀ j1 ∈ out.jobs.val, ∀ j2 ∈ out.jobs.val,
                        j1.context.generation = j2.context.generation → j1.context = j2.context) →
                      (∀ n d0, rows' n = some d0 → d0.unsafe_ = false → d0.«partial» = false →
                        (∃ occ, T.base.B.resolve n = some occ) ∨
                        (∃ job ∈ out.jobs.val, job.decl.name = n) ∨
                        (∃ batch, out.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n)) →
                      ((out.jobs.val = inp.jobs.val ++ [newJob] ∧ out.pending_batch = inp.pending_batch) ∨
                       (out.jobs.val = [] ∧ ∃ batch, out.pending_batch = some batch ∧
                        batch.jobs.val = inp.jobs.val ++ [newJob])) →
                      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled out.env snaps) →
                      (∀ text, ∃ o, nameGet out.env text = Result.ok o) →
                      ∃ (rows : U32 → Option env.Decl) (d1 : env.Decl) (ctx' : synthetic.Context) (lim : limits.Limits),
                        let rows' := Function.update rows d.name (some d1)
                        rows d.name = none ∧
                        d1.name = d.name ∧ d1.params = d.params ∧ d1.ty = d.ty ∧ d1.kind = d.kind ∧
                        d1.unsafe_ = false ∧ d1.«partial» = false ∧
                        out.root = inp.root ∧ out.views = inp.views ∧
                        out.transaction = inp.transaction ∧ out.transaction_failed = false ∧
                        out.context_reset = false ∧ inp.generations.val ≤ out.generations.val ∧
                        FingerprintsValidFor inp out.fingerprints ∧
                        StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
                        arenaVals out.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
                        arenaVals out.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
                        arenaVals out.t.u.levels = arenaVals inp.t.u.levels ∧
                        arenaVals out.env.name_keys = arenaVals inp.env.name_keys ∧
                        (∀ q di, parse.views.Input.declaration_identity inp q = Result.ok (some di) →
                          parse.views.Input.declaration_identity out q = Result.ok (some di)) ∧
                        NameTablesOK out.env ∧
                        EffectiveCtx out ctx' ∧ out.context.live = false ∧
                        out.context.generation.val ≤ out.generations.val ∧
                        EnvOK out.t out.env ctx' rows' ∧ KnownOK out.env ctx' ctx'.known ∧
                        PartialMaskCoherent out rows' ∧
                        FingerprintsValidFor out out.fingerprints ∧
                        PendingBatchOK out rows' ∧
                        (∀ s ∈ out.stores.val, StorePoolEntryOK out rows' s) ∧
                        (∀ W' ev', StoreInv W' Ghost.init out.checks ev') ∧
                        (∀ job ∈ out.jobs.val, JobRowOK out rows' job) ∧
                        (∀ j1 ∈ out.jobs.val, ∀ j2 ∈ out.jobs.val,
                          j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
                        (∀ n d0, rows' n = some d0 → d0.unsafe_ = false → d0.«partial» = false →
                          (∃ occ, T.base.B.resolve n = some occ) ∨
                          (∃ job ∈ out.jobs.val, job.decl.name = n) ∨
                          (∃ batch, out.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n)) ∧
                        ((out.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value2, «theorem» := thm, limits := lim, context := out.context }] ∧
                          out.pending_batch = inp.pending_batch) ∨
                         (out.jobs.val = [] ∧ ∃ batch, out.pending_batch = some batch ∧
                          batch.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value2, «theorem» := thm, limits := lim, context := out.context }])) ∧
                        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled out.env snaps) ∧
                        (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled out.views vsnaps) ∧
                        (∀ orig ∈ out.views.partial_definitions.val, orig.name ≠ d.name) ∧
                        (∀ cur, out.views.current = some cur →
                          (∀ d0 c, mapGetU32 out.views.«local» d0 = Result.ok (some c) →
                            (c ≠ d0 ∧ ViewVisible out c ∧
                              ∃ copies, mapGetU32Vec out.views.copies d0 = Result.ok (some copies) ∧ c ∈ copies.val) ∨
                            mapGetU32 out.views.minted c = Result.ok (some d0)) ∧
                          (∀ c d0, mapGetU32 out.views.minted c = Result.ok (some d0) →
                            mapGetU32 out.views.«local» d0 = Result.ok (some c) ∧
                            (c = d.name ∨ rows' c = none ∨
                              (c ≠ d0 ∧ mapGetU32 out.views.owner c = Result.ok (some cur) ∧
                               mapGetU32 out.views.copy_of c = Result.ok (some d0) ∧
                               ∃ copies, mapGetU32Vec out.views.copies d0 = Result.ok (some copies) ∧ c ∈ copies.val)))) ∧
                        (out.views.current = none →
                          mapLenU32 out.views.«local» = Result.ok 0#usize ∧
                          (∀ d0, mapGetU32 out.views.«local» d0 = Result.ok none) ∧
                          mapLenU32 out.views.minted = Result.ok 0#usize ∧
                          ∀ c, mapGetU32 out.views.minted c = Result.ok none) ∧
                        ViewsMapsTotal out ∧
                        (mapGetU32 inp.views.minted d.name = Result.ok none → M4InputCoupled out T) := by
                    intro out ort ovw otx otf octx ocr ogen ofpEq ook olw oinst ovN ovM ovL ovK oId ont oE okn opmc ofp opb
                      ost ochk ojb ojbu ocov ojbShape oJ onmTot
                    have hvwInp : out.views = inp.views := ovw.trans (hvw3.trans hvw2)
                    have hTotOut : ViewsMapsTotal out :=
                      ⟨by rw [ovw]; exact hVrc3.2.2.1, onmTot,
                       fun n => by rw [ovw]; exact hVrc3.2.2.2.2.1 n,
                       fun cur hc => by rw [ovw]; exact hVrc3.2.2.2.2.2.1 cur (by rw [ovw] at hc; exact hc),
                       by rw [ovw]; exact hVrc3.2.2.2.2.2.2⟩
                    have hVrcCur : ∀ cur, out.views.current = some cur →
                        (∀ d0 c, mapGetU32 out.views.«local» d0 = Result.ok (some c) →
                          (c ≠ d0 ∧ ViewVisible out c ∧
                            ∃ copies, mapGetU32Vec out.views.copies d0 = Result.ok (some copies) ∧ c ∈ copies.val) ∨
                          mapGetU32 out.views.minted c = Result.ok (some d0)) ∧
                        (∀ c d0, mapGetU32 out.views.minted c = Result.ok (some d0) →
                          mapGetU32 out.views.«local» d0 = Result.ok (some c) ∧
                          (c = d.name ∨ rows' c = none ∨
                            (c ≠ d0 ∧ mapGetU32 out.views.owner c = Result.ok (some cur) ∧
                             mapGetU32 out.views.copy_of c = Result.ok (some d0) ∧
                             ∃ copies, mapGetU32Vec out.views.copies d0 = Result.ok (some copies) ∧ c ∈ copies.val))) := by
                      intro cur hcur
                      have hcur3 : self3.views.current = some cur := by rw [ovw] at hcur; exact hcur
                      refine ⟨fun d0 c hl => ?_, fun c d0 hm => ?_⟩
                      · rw [ovw] at hl
                        rcases (hVrc3.2.1 cur hcur3).1 d0 c hl with ⟨hne, hv, cp0, hcp0, hcm0⟩ | hm
                        · exact .inl ⟨hne, by unfold ViewVisible at hv ⊢; rw [ovw]; exact hv, cp0, by rw [ovw]; exact hcp0, hcm0⟩
                        · exact .inr (by rw [ovw]; exact hm)
                      · rw [ovw] at hm
                        obtain ⟨hl, hst⟩ := (hVrc3.2.1 cur hcur3).2 c d0 hm
                        refine ⟨by rw [ovw]; exact hl, ?_⟩
                        by_cases hcd : c = d.name
                        · exact .inl hcd
                        · rcases hst with hr | ⟨hne, how, hco, cp0, hcp0, hcm0⟩
                          · exact .inr (.inl (by dsimp only [rows']; rw [Function.update_of_ne hcd]; exact hr))
                          · exact .inr (.inr ⟨hne, by rw [ovw]; exact how, by rw [ovw]; exact hco, cp0, by rw [ovw]; exact hcp0, hcm0⟩)
                    refine ⟨rows3, d1, out.context, lim, hNone3, rfl, rfl, rfl, rfl, hSafe.1, hSafe.2,
                      ort.trans (hrt3.trans hrt2), hvwInp, otx.trans (htx3.trans htx2), otf, ocr,
                      by rw [ogen, ← hgen2]; exact hgenLe3, by rw [ofpEq]; exact hFp2Inp, ook, olw, oinst, ovN, ovM, ovL, ovK, oId, ont,
                      EffectiveCtx.of_eq ocr (by rw [octx]; exact hlive3) (by rw [octx, ogen]; exact hgenLe3'),
                      by rw [octx]; exact hlive3, by rw [octx, ogen]; exact hgenLe3', oE, okn, opmc, ofp,
                      opb, ost, ochk, ojb, ojbu, ocov,
                      by rw [octx]; exact ojbShape, oJ, fun _ hvj => by rw [hvwInp]; exact hvj,
                      fun orig horig => hPmcMid.2 orig (by rw [ovw] at horig; exact horig),
                      hVrcCur, fun h0 => by rw [ovw]; exact hVrc3.1 (by rw [ovw] at h0; exact h0), hTotOut, ?_⟩
                    intro hMintNone
                    refine ⟨rows', out.context, (ort.trans (hrt3.trans hrt2)).trans hrt, ook, olw, oinst, ont,
                      EffectiveCtx.of_eq ocr (by rw [octx]; exact hlive3) (by rw [octx, ogen]; exact hgenLe3'),
                      by rw [octx]; exact hlive3, by rw [octx, ogen]; exact hgenLe3', oE, okn, opmc, ?_,
                      ofp, opb, fun _ => ost, ochk, ojb, ojbu, by simp only [otf, ↓reduceIte]; exact ocov⟩
                    refine ⟨fun h0 => by rw [ovw]; exact hVrc3.1 (by rw [ovw] at h0; exact h0),
                      fun cur hcur => ⟨(hVrcCur cur hcur).1, fun c d0 hm => ?_⟩, hTotOut⟩
                    obtain ⟨hl, hst⟩ := (hVrcCur cur hcur).2 c d0 hm
                    refine ⟨hl, ?_⟩
                    rcases hst with rfl | hrest
                    · rw [hvwInp] at hm; have := Result.ok_injective (hm.symm.trans hMintNone); cases this
                    · exact hrest
                  have hIdMid : ∀ q di, parse.views.Input.declaration_identity inp q = Result.ok (some di) →
                      parse.views.Input.declaration_identity inpMid q = Result.ok (some di) := by
                    intro q di hd
                    have hd3 : parse.views.Input.declaration_identity self3 q = Result.ok (some di) := by
                      rw [declaration_identity_congr q (congrArg env.Environment.decls (he3.trans he2))
                        (congrArg parse.views.ModuleViews.declaration_rows (hvw3.trans hvw2))
                        (congrArg parse.views.ModuleViews.owner (hvw3.trans hvw2))
                        (congrArg parse.views.ModuleViews.base (hvw3.trans hvw2))
                        (congrArg parse.views.ModuleViews.identities (hvw3.trans hvw2))]; exact hd
                    exact hIdStep3 q di hd3
                  cases hds : self3.defer_submit with
                  | true =>
                    simp only [hds, ↓reduceIte] at h
                    obtain ⟨cnt', -, h⟩ := bind_eq_ok h
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    have hres := hPack { inpMid with count := cnt' } rfl rfl rfl htf3F rfl hcr3 rfl hfp3
                      hok3 hlw3 hinst3 (by rw [ht3, ht2]) (by rw [ht3, ht2]) (by rw [ht3, ht2])
                      (by dsimp only [inpMid]; rw [he4NK, he3, he2]) hIdMid
                      hnt4 hE4 hknOK4 hPmcMid.1
                      (hFpMid.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩)
                      hPbMid hStoresMid hChkInv3 hJobsMid hJobsUniqMid
                      hCovMid (.inl ⟨hvJobsVal, hpb3.trans hpb2⟩) hJMid
                      (fun text => by unfold nameGet; rw [he4NM]; exact hVrc3.2.2.2.1 text)
                    dsimp only [inpMid] at hres; rw [hds] at hres; exact hres
                  | false =>
                    simp only [hds, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hge : alloc.vec.Vec.len vJobs ≥ parse.BATCH
                    · simp only [hge, ↓reduceIte] at h
                      have hIdle : inp.pending.val = [] ∧ inp.pending_batch = none := by
                        rcases hNoBatchOrIdle with hd | hlt | hid
                        · rw [hDef3, hdef2, hd] at hds; cases hds
                        · have hvLen : (alloc.vec.Vec.len vJobs).val = inp.jobs.val.length + 1 := by
                            simp [alloc.vec.Vec.len, hvJobsVal]
                          have hge' : parse.BATCH.val ≤ (alloc.vec.Vec.len vJobs).val := hge
                          omega
                        · exact hid
                      obtain ⟨sb, -, h⟩ := bind_eq_ok h
                      obtain ⟨⟨r3, self4⟩, hsub, h⟩ := bind_eq_ok h
                      cases r3 with
                      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                      | Ok _ =>
                        obtain ⟨cnt', -, h⟩ := bind_eq_ok h
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        -- Unfold `submit inpMid sb = ok (.Ok (), self4)` with idle `pending`/`pending_batch` and non-empty `vJobs`!
                        have hsub' : parse.Input.submit inpMid sb = Result.ok (.Ok (), self4) := by
                          dsimp only [inpMid]; rw [← hds] at hsub; exact hsub
                        unfold parse.Input.submit at hsub'
                        obtain ⟨⟨rF, sF⟩, hfin, hsub'⟩ := bind_eq_ok hsub'
                        have hpMid : inpMid.pending.val = [] := by dsimp only [inpMid]; rw [hpd3, hpd2]; exact hIdle.1
                        have hpbMid0 : inpMid.pending_batch = none := by dsimp only [inpMid]; rw [hpb3, hpb2]; exact hIdle.2
                        obtain ⟨htF, heF, hpF, hpbF, hvwF, hjbF, htxF⟩ := finish_idle hMapErr hpMid hpbMid0 hfin
                        obtain ⟨frF, fcF, fcrF, fgF, _, _, ftfF, fchkF, ffpF, _, _, _, _, _, _, _⟩ := finish_extra_fields_any hfin
                        have hrFOk : rF = .Ok () := by
                          cases rF with | Ok _ => rfl | Err _ => cases (Prod.mk.inj (Result.ok_injective hsub')).1
                        subst hrFOk
                        obtain ⟨bEmp, hbEmp, hsub'⟩ := bind_eq_ok hsub'
                        have hbEmpF : bEmp = false := by
                          unfold alloc.vec.Vec.is_empty at hbEmp
                          rw [hjbF] at hbEmp; dsimp only [inpMid] at hbEmp; rw [hvJobsVal] at hbEmp
                          cases h0 : (inp.jobs.val ++ [newJob]) with
                          | nil => exact absurd (congrArg List.length h0) (by simp)
                          | cons _ _ => simp [h0] at hbEmp; exact hbEmp
                        rw [hbEmpF] at hsub'
                        simp only [Bool.false_eq_true, ↓reduceIte, core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hsub'
                        obtain ⟨⟨rJ, sJ⟩, hsj, hsub'⟩ := bind_eq_ok hsub'
                        have hrJOk : rJ = .Ok () := by
                          cases rJ with | Ok _ => rfl | Err _ => cases (Prod.mk.inj (Result.ok_injective hsub')).1
                        subst hrJOk
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub')
                        have hokF : StoreOK sF.t.u.levels sF.t.scope := by rw [htF]; exact hok3
                        have hlwF : LevelArenaWF sF.t.u.levels := by rw [htF]; exact hlw3
                        have hinstF : InstOK sF.t := by rw [htF]; exact hinst3
                        let sF' : parse.Input := { sF with transaction_failed := true }
                        have hsj' : parse.Input.submit_jobs sF' sb = Result.ok (.Ok (), sJ) := hsj
                        obtain ⟨sr, sc, scr, sg, sv, stx, _, schk, sfp, sjb, hokJ, hlwJ, hinstJ,
                          hvNJ, hvMJ, hvLJ, hwNJ, hwKJ, hagJ, hccJ, hjJ, _, hBatchJ⟩ :=
                          submit_jobs_any_preserves hArc (inp := sF') hokF hlwF hinstF (by rw [heF]; exact hnt4.1)
                            (by rw [heF]; exact hnt4.2.1) hsj'
                        obtain ⟨batch, hpbJ, hbjVal⟩ := hBatchJ rfl
                        have hntJ : NameTablesOK sJ.env := NameTablesOK.agree (by rw [heF]; exact hnt4) hagJ hwNJ hwKJ
                        have hcnJ : arenaCell sJ.t.scope.nodes = arenaCell self3.t.scope.nodes :=
                          arenaCell_agree hok3.terms.nodesWF hokJ.terms.nodesWF (hvNJ.trans (by rw [htF]))
                        have hclJ : arenaCell sJ.t.u.levels = arenaCell self3.t.u.levels :=
                          arenaCell_agree hlw3.mem hlwJ.mem (hvLJ.trans (by rw [htF]))
                        have hLenLJ : arenaLen sJ.t.u.levels = arenaLen self3.t.u.levels := by
                          rw [← arenaVals_length hlwJ.mem, ← arenaVals_length hlw3.mem, hvLJ, htF]
                        have hEJ : ∀ c0, EnvOK self3.t e4 c0 rows' → EnvOK sJ.t sJ.env c0 rows' := fun c0 hE0 =>
                          hE0.agree hcnJ hLenLJ (by rw [heF] at hagJ; exact hagJ) (.inr (by rw [heF] at hccJ; exact hccJ)) hwNJ
                        have hknJ : ∀ c0, KnownOK e4 c0 c0.known → KnownOK sJ.env c0 c0.known := fun c0 hk0 o s0 hm0 =>
                          (resolve_congr (fun k => nameGet_agree (by rw [heF] at hagJ; exact hagJ) k) c0 s0).trans (hk0 o s0 hm0)
                        have hStoresF : ∀ s ∈ sF.stores.val, StorePoolEntryOK inpMid rows' s := by
                          intro s hs
                          -- On idle `finish`, `sF.stores = inpMid.stores`!
                          have hsEq : sF.stores = inpMid.stores := by
                            unfold parse.Input.finish at hfin
                            simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfin
                            obtain ⟨⟨_, s0⟩, hsb, hfin⟩ := bind_eq_ok hfin
                            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
                            unfold parse.Input.settle_batch at hsb
                            simp only [core.option.Option.take, hpbMid0, Aeneas.Std.uncurry_apply_pair,
                              core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hsb
                            obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
                            obtain ⟨⟨v0, _⟩, htk, hsb⟩ := bind_eq_ok hsb
                            unfold core.mem.take at htk
                            simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htk
                            obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htk)
                            obtain ⟨it, hit, hsb⟩ := bind_eq_ok hsb
                            unfold alloc.vec.IntoIteratorVec.into_iter at hit; cases Result.ok_injective hit
                            obtain ⟨⟨_, _, _, _, _, _⟩, hlp, hsb⟩ := bind_eq_ok hsb
                            cases settle_batch_loop_empty none _ _ _ _ _ _ _ _ hlp hpMid
                            obtain ⟨⟨_, _, _⟩, hm, hsb⟩ := bind_eq_ok hsb
                            iterate 3 obtain ⟨_, -, hm⟩ := bind_eq_ok hm
                            have hmInj := Result.ok_injective hm; simp only [Prod.mk.injEq] at hmInj
                            obtain ⟨rfl, rfl, rfl⟩ := hmInj
                            obtain ⟨⟨_, _⟩, -, hsb⟩ := bind_eq_ok hsb
                            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb); rfl
                          rw [hsEq] at hs; exact hStoresMid s hs
                        have hStoresJ : ∀ s ∈ sJ.stores.val, StorePoolEntryOK { sJ with transaction_failed := sF.transaction_failed, count := cnt' } rows' s := by
                          have hSubSt : ∀ s ∈ sJ.stores.val, s ∈ sF.stores.val := by
                            have h1 := submit_jobs_stores_sub hsj'
                            exact h1
                          intro s hs
                          rcases hStoresF s (hSubSt s hs) with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                          · exact .inl hNone
                          · refine .inr ⟨ctx', G, a1, a2, by rw [sg, fgF]; exact a3, by rw [sc, fcF]; exact a4,
                              (fun job hj => by dsimp only at hj; rw [sjb] at hj; cases hj),
                              hknJ ctx' a6, hEJ ctx' a7, ?_, a9⟩
                            have hWSt : staticWorld sJ.t sJ.env ctx' ctx'.known = staticWorld self3.t e4 ctx' ctx'.known :=
                              staticWorld_agree_gen hcnJ hclJ (by rw [heF] at hagJ; exact hagJ)
                                (.inr (by rw [heF] at hccJ; exact hccJ)) hE4.table hnt4.1 hwNJ hnt4.2.1 hwKJ
                            exact StoreInv.env_congr_rows (hWSt ▸ a8) a7 (hEJ ctx' a7)
                        have hPmcJ : PartialMaskCoherent { sJ with transaction_failed := sF.transaction_failed, count := cnt' } rows' := by
                          refine ⟨fun h0 => by dsimp only at h0 ⊢; rw [sv, hvwF] at h0 ⊢; exact hPmcMid.1.1 h0,
                            by dsimp only; rw [sv, hvwF]; exact hPmcMid.1.2.1, fun orig horig => ?_⟩
                          dsimp only at horig; rw [sv, hvwF] at horig
                          obtain ⟨hp0, hrok, hown, hmask⟩ := hPmcMid.1.2.2 orig horig
                          have hxNmJ : ArenaExtends e4.names sJ.env.names := fun k v hv => by
                            have hcn := arenaCell_agree hnt4.1 hwNJ (by rw [heF] at hagJ; exact hagJ.2.2.2.2.2.2.1)
                            rw [congrFun hcn k]; exact hv
                          exact ⟨hp0, DeclRowOK.mono hrok (fun k v hv => by rw [congrFun hcnJ k]; exact hv)
                            (Nat.le_of_eq hLenLJ.symm) hxNmJ hnt4.1 hwNJ, by dsimp only; rw [sv, hvwF]; exact hown, hmask⟩
                        have hFpaJ : FingerprintsAgree inpMid { sJ with transaction_failed := sF.transaction_failed, count := cnt' } := by
                          refine ⟨fun k v hv => ?_, fun k v hv => ?_, fun k v hv => ?_, fun q dq hd => ?_⟩
                          · rw [arena_try_get_eq_append _ hok3.terms.nodesWF, ← arenaCell_eq_append hok3.terms.nodesWF] at hv
                            rw [arena_try_get_eq_append _ hokJ.terms.nodesWF, ← arenaCell_eq_append hokJ.terms.nodesWF, hcnJ]
                            exact hv
                          · rw [arena_index_agree hlw3.mem hlwJ.mem (hvLJ.trans (by rw [htF]))]; exact hv
                          · unfold env.Environment.name_key at hv ⊢; simp only [lift, bind_ok] at hv ⊢
                            rw [arena_index_agree hnt4.2.1 hwKJ (by rw [heF] at hagJ; exact hagJ.2.2.2.2.2.2.2)]; exact hv
                          · unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key at hd ⊢
                            simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
                            have hdm := lookupDeclInMap_agree (by rw [heF] at hagJ; exact hagJ) q
                            unfold Leap.EndStatement.lookupDeclInMap at hdm
                            rw [hdm, sv, hvwF]; exact hd
                        have hPbJ : PendingBatchOK { sJ with transaction_failed := sF.transaction_failed, count := cnt' } rows' := by
                          unfold PendingBatchOK; dsimp only; rw [hpbJ]
                          refine ⟨fun job hj => ?_, ?_⟩
                          · rw [hbjVal, hjbF] at hj
                            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsMid job hj
                            exact ⟨a1, a2, a3, a4, by rw [sg, fgF]; exact a5, by rw [sc, fcF]; exact a6,
                              hknJ job.context a7, hEJ job.context a8⟩
                          · rw [hbjVal, hjbF]; exact hJobsUniqMid
                        refine hPack { sJ with transaction_failed := sF.transaction_failed, count := cnt' }
                          (sr.trans frF) (sv.trans hvwF) (stx.trans htxF) (ftfF.trans htf3F)
                          (sc.trans fcF) (scr.trans (fcrF.trans hcr3)) (sg.trans fgF) (sfp.trans (ffpF.trans hfp3))
                          hokJ hlwJ hinstJ (by rw [hvNJ, htF, ht3, ht2]) (by rw [hvMJ, htF, ht3, ht2]) (by rw [hvLJ, htF, ht3, ht2])
                          (by rw [hagJ.2.2.2.2.2.2.2, heF]; dsimp only [inpMid]; rw [he4NK, he3, he2])
                          (fun q di hd => hFpaJ.2.2.2 q di (hIdMid q di hd))
                          hntJ (by rw [sc, fcF]; exact hEJ self3.context hE4) (by rw [sc, fcF]; exact hknJ self3.context hknOK4)
                          hPmcJ (by dsimp only; rw [sfp, ffpF]; exact hFpMid.mono hFpaJ) hPbJ hStoresJ
                          (by dsimp only; rw [schk, fchkF]; exact hChkInv3)
                          (fun job hj => by dsimp only at hj; rw [sjb] at hj; cases hj)
                          (fun j1 hj1 => by dsimp only at hj1; rw [sjb] at hj1; cases hj1)
                          (fun n d0 hr hu hp0 => by
                            rcases hCovMid n d0 hr hu hp0 with h1 | ⟨job, hjm, hjn⟩ | ⟨_, hpb0, _⟩
                            · exact .inl h1
                            · exact .inr (.inr ⟨batch, hpbJ, job, by rw [hbjVal, hjbF]; exact hjm, hjn⟩)
                            · rw [hpbMid0] at hpb0; cases hpb0)
                          (.inr ⟨sjb, batch, hpbJ, by rw [hbjVal, hjbF]; exact hvJobsVal⟩)
                          (fun snaps hj => hjJ snaps (by rw [heF]; exact hJMid snaps hj))
                          (fun text => by
                            rw [nameGet_agree (by rw [heF] at hagJ; exact hagJ) text]
                            unfold nameGet; rw [he4NM]; exact hVrc3.2.2.2.1 text)
                    · simp only [hge, ↓reduceIte] at h
                      obtain ⟨cnt', -, h⟩ := bind_eq_ok h
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      have hres := hPack { inpMid with count := cnt' } rfl rfl rfl htf3F rfl hcr3 rfl hfp3
                        hok3 hlw3 hinst3 (by rw [ht3, ht2]) (by rw [ht3, ht2]) (by rw [ht3, ht2])
                        (by dsimp only [inpMid]; rw [he4NK, he3, he2]) hIdMid
                        hnt4 hE4 hknOK4 hPmcMid.1
                        (hFpMid.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩)
                        hPbMid hStoresMid hChkInv3 hJobsMid hJobsUniqMid
                        hCovMid (.inl ⟨hvJobsVal, hpb3.trans hpb2⟩) hJMid
                        (fun text => by unfold nameGet; rw [he4NM]; exact hVrc3.2.2.2.1 text)
                      dsimp only [inpMid] at hres; rw [hds] at hres; exact hres

/-- **Coupled In-View `parse.Input.install` Soundness (Unminted Safe Declarations):**
specializes `m4_install_safe_in_view_step` to any unminted name (always true outside an active
view and for non-copy declarations inside a view), yielding `M4InputCoupled inp' T` directly across
both queued-job and in-flight `PendingBatchOK` paths! -/
theorem m4_install_safe_in_view_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm : Bool}
    {T : M4Target}
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hUnminted : mapGetU32 inp.views.minted d.name = Result.ok none)
    (hNoBatchOrIdle : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val ∨
      (inp.pending.val = [] ∧ inp.pending_batch = none))
    (hC : M4InputCoupled inp T)
    (hNotFail : inp.transaction_failed = false)
    (h : parse.Input.install inp d value thm false = Result.ok (.Ok (), inp')) :
    M4InputCoupled inp' T ∧
    inp'.root = inp.root ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false ∧
    inp'.context_reset = false ∧ inp.generations.val ≤ inp'.generations.val ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrt, hvw, htx, htf, hcr, hgen, _, _, _, _, hvN, hvM, hvL, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hJ, hVJ, _, _, _, _, hCoupled⟩ :=
    m4_install_safe_in_view_step hArc hMapErr hMapErrOk hSafe hKind hNamed hNoBatchOrIdle hC hNotFail h
  exact ⟨hCoupled hUnminted, hrt, hvw, htx, htf, hcr, hgen, hvN, hvM, hvL, hJ, hVJ⟩

/-- Inserting an installed artifact entry into `inp.views.artifacts` via `storage.Map.insert`
registers `installed` at `modIdx`, leaves every other key unchanged, and preserves `M4InputCoupled`,
`WorldAgreesC`, `FingerprintsValidFor`, `EnvJournaled`, and `ViewsJournaled`. -/
theorem views_insert_artifact_coupled {inp : parse.Input} {T : M4Target}
    {modIdx : U32} {installed : alloc.sync.Arc parse.artifact.Installed}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      inp.views.artifacts modIdx installed = Result.ok m)
    (hC : M4InputCoupled inp T) :
    let inp' := { inp with views := { inp.views with artifacts := m } }
    mapGetInstalled inp'.views.artifacts modIdx = Result.ok (some installed) ∧
    (∀ k, k ≠ modIdx → mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
    M4InputCoupled inp' T ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) := by
  dsimp only
  have hLookup := fun q => map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
    core.clone.CloneU32 lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hins q
  have hFpa : FingerprintsAgree inp { inp with views := { inp.views with artifacts := m } } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  refine ⟨by simpa [mapGetInstalled] using hLookup modIdx,
    fun k hne => by simpa [mapGetInstalled, hne] using hLookup k,
    m4_coupled_reframe hC rfl rfl rfl rfl rfl
      (fun _ hEff => ⟨hEff.1, hEff.2.1, hEff.2.2.1, fun hc =>
        let ⟨hsp, hnw⟩ := hEff.2.2.2 hc
        ⟨spellingNames_congr (fun _ => rfl) hsp, hnw⟩⟩)
      rfl rfl rfl rfl rfl rfl rfl (fun _ hv => hv) (fun _ _ ho => ho) (fun h => h)
      (fun _ _ _ _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) (fun hf => hf.mono hFpa) rfl rfl rfl rfl rfl,
    fun hWA => hWA, fun _ hj => hj, fun vsnaps hvj => ?_⟩
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hvj
  obtain ⟨j2', fl2⟩ := journaled_insert _ _ _ _ ⟨lawfulEq_u32, fun _ => rfl⟩ j2 hins
  have hRel : ViewsSnapRel inp.views { inp.views with artifacts := m } :=
    ⟨rfl, rfl, fl2, rfl, rfl, rfl, rfl, BaseExtends.refl hbwf.1, BaseExtends.refl hbwf.2.1,
     BaseExtends.refl hbwf.2.2.1, BaseExtends.refl hbwf.2.2.2.1, BaseExtends.refl hbwf.2.2.2.2.1⟩
  refine ⟨j0, j1, j2', j3, j4, j5, j6, ?_, hsw, hbwf⟩
  rw [List.pairwise_append] at hpw ⊢
  refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb; subst hb
  exact (hpw.2.2 a ha inp.views (List.mem_singleton_self _)).trans hRel

/-- Taking `inp.views.installed_blocks` preserves `M4InputCoupled`, `WorldAgreesC`,
`FingerprintsValidFor`, `EnvJournaled`, and `ViewsJournaled`. -/
theorem views_take_installed_blocks_coupled {inp : parse.Input} {T : M4Target}
    {v : alloc.vec.Vec (alloc.vec.Vec U32)}
    (hC : M4InputCoupled inp T) :
    let inp' := { inp with views := { inp.views with installed_blocks := v } }
    M4InputCoupled inp' T ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) := by
  dsimp only
  have hFpa : FingerprintsAgree inp { inp with views := { inp.views with installed_blocks := v } } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  refine ⟨m4_coupled_reframe hC rfl rfl rfl rfl rfl
      (fun _ hEff => ⟨hEff.1, hEff.2.1, hEff.2.2.1, fun hc =>
        let ⟨hsp, hnw⟩ := hEff.2.2.2 hc
        ⟨spellingNames_congr (fun _ => rfl) hsp, hnw⟩⟩)
      rfl rfl rfl rfl rfl rfl rfl (fun _ hv => hv) (fun _ _ ho => ho) (fun h => h)
      (fun _ _ _ _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) (fun hf => hf.mono hFpa) rfl rfl rfl rfl rfl,
    fun hWA => hWA, fun _ hj => hj, fun vsnaps hvj => ?_⟩
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hvj
  have hRel : ViewsSnapRel inp.views { inp.views with installed_blocks := v } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, BaseExtends.refl hbwf.1, BaseExtends.refl hbwf.2.1,
     BaseExtends.refl hbwf.2.2.1, BaseExtends.refl hbwf.2.2.2.1, BaseExtends.refl hbwf.2.2.2.2.1⟩
  refine ⟨j0, j1, j2, j3, j4, j5, j6, ?_, hsw, hbwf⟩
  rw [List.pairwise_append] at hpw ⊢
  refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb; subst hb
  exact (hpw.2.2 a ha inp.views (List.mem_singleton_self _)).trans hRel

/-- **Coupled Singleton `parse.views.Input.register_installed` (for `Axiom`, `Definition`, `Theorem`,
`Opaque`):** composes `display_name_coupled` with `m4_views_register_spec` on `names = [n]`,
`types = []`, upgrading `m4_install_safe_in_view_step`'s post-install state to full
`M4InputCoupled inp' T`, `EnvJournaled`, `ViewsJournaled`, and `owner[n] = cur`! -/
theorem m4_register_installed_singleton_coupled {inp inp' : parse.Input} {T : M4Target}
    {names types : Slice U32} {n : U32} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hNames : names.val = [n]) (hTypes : types.val = [])
    (hCurSelf : ∀ cur, inp.views.current = some cur →
      parse.views.ModuleViews.includes inp.views cur cur = Result.ok true)
    (hFreshPmc : ∀ orig ∈ inp.views.partial_definitions.val, orig.name ≠ n)
    (hPreFp : ∃ inp0 : parse.Input,
      FingerprintsValidFor inp0 inp.fingerprints ∧
      (∀ (e : U32) nd, verified_arena.Arena.try_get inp0.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd) →
        verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd)) ∧
      (∀ (l : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp0.t.u.levels (UScalar.cast .Usize l) = Result.ok u →
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp.t.u.levels (UScalar.cast .Usize l) = Result.ok u) ∧
      (∀ q k, env.Environment.name_key inp0.env q = Result.ok k →
        env.Environment.name_key inp.env q = Result.ok k) ∧
      (∀ q di, parse.views.Input.declaration_identity inp0 q = Result.ok (some di) →
        q ≠ n ∧ parse.views.Input.declaration_identity inp q = Result.ok (some di)))
    (hMintEmpty : ∀ c, mapGetU32 inp.views.minted c = Result.ok none)
    (hroot : inp.root = T.isRoot)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hEff : EffectiveCtx inp ctx)
    (hlive : inp.context.live = false) (hgenLe : inp.context.generation.val ≤ inp.generations.val)
    (hE : EnvOK inp.t inp.env ctx rows) (hkn : KnownOK inp.env ctx ctx.known)
    (hPmc : PartialMaskCoherent inp rows) (hVrc : ViewRoutingCoherent inp rows)
    (hFp : FingerprintsValidFor inp inp.fingerprints) (hPb : PendingBatchOK inp rows)
    (hStores : inp.transaction_failed = false → ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s)
    (hChkInv : ∀ W' ev', StoreInv W' Ghost.init inp.checks ev')
    (hJobsInv : ∀ job ∈ inp.jobs.val, JobRowOK inp rows job)
    (hJobsUniq : ∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hCov : if inp.transaction_failed = false then
        ∀ q d, rows q = some d → d.unsafe_ = false → d.«partial» = false →
          (∃ occ, T.base.B.resolve q = some occ) ∨
          (∃ job ∈ inp.jobs.val, job.decl.name = q) ∨
          (∃ batch, inp.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = q)
      else
        ∃ rows_clean : U32 → Option env.Decl,
          (∀ q d, rows_clean q = some d → rows q = some d) ∧
          (∀ q d, rows_clean q = some d → d.unsafe_ = false → d.«partial» = false →
            ∃ occ, T.base.B.resolve q = some occ) ∧
          (∀ q occ, T.base.B.resolve q = some occ →
            ∃ d, rows_clean q = some d ∧ d.unsafe_ = false ∧ d.«partial» = false))
    (hReg : parse.views.Input.register_installed inp names types = Result.ok inp') :
    M4InputCoupled inp' T ∧
    inp'.t = inp.t ∧ inp'.root = inp.root ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    inp'.jobs = inp.jobs ∧ inp'.views.current = inp.views.current ∧
    (∀ cur, inp.views.current = some cur → mapGetU32 inp'.views.owner n = Result.ok (some cur)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) := by
  have hCIn : M4InputCoupled inp T :=
    ⟨rows, ctx, hroot, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hkn, hPmc, hVrc, hFp, hPb,
     hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩
  unfold parse.views.Input.register_installed at hReg
  obtain ⟨inst0, hinst0, hReg1⟩ := bind_eq_ok hReg
  have hInst0Val : inst0.val = [n] := by
    have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names (fun _ _ => rfl)
    rw [hinst0, WP.spec_ok] at hsp
    rw [← hNames, hsp]; rfl
  obtain ⟨⟨s1, inst1, i1⟩, hlp0, hReg2⟩ := bind_eq_ok hReg1
  dsimp only at hReg2
  have hLp0 : s1 = inp ∧ inst1 = inst0 := by
    unfold parse.views.Input.register_installed_loop0 at hlp0
    have hnot : ¬ (0#usize < Slice.len types) := by simp [Slice.len, hTypes]
    simp only [hnot, ↓reduceIte] at hlp0
    have hinj := Result.ok_injective hlp0; simp only [Prod.mk.injEq] at hinj
    exact ⟨hinj.1.symm, hinj.2.1.symm⟩
  obtain ⟨hs1Eq, hinst1Eq⟩ := hLp0
  subst s1; subst inst1
  obtain ⟨oFirst, hoFirst, hReg3⟩ := bind_eq_ok hReg2
  have hoFirstNone : oFirst = none := by
    unfold core.slice.Slice.first at hoFirst
    simp [hTypes] at hoFirst; exact hoFirst.symm
  subst hoFirstNone
  obtain ⟨⟨s2, inst2⟩, hs2, hReg4⟩ := bind_eq_ok hReg3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
  obtain ⟨s3, hlp2, hReg⟩ := bind_eq_ok hReg4
  unfold parse.views.Input.register_installed_loop2 at hlp2
  have hlt0 : 0#usize < alloc.vec.Vec.len inst0 := by
    change (0#usize).val < (alloc.vec.Vec.len inst0).val
    simp [alloc.vec.Vec.len, hInst0Val]
  simp only [hlt0, ↓reduceIte] at hlp2
  obtain ⟨n0, hn0, hlp2⟩ := bind_eq_ok hlp2
  have hn0Eq : n0 = n := by
    rw [alloc.vec.Vec.index_slice_index] at hn0
    unfold alloc.vec.Vec.index_usize at hn0
    rw [alloc.vec.Vec.getElem?_Nat_eq] at hn0
    simp [hInst0Val] at hn0
    exact hn0.symm
  subst n0
  obtain ⟨i2, hi2, hlp2⟩ := bind_eq_ok hlp2
  have hi2Val : i2.val = 1 := by
    have ha := UScalar.add_equiv 0#usize 1#usize
    rw [hi2] at ha; simp only [Result.match.ok] at ha
    have h0 : (0#usize).val = 0 := rfl; have h1 : (1#usize).val = 1 := rfl; omega
  obtain ⟨⟨disp, sDisp⟩, hdisp, hlp2⟩ := bind_eq_ok hlp2
  obtain ⟨mv, hmv, hlp2⟩ := bind_eq_ok hlp2
  unfold parse.views.Input.register_installed_loop2 at hlp2
  have hnot1 : ¬ (i2 < alloc.vec.Vec.len inst0) := by
    change ¬ (i2.val < (alloc.vec.Vec.len inst0).val)
    simp [alloc.vec.Vec.len, hInst0Val, hi2Val]
  simp only [hnot1, ↓reduceIte] at hlp2
  cases Result.ok_injective hlp2
  obtain ⟨hsDispEq, hStepD, hCD, _⟩ := display_name_coupled (T := T) hdisp
  have hCD' : M4InputCoupled sDisp T := hCD hCIn
  obtain ⟨rowsD, ctxD, hrtD, hokD, hlwD, hinstD, hntD, hEffD, hliveD, hgenLeD, hED, hknD,
    hPmcD, hVrcD, hFpD, hPbD, hStoresD, hChkInvD, hJobsInvD, hJobsUniqD, hCovD⟩ := hCD'
  have hmvSpec := m4_views_register_spec
    (inp := sDisp) (n := n) (display := disp) (rows := rowsD)
    (fun cur hc => by rw [hsDispEq] at hc ⊢; exact hCurSelf cur hc)
    (fun orig horig => by rw [hsDispEq] at horig; exact hFreshPmc orig horig)
    (fun d0 hm => by rw [hsDispEq] at hm; have := Result.ok_injective (hm.symm.trans (hMintEmpty n)); cases this)
    (fun c hm => by rw [hsDispEq] at hm; have := Result.ok_injective (hm.symm.trans (hMintEmpty c)); cases this)
    ⟨hVrcD.1, fun cur hc => ⟨(hVrcD.2.1 cur hc).1, fun c d0 hm =>
      let ⟨h1, h2⟩ := (hVrcD.2.1 cur hc).2 c d0 hm; ⟨h1, .inr h2⟩⟩, hVrcD.2.2⟩
    hPmcD hmv
  obtain ⟨hmvCur, hmvPd, hmvMint, hmvClo, hmvMod, hmvId, hmvBase, hmvOwNe, hmvDrNe, hmvOwN,
    hPmcM, hVrcM, hVJM⟩ := hmvSpec
  let sMid : parse.Input := { sDisp with views := mv }
  have hFpMid : FingerprintsValidFor sMid sMid.fingerprints := by
    obtain ⟨inp0, hFp0, hN0, hL0, hK0, hId0⟩ := hPreFp
    obtain ⟨hdD, _, hntSD, _, _⟩ := hStepD
    obtain ⟨_, _, hxKD⟩ := hntSD hnt
    have hFpa0 : FingerprintsAgree inp0 sMid := by
      refine ⟨fun e nd he => by dsimp only [sMid]; rw [hsDispEq]; exact hN0 e nd he,
        fun l u hl => by dsimp only [sMid]; rw [hsDispEq]; exact hL0 l u hl,
        fun q k hk => by
          dsimp only [sMid]
          have hki := hK0 q k hk
          unfold env.Environment.name_key at hki ⊢; simp only [lift, bind_ok] at hki ⊢
          exact IndexExtends.of_extends hxKD (UScalar.cast .Usize q) k hki,
        fun q dq hd => ?_⟩
      obtain ⟨hqn, hdi⟩ := hId0 q dq hd
      unfold parse.views.Input.declaration_identity env.Environment.impl.decls at hdi ⊢
      dsimp only [sMid]
      rw [hdD]
      unfold mapGetU32Pair at hmvDrNe; unfold mapGetU32 at hmvOwNe
      rw [hmvDrNe q hqn, hmvOwNe q hqn, hmvBase, hmvId, hsDispEq]
      exact hdi
    have hfpEq : sMid.fingerprints = inp.fingerprints := by dsimp only [sMid]; rw [hsDispEq]
    rw [hfpEq]; exact hFp0.mono hFpa0
  -- Construct `EffectiveCtx` + `EnvOK` + `KnownOK` for `sMid`:
  have hEffMid : ∃ ctxM, EffectiveCtx sMid ctxM ∧ EnvOK sMid.t sMid.env ctxM rowsD ∧ KnownOK sMid.env ctxM ctxM.known := by
    cases hcr0 : sDisp.context_reset with
    | false =>
      have hctxEq : ctxD = sDisp.context := hEffD.2.2.1 hcr0
      subst hctxEq
      exact ⟨sDisp.context, EffectiveCtx.of_eq hcr0 hliveD hgenLeD, hED, hknD⟩
    | true => exact exists_effectiveCtx_of_mapsTotal hcr0 hntD hED hVrcM.2.2
  obtain ⟨ctxM, hEffM, hEM, hknM⟩ := hEffMid
  have hCMid : M4InputCoupled sMid T :=
    ⟨rowsD, ctxM, hrtD, hokD, hlwD, hinstD, hntD, hEffM, hliveD, hgenLeD, hEM, hknM,
     hPmcM, hVrcM, hFpMid, hPbD, hStoresD, hChkInvD, hJobsInvD, hJobsUniqD, hCovD⟩
  -- Handle the final optional `installed_blocks.push` in `register_installed`:
  obtain ⟨bBlk, -, hReg⟩ := bind_eq_ok hReg
  have hFinish : ∀ (vBlk : alloc.vec.Vec (alloc.vec.Vec U32)),
      let sOut : parse.Input := { sMid with views := { sMid.views with installed_blocks := vBlk } }
      M4InputCoupled sOut T ∧
      sOut.t = inp.t ∧ sOut.root = inp.root ∧ sOut.context = inp.context ∧
      sOut.context_reset = inp.context_reset ∧ sOut.generations = inp.generations ∧
      sOut.transaction = inp.transaction ∧ sOut.transaction_failed = inp.transaction_failed ∧
      sOut.pending = inp.pending ∧ sOut.pending_batch = inp.pending_batch ∧
      sOut.jobs = inp.jobs ∧ sOut.views.current = inp.views.current ∧
      (∀ cur, inp.views.current = some cur → mapGetU32 sOut.views.owner n = Result.ok (some cur)) ∧
      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled sOut.env snaps) ∧
      (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled sOut.views vsnaps) := by
    intro vBlk
    have hTake := views_take_installed_blocks_coupled (inp := sMid) (v := vBlk) hCMid
    refine ⟨hTake.1, by dsimp only [sMid]; rw [hsDispEq], by dsimp only [sMid]; rw [hsDispEq],
      by dsimp only [sMid]; rw [hsDispEq], by dsimp only [sMid]; rw [hsDispEq],
      by dsimp only [sMid]; rw [hsDispEq], by dsimp only [sMid]; rw [hsDispEq],
      by dsimp only [sMid]; rw [hsDispEq], by dsimp only [sMid]; rw [hsDispEq],
      by dsimp only [sMid]; rw [hsDispEq], by dsimp only [sMid]; rw [hsDispEq],
      by dsimp only [sMid]; rw [hmvCur, hsDispEq],
      fun cur hc => by dsimp only [sMid]; exact hmvOwN cur (by rw [hsDispEq]; exact hc),
      fun snaps hj => hStepD.2.2.2.2 snaps hj,
      fun vsnaps hvj =>
        hTake.2.2.2 vsnaps (hVJM vsnaps (by rw [hsDispEq]; exact hvj))⟩
  cases bBlk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hReg
    cases Result.ok_injective hReg
    exact hFinish sMid.views.installed_blocks
  | true =>
    simp only [↓reduceIte] at hReg
    obtain ⟨vBlk, -, hReg⟩ := bind_eq_ok hReg
    cases Result.ok_injective hReg
    exact hFinish vBlk

private theorem in_module_spec (inp : parse.Input) :
    parse.views.Input.in_module inp = Result.ok inp.views.current.isSome := by
  unfold parse.views.Input.in_module
  cases inp.views.current <;> rfl

/-- **Headline Theorem (Coupled In-View `declaration.Input.declare` for Safe Declarations):**
handles safe `Axiom`, `Definition`, `Theorem`, and `Opaque` declarations BOTH outside and inside
an active module view (`inp.views.current = some cur`), handling identical redeclarations, fresh
queued jobs, in-flight `PendingBatchOK` batches, AND `register_installed` (`owner[n] = cur`) while
preserving `M4InputCoupled inp' T`, `EnvJournaled`, `ViewsJournaled`, and `WorldAgreesC`! -/
theorem m4_declare_safe_in_view_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {decl : declaration.Declaration} {T : M4Target}
    (hSafeDecl :
      (∃ sig, decl = .Axiom sig false) ∨
      (∃ sig val hints, decl = .Definition sig val hints .Safe) ∨
      (∃ sig val, decl = .Theorem sig val) ∨
      (∃ sig val, decl = .Opaque sig val false))
    (hCurSelf : ∀ cur, inp.views.current = some cur →
      parse.views.ModuleViews.includes inp.views cur cur = Result.ok true)
    (hMintEmpty : ∀ c, mapGetU32 inp.views.minted c = Result.ok none)
    (hFreshId : inp.views.current.isSome = true →
      ∀ nm, (∀ d0, env.Environment.get inp.env nm ≠ Result.ok (.Ok d0)) →
        parse.views.Input.declaration_identity inp nm = Result.ok none)
    (hNoBatchOrIdle : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val ∨
      (inp.pending.val = [] ∧ inp.pending_batch = none))
    (hC : M4InputCoupled inp T)
    (h : declaration.Input.declare inp decl = Result.ok (.Ok (), inp')) :
    M4InputCoupled inp' T ∧
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.root = inp.root ∧
    inp'.transaction = inp.transaction ∧
    inp'.views.current = inp.views.current ∧
    inp.generations.val ≤ inp'.generations.val ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) := by
  have hNamesSpec : ∀ names types, declaration.Declaration.names decl = Result.ok (names, types) →
      ∃ nm, names.val = [nm] ∧ types.val = [] ∧
        ((∃ sig, decl = .Axiom sig false ∧ sig.name = nm) ∨
         (∃ sig val hints, decl = .Definition sig val hints .Safe ∧ sig.name = nm) ∨
         (∃ sig val, decl = .Theorem sig val ∧ sig.name = nm) ∨
         (∃ sig val, decl = .Opaque sig val false ∧ sig.name = nm)) := by
    intro names types hn
    rcases hSafeDecl with ⟨sig, rfl⟩ | ⟨sig, val, hints, rfl⟩ | ⟨sig, val, rfl⟩ | ⟨sig, val, rfl⟩ <;>
    · unfold declaration.Declaration.names at hn
      obtain ⟨v, hv, hn⟩ := bind_eq_ok hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
      have hvVal : v.val = [sig.name] := by simpa [alloc.vec.Vec.new] using vec_push_val_eq_m4 hv
      refine ⟨sig.name, hvVal, rfl, ?_⟩
      first
      | exact .inl ⟨sig, rfl, rfl⟩
      | exact .inr (.inl ⟨sig, val, hints, rfl, rfl⟩)
      | exact .inr (.inr (.inl ⟨sig, val, rfl, rfl⟩))
      | exact .inr (.inr (.inr ⟨sig, val, rfl, rfl⟩))
  unfold declaration.Input.declare at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    have htf0 : inp.transaction_failed = false := (transaction_ready_spec inp hrdy).2 rfl
    obtain ⟨⟨names, types⟩, hnm, h⟩ := bind_eq_ok h
    obtain ⟨nm, hNamesVal, hTypesVal, hDeclNm⟩ := hNamesSpec names types hnm
    obtain ⟨iterNm, hiterNm, h⟩ := bind_eq_ok h
    obtain ⟨⟨bEx, _⟩, hbEx, h⟩ := bind_eq_ok h
    have hbExFalseGet : bEx = false →
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket U32) inp.env.decls nm = Result.ok none := by
      intro hbF
      subst hbF
      unfold core.slice.Slice.iter at hiterNm; cases Result.ok_injective hiterNm
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at hbEx
      have hall := any_false
        (pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool)
        (Q := fun x => storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket U32) inp.env.decls x = Result.ok none)
        (p0 := (inp.env : declaration.Input.declare.closure)) slice_pops
        (fun x b0 p' hcall => by
          dsimp only [declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool] at hcall
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
            env.Environment.impl.decls at hcall
          simp only [alloc.sync.Arc.deref, bind_ok] at hcall
          obtain ⟨b1, hb1, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hb0, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          refine ⟨rfl, fun hbf => ?_⟩
          rw [hbf] at hb0; subst hb0
          unfold storage.Map.contains_key at hb1
          obtain ⟨oGet, hoGet, hb1⟩ := bind_eq_ok hb1
          cases oGet with
          | none => exact hoGet
          | some _ => cases Result.ok_injective hb1)
        _ _ _ hbEx rfl
      exact hall nm (by simp [sliceRest, alloc.vec.Vec.deref, hNamesVal])
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      have hErr : ∃ e, p.1 = .Err e := by
        split at hs1
        · obtain ⟨r1, -, hs1⟩ := bind_eq_ok hs1
          cases r1 with | Ok _ => cases Result.ok_injective hs1 | Err e => cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨e, rfl⟩
        · cases Result.ok_injective hs1
      obtain ⟨_, he⟩ := hErr
      have h1 := (Prod.mk.inj (Result.ok_injective h)).1; rw [he] at h1; cases h1
    | inl _ =>
      obtain ⟨rScr, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, c⟩, hand, h⟩ := bind_eq_ok h
      obtain ⟨bOk, hbOk, h⟩ := bind_eq_ok h
      -- Extract `res = .Ok ()` and `declare_inner inp decl = ok (.Ok (), self1)`:
      have hResOk : ∃ self1, res = .Ok () ∧ c = (decide (¬ bEx = true), names, self1, decl) ∧
          declaration.Input.declare_inner inp decl = Result.ok (.Ok (), self1) := by
        have htxResOk : ∀ s, parse.transaction.Input.transaction_result s res = Result.ok (.Ok (), inp') →
            res = .Ok () ∧ inp' = s := by
          intro s htr
          unfold parse.transaction.Input.transaction_result at htr
          obtain ⟨be, hbe, htr⟩ := bind_eq_ok htr
          cases be with
          | true =>
            simp only [↓reduceIte] at htr
            have hresErr : res ≠ .Ok () := by
              intro hEq; rw [hEq] at hbe; unfold core.result.Result.is_err at hbe; cases Result.ok_injective hbe
            exact absurd (Prod.mk.inj (Result.ok_injective htr)).1 hresErr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htr
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective htr); exact ⟨h1, h2.symm⟩
        have hRes : res = .Ok () := by
          cases bOk with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases c with ⟨_, _, s1, _⟩; exact (htxResOk s1 h).1
          | true =>
            unfold core.result.Result.is_ok at hbOk
            cases res with | Ok _ => rfl | Err _ => simp at hbOk
        subst hRes
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
        obtain ⟨⟨_, _, _⟩, hinner, hand⟩ := bind_eq_ok hand
        cases rScr with
        | Err _ =>
          obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
          cases (Prod.mk.inj (Result.ok_injective hand)).1
        | Ok _ =>
          obtain ⟨⟨rCall, c1⟩, hcall, hinner⟩ := bind_eq_ok hinner
          obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
          obtain ⟨hres1, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
          subst hres1
          unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
          change (if decide (¬ bEx = true) = true then _ else _) = Result.ok (core.result.Result.Ok (), c1) at hcall
          split at hcall
          · obtain ⟨⟨_, s1⟩, hdi, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨s1, rfl, rfl, hdi⟩
          · obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
            cases s0 with
            | inl r0 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exfalso
              have hNoInlOk : ∀ (idx : Usize),
                  declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop names inp idx =
                    Result.ok (.inl (.Ok ())) → False := by
                partial_induct declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
                intro loop ih idx hl; dsimp only at hl
                split at hl
                · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                  obtain ⟨r', -, hl⟩ := bind_eq_ok hl
                  cases r' with
                  | Err _ => cases Sum.inl.inj (Result.ok_injective hl)
                  | Ok _ => obtain ⟨_, -, hl⟩ := bind_eq_ok hl; exact ih _ hl
                · cases Result.ok_injective hl
              exact hNoInlOk 0#usize hs0
            | inr _ =>
              obtain ⟨⟨_, s1⟩, hdi, hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨s1, rfl, rfl, hdi⟩
      obtain ⟨self1, rfl, rfl, hdi⟩ := hResOk
      have hbOkT : bOk = true := by unfold core.result.Result.is_ok at hbOk; exact (Result.ok_injective hbOk).symm
      rw [hbOkT] at h; simp only [↓reduceIte] at h
      have hTxOk : ∀ s, parse.transaction.Input.transaction_result s (.Ok ()) = Result.ok (.Ok (), inp') →
          inp' = s := fun s htr => by
        unfold parse.transaction.Input.transaction_result at htr
        obtain ⟨be, hbe, htr⟩ := bind_eq_ok htr
        have hbeF : be = false := by unfold core.result.Result.is_err at hbe; exact (Result.ok_injective hbe).symm
        rw [hbeF] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
        exact (Prod.mk.inj (Result.ok_injective htr)).2.symm
      -- Unfold `declare_inner inp decl = ok (.Ok (), self1)`:
      unfold declaration.Input.declare_inner at hdi
      obtain ⟨rid, hrid, hdi⟩ := bind_eq_ok hdi
      cases rid with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
      | Ok same =>
        cases same with
        | true =>
          simp only [↓reduceIte] at hdi
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdi)
          have hbExT : bEx = true := by
            cases hb : bEx with
            | true => rfl
            | false =>
              exfalso
              have hgetN := hbExFalseGet hb
              unfold declaration.identical.Input.identical_redeclaration at hrid
              rcases hDeclNm with ⟨sig, rfl, rfl⟩ | ⟨sig, val, hints, rfl, rfl⟩ | ⟨sig, val, rfl, rfl⟩ | ⟨sig, val, rfl, rfl⟩ <;>
              · simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at hrid
                rw [hgetN, bind_ok] at hrid
                cases core.result.Result.Ok.inj (Result.ok_injective hrid)
          simp only [hbExT] at h
          have heq := hTxOk inp h; subst heq
          exact ⟨hC, htf0, htf0, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, fun _ hj => hj, fun _ hvj => hvj⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hdi
          have hCellLt : ∀ {k : Nat} {s : alloc.sync.Arc Str},
              arenaCell inp.env.names k = some s → k < arenaLen inp.env.names := by
            obtain ⟨_, _, _, _, _, _, hnt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC
            intro k s hc
            have h1 := (arenaCell_eq_vals hnt.1 k).symm.trans hc
            rw [← arenaVals_length hnt.1]
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1; cases h1
          -- Extract `parse.Input.install inp d val thm fpFlag = Result.ok (.Ok (), self1)` with `d.name = nm` and `hNamed`!
          have hInst : ∃ (d : env.Decl) (val : Option U32) (thm fpFlag : Bool),
              d.name = nm ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
              (d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ val = some v) ∨ d.kind = .Opaque) ∧
              d.name.val < arenaLen inp.env.names ∧
              parse.Input.install inp d val thm fpFlag = Result.ok (.Ok (), self1) := by
            rcases hDeclNm with ⟨sig, rfl, rfl⟩ | ⟨sig, val, hints, rfl, rfl⟩ | ⟨sig, val, rfl, rfl⟩ | ⟨sig, val, rfl, rfl⟩
            · obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
              cases r1 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
              | Ok d0 =>
                obtain ⟨hdn, _, _, hdk, hdu, hdp, _, ⟨_, hnmCell⟩, _, _⟩ := signature_into_decl_ok hr1
                exact ⟨d0, none, false, false, hdn, hdu, hdp, .inl hdk, hCellLt hnmCell, hdi⟩
            · obtain ⟨r1, _, hdi⟩ := bind_eq_ok hdi
              cases r1 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
              | Ok _ =>
                simp only [bind_ok] at hdi
                obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
                | Ok d0 =>
                  obtain ⟨hdn, _, _, hdk, hdu, hdp, _, ⟨_, hnmCell⟩, _, _⟩ := signature_into_decl_ok hr2
                  exact ⟨d0, some val, false, false, hdn, hdu, hdp, .inr (.inl ⟨val, hints, hdk, rfl⟩), hCellLt hnmCell, hdi⟩
            · obtain ⟨r1, _, hdi⟩ := bind_eq_ok hdi
              cases r1 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
              | Ok _ =>
                obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
                | Ok d0 =>
                  dsimp only at hdi; unfold parse.Input.typed_theorem at hdi
                  obtain ⟨hdn, _, _, hdk, hdu, hdp, _, ⟨_, hnmCell⟩, _, _⟩ := signature_into_decl_ok hr2
                  exact ⟨d0, some val, true, true, hdn, hdu, hdp, .inr (.inr hdk), hCellLt hnmCell, hdi⟩
            · obtain ⟨r1, _, hdi⟩ := bind_eq_ok hdi
              cases r1 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
              | Ok _ =>
                obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
                | Ok d0 =>
                  obtain ⟨hdn, _, _, hdk, hdu, hdp, _, ⟨_, hnmCell⟩, _, _⟩ := signature_into_decl_ok hr2
                  exact ⟨d0, some val, false, false, hdn, hdu, hdp, .inr (.inr hdk), hCellLt hnmCell, hdi⟩
          obtain ⟨d0, val0, thm0, fpFlag0, hd0Nm, hd0U, hd0P, hd0K, hd0Lt, hInstall⟩ := hInst
          obtain ⟨rows0, d1, ctx1, lim1, hNone0, _, _, _, _, _, _, hrt1, hvw1, htx1, htf1, hcr1, hgen1, hfpPre1,
            hok1, hlw1, hinst1, hvN1, hvM1, hvL1, hvK1, hId1, hnt1, hEff1, hlive1, hgenLe1, hE1, hkn1, hPmc1,
            hFp1, hPb1, hStores1, hChkInv1, hJobsInv1, hJobsUniq1, hCov1, _, hJ1, hVJ1, hPmcNe1,
            _, _, _, hC1OfMint⟩ :=
            m4_install_safe_in_view_step hArc hMapErr hMapErrOk ⟨hd0U, hd0P⟩ hd0K hd0Lt hNoBatchOrIdle hC htf0 hInstall
          have hC1 : M4InputCoupled self1 T := hC1OfMint (hMintEmpty d0.name)
          cases hbEx0 : bEx with
          | true =>
            simp only [hbEx0, not_true_eq_false, decide_false, ↓reduceIte] at h
            have heq := hTxOk self1 h; subst heq
            exact ⟨hC1, htf0, htf1, hrt1, htx1, congrArg parse.views.ModuleViews.current hvw1,
              hgen1, hvN1, hvM1, hvL1, hJ1, hVJ1⟩
          | false =>
            simp only [hbEx0, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte] at h
            change (do
              let b3 ← parse.views.Input.in_module self1
              if b3 = true then do
                let self2 ← parse.views.Input.register_installed self1 names.deref types.deref
                parse.transaction.Input.transaction_result self2 (core.result.Result.Ok ())
              else parse.transaction.Input.transaction_result self1 (core.result.Result.Ok ())) =
              Result.ok (core.result.Result.Ok (), inp') at h
            rw [in_module_spec, bind_ok] at h
            by_cases hmod : self1.views.current.isSome = true
            · simp only [hmod, ↓reduceIte] at h
              obtain ⟨self2, hreg, h⟩ := bind_eq_ok h
              have heq := hTxOk self2 h; subst heq
              have hPreFp1 : ∃ inp0 : parse.Input,
                  FingerprintsValidFor inp0 self1.fingerprints ∧
                  (∀ (e : U32) nd, verified_arena.Arena.try_get inp0.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd) →
                    verified_arena.Arena.try_get self1.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd)) ∧
                  (∀ (l : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp0.t.u.levels (UScalar.cast .Usize l) = Result.ok u →
                    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index self1.t.u.levels (UScalar.cast .Usize l) = Result.ok u) ∧
                  (∀ q k, env.Environment.name_key inp0.env q = Result.ok k →
                    env.Environment.name_key self1.env q = Result.ok k) ∧
                  (∀ q di, parse.views.Input.declaration_identity inp0 q = Result.ok (some di) →
                    q ≠ nm ∧ parse.views.Input.declaration_identity self1 q = Result.ok (some di)) := by
                obtain ⟨rowsI, _, _, hokI, hlwI, _, hntI, _, _, _, hEI, _, _, _, _, _, _, _, _, _, _⟩ := hC
                have hNoGetNm : ∀ d1, env.Environment.get inp.env nm ≠ Result.ok (.Ok d1) := fun d1 hget => by
                  have hrowsNm : rowsI nm = some d1 := (env_get_rows hEI.table nm d1).mp hget
                  have hmapNm := hEI.table.map nm
                  unfold Leap.EndStatement.lookupDeclInMap at hmapNm
                  rw [hrowsNm] at hmapNm
                  cases Result.ok_injective (hmapNm.symm.trans (hbExFalseGet hbEx0))
                have hIdNmNone : parse.views.Input.declaration_identity inp nm = Result.ok none :=
                  hFreshId (by rw [← hvw1]; exact hmod) nm hNoGetNm
                refine ⟨inp, hfpPre1,
                  fun e nd he => by
                    rw [arena_try_get_eq_append _ hokI.terms.nodesWF, ← arenaCell_eq_append hokI.terms.nodesWF] at he
                    rw [arena_try_get_eq_append _ hok1.terms.nodesWF, ← arenaCell_eq_append hok1.terms.nodesWF,
                      arenaCell_agree hokI.terms.nodesWF hok1.terms.nodesWF hvN1]
                    exact he,
                  fun l u hl => by rw [arena_index_agree hlwI.mem hlw1.mem hvL1]; exact hl,
                  fun q k hk => by
                    unfold env.Environment.name_key at hk ⊢; simp only [lift, bind_ok] at hk ⊢
                    rw [arena_index_agree hntI.2.1 hnt1.2.1 hvK1]; exact hk,
                  fun q di hd =>
                    ⟨(fun heq => by
                        subst heq
                        cases Result.ok_injective (hd.symm.trans hIdNmNone)),
                      hId1 q di hd⟩⟩
              obtain ⟨rows1, ctx1', hrt1', hok1', hlw1', hinst1', hnt1', hEff1', hlive1', hgenLe1',
                hE1', hkn1', hPmc1', hVrc1', hFp1', hPb1', hStores1', hChkInv1', hJobsInv1', hJobsUniq1', hCov1'⟩ := hC1
              obtain ⟨hC2, ht2, hrt2, _, _, hgen2, htx2, htf2, _, _, _, hcur2, _, hJ2, hVJ2⟩ :=
                m4_register_installed_singleton_coupled (T := T)
                  (by simpa [alloc.vec.Vec.deref] using hNamesVal)
                  (by simpa [alloc.vec.Vec.deref] using hTypesVal)
                  (fun cur hc => by rw [hvw1] at hc ⊢; exact hCurSelf cur hc)
                  (fun orig horig => by rw [← hd0Nm]; exact hPmcNe1 orig horig)
                  hPreFp1 (fun c => by rw [hvw1]; exact hMintEmpty c)
                  hrt1' hok1' hlw1' hinst1' hnt1' hEff1' hlive1' hgenLe1' hE1' hkn1' hPmc1' hVrc1'
                  hFp1' hPb1' hStores1' hChkInv1' hJobsInv1' hJobsUniq1' hCov1' hreg
              exact ⟨hC2, htf0, htf2.trans htf1, hrt2.trans hrt1, htx2.trans htx1,
                hcur2.trans (congrArg parse.views.ModuleViews.current hvw1),
                Nat.le_trans hgen1 (by rw [hgen2]),
                by rw [ht2]; exact hvN1, by rw [ht2]; exact hvM1, by rw [ht2]; exact hvL1,
                fun snaps hj => hJ2 snaps (hJ1 snaps hj),
                fun vsnaps hvj => hVJ2 vsnaps (hVJ1 vsnaps hvj)⟩
            · simp only [hmod] at h
              have heq := hTxOk self1 h; subst heq
              exact ⟨hC1, htf0, htf1, hrt1, htx1, congrArg parse.views.ModuleViews.current hvw1,
                hgen1, hvN1, hvM1, hvL1, hJ1, hVJ1⟩

/-- **Coupled In-View `parse.transaction.Input.checkpoint`:**
works BOTH inside and outside an active module view! On an idle input, pushes `[inp.env]` onto
`EnvJournaled` and `[inp.views]` onto `ViewsJournaled`, records `cp.views.{current, closures,
repeated, base}`, `cp.names.val = arenaLen inp.env.names`, `term.Terms.checkpoint inp'.t = ok cp.terms`,
and preserves `M4InputCoupled` and `WorldAgreesC`! -/
theorem m4_checkpoint_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint} {T : M4Target}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp')) :
    M4InputCoupled inp' T ∧
    inp'.root = inp.root ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.transaction = some cp.owner ∧ cp.parent = inp.transaction ∧
    inp'.transaction_failed = false ∧
    inp'.views.current = inp.views.current ∧ cp.views.current = inp.views.current ∧
    cp.views.closures = inp.views.closures.len ∧
    cp.views.repeated = inp.views.repeated.len ∧
    cp.views.base = inp.views.base ∧
    inp'.env.checking_cache = none ∧
    EnvAgrees inp'.env inp.env ∧
    ViewsAgrees inp'.views inp.views ∧
    cp.names.val = arenaLen inp.env.names ∧
    term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env (snaps ++ [inp.env])) ∧
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views (vsnaps ++ [inp.views])) ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      inp.env.checking_cache = none →
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨inp1, hfl, hfr, hbg, htcp, hvb, hpar, htx', hp', hpb', htf', hjb'⟩ :=
    input_checkpoint_frame h
  obtain ⟨ht1, he1, hv1, htx1, htf1, hp1, hpb1, hjb1, hrt1, hctx1, hcr1, hgen1, hC1, _, _, _⟩ :=
    m4_flush_idle_coupled hMapErr hMapErrOk hj hp hpb hC hfl
  have hExtraCp : inp'.root = inp1.root ∧ inp'.context = inp1.context ∧
      inp'.context_reset = inp1.context_reset ∧ inp'.generations = inp1.generations ∧
      inp'.stores = inp1.stores ∧ inp'.checks = inp1.checks ∧ inp'.fingerprints = inp1.fingerprints := by
    have h0 := h
    unfold parse.transaction.Input.checkpoint at h0
    obtain ⟨⟨r0, s1⟩, hfl0, h0⟩ := bind_eq_ok h0
    have hs1 : r0 = .Ok () ∧ s1 = inp1 := Prod.mk.inj (Result.ok_injective (hfl0.symm.trans hfl))
    obtain ⟨rfl, rfl⟩ := hs1
    iterate 2 obtain ⟨_, -, h0⟩ := bind_eq_ok h0
    obtain ⟨r1, -, h0⟩ := bind_eq_ok h0
    cases r1 with
    | Err _ => obtain ⟨_, -, h0⟩ := bind_eq_ok h0; cases (Prod.mk.inj (Result.ok_injective h0)).1
    | Ok _ =>
      obtain ⟨_, -, h0⟩ := bind_eq_ok h0
      obtain ⟨⟨r2, _⟩, -, h0⟩ := bind_eq_ok h0
      cases r2 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h0)).1
      | Ok _ =>
        iterate 6 obtain ⟨_, -, h0⟩ := bind_eq_ok h0
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hrt2, hctx2, hcr2, hgen2, hst2, hchk2, hfp2⟩ := hExtraCp
  obtain ⟨rows, ctx, hrtC, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    _, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
  rw [ht1] at hfr hok hlw hinst hE
  rw [he1] at hbg hnt hE hknOK
  obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, hlLF⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o0 back hg => hArc x o0 back hg) hfr
  have hvNF := arenaVals_eq_of_cells hok.terms.nodesWF hokF.terms.nodesWF hcnF
  have hvMF := arenaVals_eq_of_cells hok.terms.metasWF hokF.terms.metasWF hcmF
  have hvLF := arenaVals_eq_of_cells hlw.mem hlwF.mem hclF
  have hBeginBase : EnvAgrees inp'.env inp.env ∧ cp.names.val = arenaLen inp.env.names ∧
      InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
      inp'.env.checking_cache = none := by
    unfold env.Environment.begin_transaction at hbg
    obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg; cases Result.ok_injective hbg
    obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg; cases Result.ok_injective hbg
    obtain ⟨⟨b2, a⟩, hfrN, hbg⟩ := bind_eq_ok hbg
    obtain ⟨_, hb2, hbg⟩ := bind_eq_ok hbg
    rw [Layered.Terms.massert_ok hb2] at hfrN
    obtain ⟨⟨b3, a1⟩, hfrK, hbg⟩ := bind_eq_ok hbg
    obtain ⟨_, hb3, hbg⟩ := bind_eq_ok hbg
    rw [Layered.Terms.massert_ok hb3] at hfrK
    obtain ⟨⟨m, back⟩, hex, hbg⟩ := bind_eq_ok hbg
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
    obtain ⟨md, hmd, hbg⟩ := bind_eq_ok hbg
    obtain ⟨⟨m2, back1⟩, hex1, hbg⟩ := bind_eq_ok hbg
    obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
    obtain ⟨mn, hmn, hbg⟩ := bind_eq_ok hbg
    obtain ⟨mi, hmi, hbg⟩ := bind_eq_ok hbg
    obtain ⟨i, hi, hbg⟩ := bind_eq_ok hbg
    obtain ⟨hcpn, hev'⟩ := Prod.mk.inj (Result.ok_injective hbg)
    cases hcpn
    obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hnt.1 hfrN
    obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hnt.2.1 hfrK
    have hMapBeginSnap : ∀ {K V : Type} [DecidableEq K] {H E S} {m0 m0' : storage.Map K V},
        storage.Map.begin H E S m0 = Result.ok m0' →
        mapSnap m0' = mapSnap m0 ∧ m0'.flat = m0.flat := by
      intro K V _ H E S m0 m0' hb0
      unfold storage.Map.begin at hb0
      cases hu : m0.undo with
      | none => rw [hu] at hb0; cases Result.ok_injective hb0; exact ⟨rfl, rfl⟩
      | some _ =>
        rw [hu] at hb0; obtain ⟨_, -, hb0⟩ := bind_eq_ok hb0
        cases Result.ok_injective hb0; exact ⟨rfl, rfl⟩
    obtain ⟨hsd, hfd⟩ := hMapBeginSnap hmd
    obtain ⟨hsn, hfn⟩ := hMapBeginSnap hmn
    obtain ⟨hsi, hfi⟩ := hMapBeginSnap hmi
    have hlen : cp.names.val = arenaLen inp.env.names := by
      rw [arena_len_spec hi, ← arenaVals_length hwfA, hvA, arenaVals_length hnt.1]
    have hD : inp'.env.decls = md := by rw [← hev', hback]
    have hM : inp'.env.name_map = mn := by rw [← hev', hback1]
    have hI : inp'.env.name_intern = mi := by rw [← hev']
    have hN : inp'.env.names = a := by rw [← hev']
    have hK : inp'.env.name_keys = a1 := by rw [← hev']
    have hCC' : inp'.env.checking_cache = none := by rw [← hev']
    exact ⟨⟨by rw [hD]; exact hsd, by rw [hD]; exact hfd,
      by rw [hM]; exact hsn, by rw [hM]; exact hfn,
      by rw [hI]; exact hsi, by rw [hI]; exact hfi,
      by rw [hN]; exact hvA, by rw [hK]; exact hvA1⟩,
      hlen, by rw [hN]; exact hwfA, by rw [hK]; exact hwfA1, hCC'⟩
  obtain ⟨hag', hcpn, hwN', hwK', hcc'⟩ := hBeginBase
  obtain ⟨hmkCur, hmkClo, hmkRep, hmkBase, hvCur, hvLoc, hvMint, hvPd, _, _, hvCl, hvBase, hvId,
    hvag1, hvj1⟩ := views_begin_spec hvb
  have hvag' : ViewsAgrees inp'.views inp.views := by rw [hv1] at hvag1; exact hvag1
  have hE' : EnvOK inp'.t inp'.env ctx rows :=
    hE.agree (funext hcnF) hlLF.2.1 hag' (.inl hcc') hwN'
  have hnt' : NameTablesOK inp'.env := NameTablesOK.agree hnt hag' hwN' hwK'
  have hknOK' : KnownOK inp'.env ctx ctx.known := fun o s hm =>
    (resolve_congr (fun k => nameGet_agree hag' k) ctx s).trans (hknOK o s hm)
  have hSpEq : ∀ text, parse.views.Input.spelling inp' text = parse.views.Input.spelling inp1 text := fun text => by
    unfold parse.views.Input.spelling
    have hng := nameGet_agree hag' text
    unfold nameGet at hng
    unfold env.Environment.impl.name_map
    simp only [alloc.sync.Arc.deref, bind_ok] at hng ⊢
    rw [he1, hng]
    congr 1; funext o
    cases o with
    | none => rfl
    | some val =>
      have hvcEq : parse.views.Input.visible_constant inp' val = parse.views.Input.visible_constant inp1 val := by
        unfold parse.views.Input.visible_constant; rw [hvLoc]
      dsimp only
      rw [hvcEq]
      congr 1; funext vis
      split
      · have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) inp'.env.decls val =
            storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) inp.env.decls val := by
          unfold storage.Map.contains_key
          have hdm := lookupDeclInMap_agree hag' val
          unfold Leap.EndStatement.lookupDeclInMap at hdm; rw [hdm]
        simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
        have hvisEq : parse.views.ModuleViews.visible inp'.views val =
            parse.views.ModuleViews.visible inp1.views val := by
          unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes
          rw [hvCur, hvCl]
          cases inp1.views.current with
          | none => rfl
          | some _ => have ho := hvag1.2.1 val; unfold mapGetU32 at ho; rw [ho]
        rw [hck, hvisEq]
      · rfl
  have hVisEq : ∀ n, ViewVisible inp1 n → ViewVisible inp' n := by
    intro n hn
    unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hn ⊢
    have ho := hvag1.2.1 n; unfold mapGetU32 at ho
    rw [hvCur, hvCl, ho]; exact hn
  have hFpa : FingerprintsAgree inp1 inp' := by
    refine ⟨fun k v hv => by
        rw [ht1] at hv
        rw [arena_try_get_eq_append _ hok.terms.nodesWF, ← arenaCell_eq_append hok.terms.nodesWF] at hv
        rw [arena_try_get_eq_append _ hokF.terms.nodesWF, ← arenaCell_eq_append hokF.terms.nodesWF, hcnF]
        exact hv,
      fun k v hv => by
        rw [ht1] at hv
        rw [arena_index_agree hlw.mem hlwF.mem hvLF]; exact hv,
      fun k v hv => by
        rw [he1] at hv
        unfold env.Environment.name_key at hv ⊢
        simp only [lift, bind_ok] at hv ⊢
        rw [arena_index_agree hnt.2.1 hwK' hag'.2.2.2.2.2.2.2]; exact hv,
      fun q d hd => by
        unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key at hd ⊢
        simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
        have hdm := lookupDeclInMap_agree hag' q
        unfold Leap.EndStatement.lookupDeclInMap at hdm
        have hdr := hvag1.2.2.2.2.1 q; unfold mapGetU32Pair at hdr
        have how := hvag1.2.1 q; unfold mapGetU32 at how
        rw [he1] at hd
        rw [hdm, hdr, how, hvBase, hvId]
        exact hd⟩
  have hC' : M4InputCoupled inp' T := by
    refine ⟨rows, ctx, hrt2.trans hrtC, hokF, hlwF, hinstF, hnt',
      ⟨hEff.1, by rw [hgen2]; exact hEff.2.1,
       fun h0 => (hEff.2.2.1 (by rw [← hcr2]; exact h0)).trans hctx2.symm,
       fun h0 => let ⟨hsp, hnw⟩ := hEff.2.2.2 (by rw [← hcr2]; exact h0); ⟨spellingNames_congr hSpEq hsp, hnw⟩⟩,
      by rw [hctx2]; exact hlive, by rw [hctx2, hgen2]; exact hgenLe, hE', hknOK', ?_, ?_,
      by rw [hfp2]; exact hFp.mono hFpa,
      by unfold PendingBatchOK; rw [hpb', hpb1, hp']; exact hp1, ?_, by rw [hchk2]; exact hChkInv,
      (fun job hj0 => by rw [hjb', hjb1] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hjb', hjb1] at hj1; cases hj1), ?_⟩
    · refine ⟨fun h0 => by rw [hvPd]; exact hPmc.1 (hvCur ▸ h0),
        by rw [hvPd]; exact hPmc.2.1, fun orig hmem => ?_⟩
      rw [hvPd] at hmem
      obtain ⟨hp0, hrok, ⟨cur, owner, hcur0, how0, hne, hinc, modIdx, disp, hmod0, hdisp0⟩, hmask⟩ :=
        hPmc.2.2 orig hmem
      rw [ht1, he1] at hrok
      have hrok' : DeclRowOK inp'.t inp'.env orig :=
        DeclRowOK.mono hrok (fun k v hv => by rw [hcnF k]; exact hv) (by have := hlLF.2.1; omega)
          (fun k v hv => by
            have hcn := arenaCell_agree hnt.1 hwN' hag'.2.2.2.2.2.2.1
            rw [congrFun hcn k]; exact hv) hnt.1 hwN'
      refine ⟨hp0, hrok', ⟨cur, owner, hvCur.trans hcur0, (hvag1.2.1 orig.name).trans how0, hne,
        by unfold parse.views.ModuleViews.includes at hinc ⊢; rw [hvCl]; exact hinc,
        modIdx, disp, (hvag1.1 modIdx).trans hmod0, ?_⟩, hmask⟩
      rcases hdisp0 with rfl | ⟨copies, hcp0, hcm0⟩
      · exact .inl rfl
      · exact .inr ⟨copies, (hvag1.2.2.1 disp).trans hcp0, hcm0⟩
    · refine ⟨fun h0 => by
          have ⟨h1, h2, h3, h4⟩ := hVrc.1 (hvCur ▸ h0)
          exact ⟨by rw [hvLoc]; exact h1, fun d => by rw [hvLoc]; exact h2 d,
            by rw [hvMint]; exact h3, fun c => by rw [hvMint]; exact h4 c⟩,
        fun cur hcur => ⟨fun d c hl => ?_, fun c d hm => ?_⟩,
        ⟨by rw [hvLoc]; exact hVrc.2.2.1,
         fun text => by rw [nameGet_agree hag' text, ← he1]; exact hVrc.2.2.2.1 text,
         fun n => by rw [hvag1.2.1 n]; exact hVrc.2.2.2.2.1 n,
         fun cur hc => by rw [hvCl]; exact hVrc.2.2.2.2.2.1 cur (hvCur.symm.trans hc),
         by rw [hvCl]; exact hVrc.2.2.2.2.2.2⟩⟩
      · have hcur0 : inp1.views.current = some cur := hvCur.symm.trans hcur
        rw [hvLoc] at hl
        rcases (hVrc.2.1 cur hcur0).1 d c hl with ⟨hcd, hvis, copies, hcp, hcm⟩ | hm
        · exact .inl ⟨hcd, hVisEq c hvis, copies, (hvag1.2.2.1 d).trans hcp, hcm⟩
        · exact .inr (by rw [hvMint]; exact hm)
      · have hcur0 : inp1.views.current = some cur := hvCur.symm.trans hcur
        rw [hvMint] at hm
        obtain ⟨hl, hst⟩ := (hVrc.2.1 cur hcur0).2 c d hm
        refine ⟨by rw [hvLoc]; exact hl, ?_⟩
        rcases hst with hr | ⟨hne, how0, hco0, copies, hcp, hcm⟩
        · exact .inl hr
        · exact .inr ⟨hne, (hvag1.2.1 c).trans how0, (hvag1.2.2.2.1 c).trans hco0, copies,
            (hvag1.2.2.1 d).trans hcp, hcm⟩
    · intro _ s hs
      rw [hst2] at hs
      rcases hStores htf1 s hs with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      · exact .inl hNone
      · have a7' : EnvOK inp'.t inp'.env ctx' rows := by
          rw [ht1, he1] at a7; exact a7.agree (funext hcnF) hlLF.2.1 hag' (.inl hcc') hwN'
        have hWSt : staticWorld inp'.t inp'.env ctx' ctx'.known = staticWorld inp1.t inp1.env ctx' ctx'.known := by
          rw [ht1, he1]
          exact staticWorld_agree_gen (funext hcnF) (funext hclF) hag' (.inl hcc') hE.table hnt.1 hwN' hnt.2.1 hwK'
        refine .inr ⟨ctx', G, a1, a2, by rw [hgen2]; exact a3, by rw [hctx2]; exact a4,
          (fun job hj0 => by rw [hjb', hjb1] at hj0; cases hj0),
          (fun o s0 hm0 => (resolve_congr (fun k => nameGet_agree hag' k) ctx' s0).trans (by rw [he1] at a6; exact a6 o s0 hm0)),
          a7', StoreInv.env_congr_rows (hWSt ▸ a8) a7 a7', a9⟩
    · rw [htf', htf1] at *
      simp only [↓reduceIte] at hCov ⊢
      intro n d hr hu hp0
      rcases hCov n d hr hu hp0 with hres | ⟨job, hjm, _⟩ | ⟨_, hpb0, _⟩
      · exact .inl hres
      · rw [hjb1] at hjm; cases hjm
      · rw [hpb1] at hpb0; cases hpb0
  exact ⟨hC', hrt2.trans hrt1, hctx2.trans hctx1, hcr2.trans hcr1, hgen2.trans hgen1,
    by rw [hp']; exact hp1, hpb'.trans hpb1, by rw [hjb']; exact hjb1,
    htx', hpar.trans htx1, htf'.trans htf1, hvCur.trans (congrArg parse.views.ModuleViews.current hv1),
    hmkCur.trans (congrArg parse.views.ModuleViews.current hv1),
    hmkClo.trans (congrArg (fun v => v.closures.len) hv1),
    hmkRep.trans (congrArg (fun v => v.repeated.len) hv1),
    hmkBase.trans (congrArg parse.views.ModuleViews.base hv1),
    hcc', hag', hvag', hcpn, htcp, hvNF, hvMF, hvLF,
    fun snaps hje => (env_begin_journaled hArc hje hnt.1 hnt.2.1 hbg).1,
    fun vsnaps hvj => by
      have h0 := hvj1 vsnaps (by rw [hv1]; exact hvj)
      rw [hv1] at h0; exact h0,
    fun {hE₀} {ctx0} _ hWA => by
      have hW : staticWorld inp'.t inp'.env ctx0 ctx0.known = staticWorld inp.t inp.env ctx0 ctx0.known :=
        staticWorld_agree_gen (funext hcnF) (funext hclF) hag' (.inl hcc') hE.table hnt.1 hwN' hnt.2.1 hwK'
      have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
        unfold M4Target.toLogicalWorld M1Target.toLogicalWorld
        rw [funext hcnF, funext hclF]
      rw [hW, hL]; exact hWA⟩

/-- Post-flush half of `parse.transaction.Input.commit_checkpoint`: shared by both idle
(`m4_commit_checkpoint_coupled`) and non-empty (`m4_commit_checkpoint_nonempty_coupled`) commits. -/
private theorem m4_commit_after_flush_coupled (hArc : ArcGetMutLaw)
    {inp inp1 inp2 inp' : parse.Input} {cp : parse.transaction.Checkpoint} {closes : Bool}
    {T₁ : M4Target}
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp'))
    (hfl : parse.Input.flush inp = Result.ok (.Ok (), inp1))
    (hcl : closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true)
    (hclT : closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2)
    (hclF : closes = false → inp2 = inp1)
    (hcmE : env.Environment.commit_transaction inp2.env = Result.ok inp'.env)
    (hcmV : parse.views.ModuleViews.commit inp2.views cp.views = Result.ok inp'.views)
    (ht' : inp'.t = inp2.t) (hp' : inp'.pending = inp2.pending)
    (hpb' : inp'.pending_batch = inp2.pending_batch) (hjb' : inp'.jobs = inp2.jobs)
    (htx' : inp'.transaction = cp.parent) (htf' : inp'.transaction_failed = false)
    (htf1 : inp1.transaction_failed = false) (hp1 : inp1.pending.val = [])
    (hpb1 : inp1.pending_batch = none) (hjb1 : inp1.jobs.val = [])
    (hv1 : inp1.views = inp.views)
    (hC1 : M4InputCoupled inp1 T₁) :
    M4InputCoupled inp' T₁ ∧
    inp'.t = inp1.t ∧ inp'.root = inp1.root ∧ inp'.context = inp1.context ∧
    inp'.generations = inp1.generations ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
    (∀ k, mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
    (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
    (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
    (∀ snaps e0, EnvJournaled inp1.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
    (∀ vsnaps v0, ViewsJournaled inp.views (vsnaps ++ [v0]) → ViewsJournaled inp'.views vsnaps) ∧
    (∀ {hE₁ : EnvWF T₁.base.E},
      ((cp.views.current = none ∧ inp.views.current.isSome = true) → inp1.context_reset = false) →
      WorldAgreesC (staticWorld inp1.t inp1.env inp1.context inp1.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp1 hE₁) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp' hE₁)) := by
  have hStep2 : M4InputCoupled inp2 T₁ ∧
      inp2.t = inp1.t ∧ inp2.root = inp1.root ∧ inp2.context = inp1.context ∧
      inp2.generations = inp1.generations ∧
      inp2.pending.val = [] ∧ inp2.pending_batch = none ∧ inp2.jobs.val = [] ∧
      inp2.transaction_failed = false ∧
      inp2.views.current = inp.views.current ∧
      (∀ k, mapGetInstalled inp2.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
      (closes = true → inp2.views.partial_definitions.val = []) ∧
      (∀ snaps, EnvJournaled inp1.env snaps → EnvJournaled inp2.env snaps) ∧
      (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp2.views vsnaps) ∧
      (∀ {hE₁ : EnvWF T₁.base.E},
        ((cp.views.current = none ∧ inp.views.current.isSome = true) → inp1.context_reset = false) →
        WorldAgreesC (staticWorld inp1.t inp1.env inp1.context inp1.context.known) T₁.base.g T₁.base.K
          (T₁.toLogicalWorld inp1 hE₁) →
        WorldAgreesC (staticWorld inp2.t inp2.env inp2.context inp2.context.known) T₁.base.g T₁.base.K
          (T₁.toLogicalWorld inp2 hE₁)) := by
    cases hcl0 : closes with
    | false =>
      have heq := hclF hcl0
      subst heq
      exact ⟨hC1, rfl, rfl, rfl, rfl, hp1, hpb1, hjb1, htf1,
        congrArg parse.views.ModuleViews.current hv1,
        fun k => by rw [hv1], (fun hc => by cases hc),
        fun _ hje => hje,
        fun _ hvj => by rw [hv1]; exact hvj,
        fun _ hWA => hWA⟩
    | true =>
      have hrest := hclT hcl0
      obtain ⟨hpd2, ht2, hctx2, hrt2, hcur2, _, _, _, hjb2, _, htf2, _, hC2, hJ2, hWA2⟩ :=
        input_restore_partial_definitions_coupled hArc hjb1 hC1 hrest
      have hExtraRest : inp2.generations = inp1.generations ∧ inp2.pending = inp1.pending ∧
          inp2.pending_batch = inp1.pending_batch ∧
          inp2.views = { inp1.views with partial_definitions := inp2.views.partial_definitions } := by
        unfold parse.views.Input.restore_partial_definitions at hrest
        obtain ⟨b0, -, hrest⟩ := bind_eq_ok hrest
        cases b0 with
        | false => cases Result.ok_injective hrest; exact ⟨rfl, rfl, rfl, rfl⟩
        | true =>
          obtain ⟨⟨mv1, ev1⟩, hmv1, hrest⟩ := bind_eq_ok hrest
          have hmv1Eq : mv1 = { inp1.views with partial_definitions := mv1.partial_definitions } := by
            unfold parse.views.ModuleViews.restore_partial_definitions at hmv1
            obtain ⟨⟨_, _⟩, -, hmv1⟩ := bind_eq_ok hmv1
            obtain ⟨_, -, hmv1⟩ := bind_eq_ok hmv1
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hmv1); rfl
          unfold parse.transaction.Input.clear_checking_stores at hrest
          iterate 2 obtain ⟨_, -, hrest⟩ := bind_eq_ok hrest
          cases Result.ok_injective hrest; exact ⟨rfl, rfl, rfl, hmv1Eq⟩
      have hVJ2 : ∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp2.views vsnaps := fun vsnaps hvj => by
        obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hvj
        rw [hExtraRest.2.2.2, hv1]
        have hRel : ViewsSnapRel inp.views { inp.views with partial_definitions := inp2.views.partial_definitions } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, BaseExtends.refl hbwf.1, BaseExtends.refl hbwf.2.1,
           BaseExtends.refl hbwf.2.2.1, BaseExtends.refl hbwf.2.2.2.1, BaseExtends.refl hbwf.2.2.2.2.1⟩
        refine ⟨j0, j1, j2, j3, j4, j5, j6, ?_, hsw, hbwf⟩
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        exact (hpw.2.2 a ha inp.views (List.mem_singleton_self _)).trans hRel
      have hcpNone : cp.views.current = none ∧ inp.views.current.isSome = true := by
        obtain ⟨h1, h2⟩ := hcl.mp hcl0
        cases hcv : cp.views.current with
        | none => exact ⟨rfl, h2⟩
        | some _ => rw [hcv] at h1; cases h1
      exact ⟨hC2, ht2, hrt2, hctx2, hExtraRest.1,
        by rw [hExtraRest.2.1]; exact hp1, hExtraRest.2.2.1.trans hpb1, by rw [hjb2]; exact hjb1,
        htf2.trans htf1, hcur2.trans (congrArg parse.views.ModuleViews.current hv1),
        fun k => by rw [hExtraRest.2.2.2, hv1], fun _ => hpd2,
        hJ2, hVJ2, fun hcrGuard hWA => hWA2 htf1 (hcrGuard hcpNone) hpb1 hWA⟩
  obtain ⟨hC2, ht2, hrt2, hctx2, hgen2, hp2, hpb2, hjb2, htf2, hcur2, hArt2, hpd2, hJ2, hVJ2, hWA2⟩ := hStep2
  have hExtraCm : inp'.root = inp2.root ∧ inp'.context = inp2.context ∧
      inp'.context_reset = inp2.context_reset ∧ inp'.generations = inp2.generations ∧
      inp'.stores = inp2.stores ∧ inp'.checks = inp2.checks ∧ inp'.fingerprints = inp2.fingerprints := by
    have h0 := h
    unfold parse.transaction.Input.commit_checkpoint at h0
    obtain ⟨r0, -, h0⟩ := bind_eq_ok h0
    cases r0 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h0)).1
    | Ok _ =>
      obtain ⟨cm0, hcm0, h0⟩ := bind_eq_ok h0
      obtain ⟨sR, hsR, h0⟩ := bind_eq_ok h0
      cases sR with
      | inr p =>
        have hpErr : ∃ e, p.1 = .Err e := by
          split at hsR
          · obtain ⟨_, -, hsR⟩ := bind_eq_ok hsR
            split at hsR
            · obtain ⟨e, -, hsR⟩ := bind_eq_ok hsR
              cases Sum.inr.inj (Result.ok_injective hsR); exact ⟨e, rfl⟩
            · cases Result.ok_injective hsR
          · cases Result.ok_injective hsR
        obtain ⟨_, he⟩ := hpErr
        have hp1 := (Prod.mk.inj (Result.ok_injective h0)).1
        rw [he] at hp1; cases hp1
      | inl _ =>
        obtain ⟨⟨r1, s1⟩, hfl', h0⟩ := bind_eq_ok h0
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h0)).1
        | Ok _ =>
          have hs1Eq : s1 = inp1 := (Prod.mk.inj (Result.ok_injective (hfl'.symm.trans hfl))).2
          subst hs1Eq
          obtain ⟨s2, hs2, h0⟩ := bind_eq_ok h0
          have hcmEq : cm0 = closes := by
            by_cases hc : core.option.Option.is_none cp.views.current = true
            · simp only [hc, ↓reduceIte, parse.views.Input.in_module, core.option.Option.is_some] at hcm0
              have hv := Result.ok_injective hcm0
              cases hc2 : closes
              · have hF : inp.views.current.isSome = false := by
                  cases h3 : inp.views.current.isSome with
                  | false => rfl
                  | true => exact absurd (hcl.mpr ⟨hc, h3⟩) (by rw [hc2]; decide)
                rw [hF] at hv; exact hv.symm
              · exact hv.symm.trans (hcl.mp hc2).2
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcm0
              have hv := Result.ok_injective hcm0
              cases hc2 : closes
              · exact hv.symm
              · exact absurd (hcl.mp hc2).1 hc
          have hs2Eq : s2 = inp2 := by
            rw [hcmEq] at hs2
            cases hcl0 : closes with
            | false => rw [hcl0] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                       exact (Result.ok_injective hs2).symm.trans (hclF hcl0).symm
            | true => rw [hcl0] at hs2; simp only [↓reduceIte] at hs2
                      exact Result.ok_injective (hs2.symm.trans (hclT hcl0))
          subst hs2Eq
          iterate 5 obtain ⟨_, -, h0⟩ := bind_eq_ok h0
          obtain ⟨s3, hs3, h0⟩ := bind_eq_ok h0
          have h3 : s3.root = s2.root ∧ s3.context = s2.context ∧
              s3.context_reset = s2.context_reset ∧ s3.generations = s2.generations ∧
              s3.stores = s2.stores ∧ s3.checks = s2.checks ∧ s3.fingerprints = s2.fingerprints := by
            split at hs3
            · unfold parse.Input.clear_dependencies at hs3
              iterate 2 obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          dsimp only at h0
          split at h0
          · obtain ⟨_, -, h0⟩ := bind_eq_ok h0
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h0); exact h3
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h0); exact h3
  obtain ⟨hrt3, hctx3, hcr3, hgen3, hst3, hchk3, hfp3⟩ := hExtraCm
  have hCommitEnv : EnvAgrees inp'.env inp2.env ∧ inp'.env.names = inp2.env.names ∧
      inp'.env.name_keys = inp2.env.name_keys ∧ inp'.env.checking_cache = inp2.env.checking_cache := by
    unfold env.Environment.commit_transaction at hcmE
    obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨⟨m, back⟩, hex, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
    obtain ⟨md, hmd, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨⟨m2, back1⟩, hex1, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
    obtain ⟨mn, hmn, hcmE⟩ := bind_eq_ok hcmE
    obtain ⟨mi, hmi, hcmE⟩ := bind_eq_ok hcmE
    have hev := Result.ok_injective hcmE
    have hMapCmSnap : ∀ {K V : Type} [DecidableEq K] {H E S} {m0 m0' : storage.Map K V},
        storage.Map.commit H E S m0 = Result.ok m0' →
        mapSnap m0' = mapSnap m0 ∧ m0'.flat = m0.flat := by
      intro K V _ H E S m0 m0' h0
      unfold storage.Map.commit at h0
      obtain ⟨_, -, h0⟩ := bind_eq_ok h0
      obtain ⟨_, -, h0⟩ := bind_eq_ok h0
      obtain ⟨⟨o1, v1⟩, -, h0⟩ := bind_eq_ok h0
      change (if core.option.Option.is_none o1 = true then _ else _) = _ at h0
      cases ho : core.option.Option.is_none o1 <;> rw [ho] at h0
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0; cases Result.ok_injective h0; exact ⟨rfl, rfl⟩
      · simp only [↓reduceIte] at h0; cases Result.ok_injective h0; exact ⟨rfl, rfl⟩
    obtain ⟨hsd, hfd⟩ := hMapCmSnap hmd
    obtain ⟨hsn, hfn⟩ := hMapCmSnap hmn
    obtain ⟨hsi, hfi⟩ := hMapCmSnap hmi
    have hD : inp'.env.decls = md := by rw [← hev, hback]
    have hM : inp'.env.name_map = mn := by rw [← hev, hback1]
    have hI : inp'.env.name_intern = mi := by rw [← hev]
    have hN : inp'.env.names = inp2.env.names := by rw [← hev]
    have hK : inp'.env.name_keys = inp2.env.name_keys := by rw [← hev]
    have hCC' : inp'.env.checking_cache = inp2.env.checking_cache := by rw [← hev]
    exact ⟨⟨by rw [hD]; exact hsd, by rw [hD]; exact hfd,
      by rw [hM]; exact hsn, by rw [hM]; exact hfn,
      by rw [hI]; exact hsi, by rw [hI]; exact hfi,
      by rw [hN], by rw [hK]⟩, hN, hK, hCC'⟩
  obtain ⟨hag', hN', hK', hCC'⟩ := hCommitEnv
  obtain ⟨hvPd, hvag', hvNone, hvSome, hvPopJ⟩ := views_commit_spec hcmV
  obtain ⟨rows2, ctx2, hrtC2, hok2, hlw2, hinst2, hnt2, hEff2, hlive2, hgenLe2, hE2, hknOK2,
    hPmc2, hVrc2, hFp2, _, hStores2, hChkInv2, hJobsInv2, hJobsUniq2, hCov2⟩ := hC2
  have hE' : EnvOK inp'.t inp'.env ctx2 rows2 := by
    rw [ht']; exact hE2.agree rfl rfl hag' (.inr hCC') (by rw [hN']; exact hnt2.1)
  have hnt' : NameTablesOK inp'.env :=
    NameTablesOK.agree hnt2 hag' (by rw [hN']; exact hnt2.1) (by rw [hK']; exact hnt2.2.1)
  have hknOK' : KnownOK inp'.env ctx2 ctx2.known := fun o s hm =>
    (resolve_congr (fun k => nameGet_agree hag' k) ctx2 s).trans (hknOK2 o s hm)
  have hFpa : FingerprintsAgree inp2 inp' := by
    refine ⟨fun _ _ hx => by rw [ht']; exact hx, fun _ _ hx => by rw [ht']; exact hx,
      fun _ _ hx => by unfold env.Environment.name_key at hx ⊢; rw [hK']; exact hx,
      fun q d hd => by
        unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key at hd ⊢
        simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
        have hdm := lookupDeclInMap_agree hag' q
        unfold Leap.EndStatement.lookupDeclInMap at hdm
        have hdr := hvag'.2.2.2.2.1 q; unfold mapGetU32Pair at hdr
        have how := hvag'.2.1 q; unfold mapGetU32 at how
        rw [hdm, hdr, how, hvag'.2.2.2.2.2.2.2.1, hvag'.2.2.2.2.2.2.2.2]; exact hd⟩
  have hPmcVrc' : PartialMaskCoherent inp' rows2 ∧ ViewRoutingCoherent inp' rows2 := by
    cases hcpv : cp.views.current with
    | none =>
      obtain ⟨hcur', hNoneCase, hSomeCase⟩ := hvNone hcpv
      have hpdEmpty : inp'.views.partial_definitions.val = [] := by
        rw [hvPd]
        cases h2c : inp2.views.current with
        | none => exact hPmc2.1 h2c
        | some _ => exact hpd2 (hcl.mpr ⟨by rw [hcpv]; rfl, by rw [← hcur2, h2c]; rfl⟩)
      have hLocFlat : inp'.views.«local».flat = none := by
        cases h2c : inp2.views.current with
        | none => rw [(hNoneCase h2c).1]; exact hVrc2.2.2.1
        | some _ => exact (hSomeCase (by rw [h2c]; rfl)).2.2.1
      refine ⟨⟨fun _ => hpdEmpty, by rw [hpdEmpty]; exact .nil,
        (fun orig hm => by rw [hpdEmpty] at hm; cases hm)⟩,
        ⟨fun _ => ?_, (fun _ hc => by rw [hcur'] at hc; cases hc),
         ⟨hLocFlat,
          fun text => by rw [nameGet_agree hag' text]; exact hVrc2.2.2.2.1 text,
          fun n => by rw [hvag'.2.1 n]; exact hVrc2.2.2.2.2.1 n,
          (fun _ hc => by rw [hcur'] at hc; cases hc),
          by rw [hvag'.2.2.2.2.2.2.1]; exact hVrc2.2.2.2.2.2.2⟩⟩⟩
      cases h2c : inp2.views.current with
      | none =>
        obtain ⟨hlocE, hmintE⟩ := hNoneCase h2c
        obtain ⟨h1, h2, h3, h4⟩ := hVrc2.1 h2c
        exact ⟨by rw [hlocE]; exact h1, fun d => by rw [hlocE]; exact h2 d,
          by rw [hmintE]; exact h3, fun c => by rw [hmintE]; exact h4 c⟩
      | some _ =>
        obtain ⟨h1, h2, _, h3, h4⟩ := hSomeCase (by rw [h2c]; rfl)
        exact ⟨h1, h2, h3, h4⟩
    | some cur =>
      obtain ⟨hcur', hloc', hmint'⟩ := hvSome (by rw [hcpv]; rfl)
      have hVisEq : ∀ n, ViewVisible inp2 n → ViewVisible inp' n := fun n hn => by
        unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hn ⊢
        have how := hvag'.2.1 n; unfold mapGetU32 at how
        rw [hcur', hvag'.2.2.2.2.2.2.1, how]; exact hn
      refine ⟨⟨fun h0 => by rw [hvPd]; exact hPmc2.1 (hcur' ▸ h0),
        by rw [hvPd]; exact hPmc2.2.1, fun orig hmem => by
          rw [hvPd] at hmem
          obtain ⟨hp0, hrok, ⟨c0, ow, hc0, how0, hne, hinc, modIdx, disp, hmod0, hdisp0⟩, hmask⟩ :=
            hPmc2.2.2 orig hmem
          refine ⟨hp0, by unfold DeclRowOK at hrok ⊢; rw [ht', hN']; exact hrok,
            ⟨c0, ow, hcur'.trans hc0, (hvag'.2.1 orig.name).trans how0, hne,
             by unfold parse.views.ModuleViews.includes at hinc ⊢; rw [hvag'.2.2.2.2.2.2.1]; exact hinc,
             modIdx, disp, (hvag'.1 modIdx).trans hmod0, ?_⟩, hmask⟩
          rcases hdisp0 with rfl | ⟨copies, hcp0, hcm0⟩
          · exact .inl rfl
          · exact .inr ⟨copies, (hvag'.2.2.1 disp).trans hcp0, hcm0⟩⟩,
        ⟨fun h0 => by
          obtain ⟨h1, h2, h3, h4⟩ := hVrc2.1 (hcur' ▸ h0)
          exact ⟨by rw [hloc']; exact h1, fun d => by rw [hloc']; exact h2 d,
            by rw [hmint']; exact h3, fun c => by rw [hmint']; exact h4 c⟩,
        fun c0 hc0 => ⟨fun d c hl => ?_, fun c d hm => ?_⟩,
        ⟨by rw [hloc']; exact hVrc2.2.2.1,
         fun text => by rw [nameGet_agree hag' text]; exact hVrc2.2.2.2.1 text,
         fun n => by rw [hvag'.2.1 n]; exact hVrc2.2.2.2.2.1 n,
         fun c0 hc0 => by rw [hvag'.2.2.2.2.2.2.1]; exact hVrc2.2.2.2.2.2.1 c0 (hcur'.symm.trans hc0),
         by rw [hvag'.2.2.2.2.2.2.1]; exact hVrc2.2.2.2.2.2.2⟩⟩⟩
      · have hc2 : inp2.views.current = some c0 := hcur'.symm.trans hc0
        rw [hloc'] at hl
        rcases (hVrc2.2.1 c0 hc2).1 d c hl with ⟨hcd, hvis, copies, hcp0, hcm0⟩ | hm
        · exact .inl ⟨hcd, hVisEq c hvis, copies, (hvag'.2.2.1 d).trans hcp0, hcm0⟩
        · exact .inr (by rw [hmint']; exact hm)
      · have hc2 : inp2.views.current = some c0 := hcur'.symm.trans hc0
        rw [hmint'] at hm
        obtain ⟨hl, hst⟩ := (hVrc2.2.1 c0 hc2).2 c d hm
        refine ⟨by rw [hloc']; exact hl, ?_⟩
        rcases hst with hr | ⟨hne, how0, hco0, copies, hcp0, hcm0⟩
        · exact .inl hr
        · exact .inr ⟨hne, (hvag'.2.1 c).trans how0, (hvag'.2.2.2.1 c).trans hco0, copies,
            (hvag'.2.2.1 d).trans hcp0, hcm0⟩
  have hEffPair : ∃ ctx', EffectiveCtx inp' ctx' ∧ EnvOK inp'.t inp'.env ctx' rows2 ∧
      KnownOK inp'.env ctx' ctx'.known := by
    cases hcr0 : inp'.context_reset with
    | false =>
      have hc2 : ctx2 = inp2.context := hEff2.2.2.1 (by rw [← hcr3]; exact hcr0)
      refine ⟨ctx2, ?_, hE', hknOK'⟩
      rw [hc2, ← hctx3]
      exact EffectiveCtx.of_eq hcr0 (by rw [hctx3]; exact hlive2) (by rw [hctx3, hgen3]; exact hgenLe2)
    | true =>
      exact exists_effectiveCtx_of_mapsTotal hcr0 hnt' hE' hPmcVrc'.2.2.2
  obtain ⟨ctx', hEff', hE'c, hknOK'c⟩ := hEffPair
  have hC' : M4InputCoupled inp' T₁ := by
    refine ⟨rows2, ctx', hrt3.trans hrtC2, by rw [ht']; exact hok2, by rw [ht']; exact hlw2,
      by rw [ht']; exact hinst2, hnt', hEff',
      by rw [hctx3]; exact hlive2, by rw [hctx3, hgen3]; exact hgenLe2, hE'c, hknOK'c,
      hPmcVrc'.1, hPmcVrc'.2, by rw [hfp3]; exact hFp2.mono hFpa,
      by unfold PendingBatchOK; rw [hpb', hpb2, hp']; exact hp2, ?_,
      by rw [hchk3]; exact hChkInv2,
      (fun job hj0 => by rw [hjb', hjb2] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hjb', hjb2] at hj1; cases hj1), ?_⟩
    · intro _ s hs
      rw [hst3] at hs
      rcases hStores2 htf2 s hs with hNone | ⟨ctx0, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      · exact .inl hNone
      · have a7' : EnvOK inp'.t inp'.env ctx0 rows2 := by
          rw [ht']; exact a7.agree rfl rfl hag' (.inr hCC') (by rw [hN']; exact hnt2.1)
        have hWSt : staticWorld inp'.t inp'.env ctx0 ctx0.known = staticWorld inp2.t inp2.env ctx0 ctx0.known := by
          rw [ht']
          exact staticWorld_agree_gen rfl rfl hag' (.inr hCC') hE2.table hnt2.1
            (by rw [hN']; exact hnt2.1) hnt2.2.1 (by rw [hK']; exact hnt2.2.1)
        refine .inr ⟨ctx0, G, a1, a2, by rw [hgen3]; exact a3, by rw [hctx3]; exact a4,
          (fun job hj0 => by rw [hjb', hjb2] at hj0; cases hj0),
          (fun o s0 hm0 => (resolve_congr (fun k => nameGet_agree hag' k) ctx0 s0).trans (a6 o s0 hm0)),
          a7', StoreInv.env_congr_rows (hWSt ▸ a8) a7 a7', a9⟩
    · simp only [htf', ↓reduceIte]
      simp only [htf2, ↓reduceIte] at hCov2
      intro n d hr hu hp0
      rcases hCov2 n d hr hu hp0 with hres | ⟨job, hjm, _⟩ | ⟨_, hpb0, _⟩
      · exact .inl hres
      · rw [hjb2] at hjm; cases hjm
      · rw [hpb2] at hpb0; cases hpb0
  refine ⟨hC', ht'.trans ht2, hrt3.trans hrt2, hctx3.trans hctx2, hgen3.trans hgen2,
    by rw [hp']; exact hp2, hpb'.trans hpb2, by rw [hjb']; exact hjb2, htx', htf',
    fun k => (hvag'.2.2.2.2.2.1 k).trans (hArt2 k),
    fun hcpN => ⟨(hvNone hcpN).1, by
      rw [hvPd]
      cases h2c : inp2.views.current with
      | none => exact hPmc2.1 h2c
      | some _ => exact hpd2 (hcl.mpr ⟨by rw [hcpN]; rfl, by rw [← hcur2, h2c]; rfl⟩)⟩,
    fun hcpS => (hvSome hcpS).1.trans hcur2,
    fun snaps e0 hje => (env_commit_journaled hArc (hJ2 (snaps ++ [e0]) hje) hcmE).1,
    fun vsnaps v0 hvj => hvPopJ vsnaps v0 (hVJ2 (vsnaps ++ [v0]) hvj),
    fun {hE₁} hcrGuard hWA => ?_⟩
  have hWA2' := hWA2 hcrGuard hWA
  have hW : staticWorld inp'.t inp'.env inp'.context inp'.context.known =
      staticWorld inp2.t inp2.env inp2.context inp2.context.known := by
    rw [ht', hctx3]
    exact staticWorld_agree_gen rfl rfl hag' (.inr hCC') hE2.table hnt2.1
      (by rw [hN']; exact hnt2.1) hnt2.2.1 (by rw [hK']; exact hnt2.2.1)
  have hL : T₁.toLogicalWorld inp' hE₁ = T₁.toLogicalWorld inp2 hE₁ := by
    unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [ht']
  rw [hW, hL]; exact hWA2'

/-- **Coupled In-View `parse.transaction.Input.commit_checkpoint` (Idle Queue):**
handles BOTH nested in-view commits (`closes = false`, keeping `inp'.views.current = inp.views.current`)
AND closing-view commits (`closes = true`, restoring masked partial definitions and clearing
`inp'.views.current = none`, `local`/`minted` empty), PLUS root-view refusal (`inp.root = true ∧
cp.views.current = none ∧ inp.views.current.isSome = true → Err ∧ inp' = inp`)!
Exposes `ViewsAgrees` (in particular preserving `mapGetInstalled inp'.views.artifacts k`),
`ViewsJournaled`, and requires `inp.context_reset = false` for `WorldAgreesC` ONLY when `closes = true`
(so closing `cp.publication` after `cp.module` requires zero `context_reset = false` assumption!). -/
theorem m4_commit_checkpoint_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (r, inp')) :
    (parse.Input.in_root_view inp = Result.ok true → cp.views.current = none →
      inp.views.current.isSome = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (r = .Ok () →
      M4InputCoupled inp' T ∧
      inp'.t = inp.t ∧ inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      (∀ k, mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
      (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
      (∀ snaps e0, EnvJournaled inp.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps v0, ViewsJournaled inp.views (vsnaps ++ [v0]) → ViewsJournaled inp'.views vsnaps) ∧
      (∀ {hE₀ : EnvWF T.base.E},
        inp.transaction_failed = false →
        ((cp.views.current = none ∧ inp.views.current.isSome = true) → inp.context_reset = false) →
        WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp hE₀) →
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE₀))) := by
  constructor
  · intro hrv hcpN hcurS
    unfold parse.transaction.Input.commit_checkpoint at h
    obtain ⟨r0, -, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨e, rfl⟩, rfl⟩
    | Ok _ =>
      obtain ⟨cm, hcm, h⟩ := bind_eq_ok h
      have hcmT : cm = true := by
        simp only [hcpN, core.option.Option.is_none, Option.isNone, ↓reduceIte,
          parse.views.Input.in_module] at hcm
        exact (Result.ok_injective hcm).symm.trans hcurS
      rw [hcmT] at h
      obtain ⟨sRoot, hsRoot, h⟩ := bind_eq_ok h
      simp only [↓reduceIte] at hsRoot
      obtain ⟨b1, hb1, hsRoot⟩ := bind_eq_ok hsRoot
      have hb1T : b1 = true := Result.ok_injective (hb1.symm.trans hrv)
      rw [hb1T] at hsRoot; simp only [↓reduceIte] at hsRoot
      obtain ⟨e, -, hsRoot⟩ := bind_eq_ok hsRoot
      cases Result.ok_injective hsRoot
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨e, rfl⟩, rfl⟩
  · intro hOk; subst hOk
    obtain ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht', hp', hpb', hjb', htx', htf'⟩ :=
      input_commit_frame h
    obtain ⟨ht1, he1, hv1, _, _, hp1, hpb1, hjb1, hrt1, hctx1, hcr1, hgen1, hC1, _, _, hWA1⟩ :=
      m4_flush_idle_coupled hMapErr hMapErrOk hj hp hpb hC hfl
    have htf1 : inp1.transaction_failed = false :=
      (flush_idle hMapErr hMapErrOk hj hp hpb hfl).2.2.2.2.2.2.2
    obtain ⟨hC', htF, hrtF, hctxF, hgenF, hpF, hpbF, hjbF, htxF, htfF, hArtF, hNoneF, hSomeF,
      hJF, hVJF, hWAF⟩ := m4_commit_after_flush_coupled hArc h hfl hcl hclT hclF hcmE hcmV
      ht' hp' hpb' hjb' htx' htf' htf1 hp1 hpb1 hjb1 hv1 hC1
    exact ⟨hC', htF.trans ht1, hrtF.trans hrt1, hctxF.trans hctx1, hgenF.trans hgen1,
      hpF, hpbF, hjbF, htxF, htfF, hArtF, hNoneF, hSomeF,
      fun snaps e0 hje => hJF snaps e0 (by rw [he1]; exact hje), hVJF,
      fun _ hcrGuard hWA => hWAF (fun hcl0 => hcr1.trans (hcrGuard hcl0)) (by rw [hctx1]; exact hWA1 hWA)⟩

/-- **Coupled Non-Empty In-View `parse.transaction.Input.commit_checkpoint`:**
commits a checkpoint whose queued declarations `inp.jobs.val` are **arbitrary non-empty**, flushing
them through `m4_flush_nonempty_coupled` (`T → T₁ := ⟨T₁_base, T.isRoot⟩`), restoring masked
partial definitions if closing a view, and committing both `Environment` and `ModuleViews` journals. -/
theorem m4_commit_checkpoint_nonempty_coupled
    (hPool : ∀ {α F : Type} (inst : core.ops.function.FnOnce F Unit (α × Bool))
      (f : F) (h : parse.checkers.Handle α) (res : α),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {T : M4Target} {T₁_base : M1Target} {hE₀ : EnvWF T.base.E}
    {gOf : synthetic.Context → GenContextC}
    (hNoPb : inp.pending_batch = none)
    (hNoReset : inp.context_reset = false)
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (hAdmit : ∀ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) →
      FlushBatchAdmit inp1 gOf inp.jobs.val T.base T₁_base)
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp')) :
    let T₁ : M4Target := ⟨T₁_base, T.isRoot⟩
    ∃ hE₁ : EnvWF T₁.base.E,
      M4InputCoupled inp' T₁ ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp' hE₁) ∧
      inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      (∀ k, mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
      (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
      (∀ snaps e0, EnvJournaled inp.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps v0, ViewsJournaled inp.views (vsnaps ++ [v0]) → ViewsJournaled inp'.views vsnaps) := by
  dsimp only
  obtain ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht', hp', hpb', hjb', htx', htf'⟩ :=
    input_commit_frame h
  obtain ⟨hE₁, _, htf1, hjb1, hp1, hpb1, hv1, _, hrt1, hctx1, hcr1, hgen1, _, hC1, hWA1, hJ1, _, _, _⟩ :=
    m4_flush_nonempty_coupled hPool hCatch hArc hMapErrOk hNoPb hNoReset hC hWA
      hJobsKindOrName hJobsWorld (hAdmit inp1 hfl) hfl
  obtain ⟨hC', _, hrtF, hctxF, hgenF, hpF, hpbF, hjbF, htxF, htfF, hArtF, hNoneF, hSomeF,
    hJF, hVJF, hWAF⟩ := m4_commit_after_flush_coupled hArc h hfl hcl hclT hclF hcmE hcmV
    ht' hp' hpb' hjb' htx' htf' htf1 hp1 hpb1 hjb1 hv1 hC1
  exact ⟨hE₁, hC', hWAF (fun _ => hcr1) hWA1, hrtF.trans hrt1, hctxF.trans hctx1, hgenF.trans hgen1,
    hpF, hpbF, hjbF, htxF, htfF, hArtF, hNoneF, hSomeF,
    fun snaps e0 hje => hJF snaps e0 (hJ1 (snaps ++ [e0]) hje), hVJF⟩

/-- **Headline Theorem (`parse.artifact.Input.commit_artifact_checkpoint` Frame):**
commits `cp` on `.Ok ()` (closing the module view if `cp.views.current = none`, popping one
environment journal frame, and restoring `inp'.transaction = cp.parent`, `transaction_failed = false`),
or rolls back `cp` on `.Err e`. -/
theorem commit_artifact_checkpoint_frame (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.commit_artifact_checkpoint inp cp = Result.ok (r, inp')) :
    (r = .Ok () →
      ∃ (inp1 inp2 : parse.Input) (closes : Bool),
        parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
        (closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true) ∧
        (closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2) ∧
        (closes = false → inp2 = inp1) ∧
        env.Environment.commit_transaction inp2.env = Result.ok inp'.env ∧
        parse.views.ModuleViews.commit inp2.views cp.views = Result.ok inp'.views ∧
        inp'.t = inp2.t ∧ inp'.pending = inp2.pending ∧ inp'.pending_batch = inp2.pending_batch ∧
        inp'.jobs = inp2.jobs ∧ inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
        (∀ snaps e0, EnvJournaled inp2.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps)) ∧
    (∀ e, r = .Err e →
      ∃ self1 e1 r1,
        parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Err e1, self1) ∧
        parse.transaction.Input.rollback self1 cp = Result.ok (r1, inp')) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at h
  obtain ⟨⟨rc, self1⟩, hcc, h⟩ := bind_eq_ok h
  cases rc with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht, hp, hpb, hjb, htx, htf⟩ :=
      input_commit_frame hcc
    refine ⟨fun _ => ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht, hp, hpb, hjb, htx, htf,
      fun snaps e0 hj => (env_commit_journaled hArc hj hcmE).1⟩, fun _ hc => by cases hc⟩
  | Err e1 =>
    obtain ⟨⟨r1, self2⟩, hrb, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Ok (), hcc, hrb⟩⟩
    | Err e2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Err e2, hcc, hrb⟩⟩

/-- **Coupled `parse.artifact.Input.commit_artifact_checkpoint` Soundness (Idle Queue):**
lifts `commit_artifact_checkpoint_frame` to full `M4InputCoupled`, `WorldAgreesC`, `EnvJournaled`,
`ViewsJournaled`, and `mapGetInstalled` preservation on `.Ok ()`, and exact `commit_checkpoint` +
`rollback` delegation on `.Err e`. -/
theorem commit_artifact_checkpoint_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.commit_artifact_checkpoint inp cp = Result.ok (r, inp')) :
    (r = .Ok () →
      M4InputCoupled inp' T ∧
      inp'.t = inp.t ∧ inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      (∀ k, mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
      (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
      (∀ snaps e0, EnvJournaled inp.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps v0, ViewsJournaled inp.views (vsnaps ++ [v0]) → ViewsJournaled inp'.views vsnaps) ∧
      (∀ {hE₀ : EnvWF T.base.E},
        inp.transaction_failed = false →
        ((cp.views.current = none ∧ inp.views.current.isSome = true) → inp.context_reset = false) →
        WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp hE₀) →
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE₀))) ∧
    (∀ e, r = .Err e →
      ∃ self1 e1 r1,
        parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Err e1, self1) ∧
        parse.transaction.Input.rollback self1 cp = Result.ok (r1, inp')) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at h
  obtain ⟨⟨rc, self1⟩, hcc, h⟩ := bind_eq_ok h
  cases rc with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => (m4_commit_checkpoint_coupled hArc hMapErr hMapErrOk hj hp hpb hC hcc).2 rfl,
      fun _ hc => by cases hc⟩
  | Err e1 =>
    obtain ⟨⟨r1, self2⟩, hrb, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Ok (), hcc, hrb⟩⟩
    | Err e2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Err e2, hcc, hrb⟩⟩

/-- **Coupled Non-Empty In-View `parse.artifact.Input.commit_artifact_checkpoint`:**
flushes an arbitrary non-empty `inp.jobs.val` through `m4_commit_checkpoint_nonempty_coupled`,
advancing `T → T₁ := ⟨T₁_base, T.isRoot⟩` with `EnvWF T₁.base.E`, `M4InputCoupled inp' T₁`,
`WorldAgreesC`, `mapGetInstalled`, `EnvJournaled`, and `ViewsJournaled`. -/
theorem commit_artifact_checkpoint_nonempty_coupled
    (hPool : ∀ {α F : Type} (inst : core.ops.function.FnOnce F Unit (α × Bool))
      (f : F) (h : parse.checkers.Handle α) (res : α),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {T : M4Target} {T₁_base : M1Target} {hE₀ : EnvWF T.base.E}
    {gOf : synthetic.Context → GenContextC}
    (hNoPb : inp.pending_batch = none)
    (hNoReset : inp.context_reset = false)
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (hAdmit : ∀ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) →
      FlushBatchAdmit inp1 gOf inp.jobs.val T.base T₁_base)
    (h : parse.artifact.Input.commit_artifact_checkpoint inp cp = Result.ok (.Ok (), inp')) :
    let T₁ : M4Target := ⟨T₁_base, T.isRoot⟩
    ∃ hE₁ : EnvWF T₁.base.E,
      M4InputCoupled inp' T₁ ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp' hE₁) ∧
      inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      (∀ k, mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
      (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
      (∀ snaps e0, EnvJournaled inp.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps v0, ViewsJournaled inp.views (vsnaps ++ [v0]) → ViewsJournaled inp'.views vsnaps) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at h
  obtain ⟨⟨rc, self1⟩, hcc, h⟩ := bind_eq_ok h
  cases rc with
  | Ok _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact m4_commit_checkpoint_nonempty_coupled hPool hCatch hArc hMapErrOk hNoPb hNoReset hC hWA
      hJobsKindOrName hJobsWorld hAdmit hcc
  | Err e1 =>
    obtain ⟨⟨r1, _⟩, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1

/-! ### 3. Artifact Entry & Registration (`open_module_artifact`, `begin_module_artifact`,
`commit_hashed_artifact`, `import_hashed_artifact`) -/

private theorem enter_module_view_tx_cur {s s' : parse.Input} {module : U32} {nm : Str}
    {imports : Slice U32} {partial_axioms : Slice (U32 × U32)}
    (h : parse.views.Input.enter_module_view s module nm imports partial_axioms = Result.ok (.Ok (), s')) :
    s'.transaction = s.transaction ∧ s'.views.current.isSome = true := by
  unfold parse.views.Input.enter_module_view at h
  cases htx : core.option.Option.is_none s.transaction <;> rw [htx] at h
  swap
  · simp only [↓reduceIte] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hcu : core.option.Option.is_some s.views.current <;> rw [hcu] at h
  swap
  · simp only [↓reduceIte] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  cases s0 with
  | inr p =>
    have hErr : ∃ e, p.1 = .Err e := by
      split at hs0
      · cases Result.ok_injective hs0
      · obtain ⟨b3, -, hs0⟩ := bind_eq_ok hs0
        cases b3 with
        | false => obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0; cases Sum.inr.inj (Result.ok_injective hs0); exact ⟨_, rfl⟩
        | true =>
          obtain ⟨b4, -, hs0⟩ := bind_eq_ok hs0
          cases b4 with
          | false => obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0; cases Sum.inr.inj (Result.ok_injective hs0); exact ⟨_, rfl⟩
          | true => cases Result.ok_injective hs0
    obtain ⟨_, he⟩ := hErr
    have h1 := (Prod.mk.inj (Result.ok_injective h)).1
    rw [he] at h1; cases h1
  | inl _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨b3, -, h⟩ := bind_eq_ok h
    cases b3 with
    | true => obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      obtain ⟨⟨rAdd, mv⟩, _, h⟩ := bind_eq_ok h
      cases rAdd with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨⟨r1, mv1, ev1⟩, hselPart, h⟩ := bind_eq_ok h
        have hmv1Cur : mv1.current = some val := by
          unfold parse.views.ModuleViews.select_partial_axioms at hselPart
          obtain ⟨cur, _, hselPart⟩ := bind_eq_ok hselPart
          obtain ⟨iter, _, hselPart⟩ := bind_eq_ok hselPart
          have hloop : ∀ (it : core.slice.iter.Iter (U32 × U32)) (m0 : parse.views.ModuleViews) (e0 : env.Environment)
              (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)) (m' : parse.views.ModuleViews) (e' : env.Environment),
              parse.views.ModuleViews.select_partial_axioms_loop0 it m0 e0 cur (toStr "an entered module") = Result.ok (rr, m', e') →
              m'.current = m0.current := by
            partial_induct parse.views.ModuleViews.select_partial_axioms_loop0
            intro loop ih it m0 e0 rr m' e' hl
            dsimp only at hl
            obtain ⟨⟨o, it1⟩, -, hl⟩ := bind_eq_ok hl
            cases o with
            | none =>
              obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
              exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
            | some p =>
              obtain ⟨_, -, hl⟩ := bind_eq_ok hl
              obtain ⟨ra, -, hl⟩ := bind_eq_ok hl
              cases ra with
              | Err _ =>
                obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
              | Ok _ =>
                dsimp only at hl
                split at hl
                · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                  obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                  exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                · obtain ⟨bb, -, hl⟩ := bind_eq_ok hl
                  cases bb with
                  | false =>
                    obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                    obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                    exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                  | true =>
                    iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                    obtain ⟨rb, -, hl⟩ := bind_eq_ok hl
                    cases rb with
                    | Err _ =>
                      obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                      obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                      exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                    | Ok _ =>
                      iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                      obtain ⟨rc, -, hl⟩ := bind_eq_ok hl
                      cases rc with
                      | Err _ =>
                        obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                        obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                        exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                      | Ok _ =>
                        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hl
                        split at hl
                        · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          simp only [alloc.sync.Arc.clone] at hl
                          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          simp only [alloc.sync.Arc.new] at hl
                          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          have := ih it1 _ _ rr m' e' hl
                          exact this
                        · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                          exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
          exact hloop iter _ _ r1 mv1 ev1 hselPart
        obtain ⟨⟨selected, c⟩, hand, h⟩ := bind_eq_ok h
        have hmv2Cur : ∃ mv2, c = ((s.t, ev1, mv2) : parse.views.Input.enter_module_view.closure_1) ∧ mv2.current = some val := by
          unfold core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at hand
          obtain ⟨⟨r', b', back⟩, hinner, hand⟩ := bind_eq_ok hand
          cases r1 with
          | Err _ =>
            obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
            exact ⟨mv1, rfl, hmv1Cur⟩
          | Ok _ =>
            obtain ⟨⟨_, _⟩, hcall, hinner⟩ := bind_eq_ok hinner
            unfold parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
            obtain ⟨⟨_, mv2⟩, hselAll, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
            obtain ⟨hmv2Eq, _, _⟩ := select_all_views_frame hselAll
            exact ⟨mv2, rfl, by rw [hmv2Eq]; exact hmv1Cur⟩
        obtain ⟨mv2, rfl, hmv2Cur⟩ := hmv2Cur
        cases selected with
        | Err _ =>
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          simp only [lift, bind_ok] at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨b5, -, h⟩ := bind_eq_ok h
          cases b5 with
          | false =>
            obtain ⟨s1, hcd, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            unfold parse.Input.clear_dependencies at hcd
            iterate 2 obtain ⟨_, -, hcd⟩ := bind_eq_ok hcd
            cases Result.ok_injective hcd
            exact ⟨rfl, by dsimp only; rw [hmv2Cur]; rfl⟩
          | true =>
            obtain ⟨s1, hclr, h⟩ := bind_eq_ok h
            obtain ⟨s2, hcd, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            unfold parse.transaction.Input.clear_checking_stores at hclr
            iterate 2 obtain ⟨_, -, hclr⟩ := bind_eq_ok hclr
            cases Result.ok_injective hclr
            unfold parse.Input.clear_dependencies at hcd
            iterate 2 obtain ⟨_, -, hcd⟩ := bind_eq_ok hcd
            cases Result.ok_injective hcd
            exact ⟨rfl, by dsimp only; rw [hmv2Cur]; rfl⟩

/-- **Headline Theorem (`parse.artifact.Input.open_module_artifact` Framing & Soundness):**
enforces `transaction_ready`, `!in_module`, registered `native_module_name`, and
`!has_unowned_declarations` before touching state (`inp' = inp`), opens nested `publication` and
`module` checkpoints, enters the module view (`enter_module_view_coupled`), and rolls back on
any post-checkpoint failure. -/
theorem open_module_artifact_frame
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.open_module_artifact inp module imports = Result.ok (r, inp')) :
    (inp.transaction_failed = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (inp.views.current.isSome = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      ∃ self1 self2,
        inp.transaction_failed = false ∧
        inp.views.current = none ∧
        cp.toolchain = module.toolchain ∧
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Ok (), inp') ∧
        cp.publication.views.current = none ∧
        cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧
        cp.module.parent = some cp.publication.owner ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.views.current.isSome = true) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ e1, parse.transaction.Input.checkpoint inp = Result.ok (.Err e1, inp')) ∨
      (∃ pub self1 self2 e2 r3,
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok pub, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Err e2, self2) ∧
        parse.transaction.Input.rollback self2 pub = Result.ok (r3, inp')) ∨
      (∃ cp self1 self2 self3 e3 r4,
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Err e3, self3) ∧
        parse.artifact.Input.rollback_module_artifact self3 cp = Result.ok (r4, inp'))) := by
  unfold parse.artifact.Input.open_module_artifact at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  have hrdySpec : (inp.transaction_failed = true → ∃ e, rdy = .Err e) ∧
      (rdy = .Ok () → inp.transaction_failed = false) := by
    unfold parse.transaction.Input.transaction_ready at hrdy
    by_cases htf : inp.transaction_failed = true
    · simp only [htf, ↓reduceIte] at hrdy
      obtain ⟨_, -, hrdy⟩ := bind_eq_ok hrdy
      cases Result.ok_injective hrdy
      exact ⟨fun _ => ⟨_, rfl⟩, fun hc => by cases hc⟩
    · have htfF : inp.transaction_failed = false := by cases hc : inp.transaction_failed <;> simp_all
      simp only [htfF, Bool.false_eq_true, ↓reduceIte] at hrdy
      cases Result.ok_injective hrdy
      exact ⟨(fun hc => by rw [htfF] at hc; cases hc), fun _ => htfF⟩
  cases rdy with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, fun _ => ⟨⟨e, rfl⟩, rfl⟩,
      (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  | Ok _ =>
    have htfF := hrdySpec.2 rfl
    rw [in_module_spec, bind_ok] at h
    by_cases hcur : inp.views.current.isSome = true
    · simp only [hcur, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by rw [htfF] at hc; cases hc), fun _ => ⟨⟨_, rfl⟩, rfl⟩,
        (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
    · have hcurF : inp.views.current.isSome = false := by cases hc : inp.views.current.isSome <;> simp_all
      have hcurNone : inp.views.current = none := by
        cases hc : inp.views.current with
        | none => rfl
        | some _ => simp [hc] at hcurF
      simp only [hcurF, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
          (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
      | false =>
        obtain ⟨b2, -, h⟩ := bind_eq_ok h
        cases b2 with
        | true =>
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
            (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
        | false =>
          obtain ⟨⟨r1, self1⟩, hcp1, h⟩ := bind_eq_ok h
          cases r1 with
          | Err e1 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
              (fun _ hc => by cases hc), fun _ _ => .inr (.inl ⟨e1, hcp1⟩)⟩
          | Ok pub =>
            obtain ⟨⟨r2, self2⟩, hcp2, h⟩ := bind_eq_ok h
            cases r2 with
            | Err e2 =>
              obtain ⟨⟨r3, self3⟩, hrb3, h⟩ := bind_eq_ok h
              cases r3 with
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                  (fun _ hc => by cases hc), fun _ _ => .inr (.inr (.inl ⟨pub, self1, self2, e2, .Ok (), hcp1, hcp2, hrb3⟩))⟩
              | Err e3 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                  (fun _ hc => by cases hc), fun _ _ => .inr (.inr (.inl ⟨pub, self1, self2, e2, .Err e3, hcp1, hcp2, hrb3⟩))⟩
            | Ok modCp =>
              obtain ⟨⟨r3, self3⟩, hemv, h⟩ := bind_eq_ok h
              cases r3 with
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨inpA, hflA, _, _, _, hvb1, hpar1, htx1, _, _, _, _⟩ := input_checkpoint_frame hcp1
                obtain ⟨inpB, hflB, _, _, _, hvb2, hpar2, htx2, _, _, _, _⟩ := input_checkpoint_frame hcp2
                have hflA_cur : inpA.views.current = none := by
                  have hcur_eq := flush_preserves_views_current hflA
                  exact hcur_eq.trans hcurNone
                have hflA_tx : inpA.transaction = inp.transaction := flush_preserves_transaction hflA
                obtain ⟨hmk1, _, _, _, hv1Cur, _, _, _, _, _, _, _, _, _, _⟩ := views_begin_spec hvb1
                have hflB_cur : inpB.views.current = none := by
                  have hcur_eq := flush_preserves_views_current hflB
                  exact hcur_eq.trans (hv1Cur.trans hflA_cur)
                have hflB_tx : inpB.transaction = some pub.owner := (flush_preserves_transaction hflB).trans htx1
                obtain ⟨hmk2, _, _, _, hv2Cur, _, _, _, _, _, _, _, _, _, _⟩ := views_begin_spec hvb2
                have hemvTx : self3.transaction = self2.transaction ∧ self3.views.current.isSome = true :=
                  enter_module_view_tx_cur hemv
                refine ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                  fun cp hcp => ?_, fun _ hc => by cases hc⟩
                cases core.result.Result.Ok.inj hcp
                exact ⟨self1, self2, htfF, hcurNone, rfl, hcp1, hcp2, hemv,
                  hmk1.trans hflA_cur, hmk2.trans hflB_cur,
                  hpar1.trans hflA_tx, hpar2.trans hflB_tx,
                  hemvTx.1.trans htx2, hemvTx.2⟩
              | Err e3 =>
                obtain ⟨⟨r4, self4⟩, hrb4, h⟩ := bind_eq_ok h
                cases r4 with
                | Ok _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                    (fun _ hc => by cases hc),
                    fun _ _ => .inr (.inr (.inr ⟨⟨modCp, pub, module.toolchain⟩, self1, self2, self3, e3, .Ok (), hcp1, hcp2, hemv, hrb4⟩))⟩
                | Err e4 =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                    (fun _ hc => by cases hc),
                    fun _ _ => .inr (.inr (.inr ⟨⟨modCp, pub, module.toolchain⟩, self1, self2, self3, e3, .Err e4, hcp1, hcp2, hemv, hrb4⟩))⟩
where
  flush_preserves_views_current {a b : parse.Input}
      (hfl : parse.Input.flush a = Result.ok (.Ok (), b)) : b.views.current = a.views.current :=
    congrArg parse.views.ModuleViews.current (flush_frame_fields hfl).1
  flush_preserves_transaction {a b : parse.Input}
      (hfl : parse.Input.flush a = Result.ok (.Ok (), b)) : b.transaction = a.transaction :=
    (flush_frame_fields hfl).2

private theorem base_push_len {α : Type} {b b' : storage.Base α} {x : α}
    (hpush : storage.Base.push b x = Result.ok b') :
    b'.len.val = b.len.val + 1 := by
  unfold storage.Base.push at hpush
  cases hf : b.flat <;> rw [hf] at hpush
  · obtain ⟨_, -, hpush⟩ := bind_eq_ok hpush
    obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have ha := UScalar.add_equiv b.len 1#usize
    have h1 : (1#usize).val = 1 := rfl
    rw [hlen1] at ha; simp only [Result.match.ok] at ha; dsimp only; omega
  · obtain ⟨_, -, hpush⟩ := bind_eq_ok hpush
    obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have ha := UScalar.add_equiv b.len 1#usize
    have h1 : (1#usize).val = 1 := rfl
    rw [hlen1] at ha; simp only [Result.match.ok] at ha; dsimp only; omega

private theorem union_closure_loop_preserves_bit (imported : Slice U64) (wIdx : Nat) (mask : U64) :
    ∀ (closure closure' : Slice U64) (i : Usize),
      (∃ w, closure.val[wIdx]? = some w ∧ (w.bv &&& mask.bv) ≠ 0) →
      parse.views.union_closure_loop imported closure i = Result.ok closure' →
      ∃ w', closure'.val[wIdx]? = some w' ∧ (w'.bv &&& mask.bv) ≠ 0 := by
  partial_induct parse.views.union_closure_loop
  intro loop ih closure closure' i hbit h
  dsimp only at h
  by_cases hlt : i < Slice.len imported
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, hwNz⟩ := hbit
    have hsBit : ∃ w1, s.val[wIdx]? = some w1 ∧ (w1.bv &&& mask.bv) ≠ 0 := by
      unfold Slice.update at hs
      split at hs
      · simp at hs
      · rename_i v hv
        cases Result.ok_injective hs
        have hltC : i.val < closure.val.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
        by_cases heq : wIdx = i.val
        · subst heq
          have hi3Eq : i3 = w := by
            unfold Slice.index_usize at hi3
            split at hi3
            · simp at hi3
            · rename_i v0 hv0; cases Result.ok_injective hi3
              exact Option.some.inj (hv0.symm.trans hw)
          subst hi3Eq
          refine ⟨i3 ||| i2, ?_, ?_⟩
          · rw [Slice.from_val, List.getElem?_set_self hltC]
          · intro hzero
            have h1 : ((i3.bv ||| i2.bv) &&& mask.bv) = (i3.bv &&& mask.bv) ||| (i2.bv &&& mask.bv) :=
              BitVec.and_or_distrib_right
            change (i3.bv ||| i2.bv) &&& mask.bv = 0 at hzero
            rw [h1] at hzero
            have h3 := (BitVec.or_eq_zero_iff.mp hzero).1
            exact hwNz h3
        · refine ⟨w, ?_, hwNz⟩
          rw [Slice.from_val, List.getElem?_set_ne (Ne.symm heq)]; exact hw
    exact ih s closure' i5 hsBit h
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hbit

private theorem add_module_loop_preserves_bit (imports : Slice U32) (mv : parse.views.ModuleViews)
    (module : U32) (wIdx : Nat) (mask : U64) :
    ∀ (cl : alloc.vec.Vec U64) (pa : alloc.vec.Vec U32) (i : Usize) (res : _),
      (∃ w, cl.val[wIdx]? = some w ∧ (w.bv &&& mask.bv) ≠ 0) →
      parse.views.ModuleViews.add_module_loop imports mv module cl pa i = Result.ok res →
      ∀ mv' cl' pa', res = Sum.inr (mv', cl', pa') →
        mv' = mv ∧ ∃ w', cl'.val[wIdx]? = some w' ∧ (w'.bv &&& mask.bv) ≠ 0 := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih cl pa i res hbit h mv' cl' pa' hres
  subst hres
  dsimp only at h
  by_cases hlt : i < Slice.len imports
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some _ =>
      obtain ⟨pa1, -, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      obtain ⟨i3, -, h⟩ := bind_eq_ok h
      have hs2Bit := union_closure_loop_preserves_bit _ wIdx mask _ s2 0#usize
        (by exact hbit) hs2
      exact ih _ pa1 i3 _ (by exact hs2Bit) h mv' cl' pa' rfl
  · simp only [hlt, ↓reduceIte] at h
    have hinj := Sum.inr.inj (Result.ok_injective h)
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, rfl, _⟩ := hinj
    exact ⟨rfl, hbit⟩

/-- `ModuleViews.add_module` preserves `ViewsJournaled` (extending the 4 lockstep module bases
and journaling `modules`/`ordinals_by_name`) and sets the new module's own bit in `closures`, so
`includes mv' val val = Result.ok true`. -/
private theorem add_module_views_journaled {mv mv' : parse.views.ModuleViews} {module : U32}
    {nm : Str} {imports : Slice U32} {val : U32}
    (h : parse.views.ModuleViews.add_module mv module nm imports = Result.ok (.Ok val, mv')) :
    (∀ vsnaps, ViewsJournaled mv vsnaps → ViewsJournaled mv' vsnaps) ∧
    (ViewsBaseLenWF mv → parse.views.ModuleViews.includes mv' val val = Result.ok true) := by
  unfold parse.views.ModuleViews.add_module at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | false =>
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    cases b1 with
    | true =>
      iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok ord =>
        have hOrdLen : ord.val = mv.closures.len.val := by
          unfold storage.Base.impl.len at hiLen
          cases Result.ok_injective hiLen
          obtain ⟨r', hr', hP⟩ := spec_exists
            (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec mv.closures.len)
          rw [hr'] at hr0; cases Result.ok_injective hr0
          by_cases hb : mv.closures.len.val ≤ U32.max
          · obtain ⟨x, rfl, hx⟩ := hP.1 hb
            unfold core.result.Result.map_err at hr1
            cases Result.ok_injective hr1; exact hx
          · rw [hP.2 (by omega)] at hr1
            unfold core.result.Result.map_err at hr1
            obtain ⟨_, -, hr1⟩ := bind_eq_ok hr1; cases Result.ok_injective hr1
        simp only [lift, bind_ok] at h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        obtain ⟨cl0, hcl0, h⟩ := bind_eq_ok h
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        obtain ⟨(i5 : U64), hi5, h⟩ := bind_eq_ok h
        obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
        obtain ⟨⟨i8, idxBack⟩, hidx, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        cases s with
        | inl _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | inr t =>
          rcases t with ⟨mv1, cl2, pa1⟩
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨o1, -, h⟩ := bind_eq_ok h
          obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
          obtain ⟨mMod, hmMod, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨mOrd, hmOrd, h⟩ := bind_eq_ok h
          obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
          obtain ⟨b5, hb5, h⟩ := bind_eq_ok h
          obtain ⟨hvalEq, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hordValEq : ord = val := core.result.Result.Ok.inj hvalEq
          subst val
          have hi2Val : i2.val = ord.val / 64 := by
            obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (UScalar.cast .Usize ord) (y := 64#usize) (by decide)
            rw [hi2] at hz; cases Result.ok_injective hz
            have hcast : (UScalar.cast .Usize ord).val = ord.val := by scalar_tac
            have h64 : (64#usize).val = 64 := rfl
            rw [hcast, h64] at hzv
            exact hzv
          have hi7Eq : i7 = i2 := Result.ok_injective (hi7.symm.trans hi2)
          subst i7
          have hi3Val : i3.val = i2.val + 1 := by
            have ha := UScalar.add_equiv i2 1#usize
            have h1 : (1#usize).val = 1 := rfl
            rw [hi3] at ha; simp only [Result.match.ok] at ha; omega
          have hi4Val : i4.val = ord.val % 64 := by
            have hv := UScalar.rem_spec ord (y := 64#u32) (by decide)
            rw [hi4, WP.spec_ok] at hv
            have h64 : (64#u32).val = 64 := rfl
            rw [h64] at hv
            exact hv
          have hi5Val : i5.bv = (1#u64).bv <<< i4.val := by
            change UScalar.shiftLeft 1#u64 i4 = Result.ok i5 at hi5
            unfold UScalar.shiftLeft at hi5
            have hlt64 : i4.val < 64 := by omega
            have hlt : i4.val < UScalarTy.U64.numBits := hlt64
            simp only [hlt, ↓reduceIte] at hi5
            cases Result.ok_injective hi5; rfl
          have hi5Nz : i5.bv ≠ 0 := by
            rw [hi5Val]
            have hlt64 : i4.val < 64 := by omega
            intro hz
            have hbit := congrArg (fun bv => bv.getLsbD i4.val) hz
            simp [hlt64] at hbit
          have hcl1Bit : ∃ w : U64, (idxBack (i8 ||| i5)).val[i2.val]? = some w ∧ (w.bv &&& i5.bv) ≠ 0 := by
            have hlen0 : cl0.val.length = i3.val := by
              have hsp := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i3 rfl
              rw [hcl0, WP.spec_ok] at hsp
              rw [hsp.1, List.length_replicate]
            have hlt0 : i2.val < cl0.val.length := by omega
            have hget0 : (idxBack (i8 ||| i5)).val[i2.val]? = some (i8 ||| i5) := by
              have hset : (idxBack (i8 ||| i5)).val = cl0.val.set i2.val (i8 ||| i5) := by
                rw [alloc.vec.Vec.index_mut_slice_index] at hidx
                unfold alloc.vec.Vec.index_mut_usize at hidx
                obtain ⟨x0, hx0, hidx⟩ := bind_eq_ok hidx
                obtain ⟨_, hbackEq⟩ := Prod.mk.inj (Result.ok_injective hidx)
                rw [← hbackEq]
                exact alloc.vec.Vec.set_val_eq cl0 i2 (i8 ||| i5)
              rw [hset, List.getElem?_set_self hlt0]
            refine ⟨i8 ||| i5, hget0, ?_⟩
            intro hz
            have h1 : ((i8.bv ||| i5.bv) &&& i5.bv) = (i8.bv &&& i5.bv) ||| (i5.bv &&& i5.bv) :=
              BitVec.and_or_distrib_right
            change (i8.bv ||| i5.bv) &&& i5.bv = 0 at hz
            rw [h1, BitVec.and_self] at hz
            exact hi5Nz (BitVec.or_eq_zero_iff.mp hz).2
          obtain ⟨hmv1Eq, hcl2Bit⟩ := add_module_loop_preserves_bit imports mv module i2.val i5
            (idxBack (i8 ||| i5)) _ 0#usize _ hcl1Bit hs mv1 cl2 pa1 rfl
          subst mv1
          let mvOut : parse.views.ModuleViews :=
            { mv with
              modules := mMod, ordinals_by_name := mOrd,
              names := b4, parents := b5, closures := b2, identities := b3 }
          constructor
          · intro vsnaps hvj
            obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hvj
            obtain ⟨j0', fl0⟩ := journaled_insert _ _ _ _ lawfulKey_u32 j0 hmMod
            obtain ⟨j1', fl1⟩ := journaled_insert _ _ _ _ lawfulKey_arcStr j1 hmOrd
            have hExtC := (base_push_extends_and_index hbwf.1 hb2).1
            have hExtI := (base_push_extends_and_index hbwf.2.1 hb3).1
            have hExtN := (base_push_extends_and_index hbwf.2.2.1 hb4).1
            have hExtP := (base_push_extends_and_index hbwf.2.2.2.1 hb5).1
            have hLenC := base_push_len hb2
            have hLenI := base_push_len hb3
            have hLenN := base_push_len hb4
            have hLenP := base_push_len hb5
            have hbwf' : ViewsBaseLenWF mvOut :=
              ⟨hExtC.2.1, hExtI.2.1, hExtN.2.1, hExtP.2.1, hbwf.2.2.2.2.1,
               UScalar.eq_of_val_eq (by rw [hLenI, hLenC, hbwf.2.2.2.2.2.1]),
               UScalar.eq_of_val_eq (by rw [hLenN, hLenC, hbwf.2.2.2.2.2.2.1]),
               UScalar.eq_of_val_eq (by rw [hLenP, hLenC, hbwf.2.2.2.2.2.2.2])⟩
            have hRel : ViewsSnapRel mv mvOut :=
              ⟨fl0, fl1, rfl, rfl, rfl, rfl, rfl, hExtC, hExtI, hExtN, hExtP, BaseExtends.refl hbwf.2.2.2.2.1⟩
            refine ⟨j0', j1', j2, j3, j4, j5, j6, ?_, hsw, hbwf'⟩
            rw [List.pairwise_append] at hpw ⊢
            refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            exact (hpw.2.2 a ha mv (List.mem_singleton_self _)).trans hRel
          · intro hbwf
            have hCastEq : UScalar.cast .Usize ord = mv.closures.len := by
              apply UScalar.eq_of_val_eq
              have h1 : (UScalar.cast .Usize ord).val = ord.val := by scalar_tac
              omega
            have hIdxC := (base_push_extends_and_index hbwf.1 hb2).2
            rw [← hCastEq] at hIdxC
            unfold parse.views.ModuleViews.includes
            simp only [lift, bind_ok]
            rw [hIdxC, bind_ok, hi2, bind_ok]
            obtain ⟨w', hw', hw'Nz⟩ := hcl2Bit
            have hSliceGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U64)
                (alloc.vec.Vec.deref cl2) i2 = Result.ok (some w') := by
              unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              change Result.ok (alloc.vec.Vec.deref cl2).val[i2.val]? = Result.ok (some w')
              simpa [alloc.vec.Vec.deref] using congrArg Result.ok hw'
            rw [hSliceGet, bind_ok]
            unfold core.option.Option.is_some_and
              parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool
              parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once
            dsimp only
            rw [hi4, bind_ok, hi5, bind_ok]
            unfold Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand
            simp only [bind_ok]
            have hne : (w' &&& i5) ≠ 0#u64 := fun heq => hw'Nz (congrArg UScalar.bv heq)
            simp [hne]

/-- `parse.views.Input.enter_module_view` on `.Ok ()` preserves `ViewsJournaled` and empty `minted`,
and establishes reflexivity `includes inp'.views cur cur = Result.ok true` for the entered module. -/
theorem enter_module_view_views_journaled
    {inp inp' : parse.Input} {module : U32} {nm : Str}
    {imports : Slice U32} {partial_axioms : Slice (U32 × U32)}
    (h : parse.views.Input.enter_module_view inp module nm imports partial_axioms = Result.ok (.Ok (), inp')) :
    (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps) ∧
    ((∀ c, mapGetU32 inp.views.minted c = Result.ok none) →
      ∀ c, mapGetU32 inp'.views.minted c = Result.ok none) ∧
    (ViewsBaseLenWF inp.views →
      ∀ cur, inp'.views.current = some cur →
        parse.views.ModuleViews.includes inp'.views cur cur = Result.ok true) := by
  unfold parse.views.Input.enter_module_view at h
  cases htx : core.option.Option.is_none inp.transaction <;> rw [htx] at h
  swap
  · simp only [↓reduceIte] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hcu : core.option.Option.is_some inp.views.current <;> rw [hcu] at h
  swap
  · simp only [↓reduceIte] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  cases s0 with
  | inr p =>
    have hErr : ∃ e, p.1 = .Err e := by
      split at hs0
      · cases Result.ok_injective hs0
      · obtain ⟨b3, -, hs0⟩ := bind_eq_ok hs0
        cases b3 with
        | false => obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0; cases Sum.inr.inj (Result.ok_injective hs0); exact ⟨_, rfl⟩
        | true =>
          obtain ⟨b4, -, hs0⟩ := bind_eq_ok hs0
          cases b4 with
          | false => obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0; cases Sum.inr.inj (Result.ok_injective hs0); exact ⟨_, rfl⟩
          | true => cases Result.ok_injective hs0
    obtain ⟨_, he⟩ := hErr
    have h1 := (Prod.mk.inj (Result.ok_injective h)).1
    rw [he] at h1; cases h1
  | inl _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨b3, -, h⟩ := bind_eq_ok h
    cases b3 with
    | true => obtain ⟨_, -, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      obtain ⟨⟨rAdd, mv⟩, hadd, h⟩ := bind_eq_ok h
      cases rAdd with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        obtain ⟨hAddVJ, hAddInc⟩ := add_module_views_journaled hadd
        have hAddMint : mv.minted = inp.views.minted := (add_module_views_frame hadd).2.2.1
        obtain ⟨⟨r1, mv1, ev1⟩, hselPart, h⟩ := bind_eq_ok h
        have hmv1Eq : mv1 = { mv with current := some val, partial_definitions := mv1.partial_definitions } := by
          unfold parse.views.ModuleViews.select_partial_axioms at hselPart
          obtain ⟨cur, _, hselPart⟩ := bind_eq_ok hselPart
          obtain ⟨iter, _, hselPart⟩ := bind_eq_ok hselPart
          have hloop : ∀ (it : core.slice.iter.Iter (U32 × U32)) (m0 : parse.views.ModuleViews) (e0 : env.Environment)
              (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)) (m' : parse.views.ModuleViews) (e' : env.Environment),
              parse.views.ModuleViews.select_partial_axioms_loop0 it m0 e0 cur (toStr "an entered module") = Result.ok (rr, m', e') →
              m' = { m0 with partial_definitions := m'.partial_definitions } := by
            partial_induct parse.views.ModuleViews.select_partial_axioms_loop0
            intro loop ih it m0 e0 rr m' e' hl
            dsimp only at hl
            obtain ⟨⟨o, it1⟩, -, hl⟩ := bind_eq_ok hl
            cases o with
            | none =>
              obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
              cases (Prod.mk.inj h2).1; rfl
            | some p =>
              obtain ⟨_, -, hl⟩ := bind_eq_ok hl
              obtain ⟨ra, -, hl⟩ := bind_eq_ok hl
              cases ra with
              | Err _ =>
                obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl); cases (Prod.mk.inj h2).1; rfl
              | Ok _ =>
                dsimp only at hl; split at hl
                · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                  obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl); cases (Prod.mk.inj h2).1; rfl
                · obtain ⟨bb, -, hl⟩ := bind_eq_ok hl
                  cases bb with
                  | false =>
                    obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                    obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl); cases (Prod.mk.inj h2).1; rfl
                  | true =>
                    iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                    obtain ⟨rb, -, hl⟩ := bind_eq_ok hl
                    cases rb with
                    | Err _ =>
                      obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                      obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl); cases (Prod.mk.inj h2).1; rfl
                    | Ok _ =>
                      iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                      obtain ⟨rc, -, hl⟩ := bind_eq_ok hl
                      cases rc with
                      | Err _ =>
                        obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                        obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl); cases (Prod.mk.inj h2).1; rfl
                      | Ok _ =>
                        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hl
                        split at hl
                        · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          simp only [alloc.sync.Arc.clone] at hl
                          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          simp only [alloc.sync.Arc.new] at hl
                          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          have hrec := ih it1 _ _ rr m' e' hl
                          simpa using hrec
                        · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                          obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl); cases (Prod.mk.inj h2).1; rfl
          exact hloop iter _ _ r1 mv1 ev1 hselPart
        obtain ⟨⟨selected, c⟩, hand, h⟩ := bind_eq_ok h
        have hmv2Eq : ∃ mv2, c = ((inp.t, ev1, mv2) : parse.views.Input.enter_module_view.closure_1) ∧
            mv2 = { mv1 with «local» := mv2.«local», generation := mv2.generation } := by
          unfold core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at hand
          obtain ⟨⟨r', b', back⟩, hinner, hand⟩ := bind_eq_ok hand
          cases r1 with
          | Err _ =>
            obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
            exact ⟨mv1, rfl, rfl⟩
          | Ok _ =>
            obtain ⟨⟨_, _⟩, hcall, hinner⟩ := bind_eq_ok hinner
            unfold parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
            obtain ⟨⟨_, mv2⟩, hselAll, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
            exact ⟨mv2, rfl, (select_all_views_frame hselAll).1⟩
        obtain ⟨mv2, rfl, hmv2Eq⟩ := hmv2Eq
        cases selected with
        | Err _ =>
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          simp only [lift, bind_ok] at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨vDir, -, h⟩ := bind_eq_ok h
          obtain ⟨b5, -, h⟩ := bind_eq_ok h
          have hViewsFinal : inp'.views = { mv2 with direct_imports := vDir } := by
            cases b5 with
            | false =>
              obtain ⟨s1, hcd, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              unfold parse.Input.clear_dependencies at hcd
              iterate 2 obtain ⟨_, -, hcd⟩ := bind_eq_ok hcd
              cases Result.ok_injective hcd; rfl
            | true =>
              obtain ⟨s1, hclr, h⟩ := bind_eq_ok h
              obtain ⟨s2, hcd, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              unfold parse.transaction.Input.clear_checking_stores at hclr
              iterate 2 obtain ⟨_, -, hclr⟩ := bind_eq_ok hclr
              cases Result.ok_injective hclr
              unfold parse.Input.clear_dependencies at hcd
              iterate 2 obtain ⟨_, -, hcd⟩ := bind_eq_ok hcd
              cases Result.ok_injective hcd; rfl
          let mvOut : parse.views.ModuleViews :=
            { mv with
              current := some val, partial_definitions := mv1.partial_definitions,
              «local» := mv2.«local», generation := mv2.generation, direct_imports := vDir }
          have hViewsStruct : inp'.views = mvOut := by
            rw [hViewsFinal, hmv2Eq, hmv1Eq]
          refine ⟨fun vsnaps hvj => ?_, fun hmint c => by rw [hViewsStruct]; dsimp only [mvOut]; rw [hAddMint]; exact hmint c,
            fun hbwf cur hcur => ?_⟩
          · obtain ⟨j0, j1, j2, j3, j4, j5, j6, hpw, hsw, hbwf⟩ := hAddVJ vsnaps hvj
            rw [hViewsStruct]
            have hRel : ViewsSnapRel mv mvOut :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, BaseExtends.refl hbwf.1, BaseExtends.refl hbwf.2.1,
               BaseExtends.refl hbwf.2.2.1, BaseExtends.refl hbwf.2.2.2.1, BaseExtends.refl hbwf.2.2.2.2.1⟩
            refine ⟨j0, j1, j2, j3, j4, j5, j6, ?_, hsw, hbwf⟩
            rw [List.pairwise_append] at hpw ⊢
            refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            exact (hpw.2.2 a ha mv (List.mem_singleton_self _)).trans hRel
          · rw [hViewsStruct] at hcur ⊢
            cases Option.some.inj hcur
            exact hAddInc hbwf

/-- **Coupled `parse.artifact.Input.open_module_artifact` Soundness:**
on `.Ok cp` from an idle `M4InputCoupled inp T` state, composes `m4_checkpoint_coupled` (twice:
`publication` then `module`), `enter_module_view_coupled`, and `enter_module_view_views_journaled`
to prove:
- `M4InputCoupled inp' T` with active view `inp'.views.current.isSome = true`,
- exact `SelectWinner` routing on every routed entry of `inp'.views.local`,
- two journal frames pushed on BOTH `EnvJournaled` and `ViewsJournaled`,
- reflexivity `includes inp'.views cur cur = Result.ok true` and empty `minted` preservation, and
- `WorldAgreesC` preserved (when unpoisoned, non-reset, `checking_cache = none`). -/
theorem open_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {T : M4Target}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.open_module_artifact inp module imports = Result.ok (r, inp')) :
    (inp.transaction_failed = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (inp.views.current.isSome = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      ∃ self1 self2,
        M4InputCoupled inp' T ∧
        inp'.root = inp.root ∧ inp'.context = inp.context ∧
        inp'.generations = inp.generations ∧
        inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.transaction_failed = false ∧
        inp'.views.current.isSome = true ∧
        (module.partial_axioms.val = [] → inp'.context_reset = inp.context_reset) ∧
        cp.toolchain = module.toolchain ∧
        cp.publication.views.current = none ∧ cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧ cp.module.parent = some cp.publication.owner ∧
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Ok (), inp') ∧
        (∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
          c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
        (∀ c, mapGetU32 inp'.views.minted c = Result.ok none) ∧
        (ViewsBaseLenWF inp.views → ∀ cur, inp'.views.current = some cur →
          parse.views.ModuleViews.includes inp'.views cur cur = Result.ok true) ∧
        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env ((snaps ++ [inp.env]) ++ [self1.env])) ∧
        (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views ((vsnaps ++ [inp.views]) ++ [self1.views])) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.env.checking_cache = none → inp.context_reset = false →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp' hE₀))) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ e1, parse.transaction.Input.checkpoint inp = Result.ok (.Err e1, inp')) ∨
      (∃ pub self1 self2 e2 r3,
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok pub, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Err e2, self2) ∧
        parse.transaction.Input.rollback self2 pub = Result.ok (r3, inp')) ∨
      (∃ cp self1 self2 self3 e3 r4,
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Err e3, self3) ∧
        parse.artifact.Input.rollback_module_artifact self3 cp = Result.ok (r4, inp'))) := by
  obtain ⟨hFail, hCur, hOk, hErr⟩ := open_module_artifact_frame h
  refine ⟨hFail, hCur, fun cp hcp => ?_, hErr⟩
  obtain ⟨self1, self2, htfF, hcurN, htc, hcp1, hcp2, hemv, hpv, hmv, hpp, hmp, htx', hcur'⟩ := hOk cp hcp
  obtain ⟨hC1, hrt1, hctx1, hcr1, hgen1, hp1, hpb1, hjb1, _, _, _, hcur1, _, _, _, _, hcc1, _, _, _, _, _, _, _,
    hJ1, hVJ1, hWA1⟩ := m4_checkpoint_coupled hArc hMapErr hMapErrOk hj hp hpb hC hcp1
  obtain ⟨hC2, hrt2, hctx2, hcr2, hgen2, hp2, hpb2, hjb2, _, _, htf2, hcur2, _, _, _, _, _, _, _, _, _, _, _, _,
    hJ2, hVJ2, hWA2⟩ := m4_checkpoint_coupled hArc hMapErr hMapErrOk hjb1 hp1 hpb1 hC1 hcp2
  obtain ⟨_, hctx3, hgen3, hrt3, _, htf3, hpb3, hjb3, _, _, hNoPa3, _, hemvOk, hC3, hJ3, hWA3⟩ :=
    enter_module_view_coupled hArc hC2 hemv
  obtain ⟨_, _, _, hWin⟩ := hemvOk rfl
  obtain ⟨hEmvVJ, hEmvMint, hEmvInc⟩ := enter_module_view_views_journaled hemv
  have hPend3 : inp'.pending.val = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPb3, _, _, _, _, _⟩ := hC3
    unfold PendingBatchOK at hPb3
    rw [hpb3.trans hpb2] at hPb3; exact hPb3
  have hMint2 : ∀ c, mapGetU32 self2.views.minted c = Result.ok none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hVrc2, _, _, _, _, _, _, _⟩ := hC2
    exact (hVrc2.1 (hcur2.trans (hcur1.trans hcurN))).2.2.2
  have hBwf2 : ViewsBaseLenWF inp.views → ViewsBaseLenWF self2.views := fun hbwf => by
    have hCpBwf : ∀ {a b : parse.Input} {c : parse.transaction.Checkpoint},
        parse.transaction.Input.checkpoint a = Result.ok (.Ok c, b) →
        ViewsBaseLenWF a.views → ViewsBaseLenWF b.views := by
      intro a b c hcp hwf
      obtain ⟨s, hfl, _, _, _, hvb, _, _, _, _, _, _⟩ := input_checkpoint_frame hcp
      have hvFl := (flush_frame_fields hfl).1
      unfold parse.views.ModuleViews.begin at hvb
      iterate 9 obtain ⟨_, -, hvb⟩ := bind_eq_ok hvb
      have hvbEq := (Prod.mk.inj (Result.ok_injective hvb)).2
      rw [← hvbEq]; exact hvFl ▸ hwf
    exact hCpBwf hcp2 (hCpBwf hcp1 hbwf)
  refine ⟨self1, self2, hC3, hrt3.trans (hrt2.trans hrt1), hctx3.trans (hctx2.trans hctx1),
    hgen3.trans (hgen2.trans hgen1), hPend3, hpb3.trans hpb2, by rw [hjb3]; exact hjb2,
    htx', htf3.trans htf2, hcur', fun hpa => (hNoPa3 hpa).2.2.2.1.trans (hcr2.trans hcr1),
    htc, hpv, hmv, hpp, hmp, hcp1, hcp2, hemv, hWin, hEmvMint hMint2,
    fun hbwf => hEmvInc (hBwf2 hbwf),
    fun snaps hje => hJ3 _ (hJ2 _ (hJ1 snaps hje)),
    fun vsnaps hvj => hEmvVJ _ (hVJ2 _ (hVJ1 vsnaps hvj)),
    fun hcc0 hcr0 hWA0 => ?_⟩
  have h1 := hWA1 (ctx := inp.context) hcc0 hWA0
  have h2 := hWA2 (ctx := self1.context) hcc1 (by rw [hctx1]; exact h1)
  exact hWA3 htf2 (hcr2.trans (hcr1.trans hcr0)) hpb2 (by rw [hctx2]; exact h2)

/-- **Headline Theorem (`parse.artifact.Input.begin_module_artifact` Soundness):**
enforces `ensure_publishes` FIRST (refusing root inputs `inp.root = true` with `inp' = inp` before
resolving imports or mutating any state), resolves imports on non-root inputs, and delegates to
`open_module_artifact_frame`. -/
theorem begin_module_artifact_frame
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.begin_module_artifact inp module = Result.ok (r, inp')) :
    (inp.root = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      inp.root = false ∧
      ∃ imports,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, inp') ∧
        inp.transaction_failed = false ∧
        inp.views.current = none ∧
        cp.toolchain = module.toolchain ∧
        cp.publication.views.current = none ∧
        cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧
        cp.module.parent = some cp.publication.owner ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.views.current.isSome = true) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      ∃ imports,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e, inp')) := by
  unfold parse.artifact.Input.begin_module_artifact at h
  by_cases hrt : inp.root = true
  · obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := ensure_publishes_root_err hrt hr0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  · have hrtF : inp.root = false := by cases hc : inp.root <;> simp_all
    rw [ensure_publishes_nonroot_ok hrtF, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by rw [hrtF] at hc; cases hc), (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
    | Ok imports =>
      obtain ⟨_, _, hOk, _⟩ := open_module_artifact_frame h
      refine ⟨(fun hc => by rw [hrtF] at hc; cases hc), fun cp hcp => ?_, fun e he => ?_⟩
      · subst hcp
        obtain ⟨_, _, htfF, hcurN, htc, _, _, _, hpv, hmv, hpp, hmp, htx, hcur'⟩ := hOk cp rfl
        exact ⟨hrtF, imports, hr1, h, htfF, hcurN, htc, hpv, hmv, hpp, hmp, htx, hcur'⟩
      · subst he
        exact .inr ⟨imports, hr1, h⟩

/-- **Coupled `parse.artifact.Input.begin_module_artifact` Soundness:**
combines root refusal (`inp.root = true → Err ∧ inp' = inp`) with `open_module_artifact_coupled`. -/
theorem begin_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {module : parse.artifact.Module} {T : M4Target}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.begin_module_artifact inp module = Result.ok (r, inp')) :
    (inp.root = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      inp.root = false ∧
      ∃ imports self1 self2,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        M4InputCoupled inp' T ∧
        inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.transaction_failed = false ∧
        inp'.views.current.isSome = true ∧
        (module.partial_axioms.val = [] → inp'.context_reset = inp.context_reset) ∧
        cp.toolchain = module.toolchain ∧
        cp.publication.views.current = none ∧ cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        (∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
          c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
        (∀ c, mapGetU32 inp'.views.minted c = Result.ok none) ∧
        (ViewsBaseLenWF inp.views → ∀ cur, inp'.views.current = some cur →
          parse.views.ModuleViews.includes inp'.views cur cur = Result.ok true) ∧
        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env ((snaps ++ [inp.env]) ++ [self1.env])) ∧
        (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views ((vsnaps ++ [inp.views]) ++ [self1.views])) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.env.checking_cache = none → inp.context_reset = false →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp' hE₀))) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      ∃ imports,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e, inp')) := by
  obtain ⟨hRoot, hOk, hErr⟩ := begin_module_artifact_frame h
  refine ⟨hRoot, fun cp hcp => ?_, hErr⟩
  obtain ⟨hrtF, imports, hres, hopen, _, _, _, _, _, _, _, _, _⟩ := hOk cp hcp
  obtain ⟨self1, self2, hC', _, _, _, hp', hpb', hjb', htx', htf', hcur', hcr', htc, hpv, hmv, hpp, _,
    hcp1, hcp2, _, hWin, hMint, hInc, hJ, hVJ, hWA⟩ :=
    (open_module_artifact_coupled hArc hMapErr hMapErrOk hj hp hpb hC hopen).2.2.1 cp rfl
  exact ⟨hrtF, imports, self1, self2, hres, hC', hp', hpb', hjb', htx', htf', hcur', hcr',
    htc, hpv, hmv, hpp, hcp1, hcp2, hWin, hMint, hInc, hJ, hVJ, hWA⟩

private theorem u8_list_zip_eq : ∀ (a b : List U8), a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = Result.ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.zip_cons_cons, List.allM]
    have hxy : liftFun2 core.cmp.impls.PartialEqU8.eq x y = Result.ok (decide (x = y)) := by
      by_cases h : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, h]
    rw [hxy]
    change (Std.bind (Result.ok (decide (x = y))) _) = _
    rw [bind_ok]
    by_cases h : x = y
    · subst h
      simp only [decide_true]
      exact (u8_list_zip_eq xs ys (by simpa using hl)).trans (by simp)
    · simp [h, Pure.pure]

private theorem u8_array_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = Result.ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.val.length = b.val.length := a.property.trans b.property.symm
  simp only [hlen, ↓reduceIte]
  have compare :
      (fun p : U8 × U8 => match p with
        | (x, y) => do
          let different ← core.cmp.PartialEqU8.ne x y
          Result.ok (decide (different ≠ true))) =
      (fun (x, y) => core.cmp.PartialEqU8.eq x y) := by
    funext p
    rcases p with ⟨x, y⟩
    by_cases same : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, same]
  rw [compare, u8_list_zip_eq _ _ hlen]
  by_cases same : a.val = b.val
  · simp only [Std.Array.ext _ _ same, decide_true]
  · have different : a ≠ b := fun eq => same (congrArg Std.Array.val eq)
    simp only [same, different, decide_false]

private theorem u8_array_ne {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = Result.ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [u8_array_eq]
  by_cases same : a = b <;> simp [same]

private theorem owns_checkpoint_spec (inp : parse.Input) (cp : parse.transaction.Checkpoint)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.owns_checkpoint inp cp = Result.ok r) :
    (inp.transaction ≠ some cp.owner → ∃ e, r = .Err e) ∧
    (r = .Ok () → inp.transaction = some cp.owner) := by
  unfold parse.transaction.Input.owns_checkpoint at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hbEq : b = decide (inp.transaction = some cp.owner) := by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
    cases htx : inp.transaction with
    | none =>
      simp only [htx] at hb; cases Result.ok_injective hb; rfl
    | some u =>
      simp only [htx] at hb
      by_cases hu : u = cp.owner <;>
        simp only [core.cmp.impls.PartialEqU64.eq, liftFun2, hu, decide_true, decide_false] at hb <;>
        (cases Result.ok_injective hb; simp [hu])
  cases b with
  | true =>
    cases Result.ok_injective h
    have hEq : inp.transaction = some cp.owner := of_decide_eq_true hbEq.symm
    exact ⟨fun hne => (hne hEq).elim, fun _ => hEq⟩
  | false =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ => ⟨_, rfl⟩, fun hc => by cases hc⟩

/-- **Headline Theorem (`parse.artifact.Input.commit_hashed_artifact` Framing):**
pins every step on both `.Ok` and `.Err`:
1. If `inp.transaction ≠ some cp.module.owner`, refuses immediately with `inp' = inp`.
2. On `.Ok sec`: `inp.transaction = some cp.module.owner`, `module.toolchain = cp.toolchain`,
   `commit_artifact_checkpoint` succeeded on `cp.module`, `parse.artifact.encode` produced
   `(sec, rows, addresses)`, `storage.Map.insert` registered the exact `Installed` record at
   `module.index`, and `commit_artifact_checkpoint` on `cp.publication` preserved it so
   **`mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed)` directly on `inp'`**.
3. On `.Err e`: every intermediate state is pinned to its exact preceding operation. -/
theorem commit_hashed_artifact_frame (hArc : ArcGetMutLaw)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher = Result.ok (r, inp')) :
    (inp.transaction ≠ some cp.module.owner → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ sec, r = .Ok sec →
      ∃ imports blocks v self1 rows addresses nameArc m,
        inp.transaction = some cp.module.owner ∧
        module.toolchain = cp.toolchain ∧
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        let installed : parse.artifact.Installed := {
          «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
          provenance := prov, direct := imports.direct,
          rows := parse.artifact.InstalledRows.Owned rows addresses }
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self1.views.artifacts module.index installed = Result.ok m ∧
        mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self1 with views := { self1.views with artifacts := m } } cp.publication = Result.ok (.Ok (), inp') ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        (cp.publication.views.current = none → inp'.views.current = none)) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ r1, parse.artifact.Input.rollback_module_artifact inp cp = Result.ok (r1, inp')) ∨
      (∃ imports blocks v self1 e2 r2,
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Err e2, self1) ∧
        parse.transaction.Input.rollback self1 cp.publication = Result.ok (r2, inp')) ∨
      (∃ imports blocks v self1 e3 r2,
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher = Result.ok (.Err e3) ∧
        parse.transaction.Input.rollback self1 cp.publication = Result.ok (r2, inp')) ∨
      (∃ imports blocks v self1 sec rows addresses nameArc m e4,
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self1.views.artifacts module.index
          ({ «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
             provenance := prov, direct := imports.direct,
             rows := parse.artifact.InstalledRows.Owned rows addresses } : parse.artifact.Installed) = Result.ok m ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self1 with views := { self1.views with artifacts := m } } cp.publication = Result.ok (.Err e4, inp'))) := by
  unfold parse.artifact.Input.commit_hashed_artifact at h
  obtain ⟨ro, hro, h⟩ := bind_eq_ok h
  obtain ⟨hNotOwn, hOwnOk⟩ := owns_checkpoint_spec inp cp.module hro
  cases ro with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  | Ok _ =>
    have hOwn := hOwnOk rfl
    rw [u8_array_ne, bind_ok] at h
    by_cases htcNe : module.toolchain ≠ cp.toolchain
    · rw [decide_eq_true htcNe] at h; simp only [↓reduceIte] at h
      obtain ⟨⟨r1, self1⟩, hrb1, h⟩ := bind_eq_ok h
      cases r1 with
      | Ok _ =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
          fun _ _ => .inr (.inl ⟨.Ok (), hrb1⟩)⟩
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
          fun _ _ => .inr (.inl ⟨.Err e1, hrb1⟩)⟩
    · have htcEq : module.toolchain = cp.toolchain := Classical.not_not.mp htcNe
      rw [decide_eq_false htcNe] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err e1 =>
        obtain ⟨⟨r2, self1⟩, hrb2, h⟩ := bind_eq_ok h
        cases r2 with
        | Ok _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
            fun _ _ => .inr (.inl ⟨.Ok (), hrb2⟩)⟩
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
            fun _ _ => .inr (.inl ⟨.Err e2, hrb2⟩)⟩
      | Ok imports =>
        obtain ⟨⟨blocks, v⟩, htake, h⟩ := bind_eq_ok h
        obtain ⟨⟨r2, self1⟩, hcmMod, h⟩ := bind_eq_ok h
        cases r2 with
        | Err e2 =>
          obtain ⟨⟨r3, self2⟩, hrb3, h⟩ := bind_eq_ok h
          cases r3 with
          | Ok _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
              fun _ _ => .inr (.inr (.inl ⟨imports, blocks, v, self1, e2, .Ok (), hr1, htake, hcmMod, hrb3⟩))⟩
          | Err e3 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
              fun _ _ => .inr (.inr (.inl ⟨imports, blocks, v, self1, e2, .Err e3, hr1, htake, hcmMod, hrb3⟩))⟩
        | Ok _ =>
          obtain ⟨r3, henc, h⟩ := bind_eq_ok h
          cases r3 with
          | Err e3 =>
            obtain ⟨⟨r4, self2⟩, hrb4, h⟩ := bind_eq_ok h
            cases r4 with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr (.inl ⟨imports, blocks, v, self1, e3, .Ok (), hr1, htake, hcmMod, henc, hrb4⟩)))⟩
            | Err e4 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr (.inl ⟨imports, blocks, v, self1, e3, .Err e4, hr1, htake, hcmMod, henc, hrb4⟩)))⟩
          | Ok encoded =>
            rcases encoded with ⟨sec, rows, addresses⟩
            obtain ⟨nameArc, hnameArc, h⟩ := bind_eq_ok h
            simp only [lift, alloc.sync.Arc.new, bind_ok] at h
            obtain ⟨m, hins, h⟩ := bind_eq_ok h
            obtain ⟨⟨r4, self2⟩, hcmPub, h⟩ := bind_eq_ok h
            cases r4 with
            | Err e4 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr (.inr ⟨imports, blocks, v, self1, sec, rows, addresses,
                  nameArc, m, e4, hr1, htake, hcmMod, henc, hnameArc, hins, hcmPub⟩)))⟩
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨inpP1, inpP2, closesP, hflP, _, hclTP, hclFP, _, hcmV, _, _, _, _, htx', htf', _⟩ :=
                (commit_artifact_checkpoint_frame hArc hcmPub).1 rfl
              have hLookupM := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
                core.clone.CloneU32 lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hins module.index
              have hArtP1 : inpP1.views = { self1.views with artifacts := m } := (flush_frame_fields hflP).1
              have hArtP2 : inpP2.views.artifacts = m := by
                cases hcl0 : closesP with
                | false => rw [hclFP hcl0, hArtP1]
                | true =>
                  have hrest := hclTP hcl0
                  unfold parse.views.Input.restore_partial_definitions at hrest
                  obtain ⟨b0, -, hrest⟩ := bind_eq_ok hrest
                  cases b0 with
                  | false => cases Result.ok_injective hrest; rw [hArtP1]
                  | true =>
                    obtain ⟨⟨mv1, ev1⟩, hmv1, hrest⟩ := bind_eq_ok hrest
                    have hmv1Art : mv1.artifacts = inpP1.views.artifacts := by
                      unfold parse.views.ModuleViews.restore_partial_definitions at hmv1
                      iterate 2 obtain ⟨_, -, hmv1⟩ := bind_eq_ok hmv1
                      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hmv1); rfl
                    unfold parse.transaction.Input.clear_checking_stores at hrest
                    iterate 2 obtain ⟨_, -, hrest⟩ := bind_eq_ok hrest
                    cases Result.ok_injective hrest; rw [hmv1Art, hArtP1]
              have hLookupOut : mapGetInstalled self2.views.artifacts module.index =
                  Result.ok (some (parse.artifact.Installed.mk nameArc sec.hash module.toolchain prov
                    imports.direct (parse.artifact.InstalledRows.Owned rows addresses))) := by
                have hvag := (views_commit_spec hcmV).2.1.2.2.2.2.2.1 module.index
                rw [hvag, hArtP2]
                simpa [mapGetInstalled] using hLookupM
              refine ⟨fun hne => (hne hOwn).elim, fun s hs => ?_, fun _ hc => by cases hc⟩
              cases core.result.Result.Ok.inj hs
              exact ⟨imports, blocks, v, self1, rows, addresses, nameArc, m, hOwn, htcEq, hr1, htake,
                hcmMod, henc, hnameArc, hins, hLookupOut, hcmPub, htx', htf',
                fun hcur => ((views_commit_spec hcmV).2.2.1 hcur).1⟩

/-- **Coupled `parse.artifact.Input.commit_hashed_artifact` Soundness (Idle Queue):**
composes `commit_hashed_artifact_frame`, `views_take_installed_blocks_coupled`,
`commit_artifact_checkpoint_coupled`, and `views_insert_artifact_coupled` to prove full
`M4InputCoupled`, `WorldAgreesC` (with NO `self1.context_reset = false` assumption, since
committing `cp.module` clears `self1.views.current = none`), two-frame `EnvJournaled` and
`ViewsJournaled` pops, and **`mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed)`
directly on `inp'`**! -/
theorem commit_hashed_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {T : M4Target}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher = Result.ok (r, inp')) :
    (inp.transaction ≠ some cp.module.owner → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ sec, r = .Ok sec →
      ∃ imports blocks self1 rows addresses nameArc,
        M4InputCoupled inp' T ∧
        inp.transaction = some cp.module.owner ∧
        module.toolchain = cp.toolchain ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        (cp.publication.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        let installed : parse.artifact.Installed := {
          «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
          provenance := prov, direct := imports.direct,
          rows := parse.artifact.InstalledRows.Owned rows addresses }
        mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
        (∀ snaps ePub eMod, EnvJournaled inp.env ((snaps ++ [ePub]) ++ [eMod]) → EnvJournaled inp'.env snaps) ∧
        (∀ vsnaps vPub vMod, ViewsJournaled inp.views ((vsnaps ++ [vPub]) ++ [vMod]) → ViewsJournaled inp'.views vsnaps) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.transaction_failed = false → inp.context_reset = false →
          cp.module.views.current = none →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp' hE₀))) := by
  obtain ⟨hNotOwn, hOk, _⟩ := commit_hashed_artifact_frame hArc inst h
  refine ⟨hNotOwn, fun sec hsec => ?_⟩
  obtain ⟨imports, blocks, v, self1, rows, addresses, nameArc, m, hOwn, htcEq, _, _,
    hcmMod, henc, _, hins, hLookupOut, hcmPub, htx', htf', _⟩ := hOk sec hsec
  obtain ⟨hCTake, hWATake, hJTake, hVJTake⟩ := views_take_installed_blocks_coupled (v := v) hC
  obtain ⟨hC1, _, _, _, _, hp1, hpb1, hjb1, _, htf1, _, hCur1, _, hJ1, hVJ1, hWA1⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { inp with views := { inp.views with installed_blocks := v } })
      hArc hMapErr hMapErrOk hj hp hpb hCTake hcmMod).1 rfl
  obtain ⟨_, _, hCIns, hWAIns, hJIns, hVJIns⟩ := views_insert_artifact_coupled hins hC1
  obtain ⟨hC2, _, _, _, _, _, _, _, _, _, _, hCur2, _, hJ2, hVJ2, hWA2⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { self1 with views := { self1.views with artifacts := m } })
      hArc hMapErr hMapErrOk hjb1 hp1 hpb1 hCIns hcmPub).1 rfl
  exact ⟨imports, blocks, self1, rows, addresses, nameArc, hC2, hOwn, htcEq, htx', htf', hCur2,
    henc, hLookupOut,
    fun snaps ePub eMod hje => hJ2 snaps ePub (hJIns _ (hJ1 (snaps ++ [ePub]) eMod (hJTake _ hje))),
    fun vsnaps vPub vMod hvj => hVJ2 vsnaps vPub (hVJIns _ (hVJ1 (vsnaps ++ [vPub]) vMod (hVJTake _ hvj))),
    fun htf0 hcr0 hModCurNone hWA0 =>
      hWA2 htf1 (fun ⟨_, hSome⟩ => by
        have hNone1 : self1.views.current = none := (hCur1 hModCurNone).1
        dsimp only at hSome; rw [hNone1] at hSome; cases hSome)
        (hWAIns (hWA1 htf0 (fun _ => hcr0) (hWATake hWA0)))⟩

/-- **Coupled Non-Empty In-View `parse.artifact.Input.commit_hashed_artifact` Soundness:**
commits a module checkpoint with an **arbitrary non-empty queued batch `inp.jobs.val`** directly
through `commit_artifact_checkpoint_nonempty_coupled` (advancing `T → T₁ := ⟨T₁_base, T.isRoot⟩`),
`encode`, `views.artifacts` insertion, and `cp.publication` commit! -/
theorem commit_hashed_artifact_nonempty_coupled
    (hPool : ∀ {α F : Type} (inst : core.ops.function.FnOnce F Unit (α × Bool))
      (f : F) (h : parse.checkers.Handle α) (res : α),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {T : M4Target} {T₁_base : M1Target} {hE₀ : EnvWF T.base.E}
    {gOf : synthetic.Context → GenContextC}
    {sec : parse.artifact.Section}
    (hNoPb : inp.pending_batch = none)
    (hNoReset : inp.context_reset = false)
    (hModCurNone : cp.module.views.current = none)
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (hAdmit : ∀ v inp1,
      parse.Input.flush { inp with views := { inp.views with installed_blocks := v } } = Result.ok (.Ok (), inp1) →
      FlushBatchAdmit inp1 gOf inp.jobs.val T.base T₁_base)
    (h : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher = Result.ok (.Ok sec, inp')) :
    let T₁ : M4Target := ⟨T₁_base, T.isRoot⟩
    ∃ (hE₁ : EnvWF T₁.base.E) (imports : parse.artifact.ResolvedImports)
      (blocks : alloc.vec.Vec (alloc.vec.Vec U32)) (self1 : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec ((Array U8 32#usize) × U32))
      (nameArc : alloc.sync.Arc Str),
      M4InputCoupled inp' T₁ ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp' hE₁) ∧
      inp'.transaction = cp.publication.parent ∧
      inp'.transaction_failed = false ∧
      (cp.publication.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
        Result.ok (.Ok (sec, rows, addresses)) ∧
      let installed : parse.artifact.Installed := {
        «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
        provenance := prov, direct := imports.direct,
        rows := parse.artifact.InstalledRows.Owned rows addresses }
      mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
      (∀ snaps ePub eMod, EnvJournaled inp.env ((snaps ++ [ePub]) ++ [eMod]) → EnvJournaled inp'.env snaps) ∧
      (∀ vsnaps vPub vMod, ViewsJournaled inp.views ((vsnaps ++ [vPub]) ++ [vMod]) → ViewsJournaled inp'.views vsnaps) := by
  dsimp only
  obtain ⟨imports, blocks, v, self1, rows, addresses, nameArc, m, _, _, _, _,
    hcmMod, henc, _, hins, hLookupOut, hcmPub, htx', htf', _⟩ :=
    (commit_hashed_artifact_frame hArc inst h).2.1 sec rfl
  obtain ⟨hCTake, hWATake, hJTake, hVJTake⟩ := views_take_installed_blocks_coupled (v := v) hC
  obtain ⟨hE₁, hC1, hWA1, _, _, _, hp1, hpb1, hjb1, _, htf1, _, hCur1, _, hJ1, hVJ1⟩ :=
    commit_artifact_checkpoint_nonempty_coupled
      (inp := { inp with views := { inp.views with installed_blocks := v } })
      hPool hCatch hArc hMapErrOk hNoPb hNoReset hCTake (hWATake hWA)
      hJobsKindOrName hJobsWorld (hAdmit v) hcmMod
  obtain ⟨_, _, hCIns, hWAIns, hJIns, hVJIns⟩ := views_insert_artifact_coupled hins hC1
  obtain ⟨hC2, _, _, _, _, _, _, _, _, _, _, hCur2, _, hJ2, hVJ2, hWA2⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { self1 with views := { self1.views with artifacts := m } })
      hArc hMapErr (fun r t t' hm => (hMapErrOk r t t' hm).1) hjb1 hp1 hpb1 hCIns hcmPub).1 rfl
  have hWA2' := hWA2 htf1 (fun ⟨_, hSome⟩ => by
    have hNone1 : self1.views.current = none := (hCur1 hModCurNone).1
    dsimp only at hSome; rw [hNone1] at hSome; cases hSome) (hWAIns hWA1)
  exact ⟨hE₁, imports, blocks, self1, rows, addresses, nameArc, hC2, hWA2', htx', htf', hCur2,
    henc, hLookupOut,
    fun snaps ePub eMod hje => hJ2 snaps ePub (hJIns _ (hJ1 (snaps ++ [ePub]) eMod (hJTake _ hje))),
    fun vsnaps vPub vMod hvj => hVJ2 vsnaps vPub (hVJIns _ (hVJ1 (vsnaps ++ [vPub]) vMod (hVJTake _ hvj)))⟩

/-- **End-to-End Non-Empty In-View Chain (`begin_module_artifact → declare → flush → commit_hashed_artifact`):**
composes all four real Rust entry points in sequence inside a live module view (`inp1.views.current.isSome = true`)
with a non-empty queued declaration (`inp2.jobs.val`) flushed via `m4_flush_nonempty_coupled`:
1. `begin_module_artifact inp0 module = ok (.Ok cp, inp1)` opens nested checkpoints and enters the view,
2. `declaration.Input.declare inp1 decl = ok (.Ok (), inp2)` installs and registers a safe declaration
   in the active view,
3. `parse.Input.flush inp2 = ok (.Ok (), inp3)` checks the non-empty batch in-view and advances
   `T → T₁ := ⟨T₁_base, T.isRoot⟩` with `EnvWF T₁.base.E`,
4. `commit_hashed_artifact inst inp3 cp module prov hasher = ok (.Ok sec, inp4)` closes the view,
   encodes the module section, registers `installed` in `inp4.views.artifacts` at `module.index`,
   pops both `EnvJournaled` and `ViewsJournaled` frames, and delivers `M4InputCoupled inp4 T₁` and
   `WorldAgreesC` on `inp4`! -/
theorem m4_nonempty_in_view_declare_flush_commit_chain
    (hPool : ∀ {α F : Type} (inst : core.ops.function.FnOnce F Unit (α × Bool))
      (f : F) (h : parse.checkers.Handle α) (res : α),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp0 inp1 inp2 inp3 inp4 : parse.Input}
    {module : parse.artifact.Module} {cp : parse.artifact.ModuleCheckpoint}
    {decl : declaration.Declaration} {prov : parse.artifact.manifest.Provenance}
    {hasher : H} {sec : parse.artifact.Section}
    {T : M4Target} {T₁_base : M1Target} {hE₀ : EnvWF T.base.E}
    {gOf : synthetic.Context → GenContextC}
    {snaps : List env.Environment} {vsnaps : List parse.views.ModuleViews}
    (hj0 : inp0.jobs.val = []) (hp0 : inp0.pending.val = []) (hpb0 : inp0.pending_batch = none)
    (hC0 : M4InputCoupled inp0 T)
    (hJ0 : EnvJournaled inp0.env snaps)
    (hVJ0 : ViewsJournaled inp0.views vsnaps)
    (hBegin : parse.artifact.Input.begin_module_artifact inp0 module = Result.ok (.Ok cp, inp1))
    (hSafeDecl :
      (∃ sig, decl = .Axiom sig false) ∨
      (∃ sig val hints, decl = .Definition sig val hints .Safe) ∨
      (∃ sig val, decl = .Theorem sig val) ∨
      (∃ sig val, decl = .Opaque sig val false))
    (hFreshId1 : ∀ nm, (∀ d0, env.Environment.get inp1.env nm ≠ Result.ok (.Ok d0)) →
      parse.views.Input.declaration_identity inp1 nm = Result.ok none)
    (hDecl : declaration.Input.declare inp1 decl = Result.ok (.Ok (), inp2))
    (hNoPb2 : inp2.pending_batch = none) (hNoReset2 : inp2.context_reset = false)
    (hWA2 : WorldAgreesC (staticWorld inp2.t inp2.env inp2.context inp2.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp2 hE₀))
    (hJobsKindOrName : ∀ job ∈ inp2.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp2.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsWorld : ∀ job ∈ inp2.jobs.val,
      (∀ n, (staticWorld inp2.t inp2.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp2.t inp2.env job.context job.context.known).ReservedSafe
            (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp2.t inp2.env job.context job.context.known).ReservedSafe
            (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp2.t inp2.env job.context job.context.known) (gOf job.context))
    (hAdmit : FlushBatchAdmit inp3 gOf inp2.jobs.val T.base T₁_base)
    (hFlush : parse.Input.flush inp2 = Result.ok (.Ok (), inp3))
    (hCommit : parse.artifact.Input.commit_hashed_artifact inst inp3 cp module prov hasher =
      Result.ok (.Ok sec, inp4)) :
    let T₁ : M4Target := ⟨T₁_base, T.isRoot⟩
    ∃ (hE₁ : EnvWF T₁.base.E) (imports : parse.artifact.ResolvedImports)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec ((Array U8 32#usize) × U32))
      (nameArc : alloc.sync.Arc Str),
      inp1.views.current.isSome = true ∧
      inp2.views.current = inp1.views.current ∧
      inp3.views.current = inp1.views.current ∧
      M4InputCoupled inp4 T₁ ∧
      WorldAgreesC (staticWorld inp4.t inp4.env inp4.context inp4.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp4 hE₁) ∧
      inp4.views.current = none ∧
      inp4.views.partial_definitions.val = [] ∧
      inp4.transaction = inp0.transaction ∧
      inp4.transaction_failed = false ∧
      EnvJournaled inp4.env snaps ∧
      ViewsJournaled inp4.views vsnaps ∧
      let installed : parse.artifact.Installed := {
        «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
        provenance := prov, direct := imports.direct,
        rows := parse.artifact.InstalledRows.Owned rows addresses }
      mapGetInstalled inp4.views.artifacts module.index = Result.ok (some installed) := by
  dsimp only
  have hMapErrOk1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' hm => (hMapErrOk r t t' hm).1
  obtain ⟨_, _, selfA, selfB, _, hC1, hp1, hpb1, hjb1, _, _, hcur1, _, _, hpv, hmv, hpp, _, _, _,
    hMint1, hInc1, hJ1, hVJ1, _⟩ :=
    (begin_module_artifact_coupled hArc hMapErr hMapErrOk1 hj0 hp0 hpb0 hC0 hBegin).2.1 cp rfl
  obtain ⟨hC2, _, _, _, _, hcur2, _, _, _, _, hJ2, hVJ2⟩ :=
    m4_declare_safe_in_view_coupled hArc hMapErr hMapErrOk1 hSafeDecl (hInc1 hVJ0.2.2.2.2.2.2.2.2.2)
      hMint1 (fun _ => hFreshId1) (.inr (.inr ⟨hp1, hpb1⟩)) hC1 hDecl
  obtain ⟨hE₁, _, htf3, hjb3, hp3, hpb3, hvw3, _, _, _, hcr3, _, _, hC3, hWA3, hJ3, hVJ3, _, _⟩ :=
    m4_flush_nonempty_coupled hPool hCatch hArc hMapErrOk hNoPb2 hNoReset2 hC2 hWA2
      hJobsKindOrName hJobsWorld hAdmit hFlush
  obtain ⟨imports, _, _, rows, addresses, nameArc, hC4, _, _, htx4, htf4, hCur4,
    _, hArt4, hJ4, hVJ4, hWA4⟩ :=
    (commit_hashed_artifact_coupled hArc hMapErr hMapErrOk1 inst hjb3 hp3 hpb3 hC3 hCommit).2 sec rfl
  exact ⟨hE₁, imports, rows, addresses, nameArc,
    hcur1, hcur2, (congrArg parse.views.ModuleViews.current hvw3).trans hcur2,
    hC4, hWA4 htf3 hcr3 hmv hWA3,
    (hCur4 hpv).1, (hCur4 hpv).2, htx4.trans hpp, htf4,
    hJ4 snaps inp0.env selfA.env (hJ3 _ (hJ2 _ (hJ1 snaps hJ0))),
    hVJ4 vsnaps inp0.views selfA.views (hVJ3 _ (hVJ2 _ (hVJ1 vsnaps hVJ0))),
    hArt4⟩

/-- **End-to-End Poisoned-State & Rollback Recovery Chain (`checkpoint → declare → flush (.Err) → rollback`):**
composes `m4_checkpoint_coupled`, `m4_declare_safe_in_view_coupled`, `m4_flush_err_coupled` (which
**derives** `inp3.transaction_failed = true` and the poisoned branch of `M4InputCoupled inp3 T`
directly), and `m4_input_rollback_coupled` (which **recovers** clean `M4InputCoupled inp4 T`,
`inp4.transaction_failed = false`, `WorldAgreesC`, `EnvJournaled`, and `ViewsJournaled`!). -/
theorem m4_nonempty_flush_err_poisoned_and_rollback_recovery
    (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw) (hMapErrExt : MapErrTermsExtendsLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp0 inp1 inp2 inp3 inp4 : parse.Input}
    {cp : parse.transaction.Checkpoint} {decl : declaration.Declaration}
    {e : error_ast.Error error.Diagnostic}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    {snaps : List env.Environment} {vsnaps : List parse.views.ModuleViews}
    (hj0 : inp0.jobs.val = []) (hp0 : inp0.pending.val = []) (hpb0 : inp0.pending_batch = none)
    (hcc0 : inp0.env.checking_cache = none) (hcr0 : inp0.context_reset = false)
    (hCur0 : inp0.views.current = none)
    (hSync0 : ContextSynced inp0)
    (hC0 : M4InputCoupled inp0 T)
    (hWA0 : WorldAgreesC (staticWorld inp0.t inp0.env inp0.context inp0.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp0 hE₀))
    (hJ0 : EnvJournaled inp0.env snaps)
    (hVJ0 : ViewsJournaled inp0.views vsnaps)
    (hCp : parse.transaction.Input.checkpoint inp0 = Result.ok (.Ok cp, inp1))
    (hSafeDecl :
      (∃ sig, decl = .Axiom sig false) ∨
      (∃ sig val hints, decl = .Definition sig val hints .Safe) ∨
      (∃ sig val, decl = .Theorem sig val) ∨
      (∃ sig val, decl = .Opaque sig val false))
    (hDecl : declaration.Input.declare inp1 decl = Result.ok (.Ok (), inp2))
    (hRetained2 : ∀ n occ, T.base.B.resolve n = some occ →
      ∃ d, env.Environment.get inp2.env n = Result.ok (.Ok d) ∧ d.unsafe_ = false ∧ d.«partial» = false)
    (hFlushErr : parse.Input.flush inp2 = Result.ok (.Err e, inp3))
    (hRb : parse.transaction.Input.rollback inp3 cp = Result.ok (.Ok (), inp4)) :
    inp3.transaction_failed = true ∧
    M4InputCoupled inp3 T ∧
    M4InputCoupled inp4 T ∧
    inp4.transaction_failed = false ∧
    inp4.transaction = inp0.transaction ∧
    inp4.pending.val = [] ∧ inp4.pending_batch = none ∧ inp4.jobs.val = [] ∧
    inp4.views.current = none ∧ inp4.views.partial_definitions.val = [] ∧
    EnvJournaled inp4.env snaps ∧ EnvAgrees inp4.env inp0.env ∧
    ViewsJournaled inp4.views vsnaps ∧ ViewsAgrees inp4.views inp0.views ∧
    (∃ ctx4, EffectiveCtx inp4 ctx4 ∧
      WorldAgreesC (staticWorld inp4.t inp4.env ctx4 ctx4.known) T.base.g T.base.K
        (T.toLogicalWorld inp4 hE₀)) := by
  obtain ⟨hC1, hrt1, hctx1, hcr1, hgen1, hp1, hpb1, hjb1, htx1, hpar1, htf1, hcur1, hmkCur, hmkClo,
    hmkRep, hmkBase, _, hag1, hvag1, hcpn, htcp, hvN1, hvM1, hvL1, hJ1, hVJ1, _⟩ :=
    m4_checkpoint_coupled hArc hMapErr hMapErrOk hj0 hp0 hpb0 hC0 hCp
  have hCur1 : inp1.views.current = none := hcur1.trans hCur0
  have hMint1 : ∀ c, mapGetU32 inp1.views.minted c = Result.ok none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hVrc1, _, _, _, _, _, _, _⟩ := hC1
    exact (hVrc1.1 hCur1).2.2.2
  obtain ⟨hC2, _, _, hrt2, htx2, hcur2, hgen2, hvN2, hvM2, hvL2, hJ2, hVJ2⟩ :=
    m4_declare_safe_in_view_coupled hArc hMapErr hMapErrOk hSafeDecl
      (fun _ hc => by rw [hCur1] at hc; cases hc) hMint1
      (fun h => by rw [hCur1] at h; cases h) (.inr (.inr ⟨hp1, hpb1⟩)) hC1 hDecl
  have hTx2Some : inp2.transaction.isSome = true := by rw [htx2, htx1]; rfl
  obtain ⟨htf3, hC3, hrt3, _, _, hgen3, hvw3, _, hpN3, hpM3, hpL3, _, hJ3, hVJ3⟩ :=
    m4_flush_err_coupled hArc hMapErrExt hTx2Some hC2 (fun _ _ => hRetained2) hE₀ hFlushErr
  have hC3Keep : M4InputCoupled inp3 T := hC3
  obtain ⟨_, _, _, hok3, hlw3, hinst3, hnt3, _, hlive3, hgenLe3, _, _, _, _, _, _, _, _, _, _, _⟩ := hC3
  have htf0 : inp0.transaction_failed = false := by
    unfold parse.transaction.Input.checkpoint at hCp
    obtain ⟨⟨rFl, _⟩, hfl, hCp⟩ := bind_eq_ok hCp
    cases rFl with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCp)).1
    | Ok _ =>
      unfold parse.Input.flush at hfl
      obtain ⟨rdy, hrdy, hfl⟩ := bind_eq_ok hfl
      cases rdy with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl)).1
      | Ok _ => exact (transaction_ready_spec inp0 hrdy).2 rfl
  have hWA0Eff : ∃ ctx0, EffectiveCtx inp0 ctx0 ∧
      WorldAgreesC (staticWorld inp0.t inp0.env ctx0 ctx0.known) T.base.g T.base.K
        (T.toLogicalWorld inp0 hE₀) := by
    obtain ⟨_, _, _, _, _, _, _, _, hlive0, hgenLe0, _, _, _, _, _, _, _, _, _, _, _⟩ := hC0
    exact ⟨inp0.context, EffectiveCtx.of_eq hcr0 hlive0 hgenLe0, hWA0⟩
  have htcp0 : term.Terms.checkpoint inp0.t = Result.ok cp.terms := by
    obtain ⟨_, _, _, hok0, hlw0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC0
    obtain ⟨_, _, _, hok1, hlw1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC1
    unfold term.Terms.checkpoint at htcp ⊢
    obtain ⟨s1, hs1, htcp1⟩ := bind_eq_ok htcp
    obtain ⟨iN1, hiN1, htcp2⟩ := bind_eq_ok htcp1
    obtain ⟨iL1, hiL1, htcp3⟩ := bind_eq_ok htcp2
    have hs1Eq : s1 = inp1.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
      exact (Result.ok_injective hs1).symm
    subst s1
    have hLenEq : ∀ {α : Type} {a b : verified_arena.Arena α} {n : Usize},
        InMemoryArenaWF a → InMemoryArenaWF b → arenaVals b = arenaVals a →
        verified_arena.Arena.len b = Result.ok n → verified_arena.Arena.len a = Result.ok n := by
      intro α a b n hwa hwb hv hlb
      have h1 : a.base.len.val + (alloc.vec.Vec.len a.tail).val =
          b.base.len.val + (alloc.vec.Vec.len b.tail).val := by
        change arenaLen a = arenaLen b
        rw [← arenaVals_length hwa, ← arenaVals_length hwb, hv]
      unfold verified_arena.Arena.len at hlb ⊢
      simp only [alloc.sync.Arc.deref, lift, bind_ok, storage.Base.impl.len] at hlb ⊢
      change UScalar.add b.base.len (alloc.vec.Vec.len b.tail) = Result.ok n at hlb
      change UScalar.add a.base.len (alloc.vec.Vec.len a.tail) = Result.ok n
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hlb ⊢
      rw [h1]; exact hlb
    have hLenN0 := hLenEq hok0.terms.nodesWF hok1.terms.nodesWF hvN1 hiN1
    have hLenL0 := hLenEq hlw0.mem hlw1.mem hvL1 hiL1
    have hd0 : term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp0.t = Result.ok inp0.t.scope := rfl
    rw [hd0, bind_ok, hLenN0, bind_ok, hLenL0, bind_ok]; exact htcp3
  obtain ⟨hC4, hWA4, hJ4, hag4, hVJ4, hvag4, hp4, hpb4, hjb4, hcur4, _, hpd4, _, htx4, htf4, _, _, _, _⟩ :=
    m4_input_rollback_coupled hArc hMapErrExt hok3 hlw3 hinst3 hnt3.1 hnt3.2.1
      hcc0 hC0 htf0 hj0 hpb0 (fun _ => hSync0) hWA0Eff
      (hrt3.trans (hrt2.trans hrt1)) hlive3 hgenLe3
      (by rw [hgen3, ← hgen1]; exact hgen2)
      (by rw [← hvN1, ← hvN2]; exact hpN3)
      (by rw [← hvM1, ← hvM2]; exact hpM3)
      (by rw [← hvL1, ← hvL2]; exact hpL3)
      htcp0 (hJ3 _ (hJ2 _ (hJ1 snaps hJ0))) (EnvAgrees.refl inp0.env) hcpn
      (hVJ3 _ (hVJ2 _ (hVJ1 vsnaps hVJ0))) (ViewsAgrees.refl inp0.views)
      hmkCur hmkClo hmkRep hmkBase (fun _ hc => by rw [hmkCur, hCur0] at hc; cases hc) hRb
  exact ⟨htf3, hC3Keep, hC4, htf4, htx4.trans hpar1, hp4, hpb4, hjb4,
    hcur4.trans (hmkCur.trans hCur0), hpd4 (hmkCur.trans hCur0),
    hJ4, hag4, hVJ4, hvag4, hWA4⟩

/-! ### 4. `parse.artifact.encode` Specification & Theorem II.A Writer-Slice Fidelity -/

private theorem append_references_loop_spec (block : Slice U32) :
    ∀ (refs : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : alloc.vec.Vec U32) (i : Usize)
      (refs' : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names' : alloc.vec.Vec U32),
      parse.artifact.append_references_loop block refs names i = Result.ok (.Ok (), refs', names') →
      names'.val = names.val ++ block.val.drop i.val := by
  partial_induct parse.artifact.append_references_loop
  intro loop ih refs names i refs' names' h
  dsimp only at h
  by_cases hlt : i.val < block.val.length
  · have hltU : i < Slice.len block := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨nm, hnm, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨⟨_, refs1⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨names1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hRec := ih refs1 names1 i3 refs' names' h
      have hi3Val : i3.val = i.val + 1 := by
        have ha := UScalar.add_equiv i 1#usize
        have h1 : (1#usize).val = 1 := rfl
        rw [hi3] at ha; simp only [Result.match.ok] at ha; omega
      have hnmEq : block.val[i.val]? = some nm := by
        unfold Slice.index_usize at hnm
        split at hnm
        · simp at hnm
        · rename_i v hv; cases Result.ok_injective hnm; exact hv
      have hpushEq := vec_push_val_eq_m4 hpush
      rw [hRec, hpushEq, hi3Val, List.append_assoc, List.singleton_append]
      congr 1
      have hdrop : block.val.drop i.val = nm :: block.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : block.val[i.val] = nm :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hnmEq)
        exact congrArg (· :: _) hget
      exact hdrop.symm
  · have hgeU : ¬ (i < Slice.len block) := hlt
    simp only [hgeU, ↓reduceIte] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, _, rfl⟩ := hinj
    have hd : block.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)
    rw [hd, List.append_nil]

private theorem append_addresses_loop_len (block : Slice U32) (addr : Array U8 32#usize) :
    ∀ (known : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (addrs : alloc.vec.Vec ((Array U8 32#usize) × U32)) (row : Usize)
      (known' : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (addrs' : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      parse.artifact.append_addresses_loop block addr known addrs row = Result.ok (.Ok (), known', addrs') →
      addrs'.val.length = addrs.val.length + (block.val.length - row.val) := by
  partial_induct parse.artifact.append_addresses_loop
  intro loop ih known addrs row known' addrs' h
  dsimp only at h
  by_cases hlt : row.val < block.val.length
  · have hltU : row < Slice.len block := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, known1⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨addrs1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨row1, hrow1, h⟩ := bind_eq_ok h
      have hRec := ih known1 addrs1 row1 known' addrs' h
      have hrow1Val : row1.val = row.val + 1 := by
        have ha := UScalar.add_equiv row 1#usize
        have h1 : (1#usize).val = 1 := rfl
        rw [hrow1] at ha; simp only [Result.match.ok] at ha; omega
      have hpushEq := vec_push_val_eq_m4 hpush
      rw [hRec, hpushEq, List.length_append, List.length_singleton, hrow1Val]
      omega
  · have hgeU : ¬ (row < Slice.len block) := hlt
    simp only [hgeU, ↓reduceIte] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, _, rfl⟩ := hinj
    omega

private theorem write_block_loop_installed (names : Slice U32) :
    ∀ (inp : parse.Input) (enc : parse.artifact.arena.Encoder)
      (dir pay : parse.artifact.wire.Writer) (d0 : env.Decl) (grp : parse.artifact.decls.Group)
      (earlier : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
      (i1 : Usize) (i2 : U32) (i3 : parse.Input)
      (s : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
          parse.artifact.arena.Encoder × parse.artifact.wire.Writer × parse.artifact.wire.Writer)
        (parse.artifact.arena.Encoder × parse.artifact.wire.Writer × parse.artifact.wire.Writer)),
      parse.artifact.decls.write_block_loop names inp enc dir pay d0 grp earlier i1 i2 i3 = Result.ok s →
      (∀ e w1 w2, s = Sum.inl (.Ok (), e, w1, w2) → False) ∧
      (∀ e w1 w2, s = Sum.inr (e, w1, w2) →
        ∀ nm ∈ names.val.drop i1.val, ∃ d, env.Environment.get inp.env nm = Result.ok (.Ok d)) := by
  partial_induct parse.artifact.decls.write_block_loop
  intro loop ih inp enc dir pay d0 grp earlier i1 i2 i3 s h
  dsimp only at h
  by_cases hlt : i1.val < names.val.length
  · have hltU : i1 < Slice.len names := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨nm, hnm, h⟩ := bind_eq_ok h
    obtain ⟨rGet, hrGet, h⟩ := bind_eq_ok h
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    have hStep : (∀ e w1 w2, s0 = Sum.inl (.Ok (), e, w1, w2) → False) ∧
        (∀ tup, s0 = Sum.inr tup →
          (∃ d, env.Environment.get inp.env nm = Result.ok (.Ok d)) ∧
          tup.1 = inp ∧ tup.2.2.2.2.2.2.2.1.val = i1.val + 1) := by
      cases rGet with
      | Err _ =>
        cases Result.ok_injective hs0
        exact ⟨(fun _ _ _ hc => by cases Sum.inl.inj hc), (fun _ hc => by cases hc)⟩
      | Ok val =>
        obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0
        obtain ⟨r1, -, hs0⟩ := bind_eq_ok hs0
        obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
        have hS1 : (∀ e w1 w2, s1 = Sum.inl (.Ok (), e, w1, w2) → False) ∧
            (∀ tup, s1 = Sum.inr tup → tup.1 = inp ∧ tup.2.2.2.2.2.2.2.1.val = i1.val + 1) := by
          cases r1 with
          | Err _ =>
            cases Result.ok_injective hs1
            exact ⟨(fun _ _ _ hc => by cases Sum.inl.inj hc), (fun _ hc => by cases hc)⟩
          | Ok _ =>
            obtain ⟨⟨r2, enc1⟩, -, hs1⟩ := bind_eq_ok hs1
            cases r2 with
            | Err _ =>
              cases Result.ok_injective hs1
              exact ⟨(fun _ _ _ hc => by cases Sum.inl.inj hc), (fun _ hc => by cases hc)⟩
            | Ok _ =>
              obtain ⟨dir1, -, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨k, b⟩, -, hs1⟩ := bind_eq_ok hs1
              obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
              have hS2 : ∀ e w1 w2, s2 = Sum.inr (.Ok (), e, w1, w2) → False := by
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                  cases Result.ok_injective hs2; intro _ _ _ hc; cases hc
                | true =>
                  simp only [↓reduceIte] at hs2
                  obtain ⟨nk, -, hs2⟩ := bind_eq_ok hs2
                  cases nk with
                  | Str _ _ =>
                    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨r3, -, hs2⟩ := bind_eq_ok hs2
                    cases r3 with
                    | Ok _ => cases Result.ok_injective hs2; intro _ _ _ hc; cases hc
                    | Err _ =>
                      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
                      cases Result.ok_injective hs2; intro _ _ _ hc; cases Sum.inr.inj hc
                  | _ =>
                    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
                    cases Result.ok_injective hs2; intro _ _ _ hc; cases Sum.inr.inj hc
              obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
              have hS3 : (∀ e w1 w2, s3 = Sum.inl (.Ok (), e, w1, w2) → False) ∧
                  (∀ tup, s3 = Sum.inr tup → tup.1 = inp ∧ tup.2.2.2.2.2.2.2.1.val = i1.val + 1) := by
                cases s2 with
                | inr t =>
                  cases Result.ok_injective hs3
                  exact ⟨fun e w1 w2 hc => hS2 e w1 w2 (by cases Sum.inl.inj hc; rfl), fun _ hc => by cases hc⟩
                | inl parent =>
                  obtain ⟨dir2, -, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
                  have hS4 : ∀ e w1 w2, s4 = Sum.inr (.Ok (), e, w1, w2) → False := by
                    cases parent with
                    | none => cases Result.ok_injective hs4; intro _ _ _ hc; cases hc
                    | some _ =>
                      obtain ⟨r3, -, hs4⟩ := bind_eq_ok hs4
                      cases r3 with
                      | Err _ => cases Result.ok_injective hs4; intro _ _ _ hc; cases Sum.inr.inj hc
                      | Ok _ => obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4; cases Result.ok_injective hs4; intro _ _ _ hc; cases hc
                  cases s4 with
                  | inr t =>
                    cases Result.ok_injective hs3
                    exact ⟨fun e w1 w2 hc => hS4 e w1 w2 (by cases Sum.inl.inj hc; rfl), fun _ hc => by cases hc⟩
                  | inl dir3 =>
                    obtain ⟨⟨r3, dir4⟩, -, hs3⟩ := bind_eq_ok hs3
                    cases r3 with
                    | Err _ => cases Result.ok_injective hs3; exact ⟨(fun _ _ _ hc => by cases Sum.inl.inj hc), (fun _ hc => by cases hc)⟩
                    | Ok _ =>
                      obtain ⟨⟨r4, enc2, pay1⟩, -, hs3⟩ := bind_eq_ok hs3
                      cases r4 with
                      | Err _ => cases Result.ok_injective hs3; exact ⟨(fun _ _ _ hc => by cases Sum.inl.inj hc), (fun _ hc => by cases hc)⟩
                      | Ok _ =>
                        obtain ⟨⟨_, earlier1⟩, -, hs3⟩ := bind_eq_ok hs3
                        obtain ⟨i6, hi6, hs3⟩ := bind_eq_ok hs3
                        cases Result.ok_injective hs3
                        have hi6Val : i6.val = i1.val + 1 := by
                          have ha := UScalar.add_equiv i1 1#usize
                          have h1 : (1#usize).val = 1 := rfl
                          rw [hi6] at ha; simp only [Result.match.ok] at ha; omega
                        exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by cases Sum.inr.inj hc; exact ⟨rfl, hi6Val⟩)⟩
              cases s3 <;> (cases Result.ok_injective hs1; exact hS3)
        cases s1 with
        | inl _ => cases Result.ok_injective hs0; exact ⟨hS1.1, (fun _ hc => by cases hc)⟩
        | inr tup =>
          cases Result.ok_injective hs0
          exact ⟨(fun _ _ _ hc => by cases hc), (fun _ hc => by
            cases Sum.inr.inj hc; exact ⟨⟨val, hrGet⟩, hS1.2 tup rfl⟩)⟩
    cases s0 with
    | inl t =>
      cases Result.ok_injective h
      exact ⟨fun e w1 w2 hc => hStep.1 e w1 w2 (by cases Sum.inl.inj hc; rfl), fun _ _ _ hc => by cases hc⟩
    | inr tup =>
      obtain ⟨⟨dVal, hdVal⟩, hInpEq, hi6Val⟩ := hStep.2 tup rfl
      rcases tup with ⟨i5, e1, w1, w2, d1, g1, hm1, i6, i7, i8⟩
      dsimp only at hInpEq hi6Val
      subst i5
      obtain ⟨hNoInl, hInr⟩ := ih inp e1 w1 w2 d1 g1 hm1 i6 i7 i8 s h
      have hnmEq : names.val[i1.val]? = some nm := by
        unfold Slice.index_usize at hnm
        split at hnm
        · simp at hnm
        · rename_i v hv; cases Result.ok_injective hnm; exact hv
      refine ⟨hNoInl, fun e wA wB hsInr x hx => ?_⟩
      have hdrop : names.val.drop i1.val = nm :: names.val.drop (i1.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : names.val[i1.val] = nm :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hnmEq)
        exact congrArg (· :: _) hget
      rw [hdrop] at hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨dVal, hdVal⟩
      · exact hInr e wA wB hsInr x (by rw [hi6Val]; exact htl)
  · have hgeU : ¬ (i1 < Slice.len names) := hlt
    simp only [hgeU, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fun _ _ _ hc => by cases hc), (fun _ _ _ _ x hx => by
      rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)] at hx; cases hx)⟩

private theorem write_block_installed {input : parse.Input} {names : Slice U32}
    {addr : Array U8 32#usize} {enc enc' : parse.artifact.arena.Encoder}
    {dir dir' pay pay' : parse.artifact.wire.Writer}
    (h : parse.artifact.decls.write_block input names addr enc dir pay =
      Result.ok (.Ok (), enc', dir', pay')) :
    ∀ nm ∈ names.val, ∃ d, env.Environment.get input.env nm = Result.ok (.Ok d) := by
  unfold parse.artifact.decls.write_block at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨r0, -, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, _⟩, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      obtain ⟨hNoInl, hInr⟩ := write_block_loop_installed names _ _ _ _ _ _ _ _ _ _ s2 hs2
      cases s2 with
      | inl t =>
        rcases t with ⟨r2, e2, d2, p2⟩
        cases (Prod.mk.inj (Result.ok_injective h)).1
        exact (hNoInl e2 d2 p2 rfl).elim
      | inr t =>
        rcases t with ⟨e2, d2, p2⟩
        have hInst := hInr e2 d2 p2 rfl
        simpa using hInst

private theorem encode_loop0_loop0_spec {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (directory : parse.artifact.wire.Writer) :
    ∀ (input : parse.Input) (i : U32)
      (a : Array U8 32#usize) (prov : parse.artifact.manifest.Provenance)
      (imports : parse.artifact.ResolvedImports) (hasher : H)
      (known : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : alloc.vec.Vec U32) (i1 : Usize) (enc : parse.artifact.arena.Encoder)
      (dir1 pay : parse.artifact.wire.Writer)
      (addrs : alloc.vec.Vec ((Array U8 32#usize) × U32)) (i2 : parse.Input)
      (sec : parse.artifact.Section) (rows : parse.artifact.arena.Rows)
      (addrsOut : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      parse.artifact.encode_loop0_loop0 inst module blocks directory input i a prov imports hasher
        known names i1 enc dir1 pay addrs i2 = Result.ok (.inr (sec, rows, addrsOut)) →
      rows.declarations = names ∧
      addrsOut.val.length = addrs.val.length + ((blocks.val.drop i1.val).map (·.val)).flatten.length ∧
      inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash ∧
      ∀ nm ∈ ((blocks.val.drop i1.val).map (·.val)).flatten,
        ∃ d, env.Environment.get input.env nm = Result.ok (.Ok d) := by
  partial_induct parse.artifact.encode_loop0_loop0
  intro loop ih input i a prov imports hasher known names i1 enc dir1 pay addrs i2 sec rows addrsOut h
  dsimp only at h
  by_cases hlt : i1.val < blocks.val.length
  · have hltU : i1 < Slice.len blocks := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨blk, hblk, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inl _ => cases Result.ok_injective h
    | inr tup =>
      cases r with
      | Err _ => cases Result.ok_injective hs1
      | Ok addr =>
        obtain ⟨⟨r1, enc1, dir2, pay1⟩, hwb, hs1⟩ := bind_eq_ok hs1
        cases r1 with
        | Err _ => cases Result.ok_injective hs1
        | Ok _ =>
          obtain ⟨⟨r2, known1, addrs1⟩, happ, hs1⟩ := bind_eq_ok hs1
          cases r2 with
          | Err _ => cases Result.ok_injective hs1
          | Ok _ =>
            obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1)
            obtain ⟨hDec, hLen, hHash, hInstRest⟩ := ih input i a prov imports hasher
              known1 names i4 enc1 dir2 pay1 addrs1 i2 sec rows addrsOut h
            have hInstBlk := write_block_installed hwb
            have hAppLen := append_addresses_loop_len (alloc.vec.Vec.deref blk) addr known addrs 0#usize known1 addrs1 happ
            have hi4Val : i4.val = i1.val + 1 := by
              have ha := UScalar.add_equiv i1 1#usize
              have h1 : (1#usize).val = 1 := rfl
              rw [hi4] at ha; simp only [Result.match.ok] at ha; omega
            have hblkEq : blocks.val[i1.val]? = some blk := by
              unfold Slice.index_usize at hblk
              split at hblk
              · simp at hblk
              · rename_i v hv; cases Result.ok_injective hblk; exact hv
            have hdrop : blocks.val.drop i1.val = blk :: blocks.val.drop (i1.val + 1) := by
              rw [List.drop_eq_getElem_cons hlt]
              have hget : blocks.val[i1.val] = blk :=
                Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hblkEq)
              exact congrArg (· :: _) hget
            have hdv : (alloc.vec.Vec.deref blk).val = blk.val := by simp [alloc.vec.Vec.deref]
            refine ⟨hDec, ?_, hHash, ?_⟩
            · rw [hLen, hAppLen, hi4Val, hdrop, List.map_cons, List.flatten_cons, List.length_append]
              have h0v : (0#usize).val = 0 := rfl
              rw [hdv, h0v]; omega
            · intro nm hnm
              rw [hdrop, List.map_cons, List.flatten_cons, List.mem_append] at hnm
              rcases hnm with h1 | h2
              · exact hInstBlk nm (by rw [hdv]; exact h1)
              · exact hInstRest nm (by rw [hi4Val]; exact h2)
  · have hgeU : ¬ (i1 < Slice.len blocks) := hlt
    simp only [hgeU, ↓reduceIte] at h
    obtain ⟨⟨r0, w0⟩, -, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨⟨r1, w1⟩, -, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => cases Result.ok_injective h
      | Ok _ =>
        obtain ⟨v, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨r2, w2⟩, -, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => cases Result.ok_injective h
        | Ok _ =>
          obtain ⟨v1, -, h⟩ := bind_eq_ok h
          obtain ⟨hsh, hhsh, h⟩ := bind_eq_ok h
          have hinj := Sum.inr.inj (Result.ok_injective h)
          simp only [Prod.mk.injEq] at hinj
          obtain ⟨rfl, rfl, rfl⟩ := hinj
          have hd : blocks.val.drop i1.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)
          refine ⟨rfl, by rw [hd]; simp, hhsh, fun nm hnm => by rw [hd] at hnm; simp at hnm⟩

private theorem encode_loop0_spec {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (input : parse.Input) (i : U32) (a : Array U8 32#usize)
    (prov : parse.artifact.manifest.Provenance) (imports : parse.artifact.ResolvedImports)
    (hasher : H)
    (known : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ (refs : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : alloc.vec.Vec U32) (i1 : Usize)
      (sec : parse.artifact.Section) (rows : parse.artifact.arena.Rows)
      (addrsOut : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      parse.artifact.encode_loop0 inst module blocks input i a prov imports hasher refs known names i1 =
        Result.ok (.Ok (sec, rows, addrsOut)) →
      rows.declarations.val = names.val ++ ((blocks.val.drop i1.val).map (·.val)).flatten ∧
      addrsOut.val.length = (blocks.val.map (·.val)).flatten.length ∧
      inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash ∧
      ∀ nm ∈ (blocks.val.map (·.val)).flatten,
        ∃ d, env.Environment.get input.env nm = Result.ok (.Ok d) := by
  partial_induct parse.artifact.encode_loop0
  intro loop ih refs names i1 sec rows addrsOut h
  dsimp only at h
  by_cases hlt : i1.val < blocks.val.length
  · have hltU : i1 < Slice.len blocks := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨blk, hblk, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, refs1, names1⟩, happ, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨hDec, hLen, hHash, hInst⟩ := ih refs1 names1 i3 sec rows addrsOut h
      have hApp := append_references_loop_spec (alloc.vec.Vec.deref blk) refs names 0#usize refs1 names1 happ
      have hi3Val : i3.val = i1.val + 1 := by
        have ha := UScalar.add_equiv i1 1#usize
        have h1 : (1#usize).val = 1 := rfl
        rw [hi3] at ha; simp only [Result.match.ok] at ha; omega
      have hblkEq : blocks.val[i1.val]? = some blk := by
        unfold Slice.index_usize at hblk
        split at hblk
        · simp at hblk
        · rename_i v hv; cases Result.ok_injective hblk; exact hv
      have hdrop : blocks.val.drop i1.val = blk :: blocks.val.drop (i1.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : blocks.val[i1.val] = blk :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hblkEq)
        exact congrArg (· :: _) hget
      refine ⟨?_, hLen, hHash, hInst⟩
      rw [hDec, hApp, hi3Val, hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
      have h0v : (0#usize).val = 0 := rfl
      have hdv : (alloc.vec.Vec.deref blk).val = blk.val := by simp [alloc.vec.Vec.deref]
      rw [hdv, h0v, List.drop_zero]
  · have hgeU : ¬ (i1 < Slice.len blocks) := hlt
    simp only [hgeU, ↓reduceIte] at h
    obtain ⟨enc, -, h⟩ := bind_eq_ok h
    obtain ⟨dir, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, dir1⟩, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        have hNoInlOk : ∀ (input' : parse.Input) (i' : U32) (a' : Array U8 32#usize)
            (prov' : parse.artifact.manifest.Provenance) (imports' : parse.artifact.ResolvedImports)
            (hasher' : H)
            (known' : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
            (names' : alloc.vec.Vec U32) (i1' : Usize) (enc' : parse.artifact.arena.Encoder)
            (dir1' pay' : parse.artifact.wire.Writer)
            (addrs' : alloc.vec.Vec ((Array U8 32#usize) × U32)) (i2' : parse.Input) (res : _),
            parse.artifact.encode_loop0_loop0 inst module blocks dir input' i' a' prov' imports' hasher'
              known' names' i1' enc' dir1' pay' addrs' i2' = Result.ok (.inl (.Ok res)) → False := by
          partial_induct parse.artifact.encode_loop0_loop0
          intro loop2 ih2 input' i' a' prov' imports' hasher' known' names' i1' enc' dir1' pay' addrs' i2' res h2
          dsimp only at h2
          split at h2
          · obtain ⟨_, -, h2⟩ := bind_eq_ok h2
            obtain ⟨r0, -, h2⟩ := bind_eq_ok h2
            obtain ⟨s2, hs2, h2⟩ := bind_eq_ok h2
            cases s2 with
            | inl p =>
              cases r0 with
              | Err _ => cases Sum.inl.inj (Result.ok_injective hs2); cases Sum.inl.inj (Result.ok_injective h2)
              | Ok _ =>
                obtain ⟨⟨r1, _, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ => cases Sum.inl.inj (Result.ok_injective hs2); cases Sum.inl.inj (Result.ok_injective h2)
                | Ok _ =>
                  obtain ⟨⟨r2, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                  cases r2 with
                  | Err _ => cases Sum.inl.inj (Result.ok_injective hs2); cases Sum.inl.inj (Result.ok_injective h2)
                  | Ok _ => obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hs2
            | inr t =>
              cases r0 with
              | Err _ => cases Result.ok_injective hs2
              | Ok _ =>
                obtain ⟨⟨r1, _, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ => cases Result.ok_injective hs2
                | Ok _ =>
                  obtain ⟨⟨r2, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                  cases r2 with
                  | Err _ => cases Result.ok_injective hs2
                  | Ok _ =>
                    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
                    cases Sum.inr.inj (Result.ok_injective hs2)
                    exact ih2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ res h2
          · obtain ⟨⟨r0, _⟩, -, h2⟩ := bind_eq_ok h2
            cases r0 with
            | Err _ => cases Sum.inl.inj (Result.ok_injective h2)
            | Ok _ =>
              obtain ⟨⟨r1, _⟩, -, h2⟩ := bind_eq_ok h2
              cases r1 with
              | Err _ => cases Sum.inl.inj (Result.ok_injective h2)
              | Ok _ =>
                obtain ⟨_, -, h2⟩ := bind_eq_ok h2
                obtain ⟨⟨r2, _⟩, -, h2⟩ := bind_eq_ok h2
                cases r2 with
                | Err _ => cases Sum.inl.inj (Result.ok_injective h2)
                | Ok _ =>
                  iterate 2 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
                  cases Result.ok_injective h2
        cases Result.ok_injective h
        exact (hNoInlOk input i a prov imports hasher known names 0#usize enc dir1 dir (alloc.vec.Vec.new _) enc.input (sec, rows, addrsOut) hs).elim
      | inr t =>
        cases core.result.Result.Ok.inj (Result.ok_injective h)
        obtain ⟨hDec, hLen, hHash, hInst⟩ := encode_loop0_loop0_spec inst module blocks dir input i a prov
          imports hasher known names 0#usize enc dir1 dir (alloc.vec.Vec.new _) enc.input sec rows addrsOut hs
        have hd : blocks.val.drop i1.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)
        refine ⟨by rw [hDec, hd]; simp, ?_, hHash, by simpa using hInst⟩
        simpa [alloc.vec.Vec.new] using hLen

/-- **Headline Theorem (`parse.artifact.encode` Specification):**
proves directly on the extracted `parse.artifact.encode` that:
1. `rows.declarations.val = (blocks.val.map (·.val)).flatten` (every installed block declaration
   is recorded in `rows.declarations` in exact block order),
2. `addresses.val.length = rows.declarations.val.length` (one `(block_addr, row_idx)` entry per
   encoded declaration),
3. `inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash` (the returned section
   hash is the exact `SectionHasher.hash` of `sec.bytes`), and
4. **every `th ∈ rows.declarations.val` is installed in `input.env`** (`∃ d, env.Environment.get
   input.env th = Result.ok (.Ok d)`), proved directly from `decls.write_block`. -/
theorem encode_rows_and_hash_spec {H : Type} (inst : parse.artifact.SectionHasher H)
    {input : parse.Input} {module : parse.artifact.Module}
    {prov : parse.artifact.manifest.Provenance} {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : H}
    {sec : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec ((Array U8 32#usize) × U32)}
    (h : parse.artifact.encode inst input module prov imports blocks hasher =
      Result.ok (.Ok (sec, rows, addresses))) :
    rows.declarations.val = (blocks.val.map (·.val)).flatten ∧
    addresses.val.length = rows.declarations.val.length ∧
    inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash ∧
    ∀ th ∈ rows.declarations.val, ∃ d, env.Environment.get input.env th = Result.ok (.Ok d) := by
  unfold parse.artifact.encode at h
  obtain ⟨refs, -, h⟩ := bind_eq_ok h
  obtain ⟨known, -, h⟩ := bind_eq_ok h
  obtain ⟨hDec, hLen, hHash, hInst⟩ := encode_loop0_spec inst module blocks input module.index
    module.toolchain prov imports hasher known refs (alloc.vec.Vec.new U32) 0#usize sec rows addresses h
  have hDec' : rows.declarations.val = (blocks.val.map (·.val)).flatten := by
    simpa [alloc.vec.Vec.new] using hDec
  exact ⟨hDec', hLen.trans (congrArg List.length hDec'.symm), hHash, fun th hth => hInst th (hDec' ▸ hth)⟩

/-- **Headline Theorem (Theorem II.A Writer-Slice Fidelity for M4 Module Artifacts):**
at any settled writer cut modeled by `tr : RawOpTrace S₀ S₁` over seed `seed : SeedData S₀`,
restricting along any occurrence-indexed pre-erasure dependency-closed `Keep : Occurrence → Bool`
(for example, the rows owned by a committed module artifact together with their transitive
dependencies, excluding unrelated modules or `sorryAx`) produces a concrete well-formed thinned
environment `(R.ζ', R.E', R.hE', R.ι : SigsEmb R.ζ' R.ζ, R.B')` with `EnvSub R.E' R.E R.ι`,
`EnvMap R.E' R.E R.ι.toHeadRen`, exact forward/reverse coverage of `Keep`, and exact transport of
every kept declaration's type and pre-erasure body. -/
noncomputable def artifact_writer_slice_sound
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep) :
    FootprintRestriction seed Keep seed' tr :=
  footprint_structural_restriction tr Keep seed' hClosed

/-- Corollary of `artifact_writer_slice_sound`: the thinned writer slice embeds into the full
writer environment via an injective order-preserving `EnvMap` (`R.ι.toHeadRen`). -/
theorem artifact_writer_slice_envMap
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep) :
    let R := artifact_writer_slice_sound tr Keep seed' hClosed
    EnvSub R.E' R.E R.ι ∧
    EnvMap R.E' R.E R.ι.toHeadRen ∧
    (∀ {sig} (η₁ η₂ : Head R.ζ' sig), R.ι.toHeadRen.apply η₁ = R.ι.toHeadRen.apply η₂ → η₁ = η₂) ∧
    (∀ n occ, R.B.resolve n = some occ → Keep occ = true → R.B'.resolve n = some occ) ∧
    (∀ n occ, R.B'.resolve n = some occ → R.B.resolve n = some occ ∧ Keep occ = true) := by
  dsimp only [artifact_writer_slice_sound]
  let R := footprint_structural_restriction tr Keep seed' hClosed
  exact ⟨R.hSub, EnvSub.toEnvMap R.hSub, fun η₁ η₂ h => SigsEmb.toHeadRen_inj R.ι h,
    fun n occ hr hk => (R.hResKeep n occ).mpr ⟨hr, hk⟩,
    fun n occ hr => (R.hResKeep n occ).mp hr⟩

private theorem staticWorld_decl_of_env_get {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {n : U32} {d : env.Decl}
    (hget : env.Environment.get ev n = Result.ok (.Ok d)) :
    (staticWorld t ev ctx kn).decl n = some (declInfo d) := by
  dsimp only [staticWorld]
  split
  · rename_i h
    obtain ⟨r, hg, hr⟩ := bind_eq_ok h.choose_spec
    rw [hget] at hg; cases Result.ok_injective hg
    cases core.result.Result.Ok.inj (Result.ok_injective hr); rfl
  · rename_i hneg
    exact (hneg ⟨d, by rw [hget, bind_ok]⟩).elim

/-- **Headline Theorem (End-to-End `commit_hashed_artifact` → `encode` → `RustRawTrace` →
Theorem II.A/II.B Writer-Slice Soundness & Relative Consistency):**
connects a successful `parse.artifact.Input.commit_hashed_artifact` call directly to a concrete
`RustRawTrace (RustRawState.ofNew inp₀) S₁` whose `S₁.inp.env` matches the committed pre-encode
state `self1.env` (`hTie`):
1. `sec.hash` equals `inst.hash hasher (Vec.deref sec.bytes)` and `installed` is registered in
   `inp'.views.artifacts` at `module.index` (`mapGetInstalled inp'.views.artifacts module.index`),
2. `rows.declarations.val = (blocks.val.map (·.val)).flatten` with
   `addresses.val.length = rows.declarations.val.length`,
3. the thinned writer slice `R.E'` embeds into `R.E` via `EnvSub`/`EnvMap`, admits a
   `Metalean.Env.Model.{0}`, and is logically consistent (`R.E'.Con ∧ ¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`),
   even when `sorryAx` or unrelated modules were flushed outside `Keep`, AND
4. **actively using `th ∈ rows.declarations.val`**, `encode`'s `write_block` **derives**
   `∃ d, env.Environment.get self1.env th = Result.ok (.Ok d)` and `S₁.toRawState.W.decl th = some (declInfo d)`,
   so for every safe `th ∈ rows.declarations.val` with `S₁.resOcc th = some occ` and `Keep occ = true`,
   `R.B'` resolves `th` to `occ` and `R.E'` contains its exact transported `RoleCoord`, well-typed
   signature `T'`, and pre-erasure body! -/
theorem commit_hashed_artifact_writer_slice_sound
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {sec : parse.artifact.Section}
    (hCommit : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher =
      Result.ok (.Ok sec, inp'))
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {S₁ : RustRawState}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁)
    (Keep : Occurrence → Bool)
    (hClosed : PreErasureClosed
      (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1 Keep)
    (hSupp' :
      let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1
      let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      PreModeledOn R.pre')
    (hTie : ∀ v self1,
      parse.artifact.Input.commit_artifact_checkpoint
        { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) →
      ∀ n d, env.Environment.get self1.env n = Result.ok (.Ok d) →
        env.Environment.get S₁.inp.env n = Result.ok (.Ok d)) :
    let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
      (input_new_rustRawStateInv hnew) tr).1
    let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
    inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash ∧
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
    ∃ (imports : parse.artifact.ResolvedImports)
      (blocks : alloc.vec.Vec (alloc.vec.Vec U32)) (self1 : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec ((Array U8 32#usize) × U32))
      (nameArc : alloc.sync.Arc Str),
      rows.declarations.val = (blocks.val.map (·.val)).flatten ∧
      addresses.val.length = rows.declarations.val.length ∧
      let installed : parse.artifact.Installed := {
        «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
        provenance := prov, direct := imports.direct,
        rows := parse.artifact.InstalledRows.Owned rows addresses }
      mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
      EnvSub R.E' R.E R.ι ∧
      EnvMap R.E' R.E R.ι.toHeadRen ∧
      ∀ th ∈ rows.declarations.val,
        ∃ d : env.Decl,
          env.Environment.get self1.env th = Result.ok (.Ok d) ∧
          S₁.toRawState.W.decl th = some (declInfo d) ∧
          (d.unsafe_ = false → d.«partial» = false → ∀ occ, S₁.resOcc th = some occ → Keep occ = true →
            ∃ (rc' : RoleCoord (ζ := R.ζ')) (rc : RoleCoord (ζ := R.ζ))
              (hnd : (declInfo d).params.Nodup) (u : Level (declInfo d).params.length)
              (T' e_th' : Expr R.ζ' (declInfo d).params.length 0),
              R.B'.resolve th = some occ ∧
              R.B'.coord occ = some rc' ∧ R.B.coord occ = some rc ∧
              roleCoordMapHead R.ι.toHeadRen rc' = rc ∧
              ExprDenotes R.E' .all R.B' S₁.toRawState.nodes S₁.toRawState.srcLevels
                (declInfo d).params hnd .nil (fun _ => none) (declInfo d).ty T' ∧
              (R.E'[.nil] ⊢ T' : .sort u) ∧
              denoteCoord R.E' R.B' rc' (List.ofFn Level.param) = some e_th' ∧
              (R.E'[.nil] ⊢ e_th' : T')) := by
  dsimp only
  obtain ⟨imports, blocks, v, self1, rows, addresses, nameArc, _, _, _, _, _, hcmMod, henc,
    _, _, hArtOut, _, _, _, _⟩ :=
    (commit_hashed_artifact_frame hArc inst hCommit).2.1 sec rfl
  obtain ⟨hDec, hAddrLen, hHash, hInstAll⟩ := encode_rows_and_hash_spec inst henc
  have hdv : (alloc.vec.Vec.deref blocks).val = blocks.val := by simp [alloc.vec.Vec.deref]
  rw [hdv] at hDec
  obtain ⟨hModelCon, _, _⟩ :=
    rust_input_footprint_sound_and_consistent hPool hCatch (fun x o back hg => hArc x o back hg)
      hMapErrOk hnew tr Keep hClosed hSupp'
  let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
    (input_new_rustRawStateInv hnew) tr).1
  let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
  refine ⟨hHash, hModelCon, imports, blocks, self1, rows, addresses, nameArc, hDec, hAddrLen,
    hArtOut, R.hSub, EnvSub.toEnvMap R.hSub, fun th hth => ?_⟩
  obtain ⟨d, hdSelf1⟩ := hInstAll th hth
  have hdS1 : env.Environment.get S₁.inp.env th = Result.ok (.Ok d) := hTie v self1 hcmMod th d hdSelf1
  have hWDecl : S₁.toRawState.W.decl th = some (declInfo d) :=
    staticWorld_decl_of_env_get hdS1
  refine ⟨d, hdSelf1, hWDecl, fun hu hp occ hro hKeep => ?_⟩
  have hSafe : (declInfo d).Safe := ⟨hu, hp⟩
  have hResFull : R.B.resolve th = some occ :=
    (R.hResOcc th occ).mpr ⟨hro, declInfo d, hWDecl, hSafe⟩
  obtain ⟨rc', rc, hnd, u, T', e_th', hR1, hR2, hR3, hR4, hR5, _, hR7, _, hR9, hR10, _⟩ :=
    footprint_target_entry_and_body rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      th (declInfo d) occ hWDecl hResFull hKeep
  exact ⟨rc', rc, hnd, u, T', e_th', hR1, hR2, hR3, hR4, hR5, hR7, hR9, hR10⟩

/-! ### 4. Non-Order-Preserving Replay Transport (`EnvMap` / `DefeqR.mapHead`) & `import_hashed_artifact` -/

/-- Pure data representation of a finite sequence of logical entries (`Entry`) extending a base
signature `ζ₀` to `ζ₁` (covering safe axioms, definitions, opaques, quotients, and inductive blocks
in a replayed module section; no `Prop`-valued fields). -/
inductive DeltaEntries : Sigs → Sigs → Type where
  | nil {ζ : Sigs} : DeltaEntries ζ ζ
  | snoc {ζ₀ ζ₁ : Sigs} {sig : Sig} :
      DeltaEntries ζ₀ ζ₁ → Entry ζ₁ sig → DeltaEntries ζ₀ (ζ₁.snoc sig)

/-- Apply a `DeltaEntries` sequence on top of a base environment `E₀ : Env ζ₀`. -/
def DeltaEntries.apply {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) : DeltaEntries ζ₀ ζ₁ → Env ζ₁
  | .nil => E₀
  | .snoc δ e => (δ.apply E₀).snoc e

/-- Canonical signature-prefix morphism `ζ₀ ⟶ ζ₁` witnessing that `δ.apply E₀` extends `E₀`. -/
def DeltaEntries.prefixSigs {ζ₀ ζ₁ : Sigs} : DeltaEntries ζ₀ ζ₁ → (ζ₀ ⟶ ζ₁)
  | .nil => .refl
  | .snoc δ _ => .step δ.prefixSigs

/-- Canonical environment-prefix morphism `E₀.as ⟶ (δ.apply E₀).as`. -/
def DeltaEntries.prefixEnv {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) :
    (δ : DeltaEntries ζ₀ ζ₁) → (E₀.as ⟶ (δ.apply E₀).as)
  | .nil => .refl
  | .snoc δ _ => .step (δ.prefixEnv E₀)

theorem DeltaEntries.prefixEnv_sigs {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) (δ : DeltaEntries ζ₀ ζ₁) :
    (δ.prefixEnv E₀).sigs = δ.prefixSigs := by
  induction δ with
  | nil => rfl
  | snoc δ e ih =>
    change Sigs.Prefix.step (δ.prefixEnv E₀).sigs = Sigs.Prefix.step δ.prefixSigs
    rw [ih]

/-- Well-formedness predicate for a `DeltaEntries` sequence over `E₀`: every appended entry is
`EntryWF` in the preceding environment. -/
def DeltaWF {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) : DeltaEntries ζ₀ ζ₁ → Prop
  | .nil => True
  | .snoc δ e => DeltaWF E₀ δ ∧ EntryWF (δ.apply E₀) e

theorem DeltaWF.envWF {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {δ : DeltaEntries ζ₀ ζ₁}
    (hE₀ : EnvWF E₀) (hδ : DeltaWF E₀ δ) : EnvWF (δ.apply E₀) := by
  induction δ with
  | nil => exact hE₀
  | snoc δ e ih => exact EnvWF.snoc (ih hδ.1) hδ.2

/-- Transport a `DeltaEntries` sequence along an arbitrary head renaming `ρ : HeadRen ζ₀ ζ'`,
producing the replayed delta over `ζ'` together with the extended `HeadRen ζ₁ ζ₁'`. -/
def DeltaEntries.transport {ζ₀ ζ₁ ζ' : Sigs} (ρ : HeadRen ζ₀ ζ') :
    DeltaEntries ζ₀ ζ₁ → Σ ζ₁' : Sigs, DeltaEntries ζ' ζ₁' × HeadRen ζ₁ ζ₁'
  | .nil => ⟨ζ', .nil, ρ⟩
  | .snoc (sig := sig) δ e =>
    let ⟨ζm, δ', ρm⟩ := δ.transport ρ
    ⟨ζm.snoc sig, .snoc δ' (entryMapHead ρm e), ρm.liftSelf sig⟩

/-- Injectivity predicate on an arbitrary head renaming `r : HeadRen ζ₁ ζ₂` (preserved across
`liftSelf`, prefixes, and `DeltaEntries.transport`). -/
def _root_.Metalean.HeadRen.Injective {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {sig : Sig} {η₁ η₂ : Head ζ₁ sig}, r.apply η₁ = r.apply η₂ → η₁ = η₂

theorem _root_.Metalean.HeadRen.Injective.liftSelf {ζ₁ ζ₂ : Sigs} {r : HeadRen ζ₁ ζ₂}
    (hr : r.Injective) (sig : Sig) : (r.liftSelf sig).Injective := by
  intro sig0 η₁ η₂ h
  cases η₁ <;> cases η₂
  · rfl
  · cases h
  · cases h
  · exact congrArg Head.there (hr (Head.there.inj h))

theorem _root_.Metalean.HeadRen.Injective.ofPrefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) : p.toHeadRen.Injective := by
  intro sig η₁ η₂ h
  induction p with
  | refl => exact h
  | step p ih => exact ih (Head.there.inj h)

theorem DeltaEntries.transport_inj {ζ₀ ζ₁ ζ' : Sigs} {ρ : HeadRen ζ₀ ζ'}
    (hInj : ρ.Injective) (δ : DeltaEntries ζ₀ ζ₁) :
    (δ.transport ρ).2.2.Injective := by
  induction δ with
  | nil => exact hInj
  | snoc δ _ ih => exact ih.liftSelf _

/-- Every head in the replayed signature `(δ.transport ρ).1` that is in the image of BOTH
`ρ' := (δ.transport ρ).2.2` and `pre_out := (δ.transport ρ).2.1.prefixEnv E_recv` comes from a
dependency head `η_d : Head ζ₀ sig` in the base signature `ζ₀`. -/
theorem DeltaEntries.transport_fresh {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁)
    {sig : Sig} {η_s : Head ζ₁ sig} {η_r : Head ζ' sig}
    (h : (δ.transport ρ).2.2.apply η_s = η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) :
    ∃ η_d : Head ζ₀ sig, η_s = η_d.map δ.prefixSigs ∧ ρ.apply η_d = η_r := by
  induction δ with
  | nil => exact ⟨η_s, rfl, h⟩
  | snoc δ e ih =>
    cases η_s with
    | here => cases h
    | there η_s' =>
      obtain ⟨η_d, h1, h2⟩ := ih (Head.there.inj h)
      exact ⟨η_d, congrArg Head.there h1, h2⟩

/-- Every head in the replayed signature `(δ.transport ρ).1` is either a pre-existing receiver head
(`η_r.map pre_out.sigs`) or a freshly added section head (`ρ'.apply η_s` with `η_s` outside `ζ₀`). -/
theorem DeltaEntries.transport_head_dichotomy {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig}
    (η : Head (δ.transport ρ).1 sig) :
    (∃ η_r : Head ζ' sig, η = η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) ∨
    (∃ η_s : Head ζ₁ sig, η = (δ.transport ρ).2.2.apply η_s ∧
      ∀ η_d : Head ζ₀ sig, η_s ≠ η_d.map δ.prefixSigs) := by
  induction δ with
  | nil => exact .inl ⟨η, rfl⟩
  | snoc δ e ih =>
    cases η with
    | here =>
      exact .inr ⟨.here, rfl, fun _ hc => by cases hc⟩
    | there η' =>
      rcases ih η' with ⟨η_r, rfl⟩ | ⟨η_s, rfl, hFresh⟩
      · exact .inl ⟨η_r, rfl⟩
      · exact .inr ⟨.there η_s, rfl, fun η_d hc => hFresh η_d (Head.there.inj hc)⟩

private theorem head_position_lt_length {ζ : Sigs} {sig : Sig} (η : Head ζ sig) :
    η.position < ζ.length := by
  induction η with
  | here => simp [Head.position, Sigs.length]
  | there η ih => simp [Head.position, Sigs.length]; omega

private theorem head_position_map_eq {ζ₁ ζ₂ : Sigs} {sig : Sig}
    (p : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) : (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step p ih => exact ih

private theorem sigs_length_le_of_prefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) :
    ζ₁.length ≤ ζ₂.length := by
  induction p with
  | refl => exact Nat.le_refl _
  | step p ih => simp [Sigs.length]; omega

/-- Any freshly added head in `(δ.transport ρ).1` (not coming from the receiver `ζ'`) has
`position ≥ ζ'.length`, so it is automatically distinct from the private `PUnit` seed head
(whose position is `< ζ'.length`). -/
theorem DeltaEntries.transport_fresh_position {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig}
    {η : Head (δ.transport ρ).1 sig}
    (hNotRecv : ∀ η_r : Head ζ' sig, η ≠ η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) :
    ζ'.length ≤ η.position := by
  induction δ with
  | nil => exact (hNotRecv η rfl).elim
  | snoc δ e ih =>
    cases η with
    | here =>
      change ζ'.length ≤ (δ.transport ρ).1.length
      exact sigs_length_le_of_prefix ((δ.transport ρ).2.1.prefixEnv E').sigs
    | there η' =>
      exact ih (fun η_r hc => hNotRecv η_r (congrArg Head.there hc))

/-- **Headline Theorem (Non-Order-Preserving Replay Transport via `EnvMap`, `DefeqR.mapHead`,
`TypeEqR.mapHead`, and `RecAllowed` Preservation):**
given ANY well-formed dependency environment `E_dep`, ANY well-formed receiver environment `E_recv`,
an arbitrary (possibly non-order-preserving!) `EnvMap E_dep E_recv ρ` (handling opposite import
orders `A; B` vs `B; A`), and a well-formed section delta `δ : DeltaEntries ζ_dep ζ_src` with
`DeltaWF E_dep δ` (producing `E_src := δ.apply E_dep`), replaying `δ` via `δ.transport ρ` yields:
1. a well-formed receiver delta `δ'` (`DeltaWF E_recv δ'`) producing `E_out := δ'.apply E_recv`
   with `EnvWF E_out` and genuine prefix `pre := δ'.prefixEnv E_recv : E_recv.as ⟶ E_out.as`,
2. an extended `EnvMap E_src E_out ρ'`,
3. **injectivity preservation**: `ρ.Injective → ρ'.Injective`,
4. exact commutation on all dependency heads:
   `∀ {sig} (η : Head ζ_dep sig), ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map pre.sigs`,
5. **`MapsToHeadRen`-general `DefeqR` transport** (`defeqR_mapHead`),
6. **`MapsToHeadRen`-general `TypeEqR` transport** (`typeEqR_mapHead`),
7. **exact `RecAllowed` preservation** (`inductive_recAllowed_mapHead`). -/
theorem replay_delta_envMap_sound {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (hRecvWF : EnvWF E_recv)
    (hMap : EnvMap E_dep E_recv ρ)
    (δ : DeltaEntries ζ_dep ζ_src)
    (hδ : DeltaWF E_dep δ) :
    let res := δ.transport ρ
    let δ' := res.2.1
    let ρ' := res.2.2
    let E_src := δ.apply E_dep
    let E_out := δ'.apply E_recv
    DeltaWF E_recv δ' ∧
    EnvWF E_out ∧
    EnvMap E_src E_out ρ' ∧
    (ρ.Injective → ρ'.Injective) ∧
    (∀ {sig : Sig} (η : Head ζ_dep sig),
      ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {e₁ e₂ t : Expr ζ_src ℓ n},
        DefeqR E_src K₁ Γ e₁ e₂ t →
        DefeqR E_out K₂ (Γ.mapHead ρ') (e₁.mapHead ρ') (e₂.mapHead ρ') (t.mapHead ρ')) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {A B : Expr ζ_src ℓ n},
        TypeEqR E_src K₁ Γ A B →
        TypeEqR E_out K₂ (Γ.mapHead ρ') (A.mapHead ρ') (B.mapHead ρ')) ∧
    (∀ {ι : IndSig} (η : Head ζ_src (.«inductive» ι)) {ℓ : Nat}
      (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
      (E_out.get (ρ'.apply η)).block.RecAllowed ls v ↔
        (E_src.get η).block.RecAllowed ls v) := by
  have hCore :
      let res := δ.transport ρ
      let δ' := res.2.1
      let ρ' := res.2.2
      let E_src := δ.apply E_dep
      let E_out := δ'.apply E_recv
      DeltaWF E_recv δ' ∧
      EnvWF E_out ∧
      EnvMap E_src E_out ρ' ∧
      (∀ {sig : Sig} (η : Head ζ_dep sig),
        ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) := by
    induction δ with
    | nil =>
      exact ⟨trivial, hRecvWF, hMap, fun _ => rfl⟩
    | snoc δ e ih =>
      obtain ⟨hWF', hOutWF, hMap', hComm'⟩ := ih hδ.1
      have hEntry' : EntryWF ((δ.transport ρ).2.1.apply E_recv) (entryMapHead (δ.transport ρ).2.2 e) :=
        entryWF_mapHead hMap' hδ.2
      have hMapSnoc : EnvMap ((δ.apply E_dep).snoc e)
          (((δ.transport ρ).2.1.apply E_recv).snoc (entryMapHead (δ.transport ρ).2.2 e))
          ((δ.transport ρ).2.2.liftSelf _) :=
        EnvMap.snoc hMap' rfl
      refine ⟨⟨hWF', hEntry'⟩, EnvWF.snoc hOutWF hEntry', hMapSnoc, ?_⟩
      intro sig0 η
      have hc := hComm' η
      change ((δ.transport ρ).2.2.apply (η.map δ.prefixSigs)).there =
        ((ρ.apply η).map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs).there
      rw [hc]
  obtain ⟨hWF', hOutWF, hMap', hComm'⟩ := hCore
  refine ⟨hWF', hOutWF, hMap', fun hInj => δ.transport_inj hInj, hComm',
    fun {_ _} hK {_ _ _ _ _ _} hd => defeqR_mapHead hMap' hK hd,
    fun {_ _} hK {_ _ _ _ _} ht => typeEqR_mapHead hMap' hK ht,
    fun η ls v => ?_⟩
  simp [hMap'.get_block]

/-- **Replay `BindingTable` Construction with Name Remapping (`replayBindingTableAt`):**
given an injective `EnvMap E_dep E_recv ρ`, a receiver binding table `B_recv : BindingTable E_recv pre_recv`,
a source section binding table `B_src : BindingTable E_src pre_src`, a name-handle remapping
`φ : U32 → U32` (mapping source section U32 name handles to receiver-interned U32 handles), and
the fresh local section occurrence predicate `FreshOcc : Occurrence → Prop`, constructs a genuine
`BindingTable E_out (pre_recv ≫ pre_out)` preserving every receiver binding
(`BindingTableExtends B_recv _ pre_out`) and transporting every fresh section binding via `φ` and
`ρ' := (δ.transport ρ).2.2`, with `coordInj` and `seedPriv` discharged automatically from
`ρ.Injective` and `transport_fresh`. -/
noncomputable def replayBindingTableAt {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    {pre_recv : Metalean.Checker.Value.punitEnv.as ⟶ E_recv.as}
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_recv : BindingTable E_recv pre_recv)
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (φ : U32 → U32)
    (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (_hFreshDisj : ∀ occ, FreshOcc occ → B_recv.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := ζ_recv),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs) :
    BindingTable ((δ.transport ρ).2.1.apply E_recv)
      (pre_recv ≫ (δ.transport ρ).2.1.prefixEnv E_recv) := by
  classical
  let res := δ.transport ρ
  let δ' := res.2.1
  let ρ' := res.2.2
  let E_out := δ'.apply E_recv
  let pre_out : E_recv.as ⟶ E_out.as := δ'.prefixEnv E_recv
  have hInj' : ρ'.Injective := δ.transport_inj hInj
  have hPreInj : pre_out.sigs.toHeadRen.Injective := HeadRen.Injective.ofPrefix pre_out.sigs
  have hMapEq : ∀ rc_r : RoleCoord (ζ := ζ_recv),
      rc_r.map pre_out.sigs = roleCoordMapHead pre_out.sigs.toHeadRen rc_r := fun rc_r => by
    cases rc_r <;> rfl
  have hCoordEntryIdx : ∀ rc : RoleCoord (ζ := res.1),
      (∀ rc_r : RoleCoord (ζ := ζ_recv), rc ≠ rc_r.map pre_out.sigs) →
      ζ_recv.length ≤ rc.entryIndex := fun rc hNe => by
    cases rc with
    | const k nl η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.const k nl η_r) (congrArg _ h))
    | ind η s =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.ind η_r s) (congrArg (fun x => RoleCoord.ind x s) h))
    | ctor η s c =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.ctor η_r s c) (congrArg (fun x => RoleCoord.ctor x s c) h))
    | recr η s =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.recr η_r s) (congrArg (fun x => RoleCoord.recr x s) h))
    | quotTy η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotTy η_r) (congrArg RoleCoord.quotTy h))
    | quotMk η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotMk η_r) (congrArg RoleCoord.quotMk h))
    | quotLift η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotLift η_r) (congrArg RoleCoord.quotLift h))
    | quotInd η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotInd η_r) (congrArg RoleCoord.quotInd h))
  refine
    { resolve := fun n =>
        match B_recv.resolve n with
        | some occ => some occ
        | none =>
          if h : ∃ n_s occ, φ n_s = n ∧ B_src.resolve n_s = some occ ∧ FreshOcc occ then
            some (Classical.choose (Classical.choose_spec h))
          else none
      coord := fun occ =>
        match B_recv.coord occ with
        | some rc => some (rc.map pre_out.sigs)
        | none => if FreshOcc occ then (B_src.coord occ).map (roleCoordMapHead ρ') else none
      indDecor := fun {ι} η =>
        if h : ∃ η_r : Head ζ_recv (.inductive ι), η = η_r.map pre_out.sigs then
          (B_recv.indDecor h.choose).map (fun d => h.choose_spec.symm ▸ d.map pre_out)
        else if h2 : ∃ η_s : Head ζ_src (.inductive ι), η = ρ'.apply η_s then
          (B_src.indDecor h2.choose).map (fun d => h2.choose_spec.symm ▸ indBlockDecorMapHead ρ' d)
        else none
      coordInj := fun o₁ o₂ rc h1 h2 => by
        cases hr1 : B_recv.coord o₁ with
        | some rc1 =>
          rw [hr1] at h1
          cases Option.some.inj h1
          cases hr2 : B_recv.coord o₂ with
          | some rc2 =>
            rw [hr2] at h2
            have heq := Option.some.inj h2
            rw [hMapEq rc1, hMapEq rc2] at heq
            exact B_recv.coordInj o₁ o₂ rc1 hr1 ((roleCoordMapHead_inj hPreInj heq) ▸ hr2)
          | none =>
            rw [hr2] at h2
            by_cases hf2 : FreshOcc o₂
            · simp only [hf2, ↓reduceIte, Option.map_eq_some_iff] at h2
              obtain ⟨rc2, hsrc2, heq⟩ := h2
              exact (hFreshHead o₂ rc2 hf2 hsrc2 rc1 heq).elim
            · simp only [hf2, ↓reduceIte] at h2; cases h2
        | none =>
          rw [hr1] at h1
          by_cases hf1 : FreshOcc o₁
          · simp only [hf1, ↓reduceIte, Option.map_eq_some_iff] at h1
            obtain ⟨rc1, hsrc1, rfl⟩ := h1
            cases hr2 : B_recv.coord o₂ with
            | some rc2 =>
              rw [hr2] at h2
              exact (hFreshHead o₁ rc1 hf1 hsrc1 rc2 (Option.some.inj h2).symm).elim
            | none =>
              rw [hr2] at h2
              by_cases hf2 : FreshOcc o₂
              · simp only [hf2, ↓reduceIte, Option.map_eq_some_iff] at h2
                obtain ⟨rc2, hsrc2, heq⟩ := h2
                exact B_src.coordInj o₁ o₂ rc1 hsrc1 ((roleCoordMapHead_inj hInj' heq.symm) ▸ hsrc2)
              · simp only [hf2, ↓reduceIte] at h2; cases h2
          · simp only [hf1, ↓reduceIte] at h1; cases h1
      seedPriv := fun o rc ho => by
        have hSeedPos :
            ((Head.here : Head Metalean.Checker.Value.punitSigs
              (.inductive Metalean.Checker.Value.PUnit.sig)).map
              (pre_recv ≫ pre_out).sigs).position =
            ((Head.here : Head Metalean.Checker.Value.punitSigs
              (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_recv.sigs).position := by
          rw [head_position_map_eq, head_position_map_eq]
        rw [hSeedPos]
        cases hr : B_recv.coord o with
        | some rc_r =>
          rw [hr] at ho
          cases Option.some.inj ho
          have hIdx : (rc_r.map pre_out.sigs).entryIndex = rc_r.entryIndex := by
            cases rc_r <;> exact head_position_map_eq pre_out.sigs _
          rw [hIdx]
          exact B_recv.seedPriv o rc_r hr
        | none =>
          rw [hr] at ho
          by_cases hf : FreshOcc o
          · simp only [hf, ↓reduceIte, Option.map_eq_some_iff] at ho
            obtain ⟨rc_s, hsrc, rfl⟩ := ho
            have hGe : ζ_recv.length ≤ (roleCoordMapHead ρ' rc_s).entryIndex :=
              hCoordEntryIdx (roleCoordMapHead ρ' rc_s) (hFreshHead o rc_s hf hsrc)
            have hLt : ((Head.here : Head Metalean.Checker.Value.punitSigs
                (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_recv.sigs).position <
                ζ_recv.length := head_position_lt_length _
            omega
          · simp only [hf, ↓reduceIte] at ho; cases ho
      support := fun sp =>
        match B_recv.support sp with
        | some occ => some occ
        | none =>
          match B_src.support sp with
          | some occ => if FreshOcc occ then some occ else none
          | none => none }

/-- Identity-placement specialization of `replayBindingTableAt` (`φ = id`). -/
noncomputable abbrev replayBindingTable {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    {pre_recv : Metalean.Checker.Value.punitEnv.as ⟶ E_recv.as}
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_recv : BindingTable E_recv pre_recv)
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (hFreshDisj : ∀ occ, FreshOcc occ → B_recv.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := ζ_recv),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs) :
    BindingTable ((δ.transport ρ).2.1.apply E_recv)
      (pre_recv ≫ (δ.transport ρ).2.1.prefixEnv E_recv) :=
  replayBindingTableAt δ B_recv B_src id hInj FreshOcc hFreshDisj hFreshHead

/-- Pure syntactic commutation of `DeltaEntries.transport` on base heads (requiring no `EnvWF`). -/
theorem DeltaEntries.transport_comm {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig} (η : Head ζ₀ sig) :
    (δ.transport ρ).2.2.apply (η.map δ.prefixSigs) =
      (ρ.apply η).map ((δ.transport ρ).2.1.prefixEnv E').sigs := by
  induction δ with
  | nil => rfl
  | snoc δ _ ih => exact congrArg Head.there ih

/-- **`replayBindingTableAt` Specification (`BindingTableExtends` + `BindingTableMapAt` for
`exprDenotes_mapHead_placed`):**
proves that `replayBindingTableAt` with a name-handle remapping `φ : U32 → U32` (injective on fresh
section names):
1. extends `B_recv` along `pre_out` (`BindingTableExtends B_recv B_out pre_out`),
2. maps every fresh section occurrence's `B_src.coord` via `roleCoordMapHead ρ'`,
3. maps every fresh section name `n_s` to `B_out.resolve (φ n_s) = some occ`, and
4. forms a `BindingTableMapAt B_src B_out ρ' φ` whenever `B_src` agrees with `B_recv` via `(ρ, φ)` on
   non-fresh dependency bindings and the private `PUnit` seed head — immediately enabling
   `exprDenotes_mapHead_placed` for every replayed section expression! -/
private theorem env_prefix_sigs_trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (p₁ : E₀.as ⟶ E₁.as) (p₂ : E₁.as ⟶ E₂.as) :
    (p₁ ≫ p₂).sigs = Sigs.Prefix.trans p₁.sigs p₂.sigs := by
  induction p₂ with
  | refl => rfl
  | step _ ih =>
    simp only [CategoryTheory.CategoryStruct.comp, Env.Prefix.trans, Env.Prefix.sigs, Sigs.Prefix.trans] at ih ⊢
    rw [ih]

private theorem option_map_cast_eq {α β : Type} {P : α → Type} {Q : β → Type}
    {f : α → β} (F : ∀ a, P a → Q (f a)) {x y : α} {z : β}
    (hxy : x = y) (hxz : f x = z) (hyz : f y = z)
    {B : ∀ a, Option (P a)} {d : P y} {q : Q z}
    (hb : B y = some d) (hq : hyz ▸ F y d = q) :
    Option.map (fun v => hxz ▸ F x v) (B x) = some q := by
  subst hxy; rw [hb]; exact congrArg some hq

theorem replayBindingTableAt_spec {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    {pre_recv : Metalean.Checker.Value.punitEnv.as ⟶ E_recv.as}
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_recv : BindingTable E_recv pre_recv)
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (φ : U32 → U32)
    (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (hFreshDisj : ∀ occ, FreshOcc occ → B_recv.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := ζ_recv),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs) :
    let res := δ.transport ρ
    let pre_out := res.2.1.prefixEnv E_recv
    let ρ' := res.2.2
    let B_out := replayBindingTableAt δ B_recv B_src φ hInj FreshOcc hFreshDisj hFreshHead
    BindingTableExtends B_recv B_out pre_out ∧
    (∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      B_out.coord occ = some (roleCoordMapHead ρ' rc)) ∧
    (∀ n_s occ, B_src.resolve n_s = some occ → FreshOcc occ →
      ∃ occ', B_out.resolve (φ n_s) = some occ') ∧
    ((∀ n₁ n₂ o₁ o₂, FreshOcc o₁ → FreshOcc o₂ →
        B_src.resolve n₁ = some o₁ → B_src.resolve n₂ = some o₂ → φ n₁ = φ n₂ → n₁ = n₂) →
     (ρ'.apply ((Head.here : Head Metalean.Checker.Value.punitSigs
        (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_src.sigs) =
      (Head.here : Head Metalean.Checker.Value.punitSigs
        (.inductive Metalean.Checker.Value.PUnit.sig)).map (pre_recv ≫ pre_out).sigs) →
     (∀ n occ rc, B_src.resolve n = some occ → B_src.coord occ = some rc → ¬ FreshOcc occ →
       ∃ occ_r rc_r, B_recv.resolve (φ n) = some occ_r ∧ B_recv.coord occ_r = some rc_r ∧
         rc_r.map pre_out.sigs = roleCoordMapHead ρ' rc) →
     (∀ n occ rc, B_src.resolve n = some occ → B_src.coord occ = some rc → FreshOcc occ →
       B_recv.resolve (φ n) = none) →
     (∀ {ι} (η_d : Head ζ_dep (.inductive ι)) d,
       B_src.indDecor (η_d.map δ.prefixSigs) = some d →
       ∃ d_r, B_recv.indDecor (ρ.apply η_d) = some d_r ∧
         ((δ.transport_comm (E' := E_recv) η_d).symm ▸ d_r.map pre_out) =
           indBlockDecorMapHead ρ' d) →
     (∀ sp occ rc, B_src.support sp = some occ → B_src.coord occ = some rc → ¬ FreshOcc occ →
       ∃ occ_r rc_r, B_recv.support sp = some occ_r ∧ B_recv.coord occ_r = some rc_r ∧
         rc_r.map pre_out.sigs = roleCoordMapHead ρ' rc) →
     (∀ sp occ rc, B_src.support sp = some occ → B_src.coord occ = some rc → FreshOcc occ →
       B_recv.support sp = none) →
     BindingTableMapAt B_src B_out ρ' φ) := by
  dsimp only
  let res := δ.transport ρ
  let pre_out := res.2.1.prefixEnv E_recv
  let ρ' := res.2.2
  have hPreInj : pre_out.sigs.toHeadRen.Injective := HeadRen.Injective.ofPrefix pre_out.sigs
  have hInj' : ρ'.Injective := δ.transport_inj hInj
  have hExt : BindingTableExtends B_recv
      (replayBindingTableAt δ B_recv B_src φ hInj FreshOcc hFreshDisj hFreshHead) pre_out :=
    { pre_sigs := env_prefix_sigs_trans pre_recv pre_out
      resolve_mono := fun n occ hr => by dsimp only [replayBindingTableAt]; rw [hr]
      coord_mono := fun occ rc hc => by dsimp only [replayBindingTableAt]; rw [hc]
      support_mono := fun sp occ hs => by dsimp only [replayBindingTableAt]; rw [hs]
      indDecor_mono := fun {ι} η d hd => by
        dsimp only [replayBindingTableAt]
        split
        · rename_i hex
          have hch : hex.choose = η := hPreInj hex.choose_spec.symm
          exact option_map_cast_eq (fun _ d => IndBlockDecor.map pre_out d) hch _ rfl hd rfl
        · rename_i hneg
          exact (hneg ⟨η, rfl⟩).elim }
  have hFreshCoord : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      (replayBindingTableAt δ B_recv B_src φ hInj FreshOcc hFreshDisj hFreshHead).coord occ =
        some (roleCoordMapHead ρ' rc) := fun occ rc hf hsrc => by
    dsimp only [replayBindingTableAt]
    rw [hFreshDisj occ hf]
    simp only [hf, ↓reduceIte, hsrc, Option.map_some]
    rfl
  have hFreshResAny : ∀ n_s occ, B_src.resolve n_s = some occ → FreshOcc occ →
      ∃ occ', (replayBindingTableAt δ B_recv B_src φ hInj FreshOcc hFreshDisj hFreshHead).resolve (φ n_s) = some occ' := by
    intro n_s occ hres hf
    dsimp only [replayBindingTableAt]
    cases hr : B_recv.resolve (φ n_s) with
    | some occ_r => exact ⟨occ_r, rfl⟩
    | none =>
      have hex : ∃ n' o', φ n' = φ n_s ∧ B_src.resolve n' = some o' ∧ FreshOcc o' := ⟨n_s, occ, rfl, hres, hf⟩
      simp only [hex, ↓reduceDIte]
      exact ⟨_, rfl⟩
  refine ⟨hExt, hFreshCoord, hFreshResAny, fun hPhiInj hSeed hResDep hResFresh hIndDep hSuppDep hSuppFresh =>
    ⟨hSeed, ?_, ?_, ?_⟩⟩
  · intro n occ rc hres hco
    by_cases hf : FreshOcc occ
    · refine ⟨occ, ?_, hFreshCoord occ rc hf hco⟩
      dsimp only [replayBindingTableAt]
      rw [hResFresh n occ rc hres hco hf]
      have hex : ∃ n' o', φ n' = φ n ∧ B_src.resolve n' = some o' ∧ FreshOcc o' := ⟨n, occ, rfl, hres, hf⟩
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      have hnEq : Classical.choose hex = n := hPhiInj _ _ _ _ hspec.2.2 hf hspec.2.1 hres hspec.1
      set o1 := Classical.choose (Classical.choose_spec hex)
      have hspec1 : B_src.resolve (Classical.choose hex) = some o1 := hspec.2.1
      rw [hnEq] at hspec1
      have hoEq : o1 = occ := Option.some.inj (hspec1.symm.trans hres)
      rw [hoEq]
    · obtain ⟨occ_r, rc_r, hr1, hr2, hr3⟩ := hResDep n occ rc hres hco hf
      exact ⟨occ_r, hExt.resolve_mono (φ n) occ_r hr1, hr3 ▸ hExt.coord_mono occ_r rc_r hr2⟩
  · intro ι η d hd
    dsimp only [replayBindingTableAt]
    split
    · rename_i hex
      obtain ⟨η_d, hηs, hηr⟩ := δ.transport_fresh (E' := E_recv) hex.choose_spec
      subst hηs
      have hch : hex.choose = ρ.apply η_d := hηr.symm
      obtain ⟨d_r, hdr, hdeq⟩ := hIndDep η_d d hd
      exact option_map_cast_eq
        (P := fun x => IndBlockDecor E_recv x)
        (Q := fun x => IndBlockDecor (res.2.1.apply E_recv) x)
        (f := Head.map pre_out.sigs)
        (B := fun x => B_recv.indDecor x)
        (fun _ d => IndBlockDecor.map pre_out d) hch _
        (δ.transport_comm (E' := E_recv) η_d).symm hdr hdeq
    · split
      · rename_i _ hex2
        have hch : hex2.choose = η := hInj' hex2.choose_spec.symm
        exact option_map_cast_eq (fun _ d => indBlockDecorMapHead ρ' d) hch _ rfl hd rfl
      · rename_i _ hneg2
        exact (hneg2 ⟨η, rfl⟩).elim
  · intro sp occ rc hsp hco
    by_cases hf : FreshOcc occ
    · refine ⟨occ, ?_, hFreshCoord occ rc hf hco⟩
      dsimp only [replayBindingTableAt]
      rw [hSuppFresh sp occ rc hsp hco hf, hsp]
      simp only [hf, ↓reduceIte]
    · obtain ⟨occ_r, rc_r, hr1, hr2, hr3⟩ := hSuppDep sp occ rc hsp hco hf
      exact ⟨occ_r, hExt.support_mono sp occ_r hr1, hr3 ▸ hExt.coord_mono occ_r rc_r hr2⟩

/-- Identity-placement specialization of `replayBindingTableAt_spec` (`φ = id`). -/
theorem replayBindingTable_spec {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    {pre_recv : Metalean.Checker.Value.punitEnv.as ⟶ E_recv.as}
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_recv : BindingTable E_recv pre_recv)
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (hFreshDisj : ∀ occ, FreshOcc occ → B_recv.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := ζ_recv),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs) :
    let res := δ.transport ρ
    let pre_out := res.2.1.prefixEnv E_recv
    let ρ' := res.2.2
    let B_out := replayBindingTable δ B_recv B_src hInj FreshOcc hFreshDisj hFreshHead
    BindingTableExtends B_recv B_out pre_out ∧
    (∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      B_out.coord occ = some (roleCoordMapHead ρ' rc)) ∧
    ((ρ'.apply ((Head.here : Head Metalean.Checker.Value.punitSigs
        (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_src.sigs) =
      (Head.here : Head Metalean.Checker.Value.punitSigs
        (.inductive Metalean.Checker.Value.PUnit.sig)).map (pre_recv ≫ pre_out).sigs) →
     (∀ n occ rc, B_src.resolve n = some occ → B_src.coord occ = some rc → ¬ FreshOcc occ →
       ∃ occ_r rc_r, B_recv.resolve n = some occ_r ∧ B_recv.coord occ_r = some rc_r ∧
         rc_r.map pre_out.sigs = roleCoordMapHead ρ' rc) →
     (∀ n occ rc, B_src.resolve n = some occ → B_src.coord occ = some rc → FreshOcc occ →
       B_recv.resolve n = none) →
     (∀ {ι} (η_d : Head ζ_dep (.inductive ι)) d,
       B_src.indDecor (η_d.map δ.prefixSigs) = some d →
       ∃ d_r, B_recv.indDecor (ρ.apply η_d) = some d_r ∧
         ((δ.transport_comm (E' := E_recv) η_d).symm ▸ d_r.map pre_out) =
           indBlockDecorMapHead ρ' d) →
     (∀ sp occ rc, B_src.support sp = some occ → B_src.coord occ = some rc → ¬ FreshOcc occ →
       ∃ occ_r rc_r, B_recv.support sp = some occ_r ∧ B_recv.coord occ_r = some rc_r ∧
         rc_r.map pre_out.sigs = roleCoordMapHead ρ' rc) →
     (∀ sp occ rc, B_src.support sp = some occ → B_src.coord occ = some rc → FreshOcc occ →
       B_recv.support sp = none) →
     BindingTableMap B_src B_out ρ') := by
  obtain ⟨h1, h2, _, h3⟩ := replayBindingTableAt_spec δ B_recv B_src id hInj FreshOcc hFreshDisj hFreshHead
  exact ⟨h1, h2, fun hSeed hRD hRF hID hSD hSF =>
    h3 (fun _ _ _ _ _ _ _ _ h => h) hSeed hRD hRF hID hSD hSF⟩

/-- Merged reduction-rule set for a replayed module section: combines every receiver rule (mapped
along `pre_out.sigs.toHeadRen`) with every source section rule (mapped along `ρ' := (δ.transport ρ).2.2`). -/
def replayRuleSet {ζ_dep ζ_src ζ_recv : Sigs}
    {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    (K_recv : HeadRuleSet ζ_recv) (K_src : HeadRuleSet ζ_src) :
    HeadRuleSet (δ.transport ρ).1 where
  allow {sig} η k :=
    (∃ η_r : Head ζ_recv sig, η = η_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs ∧ K_recv.allow η_r k) ∨
    (∃ η_s : Head ζ_src sig, η = (δ.transport ρ).2.2.apply η_s ∧ K_src.allow η_s k)

theorem replayRuleSet_maps_recv {ζ_dep ζ_src ζ_recv : Sigs}
    {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    (K_recv : HeadRuleSet ζ_recv) (K_src : HeadRuleSet ζ_src) :
    MapsToHeadRen K_recv ((δ.transport ρ).2.1.prefixEnv E_recv).sigs.toHeadRen
      (replayRuleSet (E_recv := E_recv) δ K_recv K_src) :=
  fun η _ hk => .inl ⟨η, rfl, hk⟩

theorem replayRuleSet_maps_src {ζ_dep ζ_src ζ_recv : Sigs}
    {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    (K_recv : HeadRuleSet ζ_recv) (K_src : HeadRuleSet ζ_src) :
    MapsToHeadRen K_src (δ.transport ρ).2.2
      (replayRuleSet (E_recv := E_recv) δ K_recv K_src) :=
  fun η _ hk => .inr ⟨η, rfl, hk⟩

/-- Constructive `M4Target` after replaying a well-formed section delta `δ` along an injective
`EnvMap` `ρ` and name-handle remapping `φ`. -/
noncomputable def replayTarget {ζ_dep ζ_src : Sigs} {E_dep : Env ζ_dep}
    (T : M4Target) {ρ : HeadRen ζ_dep T.base.ζ} (δ : DeltaEntries ζ_dep ζ_src)
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (φ : U32 → U32) (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (hFreshDisj : ∀ occ, FreshOcc occ → T.base.B.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := T.base.ζ),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv T.base.E).sigs) : M4Target :=
  { base :=
      { g := T.base.g
        K := T.base.K
        ζ := (δ.transport ρ).1
        E := (δ.transport ρ).2.1.apply T.base.E
        pre := T.base.pre ≫ (δ.transport ρ).2.1.prefixEnv T.base.E
        B := replayBindingTableAt δ T.base.B B_src φ hInj FreshOcc hFreshDisj hFreshHead
        ps := T.base.ps
        hnodup := T.base.hnodup
        unsafe_ := T.base.unsafe_
        partial_ := T.base.partial_ }
    isRoot := T.isRoot }

/-- **Minimal Artifact Replay Codec Premise (`ArtifactReplayCodecPremise`):**
the M4 counterpart of `ExternalBytesEq`, capturing solely the concrete Rust-level state effects
of `parse.artifact.replay`'s 4 wire-decoding stages (`read_tables`, `read_directory`, `read_terms`,
`read_blocks`) from `self1` to `self2` without mentioning or assuming `T_after`, `EnvWF`,
`DeltaEntries.transport`, `replayBindingTableAt`, or `M4InputCoupled self2 T_after`. -/
def ArtifactReplayCodecPremise {ζ_dep ζ_src : Sigs} {E_dep : Env ζ_dep}
    (T : M4Target) (δ : DeltaEntries ζ_dep ζ_src)
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (φ : U32 → U32) (FreshOcc : Occurrence → Prop)
    (self1 self2 : parse.Input) : Prop :=
  self2.root = self1.root ∧
  self2.transaction = self1.transaction ∧
  self2.transaction_failed = false ∧
  self2.jobs.val = [] ∧
  self2.pending.val = [] ∧
  self2.pending_batch = none ∧
  self2.context.live = false ∧
  self2.context.generation.val ≤ self2.generations.val ∧
  self2.stores.val = [] ∧
  (∀ W' ev', StoreInv W' Ghost.init self2.checks ev') ∧
  StoreOK self2.t.u.levels self2.t.scope ∧
  LevelArenaWF self2.t.u.levels ∧
  InstOK self2.t ∧
  NameTablesOK self2.env ∧
  (∀ snaps, EnvJournaled self1.env snaps → EnvJournaled self2.env snaps) ∧
  (∀ vsnaps, ViewsJournaled self1.views vsnaps → ViewsJournaled self2.views vsnaps) ∧
  ∃ (rows2 : U32 → Option env.Decl) (ctx2 : synthetic.Context),
    EffectiveCtx self2 ctx2 ∧
    EnvOK self2.t self2.env ctx2 rows2 ∧
    KnownOK self2.env ctx2 ctx2.known ∧
    PartialMaskCoherent self2 rows2 ∧
    ViewRoutingCoherent self2 rows2 ∧
    FingerprintsValidFor self2 self2.fingerprints ∧
    ∀ n d, rows2 n = some d → d.unsafe_ = false → d.«partial» = false →
      (∃ occ, T.base.B.resolve n = some occ) ∨
      (∃ n_s occ, φ n_s = n ∧ B_src.resolve n_s = some occ ∧ FreshOcc occ)

/-- **Headline Corollary (Non-Order-Preserving Isomorphism for Independent Imports `A; B` vs `B; A`):**
given two independent well-formed module deltas `δA` and `δB` built atop a common base `E₀`,
constructing both installation orders `E_AB := (E₀ + δA) + δB` and `E_BA := (E₀ + δB) + δA`
yields well-formed environments `EnvWF E_AB` and `EnvWF E_BA` connected by **mutually inverse,
injective, non-order-preserving `EnvMap` homomorphisms** `ρ_AB_BA : HeadRen _ _` and
`ρ_BA_AB : HeadRen _ _` (`ρ_BA_AB ∘ ρ_AB_BA = id` and `ρ_AB_BA ∘ ρ_BA_AB = id`, hence both
`HeadRen.Injective`) that preserve every base head identically and transport every `DefeqR`/`TypeEqR`
judgment in both directions! -/
theorem replay_swap_independent_modules {ζ₀ ζA ζB : Sigs}
    {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    (δA : DeltaEntries ζ₀ ζA) (hA : DeltaWF E₀ δA)
    (δB : DeltaEntries ζ₀ ζB) (hB : DeltaWF E₀ δB) :
    let EA := δA.apply E₀
    let EB := δB.apply E₀
    let resB_on_A := δB.transport (δA.prefixEnv E₀).sigs.toHeadRen
    let resA_on_B := δA.transport (δB.prefixEnv E₀).sigs.toHeadRen
    let E_AB := resB_on_A.2.1.apply EA
    let E_BA := resA_on_B.2.1.apply EB
    EnvWF E_AB ∧ EnvWF E_BA ∧
    ∃ (ρ_AB_BA : HeadRen resB_on_A.1 resA_on_B.1) (ρ_BA_AB : HeadRen resA_on_B.1 resB_on_A.1),
      EnvMap E_AB E_BA ρ_AB_BA ∧
      ρ_AB_BA.Injective ∧
      EnvMap E_BA E_AB ρ_BA_AB ∧
      ρ_BA_AB.Injective ∧
      (∀ {sig} (η : Head resB_on_A.1 sig), ρ_BA_AB.apply (ρ_AB_BA.apply η) = η) ∧
      (∀ {sig} (η : Head resA_on_B.1 sig), ρ_AB_BA.apply (ρ_BA_AB.apply η) = η) ∧
      (∀ {sig} (η : Head ζ₀ sig),
        ρ_AB_BA.apply ((η.map δA.prefixSigs).map resB_on_A.2.1.prefixSigs) =
          (η.map δB.prefixSigs).map resA_on_B.2.1.prefixSigs) ∧
      (∀ {sig} (η : Head ζ₀ sig),
        ρ_BA_AB.apply ((η.map δB.prefixSigs).map resA_on_B.2.1.prefixSigs) =
          (η.map δA.prefixSigs).map resB_on_A.2.1.prefixSigs) := by
  have hSwapAux : ∀ {ζ_0 ζ_1 ζ_2 : Sigs} {E_0 : Env ζ_0}
      (d1 : DeltaEntries ζ_0 ζ_1) (hd1 : DeltaWF E_0 d1)
      (d2 : DeltaEntries ζ_0 ζ_2) (hd2 : DeltaWF E_0 d2)
      (h0 : EnvWF E_0),
      let r21 := d2.transport (d1.prefixEnv E_0).sigs.toHeadRen
      let r12 := d1.transport (d2.prefixEnv E_0).sigs.toHeadRen
      let E12 := r21.2.1.apply (d1.apply E_0)
      let E21 := r12.2.1.apply (d2.apply E_0)
      EnvWF E12 ∧ EnvWF E21 ∧
      ∃ ρ : HeadRen r21.1 r12.1,
        EnvMap E12 E21 ρ ∧
        (∀ {sig} (η : Head ζ_1 sig), ρ.apply (η.map r21.2.1.prefixSigs) = r12.2.2.apply η) ∧
        (∀ {sig} (η : Head ζ_2 sig), ρ.apply (r21.2.2.apply η) = η.map r12.2.1.prefixSigs) ∧
        ∀ {sig} (η : Head ζ_0 sig),
          ρ.apply ((η.map d1.prefixSigs).map r21.2.1.prefixSigs) =
            (η.map d2.prefixSigs).map r12.2.1.prefixSigs := by
    intro ζ_0 ζ_1 ζ_2 E_0 d1 hd1 d2 hd2 h0
    have hE1 : EnvWF (d1.apply E_0) := hd1.envWF h0
    have hE2 : EnvWF (d2.apply E_0) := hd2.envWF h0
    have hM1 : EnvMap E_0 (d1.apply E_0) (d1.prefixEnv E_0).sigs.toHeadRen := EnvMap.ofPrefix (d1.prefixEnv E_0)
    have hM2 : EnvMap E_0 (d2.apply E_0) (d2.prefixEnv E_0).sigs.toHeadRen := EnvMap.ofPrefix (d2.prefixEnv E_0)
    obtain ⟨_, hE12, hMap2_12, _, hComm2_12, _, _, _⟩ := replay_delta_envMap_sound hE1 hM1 d2 hd2
    obtain ⟨_, hE21, hMap1_21, _, hComm1_21, _, _, _⟩ := replay_delta_envMap_sound hE2 hM2 d1 hd1
    let pre12 : (d2.apply E_0).as ⟶ ((d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d2.apply E_0)).as :=
      (d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.prefixEnv (d2.apply E_0)
    have hLift : ∀ {ζ_t : Sigs} {E_t : Env ζ_t}
        {ρ1 : HeadRen ζ_1 ζ_t} (h1 : EnvMap (d1.apply E_0) E_t ρ1)
        {ζ_2' : Sigs} (d2' : DeltaEntries ζ_0 ζ_2')
        {ρ2 : HeadRen ζ_2' ζ_t} (h2 : EnvMap (d2'.apply E_0) E_t ρ2)
        (hAgree : ∀ {sig} (η : Head ζ_0 sig),
          ρ1.apply (η.map d1.prefixSigs) = ρ2.apply (η.map d2'.prefixSigs)),
        let r21' := d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen
        ∃ ρ : HeadRen r21'.1 ζ_t,
          EnvMap (r21'.2.1.apply (d1.apply E_0)) E_t ρ ∧
          (∀ {sig} (η : Head ζ_1 sig), ρ.apply (η.map r21'.2.1.prefixSigs) = ρ1.apply η) ∧
          (∀ {sig} (η : Head ζ_2' sig), ρ.apply (r21'.2.2.apply η) = ρ2.apply η) := by
      intro ζ_t E_t ρ1 h1 ζ_2' d2'
      induction d2' with
      | nil =>
        intro ρ2 h2 hAgree
        refine ⟨ρ1, h1, fun η => rfl, fun η => ?_⟩
        change ρ1.apply (η.map (d1.prefixEnv E_0).sigs) = ρ2.apply η
        rw [DeltaEntries.prefixEnv_sigs]
        exact hAgree η
      | @snoc ζ_b sig_e d2' e ih =>
        intro ρ2 h2 hAgree
        let ρ2_prev : HeadRen ζ_b ζ_t := ⟨fun η => ρ2.apply η.there⟩
        have h2_prev : EnvMap (d2'.apply E_0) E_t ρ2_prev := fun η => by
          have hget := h2 η.there
          change E_t.get (ρ2.apply η.there) = entryMapHead ρ2 (((d2'.apply E_0).get η).map (.step .refl)) at hget
          rw [entry_map_eq_mapHead, entryMapHead_comp] at hget
          have hren : ρ2.comp (Sigs.Prefix.step .refl).toHeadRen = ρ2_prev := by
            apply HeadRen.ext; funext sig1 η1; rfl
          rw [hren] at hget
          exact hget
        have hAgree_prev : ∀ {sig} (η : Head ζ_0 sig),
            ρ1.apply (η.map d1.prefixSigs) = ρ2_prev.apply (η.map d2'.prefixSigs) := fun η =>
          hAgree η
        obtain ⟨ρ_prev, hMap_prev, hOn1, hOn2⟩ := ih h2_prev hAgree_prev
        let ρ_cur : HeadRen ((d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).1.snoc sig_e) ζ_t :=
          ⟨fun η => match η with
            | .here => ρ2.apply .here
            | .there η' => ρ_prev.apply η'⟩
        refine ⟨ρ_cur, ?_, fun η => ?_, fun η => ?_⟩
        · intro sig0 η
          cases η with
          | here =>
            have hhere := h2 .here
            change E_t.get (ρ2.apply .here) = entryMapHead ρ2 (e.map (.step .refl)) at hhere
            change E_t.get (ρ2.apply .here) =
              entryMapHead ρ_cur ((entryMapHead (d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).2.2 e).map (.step .refl))
            have hcomp : entryMapHead ρ_cur ((entryMapHead (d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).2.2 e).map (.step .refl)) =
                entryMapHead ρ2 (e.map (.step .refl)) := by
              rw [entry_map_eq_mapHead, entryMapHead_comp, entryMapHead_comp, entry_map_eq_mapHead, entryMapHead_comp]
              congr 1
              apply HeadRen.ext; funext sig1 η1
              exact hOn2 η1
            rw [hcomp]; exact hhere
          | there η' =>
            have hprev := hMap_prev η'
            change E_t.get (ρ_prev.apply η') =
              entryMapHead ρ_cur (((d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d1.apply E_0) |>.get η').map (.step .refl))
            rw [entry_map_eq_mapHead, entryMapHead_comp]
            have hren : ρ_cur.comp (Sigs.Prefix.step .refl).toHeadRen = ρ_prev := by
              apply HeadRen.ext; funext sig1 η1; rfl
            rw [hren]; exact hprev
        · exact hOn1 η
        · cases η with
          | here => rfl
          | there η' => exact hOn2 η'
    have hMap2_into_21 : EnvMap (d2.apply E_0)
        ((d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d2.apply E_0))
        pre12.sigs.toHeadRen := EnvMap.ofPrefix pre12
    have hAgree : ∀ {sig} (η : Head ζ_0 sig),
        (d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.2.apply (η.map d1.prefixSigs) =
        pre12.sigs.toHeadRen.apply (η.map d2.prefixSigs) := fun η => by
      have hc := hComm1_21 η
      simpa [pre12, DeltaEntries.prefixEnv_sigs] using hc
    obtain ⟨ρ, hMap_12_21, hOn1, hOn2⟩ := hLift hMap1_21 d2 hMap2_into_21 hAgree
    refine ⟨hE12, hE21, ρ, hMap_12_21, hOn1, fun η => ?_, fun η => ?_⟩
    · simpa [pre12, DeltaEntries.prefixEnv_sigs] using hOn2 η
    · rw [hOn1 (η.map d1.prefixSigs)]
      have hc := hAgree η
      simpa [pre12, DeltaEntries.prefixEnv_sigs] using hc
  obtain ⟨hEAB, hEBA, ρ1, hM1, hOnA1, hOnB1, hC1⟩ := hSwapAux δA hA δB hB hE₀
  obtain ⟨_, _, ρ2, hM2, hOnB2, hOnA2, hC2⟩ := hSwapAux δB hB δA hA hE₀
  have hInv1 : ∀ {sig} (η : Head (δB.transport (δA.prefixEnv E₀).sigs.toHeadRen).1 sig),
      ρ2.apply (ρ1.apply η) = η := fun η => by
    rcases δB.transport_head_dichotomy (E' := δA.apply E₀) η with ⟨ηA, rfl⟩ | ⟨ηB, rfl, _⟩
    · have h1 := hOnA1 ηA
      rw [← DeltaEntries.prefixEnv_sigs (E₀ := δA.apply E₀)] at h1
      rw [h1]
      simpa [DeltaEntries.prefixEnv_sigs] using hOnA2 ηA
    · rw [hOnB1, hOnB2]
  have hInv2 : ∀ {sig} (η : Head (δA.transport (δB.prefixEnv E₀).sigs.toHeadRen).1 sig),
      ρ1.apply (ρ2.apply η) = η := fun η => by
    rcases δA.transport_head_dichotomy (E' := δB.apply E₀) η with ⟨ηB, rfl⟩ | ⟨ηA, rfl, _⟩
    · have h2 := hOnB2 ηB
      rw [← DeltaEntries.prefixEnv_sigs (E₀ := δB.apply E₀)] at h2
      rw [h2]
      simpa [DeltaEntries.prefixEnv_sigs] using hOnB1 ηB
    · rw [hOnA2, hOnA1]
  exact ⟨hEAB, hEBA, ρ1, ρ2, hM1,
    fun h => by simpa [hInv1] using congrArg ρ2.apply h,
    hM2,
    fun h => by simpa [hInv2] using congrArg ρ1.apply h,
    hInv1, hInv2, hC1, hC2⟩

/-! ### 5. `parse.artifact.replay` Decomposition & `import_hashed_artifact` Coupling -/

/-- Exact loop invariant for `parse.artifact.replay_loop`: appends each imported `Installed.rows`
in slice order. -/
theorem replay_loop_spec
    (imports : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)) :
    ∀ (acc : alloc.vec.Vec parse.artifact.InstalledRows) (i : Usize)
      (out : alloc.vec.Vec parse.artifact.InstalledRows),
      parse.artifact.replay_loop imports acc i = Result.ok out →
      out.val = acc.val ++ (imports.val.drop i.val).map (·.rows) := by
  partial_induct parse.artifact.replay_loop
  intro loop ih acc i out h
  dsimp only at h
  by_cases hlt : i < alloc.vec.Vec.len imports
  · simp only [hlt, ↓reduceIte] at h
    have hltNat : i.val < imports.val.length := by
      have h1 : i.val < (alloc.vec.Vec.len imports).val := hlt
      have h2 : (alloc.vec.Vec.len imports).val = imports.val.length := by simp [alloc.vec.Vec.len]
      omega
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hrec := ih acc1 i1 out h
    have haEq : imports.val[i.val] = a := by
      rw [alloc.vec.Vec.index_slice_index] at ha
      unfold alloc.vec.Vec.index_usize at ha
      cases hg : imports.val[i.val]? with
      | none =>
        rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at ha
        exact absurd ha (by simp)
      | some y =>
        rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at ha
        cases Result.ok_injective ha
        exact Option.some.inj ((List.getElem?_eq_getElem hltNat).symm.trans hg)
    have hi1Val : i1.val = i.val + 1 := by
      have hadd := UScalar.add_equiv i 1#usize
      rw [hi1] at hadd; simp only [Result.match.ok] at hadd
      have h1v : (1#usize).val = 1 := rfl; omega
    have hacc1 : acc1.val = acc.val ++ [a.rows] := vec_push_val_eq_m4 hpush
    rw [hrec, hacc1, hi1Val, List.append_assoc, List.singleton_append, ← haEq]
    congr 1
    rw [List.drop_eq_getElem_cons hltNat]
    rfl
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : imports.val.length ≤ i.val := by
      have h1 : ¬ (i.val < (alloc.vec.Vec.len imports).val) := hlt
      have h2 : (alloc.vec.Vec.len imports).val = imports.val.length := by simp [alloc.vec.Vec.len]
      omega
    rw [List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]

/-- **Structural Replay Decomposition (`parse.artifact.replay`):**
every successful `parse.artifact.replay` executes the full seven-stage wire pipeline:
1. `manifest.read_references`,
2. `replay_loop` extracting `imported.val = refs.val.map (·.rows)`,
3. `arena.read_tables`,
4. `decls.read_directory`,
5. `arena.read_terms`,
6. `decls.read_blocks`,
7. `wire.Reader.end` proving exact wire consumption (`reader5.remaining.val = []`),
   plus `literal_dependencies` validation when string or nat literals were used! -/
theorem replay_steps_spec
    {inp inp' : parse.Input} {reader : parse.artifact.wire.Reader}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec ((Array U8 32#usize) × U32)}
    (h : parse.artifact.replay inp reader module prov = Result.ok (.Ok (rows, addresses), inp')) :
    ∃ refs reader1 imported rows0 input1 reader2 rows1 input2 reader3 rows2 dir
      input3 reader4 needs literals reader5,
      parse.artifact.manifest.read_references reader inp module = Result.ok (.Ok refs, reader1) ∧
      imported.val = refs.val.map (·.rows) ∧
      parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = Result.ok rows0 ∧
      parse.artifact.arena.read_tables inp reader1 (alloc.vec.Vec.deref imported) rows0 =
        Result.ok (.Ok (), input1, reader2, rows1) ∧
      parse.artifact.decls.read_directory input1 reader2 (alloc.vec.Vec.deref imported) rows1 prov =
        Result.ok (.Ok dir, input2, reader3, rows2) ∧
      parse.artifact.arena.read_terms input2 reader3 (alloc.vec.Vec.deref imported) rows2
        (alloc.vec.Vec.deref dir.blocks) (alloc.vec.Vec.deref dir.arities) =
        Result.ok (.Ok (needs, literals), input3, reader4, rows) ∧
      parse.artifact.decls.read_blocks input3 reader4 (alloc.vec.Vec.deref imported) rows dir
        (alloc.vec.Vec.deref needs) = Result.ok (.Ok (), inp', reader5) ∧
      reader5.remaining.val = [] ∧
      addresses = dir.addresses ∧
      (literals.string = true →
        ∃ s7, lift (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok s7 ∧
          parse.Input.literal_dependencies inp' s7 = Result.ok (.Ok ())) ∧
      (literals.string = false → literals.nat = true →
        ∃ s7, lift (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok s7 ∧
          parse.Input.literal_dependencies inp' s7 = Result.ok (.Ok ())) := by
  unfold parse.artifact.replay at h
  obtain ⟨⟨r0, reader1⟩, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok refs =>
    obtain ⟨imported, himp, h⟩ := bind_eq_ok h
    have himpVal : imported.val = refs.val.map (·.rows) := by
      have hrl := replay_loop_spec refs (alloc.vec.Vec.with_capacity _ _) 0#usize imported himp
      simpa [alloc.vec.Vec.with_capacity] using hrl
    obtain ⟨rows0, hrows0, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, input1, reader2, rows1⟩, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨⟨r2, input2, reader3, rows2⟩, hr2, h⟩ := bind_eq_ok h
      cases r2 with
      | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok dir =>
        obtain ⟨⟨r3, input3, reader4, rows3⟩, hr3, h⟩ := bind_eq_ok h
        cases r3 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok val2 =>
          rcases val2 with ⟨needs, literals⟩
          obtain ⟨⟨r4, input4, reader5⟩, hr4, h⟩ := bind_eq_ok h
          cases r4 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok _ =>
            obtain ⟨r5, hr5, h⟩ := bind_eq_ok h
            cases r5 with
            | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
            | Ok _ =>
              have hEnd : reader5.remaining.val = [] := by
                unfold parse.artifact.wire.Reader.end at hr5
                obtain ⟨b, hb, hr5⟩ := bind_eq_ok hr5
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hr5
                  obtain ⟨_, -, hr5⟩ := bind_eq_ok hr5; cases Result.ok_injective hr5
                | true =>
                  unfold core.slice.Slice.is_empty at hb
                  simpa using Result.ok_injective hb
              cases hstr : literals.string with
              | true =>
                simp only [hstr, ↓reduceIte] at h
                obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                obtain ⟨r6, hr6, h⟩ := bind_eq_ok h
                cases r6 with
                | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok _ =>
                  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hpair)
                  exact ⟨refs, reader1, imported, rows0, input1, reader2, rows1, input2, reader3,
                    rows2, dir, input3, reader4, needs, literals, reader5,
                    hr0, himpVal, hrows0, hr1, hr2, hr3, hr4, hEnd, rfl,
                    (fun _ => ⟨s7, hs7, hr6⟩), fun hc => by rw [hstr] at hc; cases hc⟩
              | false =>
                simp only [hstr, Bool.false_eq_true, ↓reduceIte] at h
                cases hnat : literals.nat with
                | true =>
                  simp only [hnat, ↓reduceIte] at h
                  obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                  obtain ⟨r6, hr6, h⟩ := bind_eq_ok h
                  cases r6 with
                  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hpair)
                    exact ⟨refs, reader1, imported, rows0, input1, reader2, rows1, input2, reader3,
                      rows2, dir, input3, reader4, needs, literals, reader5,
                      hr0, himpVal, hrows0, hr1, hr2, hr3, hr4, hEnd, rfl,
                      (fun hc => by rw [hstr] at hc; cases hc), fun _ _ => ⟨s7, hs7, hr6⟩⟩
                | false =>
                  simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hpair)
                  exact ⟨refs, reader1, imported, rows0, input1, reader2, rows1, input2, reader3,
                    rows2, dir, input3, reader4, needs, literals, reader5,
                    hr0, himpVal, hrows0, hr1, hr2, hr3, hr4, hEnd, rfl,
                    (fun hc => by rw [hstr] at hc; cases hc), fun _ hc => by rw [hnat] at hc; cases hc⟩

/-- **Headline Theorem (`parse.artifact.Input.import_hashed_artifact` Tight Framing):**
verifies:
1. Hash mismatch refuses immediately with `inp' = inp` before touching any state.
2. `resolve_imports` or `manifest.read` failures refuse with `inp' = inp`.
3. On `.Ok prov`, the hash matches `expected_hash`, `open_module_artifact` opened nested
   `publication` and `module` checkpoints, `parse.artifact.replay` replayed the section,
   `commit_artifact_checkpoint` committed `cp.module`, `views.artifacts` registered the exact
   `Installed` record at `module.index`, and `commit_artifact_checkpoint` committed `cp.publication`,
   settling **`mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed)` directly
   on `inp'`**, `inp'.transaction = cp.publication.parent`, `inp'.transaction_failed = false`, and
   `inp'.views.current = none`.
4. On `.Err e`, every branch carries its exact preceding witness chain. -/
theorem import_hashed_artifact_frame (hArc : ArcGetMutLaw)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {bytes : Slice U8} {expected_hash : Array U8 32#usize} {hasher : H}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.import_hashed_artifact inst inp module bytes expected_hash hasher =
      Result.ok (r, inp')) :
    (∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
      actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ prov, r = .Ok prov →
      ∃ actual_hash imports reader1 cp self1 self2, ∃ (self3 : parse.Input), ∃ rows addresses nameArc m,
        inst.hash hasher bytes = Result.ok actual_hash ∧
        actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Ok (), self3) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self3.views.artifacts module.index installed = Result.ok m ∧
        mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self3 with views := { self3.views with artifacts := m } } cp.publication = Result.ok (.Ok (), inp') ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        inp'.views.current = none) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ actual_hash imports prov reader1 e2,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e2, inp')) ∨
      (∃ actual_hash imports prov reader1 cp self1 self2 eRep rRb,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Err eRep, self2) ∧
        parse.artifact.Input.rollback_module_artifact self2 cp = Result.ok (rRb, inp')) ∨
      (∃ actual_hash imports prov reader1 cp self1 self2 rows addresses self3 e3 rRb,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Err e3, self3) ∧
        parse.transaction.Input.rollback self3 cp.publication = Result.ok (rRb, inp')) ∨
      (∃ actual_hash imports prov reader1 cp self1 self2 rows addresses self3 nameArc m e4,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Ok (), self3) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self3.views.artifacts module.index installed = Result.ok m ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self3 with views := { self3.views with artifacts := m } } cp.publication = Result.ok (.Err e4, inp'))) := by
  unfold parse.artifact.Input.import_hashed_artifact at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  rw [u8_array_ne, bind_ok] at h
  by_cases hne : a ≠ expected_hash
  · have hdt : decide (a ≠ expected_hash) = true := decide_eq_true hne
    rw [hdt] at h
    simp only [↓reduceIte] at h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ _ _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  · have haEq : a = expected_hash := Classical.not_not.mp hne
    have hNoMismatch : ∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
        actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp := by
      intro actual_hash hact hdiff
      have heq := Result.ok_injective (ha.symm.trans hact)
      exact (hdiff (heq.symm.trans haEq)).elim
    have hdf : decide (a ≠ expected_hash) = false := decide_eq_false hne
    rw [hdf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hNoMismatch, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
    | Ok imports =>
      simp only [parse.artifact.wire.Reader.new, bind_ok] at h
      obtain ⟨⟨r1, reader1⟩, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hNoMismatch, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
      | Ok prov =>
        obtain ⟨⟨r2, self1⟩, hopen, h⟩ := bind_eq_ok h
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hNoMismatch, (fun _ hc => by cases hc),
            fun _ _ => .inr (.inl ⟨a, imports, prov, reader1, e2, ha, haEq, hr0, hr1, hopen⟩)⟩
        | Ok cp =>
          obtain ⟨⟨rRep, self2⟩, hrep, h⟩ := bind_eq_ok h
          cases rRep with
          | Err eRep =>
            obtain ⟨⟨rRb, self3⟩, hrb, h⟩ := bind_eq_ok h
            cases rRb with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2, eRep, .Ok (),
                  ha, haEq, hr0, hr1, hopen, hrep, hrb⟩))⟩
            | Err eRb =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2, eRep, .Err eRb,
                  ha, haEq, hr0, hr1, hopen, hrep, hrb⟩))⟩
          | Ok resRep =>
            rcases resRep with ⟨rows, addresses⟩
            obtain ⟨⟨r3, self3⟩, hcmMod, h⟩ := bind_eq_ok h
            cases r3 with
            | Err e3 =>
              obtain ⟨⟨rRb, self4⟩, hrb, h⟩ := bind_eq_ok h
              cases rRb with
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2,
                    rows, addresses, self3, e3, .Ok (), ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hrb⟩)))⟩
              | Err eRb =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2,
                    rows, addresses, self3, e3, .Err eRb, ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hrb⟩)))⟩
            | Ok _ =>
              obtain ⟨nameArc, hnameArc, h⟩ := bind_eq_ok h
              simp only [lift, alloc.sync.Arc.new, bind_ok] at h
              obtain ⟨m, hins, h⟩ := bind_eq_ok h
              obtain ⟨⟨r4, self4⟩, hcmPub, h⟩ := bind_eq_ok h
              cases r4 with
              | Err e4 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inr ⟨a, imports, prov, reader1, cp, self1, self2,
                    rows, addresses, self3, nameArc, m, e4, ha, haEq, hr0, hr1, hopen, hrep,
                    hcmMod, hnameArc, hins, hcmPub⟩)))⟩
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨_, _, _, _, _, _, _, _, hPubCur, _, _, _, _, _⟩ :=
                  (open_module_artifact_frame hopen).2.2.1 cp rfl
                obtain ⟨inpP1, inpP2, closesP, hflP, _, hclTP, hclFP, _, hcmV, _, _, _, _, htx', htf', _⟩ :=
                  (commit_artifact_checkpoint_frame hArc hcmPub).1 rfl
                let installed : parse.artifact.Installed :=
                  parse.artifact.Installed.mk nameArc expected_hash module.toolchain prov imports.direct
                    (parse.artifact.InstalledRows.Owned rows addresses)
                have hLookM : mapGetInstalled m module.index = Result.ok (some installed) := by
                  have hmg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
                    core.clone.CloneU32 lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hins module.index
                  simpa [mapGetInstalled] using hmg
                have hArtP1 : inpP1.views = { self3.views with artifacts := m } := (flush_frame_fields hflP).1
                have hArtP2 : inpP2.views.artifacts = m := by
                  cases hcl0 : closesP with
                  | false => rw [hclFP hcl0, hArtP1]
                  | true =>
                    have hrest := hclTP hcl0
                    unfold parse.views.Input.restore_partial_definitions at hrest
                    obtain ⟨b0, -, hrest⟩ := bind_eq_ok hrest
                    cases b0 with
                    | false => cases Result.ok_injective hrest; rw [hArtP1]
                    | true =>
                      obtain ⟨⟨mv1, ev1⟩, hmv1, hrest⟩ := bind_eq_ok hrest
                      have hmv1Art : mv1.artifacts = inpP1.views.artifacts := by
                        unfold parse.views.ModuleViews.restore_partial_definitions at hmv1
                        iterate 2 obtain ⟨_, -, hmv1⟩ := bind_eq_ok hmv1
                        have hmv1Eq := (Prod.mk.inj (Result.ok_injective hmv1)).1
                        rw [← hmv1Eq]
                      unfold parse.transaction.Input.clear_checking_stores at hrest
                      iterate 2 obtain ⟨_, -, hrest⟩ := bind_eq_ok hrest
                      cases Result.ok_injective hrest; rw [hmv1Art, hArtP1]
                have hLookOut : mapGetInstalled self4.views.artifacts module.index = Result.ok (some installed) := by
                  have hvag := (views_commit_spec hcmV).2.1.2.2.2.2.2.1 module.index
                  rw [hvag, hArtP2]; exact hLookM
                refine ⟨hNoMismatch, fun p hp => ?_, fun _ hc => by cases hc⟩
                cases core.result.Result.Ok.inj hp
                exact ⟨a, imports, reader1, cp, self1, self2, self3, rows, addresses, nameArc, m,
                  ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hnameArc, hins, hLookOut, hcmPub, htx', htf',
                  ((views_commit_spec hcmV).2.2.1 hPubCur).1⟩

/-- **End-to-End Constructive `M4InputCoupled` Theorem for `parse.artifact.Input.import_hashed_artifact`:**
connects `import_hashed_artifact` directly to `open_module_artifact_coupled`, `replay_steps_spec`,
`replay_delta_envMap_sound`, `replayBindingTableAt_spec`, `replayRuleSet`, `commit_artifact_checkpoint_coupled`,
and `views_insert_artifact_coupled` — **CONSTRUCTING `T_after := replayTarget ...` and DERIVING
`M4InputCoupled self2 T_after` and `M4InputCoupled inp' T_after`** (with NO caller assumption
`M4InputCoupled self2 T_after`!):
- Hash mismatch refuses immediately with `inp' = inp` and `M4InputCoupled inp' T`.
- On `.Ok prov`, given the well-formed source section `(δ, hδ, B_src, ρ, hMap, hInj, φ, FreshOcc)`
  and `ArtifactReplayCodecPremise` (concrete Rust-level effect of `read_tables`/`read_directory`/
  `read_terms`/`read_blocks` on `(self1 → self2)`), derives:
  1. `EnvWF T_after.base.E` and `EnvMap (δ.apply E_dep) T_after.base.E ρ'` (for `DefeqR`/`TypeEqR`
     transport via `replayRuleSet`),
  2. `BindingTableExtends T.base.B T_after.base.B pre_out` and `BindingTableMapAt B_src T_after.base.B ρ' φ`
     (for `exprDenotes_mapHead_placed`),
  3. **`M4InputCoupled self2 T_after` AND `M4InputCoupled inp' T_after`**,
  4. **`mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed)` directly on `inp'`**,
  5. end-to-end **`EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps`** and
     **`ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps`**, and
  6. exact 7-stage wire consumption (`reader5.remaining.val = []`), `inp'.views.current = none`,
     `inp'.transaction = cp.publication.parent`, and `inp'.transaction_failed = false`. -/
theorem import_hashed_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {bytes : Slice U8} {expected_hash : Array U8 32#usize} {hasher : H}
    {T : M4Target}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.import_hashed_artifact inst inp module bytes expected_hash hasher =
      Result.ok (r, inp')) :
    (∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
      actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp ∧ M4InputCoupled inp' T) ∧
    (∀ prov, r = .Ok prov →
      ∃ actual_hash imports reader1 cp self1 self2 rows addresses nameArc,
        inst.hash hasher bytes = Result.ok actual_hash ∧
        actual_hash = expected_hash ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        M4InputCoupled self1 T ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        (∃ refs rdr1 imported rows0 i1 rdr2 rws1 i2 rdr3 rws2 dir i3 rdr4 needs literals rdr5,
          parse.artifact.manifest.read_references reader1 self1 module = Result.ok (.Ok refs, rdr1) ∧
          imported.val = refs.val.map (·.rows) ∧
          parse.artifact.decls.read_blocks i3 rdr4 (alloc.vec.Vec.deref imported) rows dir
            (alloc.vec.Vec.deref needs) = Result.ok (.Ok (), self2, rdr5) ∧
          rdr5.remaining.val = [] ∧
          addresses = dir.addresses ∧
          (literals.string = true →
            ∃ s7, lift (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok s7 ∧
              parse.Input.literal_dependencies self2 s7 = Result.ok (.Ok ())) ∧
          (literals.string = false → literals.nat = true →
            ∃ s7, lift (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok s7 ∧
              parse.Input.literal_dependencies self2 s7 = Result.ok (.Ok ())) ∧
          parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = Result.ok rows0 ∧
          parse.artifact.arena.read_tables self1 rdr1 (alloc.vec.Vec.deref imported) rows0 =
            Result.ok (.Ok (), i1, rdr2, rws1) ∧
          parse.artifact.decls.read_directory i1 rdr2 (alloc.vec.Vec.deref imported) rws1 prov =
            Result.ok (.Ok dir, i2, rdr3, rws2) ∧
          parse.artifact.arena.read_terms i2 rdr3 (alloc.vec.Vec.deref imported) rws2
            (alloc.vec.Vec.deref dir.blocks) (alloc.vec.Vec.deref dir.arities) =
            Result.ok (.Ok (needs, literals), i3, rdr4, rows)) ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        inp'.views.current = none ∧
        (∀ {ζ_dep ζ_src : Sigs} {E_dep : Env ζ_dep} {ρ : HeadRen ζ_dep T.base.ζ},
          EnvWF T.base.E → EnvMap E_dep T.base.E ρ → ∀ (hInj : ρ.Injective)
          (δ : DeltaEntries ζ_dep ζ_src), DeltaWF E_dep δ →
          ∀ {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
          (B_src : BindingTable (δ.apply E_dep) pre_src)
          (φ : U32 → U32) (FreshOcc : Occurrence → Prop)
          (hFreshDisj : ∀ occ, FreshOcc occ → T.base.B.coord occ = none)
          (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
            ∀ rc_r : RoleCoord (ζ := T.base.ζ),
              roleCoordMapHead (δ.transport ρ).2.2 rc ≠
                rc_r.map ((δ.transport ρ).2.1.prefixEnv T.base.E).sigs),
          ArtifactReplayCodecPremise T δ B_src φ FreshOcc self1 self2 →
          let T_after := replayTarget T δ B_src φ hInj FreshOcc hFreshDisj hFreshHead
          let pre_out := (δ.transport ρ).2.1.prefixEnv T.base.E
          let ρ' := (δ.transport ρ).2.2
          EnvWF T_after.base.E ∧
          EnvMap (δ.apply E_dep) T_after.base.E ρ' ∧
          ρ'.Injective ∧
          BindingTableExtends T.base.B T_after.base.B pre_out ∧
          (∀ K_recv K_src,
            MapsToHeadRen K_recv pre_out.sigs.toHeadRen (replayRuleSet (E_recv := T.base.E) δ K_recv K_src) ∧
            MapsToHeadRen K_src ρ' (replayRuleSet (E_recv := T.base.E) δ K_recv K_src)) ∧
          M4InputCoupled self2 T_after ∧
          M4InputCoupled inp' T_after ∧
          (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
          (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps))) := by
  obtain ⟨hMis, hOk, _⟩ := import_hashed_artifact_frame hArc inst h
  refine ⟨fun actual_hash hact hne => by
    obtain ⟨he, heq⟩ := hMis actual_hash hact hne
    exact ⟨he, heq, heq ▸ hC⟩, fun prov hprov => ?_⟩
  obtain ⟨a, imports, reader1, cp, self1, self2, self3, rows, addresses, nameArc, m,
    ha, haEq, _, _, hopen, hrep, hcmMod, hnameArc, hins, hLookOut, hcmPub, htx', htf', hcur'⟩ := hOk prov hprov
  obtain ⟨selfA, _, hC1, hrt1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hJ1, hVJ1, _⟩ :=
    (open_module_artifact_coupled hArc hMapErr hMapErrOk hj hp hpb hC hopen).2.2.1 cp rfl
  obtain ⟨refs, rdr1, imported, rows0, i1, rdr2, rws1, i2, rdr3, rws2, dir, i3, rdr4, needs,
    literals, rdr5, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := replay_steps_spec hrep
  refine ⟨a, imports, reader1, cp, self1, self2, rows, addresses, nameArc,
    ha, haEq, hopen, hC1, hrep,
    ⟨refs, rdr1, imported, rows0, i1, rdr2, rws1, i2, rdr3, rws2, dir, i3, rdr4, needs,
      literals, rdr5, s1, s2, s7, s8, s9, s10, s11, s3, s4, s5, s6⟩,
    hLookOut, htx', htf', hcur', ?_⟩
  intro ζ_dep ζ_src E_dep ρ hRecvWF hMap hInj δ hδ pre_src B_src φ FreshOcc hFreshDisj hFreshHead hCodec
  dsimp only
  obtain ⟨_, hOutWF, hOutMap, hInjOut, _, _, _, _⟩ := replay_delta_envMap_sound hRecvWF hMap δ hδ
  obtain ⟨hBExt, _, hBFreshRes, _⟩ :=
    replayBindingTableAt_spec δ T.base.B B_src φ hInj FreshOcc hFreshDisj hFreshHead
  obtain ⟨hrt2, _, htf2, hj2, hp2, hpb2, hlive2, hgenLe2, hst2, hchk2, hok2, hlw2, hinst2, hnt2,
    hJRep, hVJRep, rows2, ctx2, hEff2, hE2, hkn2, hPmc2, hVrc2, hFp2, hCovRaw2⟩ := hCodec
  have hrtC1 : self1.root = T.isRoot := by
    obtain ⟨_, _, hr, _⟩ := hC1; exact hr
  have hC2 : M4InputCoupled self2 (replayTarget T δ B_src φ hInj FreshOcc hFreshDisj hFreshHead) := by
    refine ⟨rows2, ctx2, hrt2.trans hrtC1, hok2, hlw2, hinst2, hnt2, hEff2, hlive2, hgenLe2,
      hE2, hkn2, hPmc2, hVrc2, hFp2,
      by unfold PendingBatchOK; rw [hpb2]; exact hp2,
      (fun _ s hs => by rw [hst2] at hs; cases hs),
      hchk2,
      (fun job hj0 => by rw [hj2] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hj2] at hj1; cases hj1), ?_⟩
    simp only [htf2, ↓reduceIte]
    intro n d hr hu hp0
    rcases hCovRaw2 n d hr hu hp0 with ⟨occ, hocc⟩ | ⟨n_s, occ, rfl, hresS, hfS⟩
    · exact .inl ⟨occ, hBExt.resolve_mono n occ hocc⟩
    · exact .inl (hBFreshRes n_s occ hresS hfS)
  obtain ⟨hC3, _, _, _, _, hp3, hpb3, hj3, _, _, _, _, _, hJ3, hVJ3, _⟩ :=
    (commit_artifact_checkpoint_coupled hArc hMapErr hMapErrOk hj2 hp2 hpb2 hC2 hcmMod).1 rfl
  obtain ⟨_, _, hC3m, _, hJ3m, hVJ3m⟩ := views_insert_artifact_coupled hins hC3
  obtain ⟨hC4, _, _, _, _, _, _, _, _, _, _, _, _, hJ4, hVJ4, _⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { self3 with views := { self3.views with artifacts := m } })
      hArc hMapErr hMapErrOk hj3 hp3 hpb3 hC3m hcmPub).1 rfl
  exact ⟨hOutWF, hOutMap, hInjOut hInj, hBExt,
    fun K_recv K_src => ⟨replayRuleSet_maps_recv δ K_recv K_src, replayRuleSet_maps_src δ K_recv K_src⟩,
    hC2, hC4,
    fun snaps hJ0 => hJ4 snaps inp.env (hJ3m _ (hJ3 (snaps ++ [inp.env]) selfA.env (hJRep _ (hJ1 snaps hJ0)))),
    fun vsnaps hVJ0 => hVJ4 vsnaps inp.views (hVJ3m _ (hVJ3 (vsnaps ++ [inp.views]) selfA.views (hVJRep _ (hVJ1 vsnaps hVJ0))))⟩

#print axioms views_clear_view_spec
#print axioms views_begin_spec
#print axioms views_commit_spec
#print axioms views_rollback_general
#print axioms views_rollback_no_mod
#print axioms finish_any_result_preserves
#print axioms m4_input_rollback_coupled
#print axioms rollback_module_artifact_coupled
#print axioms m4_views_context_coupled
#print axioms m4_flush_idle_coupled
#print axioms m4_flush_nonempty_coupled
#print axioms m4_flush_err_coupled
#print axioms m4_views_register_spec
#print axioms m4_install_safe_in_view_coupled
#print axioms m4_declare_safe_in_view_coupled
#print axioms m4_checkpoint_coupled
#print axioms m4_commit_checkpoint_coupled
#print axioms m4_commit_checkpoint_nonempty_coupled
#print axioms commit_artifact_checkpoint_frame
#print axioms commit_artifact_checkpoint_coupled
#print axioms commit_artifact_checkpoint_nonempty_coupled
#print axioms enter_module_view_views_journaled
#print axioms open_module_artifact_frame
#print axioms open_module_artifact_coupled
#print axioms begin_module_artifact_frame
#print axioms begin_module_artifact_coupled
#print axioms views_insert_artifact_coupled
#print axioms views_take_installed_blocks_coupled
#print axioms commit_hashed_artifact_frame
#print axioms commit_hashed_artifact_coupled
#print axioms commit_hashed_artifact_nonempty_coupled
#print axioms m4_nonempty_in_view_declare_flush_commit_chain
#print axioms m4_nonempty_flush_err_poisoned_and_rollback_recovery
#print axioms encode_rows_and_hash_spec
#print axioms artifact_writer_slice_envMap
#print axioms commit_hashed_artifact_writer_slice_sound
#print axioms replay_delta_envMap_sound
#print axioms replayBindingTableAt_spec
#print axioms replayBindingTable_spec
#print axioms replay_swap_independent_modules
#print axioms replay_steps_spec
#print axioms import_hashed_artifact_frame
#print axioms import_hashed_artifact_coupled

end Layered.Check
