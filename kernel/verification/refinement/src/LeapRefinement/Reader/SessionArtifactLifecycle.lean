module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionFinishRead
public import LeapRefinement.Reader.SessionInputBacking
public import LeapRefinement.Reader.SessionIndexRollback

/-!
# Outer Artifact Import Lifecycle (`open_module_artifact`, `rollback_module_artifact`, `commit_artifact_checkpoint`)

Packages the combined session invariant `SessionArtifactInv` and proves normal-return preservation
across the outer artifact import lifecycle and its supporting transaction/view bridges:

- `SessionArtifactInv`: packages `SessionCoreWF`, `SessionArenaFlatOK` (both name arenas),
  `SessionArenaBackingWF` (both name arenas), `SessionViewsCopiesInv`, `SessionNameInternFrames`,
  and `SessionIndexNestedWF`.
- `parse_transaction_checkpoint_len_index_eq`, `parse_transaction_commit_checkpoint_arena_len_eq`,
  and `parse_views_enter_module_view_index_maps_eq`: arena-length and index-map bridges across
  `checkpoint`, `commit_checkpoint`, and `enter_module_view`.
- `parse_views_committed_display_name_bounded` and `parse_views_artifacts_update_inv`: display-name
  bound lookup via `views.copy_of` and definitional preservation across `views.artifacts` updates.
- `parse_artifact_commit_artifact_checkpoint_inv`, `parse_artifact_rollback_module_artifact_inv`,
  and `parse_artifact_open_module_artifact_inv`: full `Ok` and `Err` frame-stack, length, and
  index-snapshot preservation across `commit_artifact_checkpoint`, `rollback_module_artifact`, and
  `open_module_artifact`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open LeapRefinement.Reader.SessionFinishRead
open LeapRefinement.Reader.SessionIndexRollback
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

/-! ## Section 1: Combined Session Invariant -/

/-- Combined session invariant threaded across artifact module lifecycle operations
(`open_module_artifact`, `rollback_module_artifact`, `commit_artifact_checkpoint`). -/
def SessionArtifactInv (self : Kernel.parse.Input)
    (bs niBs : List Nat) (snaps : SessionIndexSnaps) : Prop :=
  SessionCoreWF self ∧
  SessionArenaFlatOK self.env.names ∧
  SessionArenaFlatOK self.env.name_keys ∧
  SessionArenaBackingWF self.env.names ∧
  SessionArenaBackingWF self.env.name_keys ∧
  SessionViewsCopiesInv self bs ∧
  SessionNameInternFrames self.env.name_intern niBs ∧
  SessionIndexNestedWF self snaps

/-! ## Section 2: Private Helpers -/

private theorem if_eq_ok_sal {A : Type} {P : Prop} [Decidable P] {t e : Result A} {x : A}
    (h : (if P then t else e) = .ok x) : (P ∧ t = .ok x) ∨ (¬ P ∧ e = .ok x) := by
  by_cases hP : P
  · exact Or.inl ⟨hP, by simpa [hP] using h⟩
  · exact Or.inr ⟨hP, by simpa [hP] using h⟩

private theorem indexMap_begin_L_eq_sal {m m' : Kernel.parse.IndexMap}
    (h : Kernel.parse.IndexMap.begin m = .ok m') :
    L m' = L m := by
  unfold Kernel.parse.IndexMap.begin at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases hu : m.undo with
  | none =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    rfl
  | some _ =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    rfl

private theorem optionCompactNameInternWF_mono_sal
    {c : Option Kernel.env.CompactNameIntern} {b1 b2 : Nat}
    (hc : OptionCompactNameInternWF c b1) (hle : b1 ≤ b2) :
    OptionCompactNameInternWF c b2 := by
  cases c with
  | none => trivial
  | some cni =>
    refine ⟨hc.1, fun p hp hne => Nat.lt_of_lt_of_le (hc.2 p hp hne) hle⟩

/-- Normal-return preservation across `parse.transaction.Input.rollback` under `SessionArtifactInv`
with independent copies (`bs`) and name-intern (`niBs`) frame stacks. -/
theorem parse_transaction_rollback_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hinv : SessionArtifactInv self (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE)]⟩)
    (hpos : 0 < cp.names.val)
    (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (hbound : ∀ idx v, savedMapN idx = some v → v.val < cp.names.val)
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (r = .Ok () →
      SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen self'.env.names = cp.names.val ∧
      self'.clique = none ∧
      L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
      L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
      L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∧
    (∀ e, r = .Err e → self' = self) := by
  rcases hinv with ⟨hwf, hfn, hfk, hbN, hbK, hcop, hniF, hidx⟩
  have him : SessionIndexMapRollbackBounded self.names cp.names.val :=
    sessionIndexMapRollbackBounded_of_nested_no_replacements w64 hidx.1 hidx.2.1 hbound
  have hniRB : SessionMapRollbackBounded self.env.name_intern cp.names.val :=
    session_map_pred_frames_to_rollback_bounded hniF
  have hcopRB : cp.views.current.isSome →
      ∀ copies',
        Kernel.storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 self.views.copies = .ok copies' →
        SessionCopiesValuesBounded copies' cp.names.val :=
    fun _ _ hrb => storage_map_rollback_copies_values_bounded hcop.2.1 hrb
  obtain ⟨hwf', hfn', hfk', hwr', hcni', hniErr, hniOk⟩ :=
    parse_transaction_rollback_name_intern_wf w64 hwf hfn hfk hpos hle hniF hcni him hcopRB h
  obtain ⟨_, _, _, _, hcopErr, hcopOk⟩ :=
    parse_transaction_rollback_copies_wf w64 hwf hfn hfk hpos hle hniRB hcni him hcop h
  obtain ⟨hbN', hbK'⟩ :=
    parse_transaction_rollback_arena_backing_wf w64 hwf.1.1 hwf.2.1.1 hbN hbK h
  obtain ⟨hidxOk, hidxErr⟩ :=
    parse_transaction_rollback_index_nested_wf w64 hidx h
  refine ⟨hwr', hcni', ?_, hidxErr⟩
  intro hok
  obtain ⟨hlen', hclq', hniF'⟩ := hniOk hok
  obtain ⟨_, _, hcop'⟩ := hcopOk hok
  obtain ⟨hidx', hLN', hlogN', hLL', hlogL', hLE', hlogE'⟩ := hidxOk hok
  exact ⟨⟨hwf', hfn', hfk', hbN', hbK', hcop', hniF', hidx'⟩,
    hlen', hclq', hLN', hlogN', hLL', hlogL', hLE', hlogE'⟩

/-! ## Section 3: Transaction and View Bridges -/

private theorem checkpoint_after_flush_len_index_eq_sal (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
    L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
    L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs := by
  unfold Kernel.parse.transaction.Input.checkpoint_after_flush at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r2, e⟩, hbt, h⟩
    obtain ⟨_, _, _, _, hlenN2, hlenK2, _, _, _, _⟩ :=
      env_begin_transaction_session_wf w64 hwf.1 hwf.2.1 hfn hfk hwf.2.2.2.2.2.2.2.1 hbt
    cases r2 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hlenN2, hlenK2, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Ok _ =>
      rcases bind_eq_ok h with ⟨im, himN, h⟩
      rcases bind_eq_ok h with ⟨im1, himL, h⟩
      rcases bind_eq_ok h with ⟨im2, himE, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hlenN2, hlenK2,
        indexMap_begin_L_eq_sal himN, logicalGet_begin himN,
        indexMap_begin_L_eq_sal himL, logicalGet_begin himL,
        indexMap_begin_L_eq_sal himE, logicalGet_begin himE⟩

/-- `parse.transaction.Input.checkpoint` preserves `sessionArenaLen` on both name arenas and
preserves `L` and `logicalGet` on all three index maps (`names`, `levels`, `exprs`) across both
`Ok` and `Err` returns. -/
theorem parse_transaction_checkpoint_len_index_eq (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.transaction.Input.checkpoint self = .ok (r, self')) :
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
    L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
    L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs := by
  unfold Kernel.parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
  obtain ⟨hwf1, hfn1, hfk1, _, _⟩ := parse_input_flush_session_wf w64 hwf hfn hfk hfl
  obtain ⟨_, hlenN1, _, _⟩ := parse_input_flush_with_order_views_len w64 hwf hfn hfk hfl
  have hlenK1 : sessionArenaLen self1.env.name_keys = sessionArenaLen self.env.name_keys := by
    rw [hwf1.2.2.1, hlenN1, ← hwf.2.2.1]
  have him1 : IndexMapsEq self self1 := flush_indexMapsEq hfl
  cases r1 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hlenN1, hlenK1,
      congrArg L him1.1.symm, congrArg logicalGet him1.1.symm,
      congrArg L him1.2.1.symm, congrArg logicalGet him1.2.1.symm,
      congrArg L him1.2.2.symm, congrArg logicalGet him1.2.2.symm⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    obtain ⟨hlenN2, hlenK2, hLN2, hlogN2, hLL2, hlogL2, hLE2, hlogE2⟩ :=
      checkpoint_after_flush_len_index_eq_sal w64 hwf1 hfn1 hfk1 h
    exact ⟨hlenN2.trans hlenN1, hlenK2.trans hlenK1,
      hLN2.trans (congrArg L him1.1.symm), hlogN2.trans (congrArg logicalGet him1.1.symm),
      hLL2.trans (congrArg L him1.2.1.symm), hlogL2.trans (congrArg logicalGet him1.2.1.symm),
      hLE2.trans (congrArg L him1.2.2.symm), hlogE2.trans (congrArg logicalGet him1.2.2.symm)⟩

/-- `parse.transaction.Input.commit_checkpoint` preserves `sessionArenaLen` on both `env.names` and
`env.name_keys` across both `Ok` and `Err` returns, transporting any handle bound strictly below
`sessionArenaLen` (including both `parse.artifact.replay` row bounds) unchanged through commit. -/
theorem parse_transaction_commit_checkpoint_arena_len_eq (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys := by
  unfold Kernel.parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨self1, _⟩, hho, h⟩
    have hself1 : self1 = self := by
      split at hho <;> exact (Prod.mk.inj (Result.ok_injective hho)).1.symm
    subst self1
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr p =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hp2 : p.2 = self := by
        split at hs
        · rcases bind_eq_ok hs with ⟨_, _, hs⟩
          split at hs
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs); rfl
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      rw [hp2]
      exact ⟨rfl, rfl⟩
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨r1, self2⟩, hfl, h⟩
      obtain ⟨hwf2, _, _, _, _⟩ := parse_input_flush_session_wf w64 hwf hfn hfk hfl
      obtain ⟨_, hlenN2, _, _⟩ := parse_input_flush_with_order_views_len w64 hwf hfn hfk hfl
      have hlenK2 : sessionArenaLen self2.env.name_keys = sessionArenaLen self.env.name_keys := by
        rw [hwf2.2.2.1, hlenN2, ← hwf.2.2.1]
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hlenN2, hlenK2⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨self3, hrp, h⟩
        have hself3_arenas :
            self3.env.names = self2.env.names ∧ self3.env.name_keys = self2.env.name_keys := by
          split at hrp
          · exact (parse_views_restore_partial_definitions_name_intern_eq hrp).2.2.2
          · cases Result.ok_injective hrp; exact ⟨rfl, rfl⟩
        rcases bind_eq_ok h with ⟨e, hct, h⟩
        obtain ⟨heN, heK, _, _, _, _⟩ := env_commit_transaction_session_wf hct
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨self4, hs4, h⟩
        have hself4_env : self4.env = e := by
          split at hs4
          · rcases bind_eq_ok hs4 with ⟨self5, hcd, hs4⟩
            have hcd_env : self5.env = e := by
              unfold Kernel.parse.Input.clear_dependencies at hcd
              rcases bind_eq_ok hcd with ⟨_, _, hcd⟩
              rcases bind_eq_ok hcd with ⟨_, _, hcd⟩
              cases Result.ok_injective hcd; rfl
            exact (parse_views_refresh_context_views_env_eq hs4).2.1.trans hcd_env
          · cases Result.ok_injective hs4; rfl
        have hself'_env : self'.env = self4.env := by
          dsimp only at h
          rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            rfl
          · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            rfl
        rw [hself'_env, hself4_env, heN, heK, hself3_arenas.1, hself3_arenas.2]
        exact ⟨hlenN2, hlenK2⟩

private theorem enter_module_view_ok_tail_indexMapsEq_sal
    {base self' : Kernel.parse.Input} {b5 b6 : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : (if b5 then
        do
          let self1 ← Kernel.parse.transaction.Input.clear_checking_stores_for_mask base
          let self2 ← Kernel.parse.Input.clear_dependencies self1
          Result.ok (core.result.Result.Ok (), self2)
      else if b6 then
        do
          let self1 ← Kernel.parse.transaction.Input.clear_checking_stores_for_mask base
          let self2 ← Kernel.parse.Input.clear_dependencies self1
          Result.ok (core.result.Result.Ok (), self2)
      else
        do
          let self1 ← Kernel.parse.views.Input.refresh_context base false
          let self2 ← Kernel.parse.Input.clear_dependencies self1
          Result.ok (core.result.Result.Ok (), self2)) = .ok (r, self')) :
    IndexMapsEq base self' := by
  rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨self1, hcm, h⟩
    rcases bind_eq_ok h with ⟨self2, hcd, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at hcm
    exact indexMapsEq_trans (refresh_context_indexMapsEq hcm) (clear_dependencies_indexMapsEq hcd)
  · rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨self1, hcm, h⟩
      rcases bind_eq_ok h with ⟨self2, hcd, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at hcm
      exact indexMapsEq_trans (refresh_context_indexMapsEq hcm) (clear_dependencies_indexMapsEq hcd)
    · rcases bind_eq_ok h with ⟨self1, hrc, h⟩
      rcases bind_eq_ok h with ⟨self2, hcd, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact indexMapsEq_trans (refresh_context_indexMapsEq hrc) (clear_dependencies_indexMapsEq hcd)

/-- `parse.views.Input.enter_module_view` leaves all three session index maps (`names`, `levels`,
`exprs`) unchanged across both `Ok` and `Err` returns. -/
theorem parse_views_enter_module_view_index_maps_eq
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {expose_all : Bool} {expose_private_of : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.Input.enter_module_view self modId modName imports partial_axioms
      expose_all expose_private_of = .ok (r, self')) :
    IndexMapsEq self self' := by
  unfold Kernel.parse.views.Input.enter_module_view at h
  rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        have hp2 : p.2 = self := by
          rcases if_eq_ok_sal hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · cases Result.ok_injective hs
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            rcases if_eq_ok_sal hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · cases Result.ok_injective hs
            · rcases bind_eq_ok hs with ⟨_, _, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs); rfl
        rw [hp2]; exact ⟨rfl, rfl, rfl⟩
      | inl _ =>
        rcases bind_eq_ok h with ⟨s1, hs1, h⟩
        cases s1 with
        | inr p =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          have hp2 : p.2 = self := by
            rcases if_eq_ok_sal hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
            · cases Result.ok_injective hs1
            · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
              rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
              rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
              cases s2 with
              | inl _ => cases Result.ok_injective hs1
              | inr p2 =>
                cases Sum.inr.inj (Result.ok_injective hs1)
                rcases if_eq_ok_sal hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                · cases Result.ok_injective hs2
                · rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                  rcases if_eq_ok_sal hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                  · cases Result.ok_injective hs2
                  · rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    cases Sum.inr.inj (Result.ok_injective hs2); rfl
          rw [hp2]; exact ⟨rfl, rfl, rfl⟩
        | inl _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          · rcases bind_eq_ok h with ⟨⟨r0, mv⟩, _, h⟩
            cases r0 with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
              exact ⟨rfl, rfl, rfl⟩
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨r1, mv1, e⟩, _, h⟩
              rcases bind_eq_ok h with ⟨⟨r2, c⟩, _, h⟩
              rcases bind_eq_ok h with ⟨⟨sel, c1⟩, _, h⟩
              cases sel with
              | Err _ =>
                rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                exact ⟨rfl, rfl, rfl⟩
              | Ok _ =>
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                dsimp only at h
                exact indexMapsEq_trans (b := { self with env := e, views := { c1.2.2 with direct_imports := _ } })
                  ⟨rfl, rfl, rfl⟩ (enter_module_view_ok_tail_indexMapsEq_sal h)

/-! ## Section 4: Display Name Lookup and `views.artifacts` Update -/

/-- `parse.views.Input.committed_display_name` returns a name handle strictly below `bound`
whenever the input handle is `< bound` and `self.views.copy_of` values are bounded by `bound`. -/
theorem parse_views_committed_display_name_bounded
    {self : Kernel.parse.Input} {«name» out : Std.U32} {bound : Nat}
    (hcopy : SessionMapValuesBounded self.views.copy_of bound)
    (hname : «name».val < bound)
    (h : Kernel.parse.views.Input.committed_display_name self «name» = .ok out) :
    out.val < bound := by
  unfold Kernel.parse.views.Input.committed_display_name at h
  rcases bind_eq_ok h with ⟨o, hget, h⟩
  rcases bind_eq_ok h with ⟨o1, hcop, h⟩
  have hout := Result.ok_injective h
  cases o with
  | none =>
    simp only [core.option.OptionShared0T.copied] at hcop
    cases Result.ok_injective hcop
    simp only [core.option.Option.unwrap_or] at hout
    rw [← hout]
    exact hname
  | some v =>
    have hmem : («name», v) ∈ self.views.copy_of.local.contents.entries :=
      storage_map_get_flat_none_mem lawfulEq_u32 hcopy.2 hget
    simp only [core.option.OptionShared0T.copied] at hcop
    cases Result.ok_injective hcop
    simp only [core.option.Option.unwrap_or] at hout
    rw [← hout]
    exact hcopy.1 («name», v) hmem

/-- Updating only `self.views.artifacts` leaves `SessionArtifactInv` unchanged. -/
theorem parse_views_artifacts_update_inv
    {self : Kernel.parse.Input}
    {m : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.parse.artifact.Installed)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps) :
    SessionArtifactInv
      { self with views := { self.views with artifacts := m } } bs niBs snaps :=
  hinv

/-! ## Section 5: Outer Artifact Lifecycle (`commit_artifact_checkpoint`, `rollback_module_artifact`, `open_module_artifact`) -/

/-- Normal-return preservation across `parse.artifact.Input.commit_artifact_checkpoint`:
- Unconditionally preserves `env.written` and `env.compact_name_intern`.
- On `Ok ()`, pops the top checkpoint frame from `bs`, `niBs`, and `snaps` (`SessionArtifactInv`),
  preserves `sessionArenaLen` on both name arenas (transporting any `< sessionArenaLen` handle
  bound, including both `parse.artifact.replay` row bounds), preserves `clique`, and preserves `L`
  and `logicalGet` on all three index maps.
- On `Err _`, either the fallback `rollback` succeeded (popping the top checkpoint frame,
  rewinding `sessionArenaLen self'.env.names` to `cp.names.val`, clearing `clique := none`, and
  restoring `L` and `logicalGet` to the saved snapshot) or the fallback `rollback` also returned
  `Err _` (leaving the top checkpoint frame unpopped, `sessionArenaLen` and `clique` unchanged,
  and `IndexMapsEq self self'`). -/
theorem parse_artifact_commit_artifact_checkpoint_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hinv : SessionArtifactInv self (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE)]⟩)
    (hpos : 0 < cp.names.val)
    (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (hbound : ∀ idx v, savedMapN idx = some v → v.val < cp.names.val)
    (h : Kernel.parse.artifact.Input.commit_artifact_checkpoint self cp = .ok (r, self')) :
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (r = .Ok () →
      SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
      sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
      self'.clique = self.clique ∧
      L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
      L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
      L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs) ∧
    (∀ e, r = .Err e →
      (SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
       sessionArenaLen self'.env.names = cp.names.val ∧
       self'.clique = none ∧
       L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
       L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
       L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∨
      (SessionArtifactInv self' (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
         ⟨snapsN ++ [(savedLenN, savedMapN)],
          snapsL ++ [(savedLenL, savedMapL)],
          snapsE ++ [(savedLenE, savedMapE)]⟩ ∧
       sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
       self'.clique = self.clique ∧
       IndexMapsEq self self')) := by
  rcases hinv with ⟨hwf, hfn, hfk, hbN, hbK, hcop, hniF, hidx⟩
  unfold Kernel.parse.artifact.Input.commit_artifact_checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hcc, h⟩
  obtain ⟨hwf1, hfn1, hfk1, hclq1, hwr1, hcopOk, hcopErr⟩ :=
    parse_transaction_commit_checkpoint_copies_inv w64 hwf hfn hfk hcop hcc
  obtain ⟨_, _, _, _, _, hcni1, hniOk, hniErr⟩ :=
    parse_transaction_commit_checkpoint_name_intern_inv w64 hwf hfn hfk hniF hcc
  obtain ⟨hbN1, hbK1⟩ :=
    parse_transaction_commit_checkpoint_arena_backing_wf w64 hwf.1.1 hwf.2.1.1 hbN hbK hcc
  obtain ⟨hidxOk, hidxErr⟩ :=
    parse_transaction_commit_checkpoint_index_nested_wf hidx hcc
  obtain ⟨hlenN1, hlenK1⟩ :=
    parse_transaction_commit_checkpoint_arena_len_eq w64 hwf hfn hfk hcc
  cases r1 with
  | Ok _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    obtain ⟨hidx1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩ := hidxOk rfl
    exact ⟨hwr1, hcni1,
      fun _ => ⟨⟨hwf1, hfn1, hfk1, hbN1, hbK1, hcopOk rfl, hniOk rfl, hidx1⟩,
        hlenN1, hlenK1, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩,
      fun _ herr => by cases herr⟩
  | Err e1 =>
    obtain ⟨him1, hidx1⟩ := hidxErr e1 rfl
    have hinv1 : SessionArtifactInv self1 (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
        ⟨snapsN ++ [(savedLenN, savedMapN)],
         snapsL ++ [(savedLenL, savedMapL)],
         snapsE ++ [(savedLenE, savedMapE)]⟩ :=
      ⟨hwf1, hfn1, hfk1, hbN1, hbK1, hcopErr e1 rfl, hniErr e1 rfl, hidx1⟩
    have hle1 : cp.names.val ≤ sessionArenaLen self1.env.names := by
      rw [hlenN1]; exact hle
    have hcni1WF : OptionCompactNameInternWF self1.env.compact_name_intern cp.names.val := by
      rw [hcni1]; exact hcni
    rcases bind_eq_ok h with ⟨⟨r2, self2⟩, hrb, h⟩
    obtain ⟨hwr2, hcni2, hrbOk, hrbErr⟩ :=
      parse_transaction_rollback_artifact_inv w64 hinv1 hpos hle1 hcni1WF hbound hrb
    cases r2 with
    | Ok _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      refine ⟨hwr2.trans hwr1, hcni2.trans hcni1, (fun hok => by cases hok), fun _ _ => ?_⟩
      exact Or.inl (hrbOk rfl)
    | Err e2 =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      have hself2 : self2 = self1 := hrbErr e2 rfl
      subst self2
      refine ⟨hwr1, hcni1, (fun hok => by cases hok), fun _ _ => ?_⟩
      exact Or.inr ⟨hinv1, hlenN1, hclq1, him1⟩

/-- Normal-return preservation across `parse.artifact.Input.rollback_module_artifact`:
- Unconditionally preserves `env.written` and `env.compact_name_intern`.
- On `Ok ()`, both nested rollbacks (`cp.module`, then `cp.publication`) succeeded: pops both
  checkpoint frames from `bs`, `niBs`, and `snaps` (`SessionArtifactInv`), rewinds
  `sessionArenaLen self'.env.names` to `cp.publication.names.val`, clears `clique := none`, and
  restores `L` and `logicalGet` to the publication snapshot.
- On `Err _`, either the inner rollback (`cp.module`) failed (returning `self' = self` with both
  frames still on the stack) or the inner rollback succeeded and the outer rollback
  (`cp.publication`) failed (popping only the module frame, leaving the publication frame on the
  stack with `sessionArenaLen self'.env.names = cp.module.names.val`, `clique := none`, and `L`
  and `logicalGet` restored to the module snapshot). -/
theorem parse_artifact_rollback_module_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.artifact.ModuleCheckpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {lenPN lenPL lenPE lenMN lenML lenME : Nat}
    {mapPN mapPL mapPE mapMN mapML mapME : Kernel.ingest.Index → Option Std.U32}
    (hinv : SessionArtifactInv self
      (bs ++ [cp.publication.names.val, cp.module.names.val])
      (niBs ++ [cp.publication.names.val, cp.module.names.val])
      ⟨snapsN ++ [(lenPN, mapPN), (lenMN, mapMN)],
       snapsL ++ [(lenPL, mapPL), (lenML, mapML)],
       snapsE ++ [(lenPE, mapPE), (lenME, mapME)]⟩)
    (hposP : 0 < cp.publication.names.val)
    (hpub_le_mod : cp.publication.names.val ≤ cp.module.names.val)
    (hmod_le : cp.module.names.val ≤ sessionArenaLen self.env.names)
    (hcniP : OptionCompactNameInternWF self.env.compact_name_intern cp.publication.names.val)
    (hboundP : ∀ idx v, mapPN idx = some v → v.val < cp.publication.names.val)
    (hboundM : ∀ idx v, mapMN idx = some v → v.val < cp.module.names.val)
    (h : Kernel.parse.artifact.Input.rollback_module_artifact self cp = .ok (r, self')) :
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (r = .Ok () →
      SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen self'.env.names = cp.publication.names.val ∧
      self'.clique = none ∧
      L self'.names = lenPN ∧ logicalGet self'.names = mapPN ∧
      L self'.levels = lenPL ∧ logicalGet self'.levels = mapPL ∧
      L self'.exprs = lenPE ∧ logicalGet self'.exprs = mapPE) ∧
    (∀ e, r = .Err e →
      self' = self ∨
      (SessionArtifactInv self'
         (bs ++ [cp.publication.names.val])
         (niBs ++ [cp.publication.names.val])
         ⟨snapsN ++ [(lenPN, mapPN)],
          snapsL ++ [(lenPL, mapPL)],
          snapsE ++ [(lenPE, mapPE)]⟩ ∧
       sessionArenaLen self'.env.names = cp.module.names.val ∧
       self'.clique = none ∧
       L self'.names = lenMN ∧ logicalGet self'.names = mapMN ∧
       L self'.levels = lenML ∧ logicalGet self'.levels = mapML ∧
       L self'.exprs = lenME ∧ logicalGet self'.exprs = mapME)) := by
  have hinv_reassoc : SessionArtifactInv self
      ((bs ++ [cp.publication.names.val]) ++ [cp.module.names.val])
      ((niBs ++ [cp.publication.names.val]) ++ [cp.module.names.val])
      ⟨(snapsN ++ [(lenPN, mapPN)]) ++ [(lenMN, mapMN)],
       (snapsL ++ [(lenPL, mapPL)]) ++ [(lenML, mapML)],
       (snapsE ++ [(lenPE, mapPE)]) ++ [(lenME, mapME)]⟩ := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hinv
  have hposM : 0 < cp.module.names.val := Nat.lt_of_lt_of_le hposP hpub_le_mod
  have hcniM : OptionCompactNameInternWF self.env.compact_name_intern cp.module.names.val :=
    optionCompactNameInternWF_mono_sal hcniP hpub_le_mod
  unfold Kernel.parse.artifact.Input.rollback_module_artifact at h
  rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hrb1, h⟩
  obtain ⟨hwr1, hcni1, hrb1Ok, hrb1Err⟩ :=
    parse_transaction_rollback_artifact_inv w64 hinv_reassoc hposM hmod_le hcniM hboundM hrb1
  cases r1 with
  | Err e1 =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hself1 : self1 = self := hrb1Err e1 rfl
    subst self1
    exact ⟨rfl, rfl, (fun hok => by cases hok), fun _ _ => Or.inl rfl⟩
  | Ok _ =>
    obtain ⟨hinv1, hlen1, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩ := hrb1Ok rfl
    have hle1 : cp.publication.names.val ≤ sessionArenaLen self1.env.names := by
      rw [hlen1]; exact hpub_le_mod
    have hcni1WF : OptionCompactNameInternWF self1.env.compact_name_intern cp.publication.names.val := by
      rw [hcni1]; exact hcniP
    obtain ⟨hwr2, hcni2, hrb2Ok, hrb2Err⟩ :=
      parse_transaction_rollback_artifact_inv w64 hinv1 hposP hle1 hcni1WF hboundP h
    refine ⟨hwr2.trans hwr1, hcni2.trans hcni1, hrb2Ok, fun e herr => ?_⟩
    have hself' : self' = self1 := hrb2Err e herr
    subst hself'
    exact Or.inr ⟨hinv1, hlen1, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩

/-- Uniform normal-return postcondition of a `flush` + `checkpoint_after_flush` checkpoint step
under `SessionArtifactInv` with independent copies (`bs`), name-intern (`niBs`), and index-map
snapshot (`snaps`) stacks. -/
def CheckpointArtifactPost (self self' : Kernel.parse.Input)
    (r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic))
    (bs niBs : List Nat) (snaps : SessionIndexSnaps) : Prop :=
  sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
  sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
  self'.clique = self.clique ∧
  self'.env.written = self.env.written ∧
  L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
  L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
  L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs ∧
  (∀ cp, r = .Ok cp →
    cp.names.val = sessionArenaLen self.env.names ∧
    0 < cp.names.val ∧
    self'.env.compact_name_intern = none ∧
    SessionArtifactInv self' (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
      ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
       snaps.levels ++ [(L self.levels, logicalGet self.levels)],
       snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ ∧
    ∀ idx v, logicalGet self.names idx = some v → v.val < cp.names.val) ∧
  (∀ e, r = .Err e →
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    SessionArtifactInv self' bs niBs snaps)

/-- Uniform normal-return postcondition of `open_module_artifact` / `openModuleArtifactWith`
under `SessionArtifactInv` with independent copies (`bs`), name-intern (`niBs`), and index-map
snapshot (`snaps`) stacks, matching `parse_artifact_open_module_artifact_inv` verbatim. -/
def OpenModuleArtifactPost (self self' : Kernel.parse.Input)
    (r : core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic))
    (bs niBs : List Nat) (snaps : SessionIndexSnaps) : Prop :=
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
                        (L self.exprs, logicalGet self.exprs)]⟩))

private theorem parse_transaction_checkpoint_after_flush_artifact_inv_sal
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    CheckpointArtifactPost self self' r bs niBs snaps := by
  rcases hinv with ⟨hwf, hfn, hfk, hbN, hbK, hcop, hniF, hidx⟩
  obtain ⟨hwf', hfn', hfk', hclq', hwr', hcopOk, hcopErr⟩ :=
    parse_transaction_checkpoint_after_flush_copies_inv w64 hwf hfn hfk hcop h
  obtain ⟨_, _, _, _, _, hniOk, hniErr⟩ :=
    parse_transaction_checkpoint_after_flush_name_intern_inv w64 hwf hfn hfk hniF h
  obtain ⟨hbN', hbK'⟩ :=
    parse_transaction_checkpoint_after_flush_arena_backing_wf w64 hwf.1.1 hwf.2.1.1 hbN hbK h
  obtain ⟨_, hidxErr⟩ :=
    parse_transaction_checkpoint_after_flush_index_nested_wf hidx h
  have hsaved := parse_transaction_checkpoint_after_flush_saved_bound w64 hwf hfn hfk hidx h
  obtain ⟨hlenN, hlenK, hLN, hlogN, hLL, hlogL, hLE, hlogE⟩ :=
    checkpoint_after_flush_len_index_eq_sal w64 hwf hfn hfk h
  refine ⟨hlenN, hlenK, hclq', hwr', hLN, hlogN, hLL, hlogL, hLE, hlogE, ?_, ?_⟩
  · intro cp hok
    obtain ⟨hcpLen, hpos, hcni', _, _, _, hcop'⟩ := hcopOk cp hok
    obtain ⟨_, _, _, _, _, _, hniF'⟩ := hniOk cp hok
    obtain ⟨hidx', hbound⟩ := hsaved cp hok
    exact ⟨hcpLen.trans hlenN, hpos, hcni',
      ⟨hwf', hfn', hfk', hbN', hbK', hcop', hniF', hidx'⟩, hbound⟩
  · intro e herr
    obtain ⟨hniF', hcni'⟩ := hniErr e herr
    obtain ⟨_, hidx'⟩ := hidxErr e herr
    exact ⟨hcni', ⟨hwf', hfn', hfk', hbN', hbK', hcopErr e herr, hniF', hidx'⟩⟩

/-- Normal-return `CheckpointArtifactPost` for any `flush` followed by `checkpoint_after_flush`
with an arbitrary `owner : Option Std.U64` (covering both extracted `checkpoint` and host
`checkpointWithDraw draw` with no `CHECKPOINTS`/`next_checkpoint` hypothesis). -/
theorem parse_transaction_flush_checkpoint_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self1 self' : Kernel.parse.Input}
    {r_fl : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (hfl : Kernel.parse.Input.flush self = .ok (r_fl, self1))
    (herr : ∀ e, r_fl = .Err e → r = .Err e ∧ self' = self1)
    (hok : r_fl = .Ok () → ∃ owner : Option Std.U64,
      Kernel.parse.transaction.Input.checkpoint_after_flush self1 owner = .ok (r, self')) :
    CheckpointArtifactPost self self' r bs niBs snaps := by
  rcases hinv with ⟨hwf, hfn, hfk, hbN, hbK, hcop, hniF, hidx⟩
  obtain ⟨hwf1, hfn1, hfk1, hclq1, hwr1⟩ := parse_input_flush_session_wf w64 hwf hfn hfk hfl
  obtain ⟨hviews1, hlenN1, hni1, hcni1⟩ :=
    parse_input_flush_with_order_views_len w64 hwf hfn hfk hfl
  have hlenK1 : sessionArenaLen self1.env.name_keys = sessionArenaLen self.env.name_keys := by
    rw [hwf1.2.2.1, hlenN1, ← hwf.2.2.1]
  obtain ⟨hbN1, hbK1, _, _, _⟩ :=
    parse_input_flush_arena_backing_wf w64 hwf.1.1 hwf.2.1.1 hbN hbK hfl
  have him1 : IndexMapsEq self self1 := flush_indexMapsEq hfl
  have hcop1 : SessionViewsCopiesInv self1 bs := by
    unfold SessionViewsCopiesInv at hcop ⊢
    rw [hviews1, hlenN1]
    exact hcop
  have hniF1 : SessionNameInternFrames self1.env.name_intern niBs := by
    rw [hni1]
    exact hniF
  have hidx1 : SessionIndexNestedWF self1 snaps := sessionIndexNestedWF_of_eq hidx him1
  have hinv1 : SessionArtifactInv self1 bs niBs snaps :=
    ⟨hwf1, hfn1, hfk1, hbN1, hbK1, hcop1, hniF1, hidx1⟩
  cases r_fl with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := herr e rfl
    exact ⟨hlenN1, hlenK1, hclq1, hwr1,
      congrArg L him1.1.symm, congrArg logicalGet him1.1.symm,
      congrArg L him1.2.1.symm, congrArg logicalGet him1.2.1.symm,
      congrArg L him1.2.2.symm, congrArg logicalGet him1.2.2.symm,
      (fun _ hcp => by cases hcp), fun _ _ => ⟨hcni1, hinv1⟩⟩
  | Ok u =>
    cases u
    obtain ⟨owner, hcaf⟩ := hok rfl
    obtain ⟨hlenN2, hlenK2, hclq2, hwr2, hLN2, hlogN2, hLL2, hlogL2, hLE2, hlogE2,
      hcafOk, hcafErr⟩ := parse_transaction_checkpoint_after_flush_artifact_inv_sal w64 hinv1 hcaf
    refine ⟨hlenN2.trans hlenN1, hlenK2.trans hlenK1, hclq2.trans hclq1, hwr2.trans hwr1,
      hLN2.trans (congrArg L him1.1.symm), hlogN2.trans (congrArg logicalGet him1.1.symm),
      hLL2.trans (congrArg L him1.2.1.symm), hlogL2.trans (congrArg logicalGet him1.2.1.symm),
      hLE2.trans (congrArg L him1.2.2.symm), hlogE2.trans (congrArg logicalGet him1.2.2.symm),
      ?_, ?_⟩
    · intro cp hcp
      obtain ⟨hcpLen, hpos, hcni', hinv', hbound⟩ := hcafOk cp hcp
      refine ⟨hcpLen.trans hlenN1, hpos, hcni', ?_, ?_⟩
      · simpa only [him1.1, him1.2.1, him1.2.2] using hinv'
      · intro idx v hv
        exact hbound idx v (by rw [← him1.1]; exact hv)
    · intro e he
      obtain ⟨hcni', hinv'⟩ := hcafErr e he
      exact ⟨hcni'.trans hcni1, hinv'⟩

private theorem parse_transaction_checkpoint_artifact_inv_sal (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.transaction.Input.checkpoint self = .ok (r, self')) :
    CheckpointArtifactPost self self' r bs niBs snaps := by
  unfold Kernel.parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r_fl, self1⟩, hfl, h⟩
  refine parse_transaction_flush_checkpoint_artifact_inv w64 hinv hfl ?_ ?_
  · intro e he
    rw [he] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro hok
    rw [hok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩
    exact ⟨o, h⟩

/-- Step-parametric `open_module_artifact` replacing only its two checkpoint calls with two
independent checkpoint steps `cp1` (outer `publication`) and `cp2` (inner `module`), keeping all
four pre-checkpoint guards and every continuation inside. -/
noncomputable def openModuleArtifactWith
    (cp1 cp2 : Kernel.parse.Input →
      Result ((core.result.Result Kernel.parse.transaction.Checkpoint
        (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.parse.Input))
    (self : Kernel.parse.Input) (module : Kernel.parse.artifact.Module)
    (imports : Kernel.parse.artifact.ResolvedImports) :
    Result ((core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.parse.Input) := do
  let r ← parse.transaction.Input.transaction_ready self
  match r with
  | core.result.Result.Ok _ =>
    let b ← parse.views.Input.in_module self
    if b
    then
      let e ←
        core.convert.IntoFrom.into
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
          "kernel artifact entry requires no active module")
      _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self)
    else
      let o ← parse.views.Input.native_module_name self module.index
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (core.cmp.PartialEqShared Str.Insts.CoreCmpPartialEqStr)) o (some
          module.name)
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "kernel artifact entry requires its registered module name")
        _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self)
      else
        let b2 ← parse.views.Input.has_unowned_declarations self
        if b2
        then
          let e ←
            core.convert.IntoFrom.into
              error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
              "kernel artifact input contains unowned declarations; import a bootstrap section first")
          _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self)
        else
          let (r1, self1) ← cp1 self
          match r1 with
          | core.result.Result.Ok val =>
            let (r2, self2) ← cp2 self1
            match r2 with
            | core.result.Result.Ok checkpoint =>
              let s := alloc.vec.Vec.deref imports.direct
              let (r3, self3) ←
                parse.views.Input.enter_module_view self2 module.index
                  module.name s module.partial_axioms module.expose_all
                  module.expose_private_of
              match r3 with
              | core.result.Result.Ok _ =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Ok
                  {
                    module := checkpoint,
                    publication := val,
                    toolchain := module.toolchain
                  }, self3)
              | core.result.Result.Err error1 =>
                let (r4, self4) ←
                  parse.artifact.Input.rollback_module_artifact self3
                    {
                      module := checkpoint,
                      publication := val,
                      toolchain := module.toolchain
                    }
                match r4 with
                | core.result.Result.Ok _ =>
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Err error1,
                    self4)
                | core.result.Result.Err e =>
                  _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self4)
            | core.result.Result.Err error1 =>
              let (r3, self3) ← parse.transaction.Input.rollback self2 val
              match r3 with
              | core.result.Result.Ok _ =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err error1,
                  self3)
              | core.result.Result.Err e =>
                _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self3)
          | core.result.Result.Err e =>
            _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self1)
  | core.result.Result.Err e =>
    _root_.Aeneas.Std.Result.ok (core.result.Result.Err e, self)

private theorem parse_artifact_open_module_artifact_eq_with_sal
    (self : Kernel.parse.Input) (module : Kernel.parse.artifact.Module)
    (imports : Kernel.parse.artifact.ResolvedImports) :
    Kernel.parse.artifact.Input.open_module_artifact self module imports =
      openModuleArtifactWith Kernel.parse.transaction.Input.checkpoint
        Kernel.parse.transaction.Input.checkpoint self module imports := rfl

/-- Normal-return `OpenModuleArtifactPost` across `openModuleArtifactWith cp1 cp2` for any two
independent checkpoint steps `cp1` and `cp2` satisfying `CheckpointArtifactPost`. -/
theorem parse_artifact_open_module_artifact_with_inv (w64 : System.Platform.numBits = 64)
    {cp1 cp2 : Kernel.parse.Input →
      Result ((core.result.Result Kernel.parse.transaction.Checkpoint
        (Kernel.error_ast.Error Kernel.error.Diagnostic)) × Kernel.parse.Input)}
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {imports : Kernel.parse.artifact.ResolvedImports}
    {r : core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hcp1 : ∀ {s s' r1 bs1 niBs1 snaps1},
      SessionArtifactInv s bs1 niBs1 snaps1 →
      cp1 s = .ok (r1, s') →
      CheckpointArtifactPost s s' r1 bs1 niBs1 snaps1)
    (hcp2 : ∀ {s s' r2 bs2 niBs2 snaps2},
      SessionArtifactInv s bs2 niBs2 snaps2 →
      cp2 s = .ok (r2, s') →
      CheckpointArtifactPost s s' r2 bs2 niBs2 snaps2)
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : openModuleArtifactWith cp1 cp2 self module imports = .ok (r, self')) :
    OpenModuleArtifactPost self self' r bs niBs snaps := by
  unfold openModuleArtifactWith at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, (fun _ hok => by cases hok), fun _ _ => Or.inl hinv⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, (fun _ hok => by cases hok), fun _ _ => Or.inl hinv⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      split at h
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, (fun _ hok => by cases hok), fun _ _ => Or.inl hinv⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        split at h
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, (fun _ hok => by cases hok), fun _ _ => Or.inl hinv⟩
        · rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hcp1_eq, h⟩
          obtain ⟨hlenN1, hlenK1, hclq1, hwr1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1,
            hcp1Ok, hcp1Err⟩ := hcp1 hinv hcp1_eq
          cases r1 with
          | Err e1 =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨hlenN1, hlenK1, hwr1, (fun _ hok => by cases hok),
              fun _ _ => Or.inl (hcp1Err e1 rfl).2⟩
          | Ok val =>
            obtain ⟨hvalLen, hvalPos, hcni1, hinv1, hbound⟩ := hcp1Ok val rfl
            rcases bind_eq_ok h with ⟨⟨r2, self2⟩, hcp2_eq, h⟩
            obtain ⟨hlenN2, hlenK2, hclq2, hwr2, hLN2, hlogN2, hLL2, hlogL2, hLE2, hlogE2,
              hcp2Ok, hcp2Err⟩ := hcp2 hinv1 hcp2_eq
            cases r2 with
            | Err e2 =>
              obtain ⟨hcni2, hinv2⟩ := hcp2Err e2 rfl
              have hcni2_none : self2.env.compact_name_intern = none := hcni2.trans hcni1
              have hle2 : val.names.val ≤ sessionArenaLen self2.env.names := by
                rw [hlenN2, hlenN1, hvalLen]
              have hcni2WF : OptionCompactNameInternWF self2.env.compact_name_intern val.names.val := by
                rw [hcni2_none]; trivial
              rcases bind_eq_ok h with ⟨⟨r3, self3⟩, hrb3, h⟩
              obtain ⟨hwr3, hcni3, hrb3Ok, hrb3Err⟩ :=
                parse_transaction_rollback_artifact_inv w64 hinv2 hvalPos hle2 hcni2WF hbound hrb3
              cases r3 with
              | Ok _ =>
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                obtain ⟨hinv3, hlen3, _, _, _, _, _, _, _⟩ := hrb3Ok rfl
                have hlenN3 : sessionArenaLen self3.env.names = sessionArenaLen self.env.names :=
                  hlen3.trans hvalLen
                have hlenK3 : sessionArenaLen self3.env.name_keys = sessionArenaLen self.env.name_keys := by
                  rw [hinv3.1.2.2.1, hlenN3, ← hinv.1.2.2.1]
                exact ⟨hlenN3, hlenK3, hwr3.trans (hwr2.trans hwr1),
                  (fun _ hok => by cases hok), fun _ _ => Or.inl hinv3⟩
              | Err e3 =>
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                have hself3 : self3 = self2 := hrb3Err e3 rfl
                subst self3
                have hinv2' : SessionArtifactInv self2
                    (bs ++ [sessionArenaLen self.env.names])
                    (niBs ++ [sessionArenaLen self.env.names])
                    ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
                     snaps.levels ++ [(L self.levels, logicalGet self.levels)],
                     snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ := by
                  simpa only [hvalLen] using hinv2
                exact ⟨hlenN2.trans hlenN1, hlenK2.trans hlenK1, hwr2.trans hwr1,
                  (fun _ hok => by cases hok), fun _ _ => Or.inr (Or.inl ⟨hcni2_none, hinv2'⟩)⟩
            | Ok cpMod =>
              obtain ⟨hmodLen1, _, hcni2, hinv2_raw, _⟩ := hcp2Ok cpMod rfl
              have hmodLen : cpMod.names.val = sessionArenaLen self.env.names :=
                hmodLen1.trans hlenN1
              have hinv2 : SessionArtifactInv self2
                  (bs ++ [val.names.val, cpMod.names.val])
                  (niBs ++ [val.names.val, cpMod.names.val])
                  ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                                   (L self.names, logicalGet self.names)],
                   snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                    (L self.levels, logicalGet self.levels)],
                   snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                                   (L self.exprs, logicalGet self.exprs)]⟩ := by
                simpa only [List.append_assoc, List.cons_append, List.nil_append,
                  hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1] using hinv2_raw
              rcases bind_eq_ok h with ⟨⟨r3, self3⟩, hemv, h⟩
              obtain ⟨hwf3, hfn3, hfk3, hclq3, hwr3, hcop3, _, _, _, hnames3⟩ :=
                parse_views_enter_module_view_copies_wf hinv2.1 hinv2.2.1 hinv2.2.2.1
                  hinv2.2.2.2.2.2.1 hemv
              obtain ⟨hni3, hcni3, _, hnames3', hkeys3⟩ :=
                parse_views_enter_module_view_name_intern_eq hemv
              have hbN3 : SessionArenaBackingWF self3.env.names := by
                rw [hnames3']; exact hinv2.2.2.2.1
              have hbK3 : SessionArenaBackingWF self3.env.name_keys := by
                rw [hkeys3]; exact hinv2.2.2.2.2.1
              have hniF3 : SessionNameInternFrames self3.env.name_intern
                  (niBs ++ [val.names.val, cpMod.names.val]) := by
                rw [hni3]; exact hinv2.2.2.2.2.2.2.1
              have hidx3 : SessionIndexNestedWF self3
                  ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                                   (L self.names, logicalGet self.names)],
                   snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                    (L self.levels, logicalGet self.levels)],
                   snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                                   (L self.exprs, logicalGet self.exprs)]⟩ :=
                sessionIndexNestedWF_of_eq hinv2.2.2.2.2.2.2.2
                  (parse_views_enter_module_view_index_maps_eq hemv)
              have hinv3 : SessionArtifactInv self3
                  (bs ++ [val.names.val, cpMod.names.val])
                  (niBs ++ [val.names.val, cpMod.names.val])
                  ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                                   (L self.names, logicalGet self.names)],
                   snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                    (L self.levels, logicalGet self.levels)],
                   snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                                   (L self.exprs, logicalGet self.exprs)]⟩ :=
                ⟨hwf3, hfn3, hfk3, hbN3, hbK3, hcop3, hniF3, hidx3⟩
              have hlenN3 : sessionArenaLen self3.env.names = sessionArenaLen self.env.names := by
                rw [hnames3']; exact hlenN2.trans hlenN1
              have hlenK3 : sessionArenaLen self3.env.name_keys = sessionArenaLen self.env.name_keys := by
                rw [hkeys3]; exact hlenK2.trans hlenK1
              have hcni3_none : self3.env.compact_name_intern = none := hcni3.trans hcni2
              cases r3 with
              | Ok _ =>
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                refine ⟨hlenN3, hlenK3, hwr3.trans (hwr2.trans hwr1), ?_, fun _ herr => by cases herr⟩
                intro mcp hok
                cases core.result.Result.Ok.inj hok
                exact ⟨hvalLen, hmodLen, hvalPos,
                  hclq3.trans (hclq2.trans hclq1), hcni3_none, hinv3, hbound⟩
              | Err e3 =>
                let mcp : Kernel.parse.artifact.ModuleCheckpoint :=
                  { module := cpMod, publication := val, toolchain := module.toolchain }
                have hpub_le_mod : mcp.publication.names.val ≤ mcp.module.names.val := by
                  change val.names.val ≤ cpMod.names.val
                  rw [hvalLen, hmodLen]
                have hmod_le : mcp.module.names.val ≤ sessionArenaLen self3.env.names := by
                  change cpMod.names.val ≤ sessionArenaLen self3.env.names
                  rw [hmodLen, hlenN3]
                have hcni3WF : OptionCompactNameInternWF self3.env.compact_name_intern
                    mcp.publication.names.val := by
                  rw [hcni3_none]; trivial
                have hboundM : ∀ idx v, logicalGet self.names idx = some v →
                    v.val < mcp.module.names.val := by
                  intro idx v hv
                  change v.val < cpMod.names.val
                  rw [hmodLen, ← hvalLen]
                  exact hbound idx v hv
                rcases bind_eq_ok h with ⟨⟨r4, self4⟩, hrb4, h⟩
                obtain ⟨hwr4, hcni4, hrb4Ok, hrb4Err⟩ :=
                  parse_artifact_rollback_module_artifact_inv w64 (cp := mcp) hinv3 hvalPos
                    hpub_le_mod hmod_le hcni3WF hbound hboundM hrb4
                have hcni4_none : self4.env.compact_name_intern = none := hcni4.trans hcni3_none
                cases r4 with
                | Ok _ =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                  obtain ⟨hinv4, hlen4, _, _, _, _, _, _, _⟩ := hrb4Ok rfl
                  have hlenN4 : sessionArenaLen self4.env.names = sessionArenaLen self.env.names :=
                    hlen4.trans hvalLen
                  have hlenK4 : sessionArenaLen self4.env.name_keys = sessionArenaLen self.env.name_keys := by
                    rw [hinv4.1.2.2.1, hlenN4, ← hinv.1.2.2.1]
                  exact ⟨hlenN4, hlenK4, hwr4.trans (hwr3.trans (hwr2.trans hwr1)),
                    (fun _ hok => by cases hok), fun _ _ => Or.inl hinv4⟩
                | Err e4 =>
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
                  rcases hrb4Err e4 rfl with hself4 | ⟨hinv4, hlen4, _, _, _, _, _, _, _⟩
                  · subst self4
                    have hinv3' : SessionArtifactInv self3
                        (bs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
                        (niBs ++ [sessionArenaLen self.env.names, sessionArenaLen self.env.names])
                        ⟨snaps.names ++ [(L self.names, logicalGet self.names),
                                         (L self.names, logicalGet self.names)],
                         snaps.levels ++ [(L self.levels, logicalGet self.levels),
                                          (L self.levels, logicalGet self.levels)],
                         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs),
                                         (L self.exprs, logicalGet self.exprs)]⟩ := by
                      simpa only [hvalLen, hmodLen] using hinv3
                    exact ⟨hlenN3, hlenK3, hwr3.trans (hwr2.trans hwr1),
                      (fun _ hok => by cases hok),
                      fun _ _ => Or.inr (Or.inr ⟨hcni3_none, hinv3'⟩)⟩
                  · have hlenN4 : sessionArenaLen self4.env.names = sessionArenaLen self.env.names :=
                      hlen4.trans hmodLen
                    have hlenK4 : sessionArenaLen self4.env.name_keys = sessionArenaLen self.env.name_keys := by
                      rw [hinv4.1.2.2.1, hlenN4, ← hinv.1.2.2.1]
                    have hinv4' : SessionArtifactInv self4
                        (bs ++ [sessionArenaLen self.env.names])
                        (niBs ++ [sessionArenaLen self.env.names])
                        ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
                         snaps.levels ++ [(L self.levels, logicalGet self.levels)],
                         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ := by
                      simpa only [mcp, hvalLen] using hinv4
                    exact ⟨hlenN4, hlenK4, hwr4.trans (hwr3.trans (hwr2.trans hwr1)),
                      (fun _ hok => by cases hok),
                      fun _ _ => Or.inr (Or.inl ⟨hcni4_none, hinv4'⟩)⟩

/-- Normal-return preservation across `parse.artifact.Input.open_module_artifact`:
- Unconditionally preserves `sessionArenaLen` on both name arenas and `env.written`.
- On `Ok mcp`, pushes two nested checkpoints (`mcp.publication` then `mcp.module`) with
  `mcp.publication.names.val = sessionArenaLen self.env.names`,
  `mcp.module.names.val = sessionArenaLen self.env.names`, `0 < mcp.publication.names.val`,
  `self'.clique = self.clique`, `self'.env.compact_name_intern = none`, `SessionArtifactInv` at
  the double-pushed frame stacks (with identical saved index snapshots matching `self`), and the
  saved index-map handle bound `∀ idx v, logicalGet self.names idx = some v → v.val < mcp.publication.names.val`.
- On `Err _`, leaves `0`, `1`, or `2` extra frames (all bounded by `sessionArenaLen self.env.names`
  with saved index snapshot matching `self`) on `bs`, `niBs`, and `snaps`, matching the guard /
  first-checkpoint / second-checkpoint-rollback / `enter_module_view`-rollback failure exits. -/
theorem parse_artifact_open_module_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module}
    {imports : Kernel.parse.artifact.ResolvedImports}
    {r : core.result.Result Kernel.parse.artifact.ModuleCheckpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hinv : SessionArtifactInv self bs niBs snaps)
    (h : Kernel.parse.artifact.Input.open_module_artifact self module imports = .ok (r, self')) :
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
  rw [parse_artifact_open_module_artifact_eq_with_sal] at h
  exact parse_artifact_open_module_artifact_with_inv w64
    (fun hinv' h' => parse_transaction_checkpoint_artifact_inv_sal w64 hinv' h')
    (fun hinv' h' => parse_transaction_checkpoint_artifact_inv_sal w64 hinv' h')
    hinv h

/-! ## Section 5: Transaction Ownership, Refusal, and Plain Commit Bridges -/

private theorem owns_checkpoint_ok_iff_sal
    {self : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.owns_checkpoint self cp = .ok r) :
    r = .Ok () ↔ self.transaction = some cp.owner := by
  unfold Kernel.parse.transaction.Input.owns_checkpoint at h
  rcases bind_eq_ok h with ⟨b, hb, h⟩
  have hbt : b = true ↔ self.transaction = some cp.owner := by
    cases ht : self.transaction with
    | none =>
      rw [ht] at hb
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
      cases Result.ok_injective hb
      simp
    | some o =>
      rw [ht] at hb
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
        core.cmp.impls.PartialEqU64.eq] at hb
      cases Result.ok_injective hb
      simp
  split at h
  · rename_i yes
    cases Result.ok_injective h
    exact iff_of_true rfl (hbt.mp yes)
  · rename_i no
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact iff_of_false (by simp) (fun htx => no (hbt.mpr htx))

/-- When `self.transaction ≠ some cp.owner`, `parse.transaction.Input.owns_checkpoint` refuses
with `.Err e`. -/
theorem parse_transaction_owns_checkpoint_mismatch
    {self : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hmis : self.transaction ≠ some cp.owner)
    (h : Kernel.parse.transaction.Input.owns_checkpoint self cp = .ok r) :
    ∃ e, r = .Err e := by
  have hiff := owns_checkpoint_ok_iff_sal h
  cases r with
  | Ok u =>
    cases u
    exact (hmis (hiff.mp rfl)).elim
  | Err e =>
    exact ⟨e, rfl⟩

/-- Transaction-owner and parent-link update across `parse.transaction.Input.checkpoint_after_flush`:
on `Ok cp`, `cp.parent = self.transaction` and `self'.transaction = some cp.owner`; on `Err e`,
`self'.transaction = self.transaction`. -/
theorem parse_transaction_checkpoint_after_flush_tx
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    (∀ cp, r = .Ok cp →
      cp.parent = self.transaction ∧ self'.transaction = some cp.owner) ∧
    (∀ e, r = .Err e → self'.transaction = self.transaction) := by
  unfold Kernel.parse.transaction.Input.checkpoint_after_flush at h
  rcases bind_eq_ok h with ⟨ro, hro, h⟩
  cases owner with
  | none =>
    simp only [core.option.Option.ok_or, Result.ok.injEq] at hro
    subst hro
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨(fun _ hok => by cases hok), fun _ _ => rfl⟩
  | some o =>
    simp only [core.option.Option.ok_or, Result.ok.injEq] at hro
    subst hro
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, e⟩, _, h⟩
    cases r1 with
    | Err e1 =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨(fun _ hok => by cases hok), fun _ _ => rfl⟩
    | Ok val1 =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨parent, o'⟩, hrep, h⟩
      simp only [core.option.Option.replace, Result.ok.injEq, Prod.mk.injEq] at hrep
      obtain ⟨rfl, rfl⟩ := hrep
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨fun cp hok => by cases core.result.Result.Ok.inj hok; exact ⟨rfl, rfl⟩,
        fun _ herr => by cases herr⟩

/-- When `self.transaction ≠ some cp.owner`, `parse.transaction.Input.commit_checkpoint` refuses
immediately with `.Err e` and leaves `self` unchanged (at arbitrary checkpoint stack depth). -/
theorem parse_transaction_commit_checkpoint_mismatch
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hmis : self.transaction ≠ some cp.owner)
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    self' = self ∧ ∃ e, r = .Err e := by
  unfold Kernel.parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨ro, hro, h⟩
  obtain ⟨e, rfl⟩ := parse_transaction_owns_checkpoint_mismatch hmis hro
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  exact ⟨rfl, e, rfl⟩

/-- Exact owner-branch behavior of `parse.transaction.Input.rollback` (at arbitrary stack depth):
on owner match (`self.transaction = some cp.owner`), every normal return is `Ok ()` with
`self'.transaction = cp.parent`; on owner mismatch (`self.transaction ≠ some cp.owner`), it
refuses with `.Err e` and leaves `self` unchanged. -/
theorem parse_transaction_rollback_tx
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    (self.transaction = some cp.owner → r = .Ok () ∧ self'.transaction = cp.parent) ∧
    (self.transaction ≠ some cp.owner → self' = self ∧ ∃ e, r = .Err e) := by
  unfold Kernel.parse.transaction.Input.rollback at h
  rcases bind_eq_ok h with ⟨ro, hro, h⟩
  refine ⟨fun hown => ?_, fun hmis => ?_⟩
  · have hro_ok : ro = .Ok () := (owns_checkpoint_ok_iff_sal hro).mpr hown
    subst hro_ok
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · obtain ⟨e, rfl⟩ := parse_transaction_owns_checkpoint_mismatch hmis hro
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, e, rfl⟩

private theorem commit_checkpoint_ok_tx_sal
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self'))
    (hok : r = .Ok ()) :
    self'.transaction = cp.parent := by
  unfold Kernel.parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    cases hok
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr p =>
      have hp1 : p.1 = r := congrArg Prod.fst (Result.ok_injective h)
      have herr : ∃ e, p.1 = .Err e := by
        split at hs
        · rcases bind_eq_ok hs with ⟨_, _, hs⟩
          split at hs
          · rcases bind_eq_ok hs with ⟨e, _, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs); exact ⟨e, rfl⟩
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      obtain ⟨e, he⟩ := herr
      rw [← hp1, he] at hok
      cases hok
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
        cases hok
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        dsimp only at h
        rcases if_eq_ok_sal h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          rfl
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          rfl

/-- Normal-return `SessionArtifactInv` preservation across plain
`parse.transaction.Input.commit_checkpoint` (with no rollback premises):
- Unconditionally preserves `sessionArenaLen` on both name arenas, `clique`, `env.written`, and
  `env.compact_name_intern`.
- On `Ok ()`, restores `self'.transaction = cp.parent`, pops the top checkpoint frame from `bs`,
  `niBs`, and `snaps`, and preserves `L` and `logicalGet` on all three index maps.
- On `Err e`, keeps the top checkpoint frame unpopped and preserves `IndexMapsEq self self'`. -/
theorem parse_transaction_commit_checkpoint_artifact_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs niBs : List Nat} {b_top ni_top : Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {topN topL topE : Nat × (Kernel.ingest.Index → Option Std.U32)}
    (hinv : SessionArtifactInv self (bs ++ [b_top]) (niBs ++ [ni_top])
      ⟨snapsN ++ [topN], snapsL ++ [topL], snapsE ++ [topE]⟩)
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (r = .Ok () →
      self'.transaction = cp.parent ∧
      SessionArtifactInv self' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
      L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
      L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs) ∧
    (∀ e, r = .Err e →
      SessionArtifactInv self' (bs ++ [b_top]) (niBs ++ [ni_top])
        ⟨snapsN ++ [topN], snapsL ++ [topL], snapsE ++ [topE]⟩ ∧
      IndexMapsEq self self') := by
  rcases hinv with ⟨hwf, hfn, hfk, hbN, hbK, hcop, hniF, hidx⟩
  obtain ⟨hwf', hfn', hfk', hclq', hwr', hcopOk, hcopErr⟩ :=
    parse_transaction_commit_checkpoint_copies_inv w64 hwf hfn hfk hcop h
  obtain ⟨_, _, _, _, _, hcni', hniOk, hniErr⟩ :=
    parse_transaction_commit_checkpoint_name_intern_inv w64 hwf hfn hfk hniF h
  obtain ⟨hbN', hbK'⟩ :=
    parse_transaction_commit_checkpoint_arena_backing_wf w64 hwf.1.1 hwf.2.1.1 hbN hbK h
  obtain ⟨hidxOk, hidxErr⟩ :=
    parse_transaction_commit_checkpoint_index_nested_wf hidx h
  obtain ⟨hlenN', hlenK'⟩ :=
    parse_transaction_commit_checkpoint_arena_len_eq w64 hwf hfn hfk h
  refine ⟨hlenN', hlenK', hclq', hwr', hcni', ?_, ?_⟩
  · intro hok
    obtain ⟨hidx', hLN', hlogN', hLL', hlogL', hLE', hlogE'⟩ := hidxOk hok
    exact ⟨commit_checkpoint_ok_tx_sal h hok,
      ⟨hwf', hfn', hfk', hbN', hbK', hcopOk hok, hniOk hok, hidx'⟩,
      hLN', hlogN', hLL', hlogL', hLE', hlogE'⟩
  · intro e herr
    obtain ⟨him', hidx'⟩ := hidxErr e herr
    exact ⟨⟨hwf', hfn', hfk', hbN', hbK', hcopErr e herr, hniErr e herr, hidx'⟩, him'⟩

end LeapRefinement.Reader
