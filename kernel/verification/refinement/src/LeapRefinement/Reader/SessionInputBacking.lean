module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionFinishRead
public import LeapRefinement.Reader.SessionViewBounds

/-!
# Input-Level Arena Backing Preservation

Preservation of `SessionArenaBackingWF`, name-arena lengths, and unchanged-base/arena equalities
across `parse.Input` lifecycle operations, organized into six groups:

1. **Batch checking and read teardown** (`release_ingest_tables`, `check_queued_with_order`,
   `flush_with_order`, `flush`, `finish_read`): `release_ingest_tables` requires only
   `SessionArenaBackingWF` on both arenas (no `w64` or `< 2 ^ 64` length bound);
   `check_queued_with_order`, `flush_with_order`, `flush`, and `finish_read` require `w64`,
   `sessionArenaLen < 2 ^ 64`, and `SessionArenaBackingWF` on both arenas. All five conclude
   `SessionArenaBackingWF`, `sessionArenaLen` equality on both arenas, and `self'.views = self.views`.
   `release_ingest_tables` uses `parse_input_release_ingest_tables_env_arenas_eq` directly.
   The other four instantiate the generic environment-predicate transfer in `SessionFinishRead` with the parent
   snapshot/retire backing wrappers in `SessionViewBounds` and `session_arena_freeze_len_eq` in
   `SessionLifecycle`.
2. **Read setup** (`parse.Input.begin_read`): requires only `SessionArenaBackingWF` on both arenas
   (no `w64` or `< 2 ^ 64`); concludes `SessionArenaBackingWF` and `sessionArenaLen` equality on
   both arenas.
3. **View transitions** (`parse.views.Input.restore_partial_definitions`, `enter_module_view`,
   `enter_root_view`): premise-free; concludes exact `self'.env.names = self.env.names` and
   `self'.env.name_keys = self.env.name_keys`.
4. **Transactions** (`parse.transaction.Input.checkpoint_after_flush`, `checkpoint`,
   `commit_checkpoint`, `rollback`): requires `w64`, `sessionArenaLen < 2 ^ 64`, and
   `SessionArenaBackingWF` on both arenas; concludes `SessionArenaBackingWF` on both arenas only.
5. **Page trimming** (`parse.pages.Budget.visit_input`, `trim`, `trim_decoded_pages`,
   `parse.Input.release_checking_memory`): requires only `SessionArenaBackingWF` on both arenas
   (no `w64` or `< 2 ^ 64`); concludes `SessionArenaBackingWF` on both arenas only.
6. **Unchanged-base name constructors and records** (`env.Environment.name`, `replace_prefix`,
   `append_after`, `parse.Input.name_record`): premise-free; concludes `names.base` and
   `name_keys.base` equalities.

## Scope and Non-Claims

- Normal-return (`= .ok ...`) preservation on the returned parent `parse.Input` or `env.Environment`,
  covering both inner `Ok` and inner `Err` replies where applicable.
- Does not require `SessionCoreWF` or `SessionArenaFlatOK`, and does not claim
  `SessionArenaBackingWF` on cloned checking snapshots, `SessionCoreWF`, `SessionArenaFlatOK`,
  interner preservation, index-map frames, checkpoint-token provenance, termination, or pulled
  reader-loop equivalence.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint
open LeapRefinement.Reader.SessionFinishRead

private theorem arena_fork_leased_len_eq {T : Type _}
    {a child a' : Kernel.verified_arena.Arena T} {lease : Kernel.verified_arena.ArenaLease}
    (h : Kernel.verified_arena.Arena.fork_leased a = .ok ((child, lease), a')) :
    sessionArenaLen a' = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.fork_leased at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  rfl

private theorem arena_retire_len_eq {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {lease : Kernel.verified_arena.ArenaLease}
    (h : Kernel.verified_arena.Arena.retire a lease = .ok a') :
    sessionArenaLen a' = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.retire at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  rfl

/-- `Environment.snapshot_for_checking` preserves `sessionArenaLen` on the returned parent
environment's `names` and `name_keys`, assuming `w64` and both arenas have length `< 2 ^ 64`. -/
theorem env_snapshot_for_checking_arena_len_eq (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {snap : alloc.sync.Arc Kernel.env.Environment}
    {lease : Kernel.env.SnapshotLease}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (h : Kernel.env.Environment.snapshot_for_checking e = .ok ((snap, lease), e')) :
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys := by
  unfold Kernel.env.Environment.snapshot_for_checking at h
  rcases bind_eq_ok h with ⟨⟨_, a⟩, ha, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, a1⟩, ha1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, a3⟩, ha3, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, a4⟩, ha4, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  exact ⟨(arena_fork_leased_len_eq ha3).trans (session_arena_freeze_len_eq w64 hlenN ha),
    (arena_fork_leased_len_eq ha4).trans (session_arena_freeze_len_eq w64 hlenK ha1)⟩

/-- `Environment.retire_snapshot` preserves `sessionArenaLen` on the parent environment's
`names` and `name_keys`. -/
theorem env_retire_snapshot_arena_len_eq
    {e e' : Kernel.env.Environment} {lease : Kernel.env.SnapshotLease}
    (h : Kernel.env.Environment.retire_snapshot e lease = .ok e') :
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys := by
  unfold Kernel.env.Environment.retire_snapshot at h
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  rcases bind_eq_ok h with ⟨a1, ha1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨arena_retire_len_eq ha, arena_retire_len_eq ha1⟩

private def BackingLenInv (nLen kLen : Nat) (e : Kernel.env.Environment) : Prop :=
  SessionArenaBackingWF e.names ∧
  SessionArenaBackingWF e.name_keys ∧
  sessionArenaLen e.names = nLen ∧
  sessionArenaLen e.name_keys = kLen

private theorem backingLenInv_snap (w64 : System.Platform.numBits = 64)
    {nLen kLen : Nat} (hn : nLen < 2 ^ 64) (hk : kLen < 2 ^ 64)
    {e e' : Kernel.env.Environment}
    {snap : alloc.sync.Arc Kernel.env.Environment} {lease : Kernel.env.SnapshotLease}
    (hP : BackingLenInv nLen kLen e)
    (h : Kernel.env.Environment.snapshot_for_checking e = .ok ((snap, lease), e')) :
    BackingLenInv nLen kLen e' := by
  rcases hP with ⟨hbN, hbK, hln, hlk⟩
  have hltN : sessionArenaLen e.names < 2 ^ 64 := hln.symm ▸ hn
  have hltK : sessionArenaLen e.name_keys < 2 ^ 64 := hlk.symm ▸ hk
  obtain ⟨hbN', hbK'⟩ := env_snapshot_for_checking_arena_backing_wf w64 hltN hltK hbN hbK h
  obtain ⟨hln', hlk'⟩ := env_snapshot_for_checking_arena_len_eq w64 hltN hltK h
  exact ⟨hbN', hbK', hln'.trans hln, hlk'.trans hlk⟩

private theorem backingLenInv_ret {nLen kLen : Nat}
    {e e' : Kernel.env.Environment} {lease : Kernel.env.SnapshotLease}
    (hP : BackingLenInv nLen kLen e)
    (h : Kernel.env.Environment.retire_snapshot e lease = .ok e') :
    BackingLenInv nLen kLen e' := by
  rcases hP with ⟨hbN, hbK, hln, hlk⟩
  obtain ⟨hbN', hbK'⟩ := env_retire_snapshot_arena_backing_wf hbN hbK h
  obtain ⟨hln', hlk'⟩ := env_retire_snapshot_arena_len_eq h
  exact ⟨hbN', hbK', hln'.trans hln, hlk'.trans hlk⟩

private theorem backingLenInv_drop {nLen kLen : Nat}
    {e e' : Kernel.env.Environment}
    (hP : BackingLenInv nLen kLen e)
    (h : Kernel.env.Environment.drop_intern_for_checking e = .ok e') :
    BackingLenInv nLen kLen e' := by
  rcases hP with ⟨hbN, hbK, hln, hlk⟩
  obtain ⟨heN, heK⟩ := env_drop_intern_for_checking_arenas_eq h
  exact ⟨heN ▸ hbN, heK ▸ hbK, by rw [heN, hln], by rw [heK, hlk]⟩

/-- `parse.Input.release_ingest_tables` preserves `SessionArenaBackingWF`, `sessionArenaLen` on
both `env.names` and `env.name_keys`, and `views`. -/
theorem parse_input_release_ingest_tables_arena_backing_wf
    {self self' : Kernel.parse.Input}
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.release_ingest_tables self = .ok self') :
    SessionArenaBackingWF self'.env.names ∧
    SessionArenaBackingWF self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.views = self.views := by
  obtain ⟨hv, hn, hk⟩ := parse_input_release_ingest_tables_env_arenas_eq h
  exact ⟨hn ▸ hbN, hk ▸ hbK, congrArg sessionArenaLen hn, congrArg sessionArenaLen hk, hv⟩

/-- `parse.Input.check_queued_with_order` preserves `SessionArenaBackingWF`, `sessionArenaLen` on
both `env.names` and `env.name_keys`, and `views` on either inner reply. -/
theorem parse_input_check_queued_with_order_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.check_queued_with_order self budget use_ns_lex = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧
    SessionArenaBackingWF self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.views = self.views := by
  have hP0 : BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys)
      self.env := ⟨hbN, hbK, rfl, rfl⟩
  obtain ⟨⟨hbN', hbK', hln', hlk'⟩, hv⟩ :=
    parse_input_check_queued_with_order_env_pred
      (P := BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys))
      (backingLenInv_snap w64 hlenN hlenK) backingLenInv_ret hP0 h
  exact ⟨hbN', hbK', hln', hlk', hv⟩

/-- `parse.Input.flush_with_order` preserves `SessionArenaBackingWF`, `sessionArenaLen` on both
`env.names` and `env.name_keys`, and `views` on either inner reply. -/
theorem parse_input_flush_with_order_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.flush_with_order self use_ns_lex = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧
    SessionArenaBackingWF self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.views = self.views := by
  have hP0 : BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys)
      self.env := ⟨hbN, hbK, rfl, rfl⟩
  obtain ⟨⟨hbN', hbK', hln', hlk'⟩, hv⟩ :=
    parse_input_flush_with_order_env_pred
      (P := BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys))
      (backingLenInv_snap w64 hlenN hlenK) backingLenInv_ret hP0 h
  exact ⟨hbN', hbK', hln', hlk', hv⟩

/-- `parse.Input.flush` preserves `SessionArenaBackingWF`, `sessionArenaLen` on both `env.names`
and `env.name_keys`, and `views` on either inner reply. -/
theorem parse_input_flush_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.flush self = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧
    SessionArenaBackingWF self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.views = self.views := by
  have hP0 : BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys)
      self.env := ⟨hbN, hbK, rfl, rfl⟩
  obtain ⟨⟨hbN', hbK', hln', hlk'⟩, hv⟩ :=
    parse_input_flush_env_pred
      (P := BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys))
      (backingLenInv_snap w64 hlenN hlenK) backingLenInv_ret hP0 h
  exact ⟨hbN', hbK', hln', hlk', hv⟩

/-- `parse.Input.finish_read` preserves `SessionArenaBackingWF`, `sessionArenaLen` on both
`env.names` and `env.name_keys`, and `views` on either inner reply. -/
theorem parse_input_finish_read_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {read_result r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {metadata_seen drop_ingest prev_import_hints monotonic_deps : Bool}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.finish_read self read_result metadata_seen drop_ingest
      prev_import_hints monotonic_deps = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧
    SessionArenaBackingWF self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys ∧
    self'.views = self.views := by
  have hP0 : BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys)
      self.env := ⟨hbN, hbK, rfl, rfl⟩
  obtain ⟨⟨hbN', hbK', hln', hlk'⟩, hv⟩ :=
    parse_input_finish_read_env_pred
      (P := BackingLenInv (sessionArenaLen self.env.names) (sessionArenaLen self.env.name_keys))
      (backingLenInv_snap w64 hlenN hlenK) backingLenInv_ret backingLenInv_drop hP0 h
  exact ⟨hbN', hbK', hln', hlk', hv⟩


/-! ## `begin_read`, View-Transition Arena Transports, Transactions, Page Trimming, and Unchanged-Base Transports -/

private theorem if_eq_ok_sib {P : Prop} [Decidable P] {α : Type _} {t e : Result α} {r : α}
    (h : (if P then t else e) = .ok r) :
    (P ∧ t = .ok r) ∨ (¬ P ∧ e = .ok r) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem env_enable_compact_name_intern_arenas_eq_sib
    {e e' : Kernel.env.Environment} {est : Std.Usize}
    (h : Kernel.env.Environment.enable_compact_name_intern e est = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys := by
  unfold Kernel.env.Environment.enable_compact_name_intern at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h; exact ⟨rfl, rfl⟩
      · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem env_reserve_for_export_arenas_eq_sib
    {e e' : Kernel.env.Environment} {nodes : Std.Usize} {track : Bool}
    (h : Kernel.env.Environment.reserve_for_export e nodes track = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys := by
  unfold Kernel.env.Environment.reserve_for_export at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨a, ha, h⟩
      rcases bind_eq_ok h with ⟨a1, ha1, h⟩
      have haEq : a = e.names := arena_reserve_eq ha
      have ha1Eq : a1 = e.name_keys := arena_reserve_eq ha1
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, back1⟩, hnm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, back2⟩, hdm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        unfold Kernel.env.Environment.name_map_mut at hnm
        rcases bind_eq_ok hnm with ⟨_, _, hnm⟩
        rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
        rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨_, rfl⟩
        unfold Kernel.env.Environment.decls_mut at hdm
        rcases bind_eq_ok hdm with ⟨_, _, hdm⟩
        rcases bind_eq_ok hdm with ⟨⟨_, _⟩, _, hdm⟩
        rcases Prod.mk.inj (Result.ok_injective hdm) with ⟨_, rfl⟩
        exact ⟨haEq, ha1Eq⟩
      · rcases bind_eq_ok h with ⟨e1, he1, h⟩
        rcases bind_eq_ok h with ⟨⟨_, back2⟩, hdm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        unfold Kernel.env.Environment.decls_mut at hdm
        rcases bind_eq_ok hdm with ⟨_, _, hdm⟩
        rcases bind_eq_ok hdm with ⟨⟨_, _⟩, _, hdm⟩
        rcases Prod.mk.inj (Result.ok_injective hdm) with ⟨_, rfl⟩
        rcases env_enable_compact_name_intern_arenas_eq_sib he1 with ⟨heN, heK⟩
        exact ⟨heN.trans haEq, heK.trans ha1Eq⟩

/-- `parse.Input.begin_read` preserves `SessionArenaBackingWF` and `sessionArenaLen` on both
`env.names` and `env.name_keys` (on both inner `Ok` and `Err` returns, without `w64`). -/
theorem parse_input_begin_read_arena_backing_wf
    {self self' : Kernel.parse.Input} {size : Option Std.U64} {drop_ingest : Bool}
    {r : core.result.Result (Bool × Bool) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.begin_read self size drop_ingest = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧
    SessionArenaBackingWF self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys := by
  unfold Kernel.parse.Input.begin_read at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN, hbK, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨self1, h1, h⟩
    have h1Eq : self1.env.names = self.env.names ∧ self1.env.name_keys = self.env.name_keys := by
      cases size with
      | none =>
        rcases if_eq_ok_sib h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨e, he, h1⟩
          cases Result.ok_injective h1
          rcases if_eq_ok_sib he with ⟨_, he⟩ | ⟨_, he⟩
          · exact env_enable_compact_name_intern_arenas_eq_sib he
          · cases Result.ok_injective he; exact ⟨rfl, rfl⟩
        · cases Result.ok_injective h1; exact ⟨rfl, rfl⟩
      | some size1 =>
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases bind_eq_ok h1 with ⟨e, he, h1⟩
        cases Result.ok_injective h1
        exact env_reserve_for_export_arenas_eq_sib he
    have hfinEnv : self'.env = self1.env := by
      dsimp only [core.mem.replace] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
      · cases size with
        | none =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
        | some _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
    have hN : self'.env.names = self.env.names := by rw [hfinEnv]; exact h1Eq.1
    have hK : self'.env.name_keys = self.env.name_keys := by rw [hfinEnv]; exact h1Eq.2
    rw [hN, hK]
    exact ⟨hbN, hbK, rfl, rfl⟩

/-- `parse.views.Input.restore_partial_definitions` leaves `env.names` and `env.name_keys`
unchanged. -/
theorem parse_views_restore_partial_definitions_arenas_eq
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.views.Input.restore_partial_definitions self = .ok self') :
    self'.env.names = self.env.names ∧ self'.env.name_keys = self.env.name_keys := by
  rcases parse_views_restore_partial_definitions_name_intern_eq h with ⟨_, _, _, hN, hK⟩
  exact ⟨hN, hK⟩

/-- `parse.views.Input.enter_module_view` leaves `env.names` and `env.name_keys` unchanged
on both inner `Ok` and `Err` returns. -/
theorem parse_views_enter_module_view_arenas_eq
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partialAxioms : Slice (Std.U32 × Std.U32)}
    {expose_all : Bool} {expose_private_of : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.Input.enter_module_view self modId modName imports partialAxioms
      expose_all expose_private_of = .ok (r, self')) :
    self'.env.names = self.env.names ∧ self'.env.name_keys = self.env.name_keys := by
  rcases parse_views_enter_module_view_name_intern_eq h with ⟨_, _, _, hN, hK⟩
  exact ⟨hN, hK⟩

/-- `parse.views.Input.enter_root_view` leaves `env.names` and `env.name_keys` unchanged
on both inner `Ok` and `Err` returns. -/
theorem parse_views_enter_root_view_arenas_eq
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partialAxioms : Slice (Std.U32 × Std.U32)}
    {expose_all : Bool} {expose_private_of : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.Input.enter_root_view self modId modName imports partialAxioms
      expose_all expose_private_of = .ok (r, self')) :
    self'.env.names = self.env.names ∧ self'.env.name_keys = self.env.name_keys := by
  rcases parse_views_enter_root_view_name_intern_eq h with ⟨_, _, _, hN, hK⟩
  exact ⟨hN, hK⟩

/-- `parse.transaction.Input.checkpoint_after_flush` preserves `SessionArenaBackingWF` on both
name arenas on both inner `Ok` and `Err` returns. -/
theorem parse_transaction_checkpoint_after_flush_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.transaction.Input.checkpoint_after_flush at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN, hbK⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, e⟩, hbt, h⟩
    have hbE := env_begin_transaction_arena_backing_wf w64 hlenN hlenK hbN hbK hbt
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact hbE
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact hbE

/-- `parse.transaction.Input.checkpoint` preserves `SessionArenaBackingWF` on both name arenas
on both inner `Ok` and `Err` returns. -/
theorem parse_transaction_checkpoint_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.transaction.Input.checkpoint self = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r0, self1⟩, hfl, h⟩
  rcases parse_input_flush_arena_backing_wf w64 hlenN hlenK hbN hbK hfl with
    ⟨hbN1, hbK1, hlenN1, hlenK1, _⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN1, hbK1⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    exact parse_transaction_checkpoint_after_flush_arena_backing_wf w64
      (by rw [hlenN1]; exact hlenN) (by rw [hlenK1]; exact hlenK) hbN1 hbK1 h

private theorem clear_dependencies_env_eq_sib
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.Input.clear_dependencies self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.Input.clear_dependencies at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; rfl

private theorem clear_checking_stores_env_eq_sib
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.transaction.Input.clear_checking_stores self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.transaction.Input.clear_checking_stores at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; rfl

private theorem forget_fingerprints_env_eq_sib
    {self self' : Kernel.parse.Input}
    (h : Kernel.declaration.identical.Input.forget_fingerprints self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.declaration.identical.Input.forget_fingerprints at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; rfl

/-- `parse.transaction.Input.commit_checkpoint` preserves `SessionArenaBackingWF` on both name
arenas on both inner `Ok` and `Err` returns. -/
theorem parse_transaction_commit_checkpoint_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN, hbK⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨cm, _, h⟩
    rcases bind_eq_ok h with ⟨⟨self0, _⟩, hho, h⟩
    have hself0 : self = self0 := by
      rcases if_eq_ok_sib hho with ⟨_, hho⟩ | ⟨_, hho⟩
      · exact (Prod.mk.inj (Result.ok_injective hho)).1
      · exact (Prod.mk.inj (Result.ok_injective hho)).1
    subst hself0
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr p =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hp : p.2 = self := by
        rcases if_eq_ok_sib hs with ⟨_, hs⟩ | ⟨_, hs⟩
        · rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases if_eq_ok_sib hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs); rfl
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      rw [hp]; exact ⟨hbN, hbK⟩
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
      rcases parse_input_flush_arena_backing_wf w64 hlenN hlenK hbN hbK hfl with
        ⟨hbN1, hbK1, _, _, _⟩
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hbN1, hbK1⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨self2, hself2, h⟩
        have hb2 : SessionArenaBackingWF self2.env.names ∧
            SessionArenaBackingWF self2.env.name_keys := by
          rcases if_eq_ok_sib hself2 with ⟨_, hself2⟩ | ⟨_, hself2⟩
          · rcases parse_views_restore_partial_definitions_arenas_eq hself2 with ⟨hN2, hK2⟩
            rw [hN2, hK2]; exact ⟨hbN1, hbK1⟩
          · cases Result.ok_injective hself2; exact ⟨hbN1, hbK1⟩
        rcases bind_eq_ok h with ⟨e, he, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        have hbE := env_commit_transaction_arena_backing_wf hb2.1 hb2.2 he
        rcases bind_eq_ok h with ⟨self3, hself3, h⟩
        have he3 : self3.env = e := by
          rcases if_eq_ok_sib hself3 with ⟨_, hself3⟩ | ⟨_, hself3⟩
          · rcases bind_eq_ok hself3 with ⟨self4, hcd, hself3⟩
            exact (parse_views_refresh_context_views_env_eq hself3).2.1.trans
              (clear_dependencies_env_eq_sib hcd)
          · cases Result.ok_injective hself3; rfl
        rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          change SessionArenaBackingWF self3.env.names ∧ SessionArenaBackingWF self3.env.name_keys
          rw [he3]; exact hbE
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          change SessionArenaBackingWF self3.env.names ∧ SessionArenaBackingWF self3.env.name_keys
          rw [he3]; exact hbE

/-- `parse.transaction.Input.rollback` preserves `SessionArenaBackingWF` on both name arenas
on both inner `Ok` and `Err` returns, for arbitrary `cp.names`. -/
theorem parse_transaction_rollback_arena_backing_wf
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hlenN : sessionArenaLen self.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen self.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.transaction.Input.rollback at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN, hbK⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self1, hcs, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self2, hff, h⟩
    have he1 := clear_checking_stores_env_eq_sib hcs
    have he2 := forget_fingerprints_env_eq_sib hff
    have he2' : self2.env = self.env := he2.trans he1
    rcases bind_eq_ok h with ⟨e, hrb, h⟩
    rw [he2'] at hrb
    have hbE := env_rollback_transaction_arena_backing_wf w64 hlenN hlenK hbN hbK hrb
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
    rcases bind_eq_ok h with ⟨self3, hrc, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    have he3 : self3.env = e := (parse_views_refresh_context_views_env_eq hrc).2.1
    change SessionArenaBackingWF self3.env.names ∧ SessionArenaBackingWF self3.env.name_keys
    rw [he3]; exact hbE

/-- `parse.pages.Budget.visit_input` preserves `SessionArenaBackingWF` on both name arenas. -/
theorem parse_pages_budget_visit_input_arena_backing_wf
    {budget budget' : Kernel.parse.pages.Budget} {self self' : Kernel.parse.Input}
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.pages.Budget.visit_input budget self = .ok (budget', self')) :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.pages.Budget.visit_input at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨e, _⟩, htp, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  exact env_trim_pass_arena_backing_wf hbN hbK htp

/-- `parse.pages.trim` preserves `SessionArenaBackingWF` on both name arenas. -/
theorem parse_pages_trim_arena_backing_wf
    {self self' : Kernel.parse.Input} {limit : Std.Usize}
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.pages.trim self limit = .ok self') :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.pages.trim at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, self1⟩, hv1, h⟩
  have hb1 := parse_pages_budget_visit_input_arena_backing_wf hbN hbK hv1
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨⟨_, self2⟩, hv2, h⟩
    cases Result.ok_injective h
    exact parse_pages_budget_visit_input_arena_backing_wf hb1.1 hb1.2 hv2
  · cases Result.ok_injective h
    exact hb1

/-- `parse.pages.trim_decoded_pages` preserves `SessionArenaBackingWF` on both name arenas. -/
theorem parse_pages_trim_decoded_pages_arena_backing_wf
    {self self' : Kernel.parse.Input}
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.pages.trim_decoded_pages self = .ok self') :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.pages.trim_decoded_pages at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  exact parse_pages_trim_arena_backing_wf hbN hbK h

private theorem release_checking_memory_loop_env_eq_sib :
    ∀ (self : Kernel.parse.Input) (i : Std.Usize) (self' : Kernel.parse.Input),
      Kernel.parse.Input.release_checking_memory_loop self i = .ok self' →
      self'.env = self.env := by
  partial_induct Kernel.parse.Input.release_checking_memory_loop
  intro loop ih self i self' h
  dsimp only at h
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨i3, _, h⟩
    have hrec := ih _ i3 self' h
    exact hrec
  · cases Result.ok_injective h; rfl

/-- `parse.Input.release_checking_memory` preserves `SessionArenaBackingWF` on both name arenas
on both inner `Ok` and `Err` returns. -/
theorem parse_input_release_checking_memory_arena_backing_wf
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hbN : SessionArenaBackingWF self.env.names)
    (hbK : SessionArenaBackingWF self.env.name_keys)
    (h : Kernel.parse.Input.release_checking_memory self = .ok (r, self')) :
    SessionArenaBackingWF self'.env.names ∧ SessionArenaBackingWF self'.env.name_keys := by
  unfold Kernel.parse.Input.release_checking_memory at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN, hbK⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨self1, hloop, h⟩
      rcases bind_eq_ok h with ⟨self2, htrim, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have he1 := release_checking_memory_loop_env_eq_sib self 0#usize self1 hloop
      exact parse_pages_trim_decoded_pages_arena_backing_wf
        (by rw [he1]; exact hbN) (by rw [he1]; exact hbK) htrim
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hbN, hbK⟩

private theorem env_name_loop_arena_base_eq_sib (s : Str) (bytes : Slice Std.U8) :
    ∀ (e : Kernel.env.Environment) (n : Std.U32)
      (start i : Std.Usize) (out : Std.U32) (e' : Kernel.env.Environment),
      Kernel.env.Environment.name_loop s e bytes n start i = .ok (out, e') →
      e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  partial_induct Kernel.env.Environment.name_loop
  intro loop ih e n start i out e' h
  dsimp only at h
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    rcases bind_eq_ok h with ⟨⟨e1, n1, start1⟩, hstep, h⟩
    have hb1 : e1.names.base = e.names.base ∧ e1.name_keys.base = e.name_keys.base := by
      cases s1 with
      | inr t =>
        rcases if_eq_ok_sib hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · cases Result.ok_injective hs1
        · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases if_eq_ok_sib hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
          · cases Result.ok_injective hs1
          · cases Sum.inr.inj (Result.ok_injective hs1)
            rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, -⟩
            exact ⟨rfl, rfl⟩
      | inl _ =>
        rcases bind_eq_ok hstep with ⟨⟨e2, _⟩, h2, hstep⟩
        rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, -⟩
        rcases if_eq_ok_sib h2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · rcases bind_eq_ok h2 with ⟨_, _, h2⟩
          rcases bind_eq_ok h2 with ⟨⟨_, e3⟩, hstr, h2⟩
          rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, -⟩
          exact env_str_name_arena_base_eq hstr
        · rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, -⟩
          exact ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨i3, _, h⟩
    rcases ih e1 n1 start1 i3 out e' h with ⟨hb2N, hb2K⟩
    exact ⟨hb2N.trans hb1.1, hb2K.trans hb1.2⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩

/-- `Environment.name` leaves `names.base` and `name_keys.base` unchanged. -/
theorem env_name_arena_base_eq
    {e e' : Kernel.env.Environment} {s : Str} {n : Std.U32}
    (h : Kernel.env.Environment.name e s = .ok (n, e')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  unfold Kernel.env.Environment.name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨o, _, h⟩
  cases o with
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩
  | none =>
    rcases bind_eq_ok h with ⟨bytes, _, h⟩
    exact env_name_loop_arena_base_eq_sib s bytes e 0#u32 0#usize 0#usize n e' h

private theorem env_replace_prefix_arena_base_eq_aux (e : Kernel.env.Environment) (old new : Std.U32) :
    ∀ (n : Std.U32) (opt : Option Std.U32) (e' : Kernel.env.Environment),
      Kernel.env.Environment.replace_prefix e n old new = .ok (opt, e') →
      e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  partial_induct Kernel.env.Environment.replace_prefix
  intro loop ih n opt e' h
  dsimp only at h
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nk1, _, h⟩
    cases nk1 with
    | Root =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl⟩
    | Str pre _ =>
      rcases bind_eq_ok h with ⟨⟨o, e1⟩, hrec, h⟩
      rcases ih pre o e1 hrec with ⟨hb1N, hb1K⟩
      cases o with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hb1N, hb1K⟩
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, e2⟩, hstr, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases env_str_name_arena_base_eq hstr with ⟨hb2N, hb2K⟩
        exact ⟨hb2N.trans hb1N, hb2K.trans hb1K⟩
    | Num pre _ =>
      rcases bind_eq_ok h with ⟨⟨o, e1⟩, hrec, h⟩
      rcases ih pre o e1 hrec with ⟨hb1N, hb1K⟩
      cases o with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hb1N, hb1K⟩
      | some _ =>
        rcases bind_eq_ok h with ⟨⟨_, e2⟩, hnum, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases env_num_name_arena_base_eq hnum with ⟨hb2N, hb2K⟩
        exact ⟨hb2N.trans hb1N, hb2K.trans hb1K⟩

/-- `Environment.replace_prefix` leaves `names.base` and `name_keys.base` unchanged. -/
theorem env_replace_prefix_arena_base_eq
    {e e' : Kernel.env.Environment} {n old new : Std.U32} {opt : Option Std.U32}
    (h : Kernel.env.Environment.replace_prefix e n old new = .ok (opt, e')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base :=
  env_replace_prefix_arena_base_eq_aux e old new n opt e' h

/-- `Environment.append_after` leaves `names.base` and `name_keys.base` unchanged. -/
theorem env_append_after_arena_base_eq
    {e e' : Kernel.env.Environment} {n out : Std.U32} {suffix : Str}
    (h : Kernel.env.Environment.append_after e n suffix = .ok (out, e')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  unfold Kernel.env.Environment.append_after at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨nk2, _, h⟩
  rcases bind_eq_ok h with ⟨⟨e1, _⟩, h1, h⟩
  have hb1 : e1.names.base = e.names.base ∧ e1.name_keys.base = e.name_keys.base := by
    cases nk2 with
    | Str _ _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨⟨_, e2⟩, hstr, h1⟩
      rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, -⟩
      exact env_str_name_arena_base_eq hstr
    | _ =>
      rcases bind_eq_ok h1 with ⟨⟨_, e2⟩, hstr, h1⟩
      rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, -⟩
      exact env_str_name_arena_base_eq hstr
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hb1
  · rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact hb1
    · rcases bind_eq_ok h with ⟨⟨_, e2⟩, hrp, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      rcases env_replace_prefix_arena_base_eq hrp with ⟨hb2N, hb2K⟩
      exact ⟨hb2N.trans hb1.1, hb2K.trans hb1.2⟩

private theorem read_name_part_env_eq_sib
    {self self' : Kernel.parse.Input} {part : Str}
    (h : Kernel.parse.views.Input.read_name_part self part = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.views.Input.read_name_part at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h; rfl
    · cases Result.ok_injective h; rfl
  · cases Result.ok_injective h; rfl

/-- `parse.Input.name_record` leaves `env.names.base` and `env.name_keys.base` unchanged
on both inner `Ok` and `Err` returns. -/
theorem parse_input_name_record_arena_base_eq
    {self self' : Kernel.parse.Input} {idx pre : Kernel.ingest.Index}
    {part : Kernel.ingest.NamePart}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.name_record self idx pre part = .ok (r, self')) :
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base := by
  unfold Kernel.parse.Input.name_record at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sib h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl⟩
    | Ok _ =>
      cases part with
      | Str part1 =>
        rcases bind_eq_ok h with ⟨self1, hrnp, h⟩
        rcases bind_eq_ok h with ⟨⟨_, e⟩, hstr, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        have he1 := read_name_part_env_eq_sib hrnp
        rw [he1] at hstr
        exact env_str_name_arena_base_eq hstr
      | Num num1 =>
        rcases bind_eq_ok h with ⟨⟨_, e⟩, hnum, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact env_num_name_arena_base_eq hnum

end LeapRefinement.Reader
