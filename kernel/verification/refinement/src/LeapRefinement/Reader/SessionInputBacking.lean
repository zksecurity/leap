module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionFinishRead
public import LeapRefinement.Reader.SessionViewBounds

/-!
# Input-Level Arena Backing Preservation

Preservation of `SessionArenaBackingWF` and `sessionArenaLen` on `env.names` and `env.name_keys`
(together with `views` equality) across `parse.Input.release_ingest_tables`,
`parse.Input.check_queued_with_order`, `parse.Input.flush_with_order`, `parse.Input.flush`, and
`parse.Input.finish_read`, instantiating the generic environment-predicate transfer in
`SessionFinishRead` with the parent snapshot/retire backing wrappers in `SessionViewBounds` and
the parent length helper `session_arena_freeze_len_eq` in `SessionLifecycle`.

## Scope and Non-Claims

- Normal-return (`= .ok ...`) preservation on the returned parent `parse.Input`, covering both
  inner `Ok` and inner `Err` replies.
- Requires only `w64`, `sessionArenaLen < 2 ^ 64` on both arenas, and `SessionArenaBackingWF` on
  both arenas; does not require `SessionCoreWF` or `SessionArenaFlatOK`.
- Does not claim `SessionArenaBackingWF` on the cloned checking snapshot `snap`, nor
  `SessionCoreWF`, `SessionArenaFlatOK`, interner preservation, index-map frames, termination, or
  pulled reader-loop equivalence.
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

end LeapRefinement.Reader
