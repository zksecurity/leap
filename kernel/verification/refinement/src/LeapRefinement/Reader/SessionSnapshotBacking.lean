module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionFreezeBacking

/-!
# Snapshot Backing Preservation Through `freeze_within` and `thaw'`

Normal-return (`= .ok ...`) transport of `SessionArenaBackingWF`, `SessionBaseSealedWF`, exact
`sessionArenaLen`, and lockstep equal name-arena lengths across `storage.Base.renew_pages`,
`snapshot.thaw.Frozen.renew_pages`, `verified_arena.Arena.from_base`,
`env.Environment.from_loaded`, `snapshot.thaw.freeze_within`, `snapshot.thaw.freeze`, and
`snapshot.thaw.thaw'`.

## Scope and Non-Claims

- Covers the in-memory snapshot roundtrip (`Input` → `freeze_within`/`freeze` → `Frozen` →
  `thaw'` → `Input`) for the two environment name arenas (`names` and `name_keys`), including all
  ten refusal arms of `freeze_within` (even the partial-mutation arm where `names` was sealed
  before `name_keys` refused) and both the non-renewed and `Frozen.renew_pages` success branches.
- `storage_base_renew_pages_spec`, `snapshot_frozen_renew_pages_backing_wf`,
  `verified_arena_from_base_spec`, `env_from_loaded_spec`, and `snapshot_thaw_backing_wf` need no
  `w64` hypothesis; `freeze_within` / `freeze` take `w64` and `sessionArenaLen < 2 ^ 64` only for
  arms 10–11 where `Environment.freeze_tables` invokes `Arena.freeze` / `Base.append`.
- Reuses `SessionCopies.parse_views_refresh_context_views_env_eq` rather than unfolding
  `parse.views.Input.refresh_context`.
- Does not cover `snapshot.thaw.from_image`, `snapshot.thaw.base`, or `storage.Base.from_packed`
  (kept in a separate follow-up slice that reuses `verified_arena_from_base_spec` and
  `env_from_loaded_spec`), nor `Frozen.storage` / `Frozen.levels` backing, `SessionArenaWF`,
  `SessionArenaFlatOK`, `storage.Map` value bounds, `SessionCoreWF`, `FrozenViews` invariants,
  or termination.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Frozen name-arena backing predicate -/

/-- Sealed flat backing invariant for the two name arenas stored in `Kernel.snapshot.thaw.Frozen`
(`f.names` and `f.name_keys`), together with their lockstep length equality
`f.name_keys.len = f.names.len` needed by thawed callers (`env_name_key_ok_lt`,
`parse_views_has_copy_component_ok_lt`). -/
def SessionFrozenBackingWF (f : Kernel.snapshot.thaw.Frozen) : Prop :=
  SessionBaseSealedWF f.names ∧
  SessionBaseSealedWF f.name_keys ∧
  f.name_keys.len = f.names.len

/-! ## Private helpers -/

private theorem if_eq_ok_ssb {P : Prop} [Decidable P] {α : Type _} {t e : Result α} {r : α}
    (h : (if P then t else e) = .ok r) :
    (P ∧ t = .ok r) ∨ (¬ P ∧ e = .ok r) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem usize_eq_of_val_eq_ssb {a b : Std.Usize} (h : a.val = b.val) : a = b := by
  cases a with
  | mk bv1 =>
    cases b with
    | mk bv2 =>
      congr 1
      exact BitVec.eq_of_toNat_eq h

private theorem usize_val_lt_numBits_ssb (u : Std.Usize) :
    u.val < 2 ^ System.Platform.numBits := by
  simpa [UScalarTy.numBits] using u.hBounds

/-! ## `storage.Base.renew_pages` and `snapshot.thaw.Frozen.renew_pages` -/

/-- `storage.Base.renew_pages` only replaces `f.pages` inside `b.flat = some f`: it preserves
`values`, `len`, and the flat shape `(prefix_len, chunks, sealed_len, tail)` unconditionally, and
therefore preserves both `SessionBaseBackingWF` and `SessionBaseSealedWF` (no `w64` needed). -/
theorem storage_base_renew_pages_spec {T : Type _}
    {b b' : Kernel.storage.Base T}
    (h : Kernel.storage.Base.renew_pages b = .ok b') :
    b'.values = b.values ∧
    b'.len = b.len ∧
    (b.flat = none → b'.flat = none) ∧
    (∀ fl, b.flat = some fl →
      ∃ fl', b'.flat = some fl' ∧
        fl'.prefix_len = fl.prefix_len ∧
        fl'.chunks = fl.chunks ∧
        fl'.sealed_len = fl.sealed_len ∧
        fl'.tail = fl.tail) ∧
    (SessionBaseBackingWF b → SessionBaseBackingWF b') ∧
    (SessionBaseSealedWF b → SessionBaseSealedWF b') := by
  unfold Kernel.storage.Base.renew_pages at h
  cases hf : b.flat with
  | none =>
    simp only [hf] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, (fun _ => hf), (fun _ hsome => by cases hsome), id, id⟩
  | some fl =>
    simp only [hf] at h
    cases hp : fl.pages with
    | none =>
      simp only [hp] at h
      cases Result.ok_injective h
      refine ⟨rfl, rfl, (fun hn => by cases hn), ?_, id, id⟩
      intro fl0 hfl0
      cases Option.some.inj hfl0
      exact ⟨fl, hf, rfl, rfl, rfl, rfl⟩
    | some pages =>
      simp only [hp] at h
      rcases bind_eq_ok h with ⟨pages1, _, h⟩
      cases Result.ok_injective h
      refine ⟨rfl, rfl, (fun hn => by cases hn), ?_, ?_, ?_⟩
      · intro fl0 hfl0
        cases Option.some.inj hfl0
        exact ⟨{ fl with pages := some pages1 }, rfl, rfl, rfl, rfl, rfl⟩
      · intro hb
        unfold SessionBaseBackingWF at hb ⊢
        simpa [hf] using hb
      · intro hs
        rcases hs with ⟨hv, fl0, hfl0, htail, hle⟩
        rw [hf] at hfl0
        cases Option.some.inj hfl0
        exact ⟨hv, { fl with pages := some pages1 }, rfl, htail, hle⟩

/-- `snapshot.thaw.Frozen.renew_pages` preserves `names.len`, `name_keys.len`, `views`, `verdicts`,
`SessionBaseSealedWF` on both name bases, and `SessionFrozenBackingWF` (no `w64` needed). -/
theorem snapshot_frozen_renew_pages_backing_wf
    {f f' : Kernel.snapshot.thaw.Frozen}
    (h : Kernel.snapshot.thaw.Frozen.renew_pages f = .ok f') :
    f'.names.len = f.names.len ∧
    f'.name_keys.len = f.name_keys.len ∧
    f'.views = f.views ∧
    f'.verdicts = f.verdicts ∧
    (SessionBaseSealedWF f.names → SessionBaseSealedWF f'.names) ∧
    (SessionBaseSealedWF f.name_keys → SessionBaseSealedWF f'.name_keys) ∧
    (SessionFrozenBackingWF f → SessionFrozenBackingWF f') := by
  unfold Kernel.snapshot.thaw.Frozen.renew_pages at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨b1, hb1, h⟩
  rcases bind_eq_ok h with ⟨b2, hb2, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  rcases storage_base_renew_pages_spec hb1 with ⟨_, hlenN, _, _, _, hsealN⟩
  rcases storage_base_renew_pages_spec hb2 with ⟨_, hlenK, _, _, _, hsealK⟩
  refine ⟨hlenN, hlenK, rfl, rfl, hsealN, hsealK, ?_⟩
  intro hf
  rcases hf with ⟨hsN, hsK, heq⟩
  exact ⟨hsealN hsN, hsealK hsK, by dsimp only; rw [hlenK, hlenN, heq]⟩

/-! ## `verified_arena.Arena.from_base` and `env.Environment.from_loaded` -/

/-- `verified_arena.Arena.from_base` wraps `b` in an unleased, non-private arena with empty tail
and `sessionArenaLen a = b.len.val`, transporting both `SessionBaseBackingWF` and
`SessionBaseSealedWF` (no `w64` needed; directly reusable by `thaw'` and `from_image`). -/
theorem verified_arena_from_base_spec {T : Type _}
    {b : Kernel.storage.Base T} {a : Kernel.verified_arena.Arena T}
    (h : Kernel.verified_arena.Arena.from_base b = .ok a) :
    a.base.deref = b ∧
    a.tail.val = [] ∧
    a.private = false ∧
    a.leases = 0#usize ∧
    sessionArenaLen a = b.len.val ∧
    (SessionArenaBackingWF a ↔ SessionBaseBackingWF b) ∧
    (SessionBaseSealedWF b → SessionArenaBackingWF a ∧ SessionBaseSealedWF a.base.deref) := by
  unfold Kernel.verified_arena.Arena.from_base at h
  rcases bind_eq_ok h with ⟨a0, ha0, h⟩
  simp only [lift] at ha0
  cases Result.ok_injective ha0
  cases Result.ok_injective h
  have hbase : (alloc.sync.Arc.new b).deref = b := rfl
  have htail : (alloc.vec.Vec.new T).val = [] := by simp [alloc.vec.Vec.new]
  refine ⟨hbase, htail, rfl, rfl, ?_, ?_, ?_⟩
  · simp [sessionArenaLen, hbase, htail]
  · exact sessionArenaBackingWF_iff_base _
  · intro hs
    exact ⟨(sessionArenaBackingWF_iff_base _).mpr (sessionBaseSealedWF_to_backing hs), hs⟩

/-- `env.Environment.from_loaded` installs the five supplied tables verbatim with
`compact_name_intern = none` and `written = none` (no `w64` needed; directly reusable by `thaw'`
and `from_image`). -/
theorem env_from_loaded_spec
    {names : Kernel.verified_arena.Arena (alloc.sync.Arc Str)}
    {name_keys : Kernel.verified_arena.Arena Kernel.env.NameKey}
    {name_map : Kernel.storage.Map (alloc.sync.Arc Str) Std.U32}
    {name_intern : Kernel.storage.Map Kernel.env.NameKey Std.U32}
    {decls : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)}
    {e : Kernel.env.Environment}
    (h : Kernel.env.Environment.from_loaded names name_keys name_map name_intern decls = .ok e) :
    e.names = names ∧
    e.name_keys = name_keys ∧
    e.name_map.deref = name_map ∧
    e.name_intern = name_intern ∧
    e.decls.deref = decls ∧
    e.compact_name_intern = none ∧
    e.written = none := by
  unfold Kernel.env.Environment.from_loaded at h
  rcases bind_eq_ok h with ⟨a0, ha0, h⟩
  simp only [lift] at ha0
  cases Result.ok_injective ha0
  rcases bind_eq_ok h with ⟨a1, ha1, h⟩
  simp only [lift] at ha1
  cases Result.ok_injective ha1
  rcases bind_eq_ok h with ⟨e0, he0, h⟩
  cases Result.ok_injective h
  unfold Kernel.env.Environment.Insts.CoreDefaultDefault.default at he0
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨ocni, hocni, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨owr, howr, he0⟩
  cases Result.ok_injective he0
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hocni howr
  cases Result.ok_injective hocni
  cases Result.ok_injective howr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `snapshot.thaw.freeze_within` and `snapshot.thaw.freeze` -/

/-- Every `Err (err, input')` return of `snapshot.thaw.freeze_within` (across all ten refusal arms,
including partial mutation when `names` was sealed before `name_keys` refused) preserves
`SessionArenaBackingWF` and exact `sessionArenaLen` on both name arenas, leaves every non-`t`/non-`env`
field of `input` and every non-arena field of `env` unchanged, and keeps
`input'.env.name_keys = input.env.name_keys`. -/
theorem snapshot_freeze_within_err_backing_wf (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {budget : Std.Usize} {err : core.io.error.Error}
    (hlenN : sessionArenaLen input.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen input.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF input.env.names)
    (hbK : SessionArenaBackingWF input.env.name_keys)
    (h : Kernel.snapshot.thaw.freeze_within input budget = .ok (.Err (err, input'))) :
    SessionArenaBackingWF input'.env.names ∧
    SessionArenaBackingWF input'.env.name_keys ∧
    sessionArenaLen input'.env.names = sessionArenaLen input.env.names ∧
    sessionArenaLen input'.env.name_keys = sessionArenaLen input.env.name_keys ∧
    input' = { input with t := input'.t, env := input'.env } ∧
    input'.env = { input.env with names := input'.env.names, name_keys := input'.env.name_keys } ∧
    input'.env.name_keys = input.env.name_keys := by
  unfold Kernel.snapshot.thaw.freeze_within at h
  rcases bind_eq_ok h with ⟨r, _, h⟩
  cases r with
  | Err error1 =>
    rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with ⟨_, rfl⟩
    exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨b, _, h⟩
    rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with ⟨_, rfl⟩
      exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨b1, _, h⟩
      rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with ⟨_, rfl⟩
        exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨b2, _, h⟩
        rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with ⟨_, rfl⟩
          exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
        · rcases bind_eq_ok h with ⟨b3, _, h⟩
          rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with ⟨_, rfl⟩
            exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
          · rcases bind_eq_ok h with ⟨b4, _, h⟩
            rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
            · rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with ⟨_, rfl⟩
              exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
            · rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨⟨t, _⟩, _, h⟩
              rcases bind_eq_ok h with ⟨⟨o, s1⟩, _, h⟩
              cases o with
              | none =>
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with
                  ⟨_, rfl⟩
                exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
              | some storage1 =>
                rcases bind_eq_ok h with ⟨⟨o1, a⟩, _, h⟩
                cases o1 with
                | none =>
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with
                    ⟨_, rfl⟩
                  exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
                | some levels =>
                  rcases bind_eq_ok h with ⟨⟨o2, i⟩, _, h⟩
                  cases o2 with
                  | none =>
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with
                      ⟨_, rfl⟩
                    exact ⟨hbN, hbK, rfl, rfl, rfl, rfl, rfl⟩
                  | some level_map =>
                    rcases bind_eq_ok h with ⟨⟨o3, e⟩, hft, h⟩
                    cases o3 with
                    | none =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases Prod.mk.inj (core.result.Result.Err.inj (Result.ok_injective h)) with
                        ⟨_, rfl⟩
                      rcases env_freeze_tables_none_arena_backing_wf w64 hlenN hlenK hbN hbK hft
                        with ⟨hbN', hbK', hlenN', hlenK', hrec, hnk⟩
                      exact ⟨hbN', hbK', hlenN', hlenK', rfl, hrec, hnk⟩
                    | some t1 =>
                      rcases bind_eq_ok h with ⟨⟨views, input1⟩, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases bind_eq_ok h with ⟨i1, _, h⟩
                      rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
                      · rcases bind_eq_ok h with ⟨_, _, h⟩
                        rcases bind_eq_ok h with ⟨_, _, h⟩
                        cases Result.ok_injective h
                      · rcases bind_eq_ok h with ⟨_, _, h⟩
                        cases Result.ok_injective h

/-- Every `Ok frozen` return of `snapshot.thaw.freeze_within` (whether or not `Frozen.renew_pages`
runs) produces sealed flat name bases with exact `.len.val = sessionArenaLen input.env.{names,name_keys}`,
and establishes `SessionFrozenBackingWF frozen.deref` whenever the parent name arenas had equal
length (keeps `parse.Input.freeze_views` opaque). -/
theorem snapshot_freeze_within_ok_backing_wf (w64 : System.Platform.numBits = 64)
    {input : Kernel.parse.Input} {budget : Std.Usize}
    {frozen : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    (hlenN : sessionArenaLen input.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen input.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF input.env.names)
    (hbK : SessionArenaBackingWF input.env.name_keys)
    (h : Kernel.snapshot.thaw.freeze_within input budget = .ok (.Ok frozen)) :
    SessionBaseSealedWF frozen.deref.names ∧
    SessionBaseSealedWF frozen.deref.name_keys ∧
    frozen.deref.names.len.val = sessionArenaLen input.env.names ∧
    frozen.deref.name_keys.len.val = sessionArenaLen input.env.name_keys ∧
    (sessionArenaLen input.env.name_keys = sessionArenaLen input.env.names →
      SessionFrozenBackingWF frozen.deref) := by
  unfold Kernel.snapshot.thaw.freeze_within at h
  rcases bind_eq_ok h with ⟨r, _, h⟩
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
            · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
            · rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨⟨t, _⟩, _, h⟩
              rcases bind_eq_ok h with ⟨⟨o, s1⟩, _, h⟩
              cases o with
              | none => rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
              | some storage1 =>
                rcases bind_eq_ok h with ⟨⟨o1, a⟩, _, h⟩
                cases o1 with
                | none => rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
                | some levels =>
                  rcases bind_eq_ok h with ⟨⟨o2, i⟩, _, h⟩
                  cases o2 with
                  | none => rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
                  | some level_map =>
                    rcases bind_eq_ok h with ⟨⟨o3, e⟩, hft, h⟩
                    cases o3 with
                    | none => rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h
                    | some t1 =>
                      rcases t1 with ⟨names, name_keys, nm, ni, decls⟩
                      rcases env_freeze_tables_arena_backing_wf w64 hlenN hlenK hbN hbK hft with
                        ⟨_, _, _, _, _, _, _, hsome⟩
                      rcases hsome names name_keys nm ni decls rfl with
                        ⟨_, _, _, _, hsN, hsK, _, _, hlenN', hlenK'⟩
                      rcases bind_eq_ok h with ⟨⟨views, input1⟩, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_eq_ok_ssb h with ⟨_, h⟩ | ⟨_, h⟩
                      · rcases bind_eq_ok h with ⟨fr, hren, h⟩
                        rcases bind_eq_ok h with ⟨a1, ha1, h⟩
                        simp only [lift] at ha1
                        cases Result.ok_injective ha1
                        have hfr := core.result.Result.Ok.inj (Result.ok_injective h)
                        subst hfr
                        rcases snapshot_frozen_renew_pages_backing_wf hren with
                          ⟨hrLenN, hrLenK, _, _, hrSealN, hrSealK, _⟩
                        have hN : fr.names.len.val = sessionArenaLen input.env.names := by
                          simpa [hrLenN] using hlenN'
                        have hK : fr.name_keys.len.val = sessionArenaLen input.env.name_keys := by
                          simpa [hrLenK] using hlenK'
                        refine ⟨hrSealN hsN, hrSealK hsK, hN, hK, ?_⟩
                        intro heqLen
                        refine ⟨hrSealN hsN, hrSealK hsK, usize_eq_of_val_eq_ssb ?_⟩
                        dsimp only [alloc.sync.Arc.new, alloc.sync.Arc.deref]
                        rw [hK, hN, heqLen]
                      · rcases bind_eq_ok h with ⟨a1, ha1, h⟩
                        simp only [lift] at ha1
                        cases Result.ok_injective ha1
                        have hfr := core.result.Result.Ok.inj (Result.ok_injective h)
                        subst hfr
                        refine ⟨hsN, hsK, hlenN', hlenK', ?_⟩
                        intro heqLen
                        refine ⟨hsN, hsK, usize_eq_of_val_eq_ssb ?_⟩
                        dsimp only [alloc.sync.Arc.new, alloc.sync.Arc.deref]
                        rw [hlenK', hlenN', heqLen]

/-- Unified backing preservation for the public `snapshot.thaw.freeze` entry point across both
`Ok frozen` and `Err (err, input')` returns. -/
theorem snapshot_freeze_backing_wf (w64 : System.Platform.numBits = 64)
    {input : Kernel.parse.Input}
    {res : core.result.Result (alloc.sync.Arc Kernel.snapshot.thaw.Frozen)
      (core.io.error.Error × Kernel.parse.Input)}
    (hlenN : sessionArenaLen input.env.names < 2 ^ 64)
    (hlenK : sessionArenaLen input.env.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF input.env.names)
    (hbK : SessionArenaBackingWF input.env.name_keys)
    (h : Kernel.snapshot.thaw.freeze input = .ok res) :
    (∀ frozen, res = .Ok frozen →
      SessionBaseSealedWF frozen.deref.names ∧
      SessionBaseSealedWF frozen.deref.name_keys ∧
      frozen.deref.names.len.val = sessionArenaLen input.env.names ∧
      frozen.deref.name_keys.len.val = sessionArenaLen input.env.name_keys ∧
      (sessionArenaLen input.env.name_keys = sessionArenaLen input.env.names →
        SessionFrozenBackingWF frozen.deref)) ∧
    (∀ err input', res = .Err (err, input') →
      SessionArenaBackingWF input'.env.names ∧
      SessionArenaBackingWF input'.env.name_keys ∧
      sessionArenaLen input'.env.names = sessionArenaLen input.env.names ∧
      sessionArenaLen input'.env.name_keys = sessionArenaLen input.env.name_keys ∧
      input' = { input with t := input'.t, env := input'.env } ∧
      input'.env = { input.env with names := input'.env.names, name_keys := input'.env.name_keys } ∧
      input'.env.name_keys = input.env.name_keys) := by
  unfold Kernel.snapshot.thaw.freeze at h
  rcases bind_eq_ok h with ⟨lim, _, h⟩
  refine ⟨?_, ?_⟩
  · intro frozen hr
    subst hr
    exact snapshot_freeze_within_ok_backing_wf w64 hlenN hlenK hbN hbK h
  · intro err input' hr
    subst hr
    exact snapshot_freeze_within_err_backing_wf w64 hlenN hlenK hbN hbK h

/-! ## `snapshot.thaw.thaw'` -/

/-- `snapshot.thaw.thaw'` over sealed frozen name bases builds a `parse.Input` whose name arenas
satisfy `SessionArenaBackingWF` and `SessionBaseSealedWF` with empty tails, `private = false`,
`leases = 0#usize`, `compact_name_intern = none`, `written = none`, exact
`sessionArenaLen = base.deref.{names,name_keys}.len.val < 2 ^ System.Platform.numBits`, and
lockstep equal lengths whenever `base.deref.name_keys.len = base.deref.names.len` (no `w64`
needed; reuses `SessionCopies.parse_views_refresh_context_views_env_eq`). -/
theorem snapshot_thaw_backing_wf
    {base : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {input' : Kernel.parse.Input}
    (hsN : SessionBaseSealedWF base.deref.names)
    (hsK : SessionBaseSealedWF base.deref.name_keys)
    (h : Kernel.snapshot.thaw.thaw' base threads = .ok input') :
    SessionArenaBackingWF input'.env.names ∧
    SessionArenaBackingWF input'.env.name_keys ∧
    SessionBaseSealedWF input'.env.names.base.deref ∧
    input'.env.names.tail.val = [] ∧
    SessionBaseSealedWF input'.env.name_keys.base.deref ∧
    input'.env.name_keys.tail.val = [] ∧
    input'.env.names.private = false ∧
    input'.env.names.leases = 0#usize ∧
    input'.env.name_keys.private = false ∧
    input'.env.name_keys.leases = 0#usize ∧
    sessionArenaLen input'.env.names = base.deref.names.len.val ∧
    sessionArenaLen input'.env.name_keys = base.deref.name_keys.len.val ∧
    sessionArenaLen input'.env.names < 2 ^ System.Platform.numBits ∧
    sessionArenaLen input'.env.name_keys < 2 ^ System.Platform.numBits ∧
    input'.env.compact_name_intern = none ∧
    input'.env.written = none ∧
    (base.deref.name_keys.len = base.deref.names.len →
      sessionArenaLen input'.env.name_keys = sessionArenaLen input'.env.names) := by
  unfold Kernel.snapshot.thaw.thaw' at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨f3, ef3, h⟩
  simp only [lift] at ef3
  cases Result.ok_injective ef3
  rcases bind_eq_ok h with ⟨b1, eb1, h⟩
  rcases bind_eq_ok h with ⟨a1, ea1, h⟩
  rcases bind_eq_ok h with ⟨f4, ef4, h⟩
  simp only [lift] at ef4
  cases Result.ok_injective ef4
  rcases bind_eq_ok h with ⟨b2, eb2, h⟩
  rcases bind_eq_ok h with ⟨a2, ea2, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, ee, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨input1, htv, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, hrc⟩
  have henv1 : input1.env = e := by
    unfold Kernel.parse.Input.thaw_views at htv
    rcases bind_eq_ok htv with ⟨_, _, htv⟩
    cases Result.ok_injective htv
    rfl
  have henv' : input'.env = e :=
    (parse_views_refresh_context_views_env_eq hrc).2.1.trans henv1
  rcases storage_base_share_sealed_wf hsN eb1 with ⟨hsB1, hlenB1, _⟩
  rcases storage_base_share_sealed_wf hsK eb2 with ⟨hsB2, hlenB2, _⟩
  rcases verified_arena_from_base_spec ea1 with
    ⟨_, htail1, hpriv1, hleas1, hlenA1, _, hsealA1⟩
  rcases verified_arena_from_base_spec ea2 with
    ⟨_, htail2, hpriv2, hleas2, hlenA2, _, hsealA2⟩
  rcases hsealA1 hsB1 with ⟨hbA1, hsA1⟩
  rcases hsealA2 hsB2 with ⟨hbA2, hsA2⟩
  rcases env_from_loaded_spec ee with ⟨hEN, hEK, _, _, _, hcni, hwr⟩
  have hlenN : sessionArenaLen input'.env.names = base.deref.names.len.val := by
    rw [henv', hEN, hlenA1, hlenB1]
  have hlenK : sessionArenaLen input'.env.name_keys = base.deref.name_keys.len.val := by
    rw [henv', hEK, hlenA2, hlenB2]
  refine ⟨by rw [henv', hEN]; exact hbA1, by rw [henv', hEK]; exact hbA2,
    by rw [henv', hEN]; exact hsA1, by rw [henv', hEN]; exact htail1,
    by rw [henv', hEK]; exact hsA2, by rw [henv', hEK]; exact htail2,
    by rw [henv', hEN]; exact hpriv1, by rw [henv', hEN]; exact hleas1,
    by rw [henv', hEK]; exact hpriv2, by rw [henv', hEK]; exact hleas2,
    hlenN, hlenK,
    by rw [hlenN]; exact usize_val_lt_numBits_ssb base.deref.names.len,
    by rw [hlenK]; exact usize_val_lt_numBits_ssb base.deref.name_keys.len,
    by rw [henv']; exact hcni, by rw [henv']; exact hwr, ?_⟩
  intro heq
  rw [hlenK, hlenN, heq]

end LeapRefinement.Reader
