module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore

/-!
# Whole-Session Core Invariant Across Read, View, Flush, and Transaction Lifecycles

Establishes normal-return preservation of `SessionCoreWF` directly against the extracted
`Kernel.Funs` bodies across the session lifecycle operations outside individual declaration
ingestion:

1. **Arena lifecycle primitives (`SessionArenaFlatOK`)**: `SessionArenaFlatOK` states the minimal
   flat-backing tail alignment required by `verified_arena.Arena.freeze` (vacuous when
   `base.flat = none`, i.e., for all in-memory sessions). Proves preservation of `SessionArenaWF`,
   `SessionArenaFlatOK`, and logical length across `verified_arena.Arena.freeze`,
   `verified_arena.Arena.fork_leased` (covering the returned parent arena), and
   `verified_arena.Arena.retire`, and proves that successful `verified_arena.Arena.truncate`
   preserves `SessionArenaWF` and `SessionArenaFlatOK` with logical length `min(requested, old)`.
2. **Read lifecycle and flushing**: normal-return preservation of `SessionCoreWF`,
   `SessionArenaFlatOK`, `clique`, and `env.written` across `parse.Input.begin_read`,
   `env.Environment.snapshot_for_checking`, `env.Environment.retire_snapshot`,
   `parse.Input.check_queued_with_order`, `parse.Input.flush_with_order`, `parse.Input.flush`,
   and `parse.Input.release_ingest_tables` (extending
   `SessionCore.parse_input_release_ingest_tables_session_wf` with `SessionArenaFlatOK`
   preservation).
3. **Module view transitions**: normal-return preservation of `SessionCoreWF` across
   `parse.views.ModuleViews.clear_view`, `parse.views.ModuleViews.select_all` (under
   `SessionCopiesValuesBounded`), `parse.views.Input.restore_partial_definitions`,
   `parse.views.Input.enter_module_view`, and `parse.views.Input.enter_root_view`.
4. **Transaction checkpoints, commit, and rollback**:
   - Normal-return preservation of `SessionCoreWF` across `env.Environment.begin_transaction`,
     `env.Environment.commit_transaction`, `parse.transaction.Input.checkpoint_after_flush`
     (which also records `cp.views.current = self.views.current`),
     `parse.transaction.Input.checkpoint` (which flushes first and delegates to
     `checkpoint_after_flush`), and `parse.transaction.Input.commit_checkpoint`.
   - Undo-replay rollback predicates (`SessionMapRollbackBounded` for `env.name_intern`,
     `SessionIndexMapRollbackBounded` for `self.names`) established by checkpoint opening,
     preserved by `storage.Map.insert`, `parse.IndexMap.insert` (under the nonwrap length bound
     `im.identity.val + im.dense.val.length < 2 ^ 64`, with the sparse/undo branch factored so an
     overflow guard routing `n = len = usize::MAX` to the sparse/undo path composes directly),
     and `parse.Input.name_record` (non-compact, `compact_name_intern = none`, as enforced by
     `begin_transaction`), and consumed by `env.Environment.rollback_transaction`,
     `parse.IndexMap.rollback`, `parse.views.ModuleViews.rollback`, and
     `parse.transaction.Input.rollback` (distinguishing owner mismatch `Err e → self' = self`,
     which leaves `clique` unchanged, from successful rollback `Ok () → sessionArenaLen
     self'.env.names = cp.names.val ∧ self'.clique = none`).
5. **Lifecycle composition chain**: `transaction_lifecycle_chain_new_checkpoint_name_record_rollback`
   is a normal-return implication chaining `parse.Input.new`, `checkpoint_after_flush` (`Ok cp`),
   `name_record` (with `compact_name_intern = none`), and `rollback` (`Ok ()`), deriving the
   flat-backing, view-current, nonwrap, and rollback-boundedness hypotheses along the chain and
   restoring `SessionCoreWF`, `SessionArenaFlatOK`, `sessionArenaLen = 1`, `clique = none`, and
   `env.written = none`. It does not construct `.ok` executions of those calls.

### Scope Outside This Module
- Totality or termination of checking, flush, view selection, transaction, or rollback calls: all
  theorems assert normal-return preservation (`= .ok ...`) on `SessionCoreWF`.
- Compact-on transactions (`env.Environment.begin_transaction` asserts
  `compact_name_intern.is_none()`).
- `parse.Input.finish_read` is outside this module.
- Exact denotation / transfer invariants and the pulled reader loop are outside this module.
- Establishing or preserving `SessionCopiesValuesBounded` across `parse.views.ModuleViews.register`
  (and returning it from the view-transition theorems) is outside this module.
- Preserving `SessionArenaFlatOK` across declaration and inductive ingestion outside the
  `name_record` step in Section 5 is outside this module.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Public Lifecycle Predicates and Low-Level Helpers -/

/-- Minimal flat-backing alignment for `verified_arena.Arena.freeze`: vacuous whenever
`a.base.flat = none` (every in-memory session), and satisfied by flat-backed arenas whose base
length lies in `[sealed_len, sealed_len + flat.tail.length]`. -/
def SessionArenaFlatOK {T : Type _} (a : Kernel.verified_arena.Arena T) : Prop :=
  ∀ fl, a.base.flat = some fl →
    fl.sealed_len.val ≤ a.base.len.val ∧
    a.base.len.val ≤ fl.sealed_len.val + fl.tail.val.length

/-- Every copy vector accessible by `storage.Map.index` in `copies` stores only handles strictly
below `bound`. -/
def SessionCopiesValuesBounded
    (copies : Kernel.storage.Map Std.U32 (alloc.vec.Vec Std.U32)) (bound : Nat) : Prop :=
  ∀ display vec,
    Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket Std.U32)
      PairU32VecU32.Insts.Leap_kernelStoragePageRecord copies display = .ok vec →
    ∀ c ∈ vec.val, c.val < bound

/-- Replaying `storage.MapUndo` entries newest-first onto a local overlay lookup function. -/
noncomputable def sessionReplayMap {K V : Type _}
    (es : List (K × Option V × Bool)) (f : K → Option V) : K → Option V :=
  letI := Classical.decEq K
  es.foldr (fun e g => Function.update g e.1 e.2.1) f

/-- Rollback-boundedness of a `storage.Map K Std.U32` with empty flat backing: when an undo log is
open, its top checkpoint start index lies within `undo.entries`, and replaying the undo suffix
newest-first onto `m.local` produces only values strictly below `bound`. -/
def SessionMapRollbackBounded {K : Type _}
    (m : Kernel.storage.Map K Std.U32) (bound : Nat) : Prop :=
  m.flat = none ∧
  ∀ undo, m.undo = some undo →
    let start := ((undo.checkpoints.val.getLast?).getD (undo.len, 0#usize)).2.val
    start ≤ undo.entries.val.length ∧
    ∀ k v,
      sessionReplayMap (undo.entries.val.drop start) m.local.contents.lookup k = some v →
      v.val < bound

/-- Wrapping conversion from `Nat` to `Std.U32` (matching `UScalar.cast .U32` on `Std.Usize`). -/
def sessionU32OfNat (j : Nat) : Std.U32 :=
  ⟨BitVec.ofNat 32 j⟩

/-- Logical value at dense slot `j` of an `IndexMap` `(identity, dense)` pair. -/
def sessionIndexMapDenseGet (id : Nat) (dense : List Std.U32) (j : Nat) : Option Std.U32 :=
  if j < id then some (sessionU32OfNat j) else dense[j - id]?

/-- Replaying `IndexUndo.replacements` newest-first onto a dense slot lookup function. -/
def sessionReplayIndexDense
    (rs : List (Std.Usize × Std.U32)) (f : Nat → Option Std.U32) : Nat → Option Std.U32 :=
  rs.foldr (fun p g => Function.update g p.1.val (some p.2)) f

/-- Replaying `IndexUndo.sparse` newest-first onto a sparse lookup function. -/
noncomputable def sessionReplayIndexSparse
    (es : List (Kernel.ingest.Index × Option Std.U32)) (f : Kernel.ingest.Index → Option Std.U32) :
    Kernel.ingest.Index → Option Std.U32 :=
  letI := Classical.decEq Kernel.ingest.Index
  es.foldr (fun e g => Function.update g e.1 e.2) f

/-- Rollback-boundedness of a `parse.IndexMap`: when an undo log is open, its top checkpoint cuts
lie within the undo vectors, `min undo.dense im.identity ≤ bound`, `undo.dense` does not exceed
`im.identity + im.dense.length`, every pending replacement index is `≥ im.identity`, replaying
pending replacements yields values `< bound` at all slots `[im.identity, undo.dense)`, and
replaying pending sparse entries yields values `< bound`. -/
def SessionIndexMapRollbackBounded (im : Kernel.parse.IndexMap) (bound : Nat) : Prop :=
  ∀ undo, im.undo = some undo →
    let cut := (undo.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)
    let replStart := cut.2.1.val
    let sparseStart := cut.2.2.val
    replStart ≤ undo.replacements.val.length ∧
    sparseStart ≤ undo.sparse.val.length ∧
    min undo.dense.val im.identity.val ≤ bound ∧
    undo.dense.val ≤ im.identity.val + im.dense.val.length ∧
    (∀ p ∈ undo.replacements.val.drop replStart,
      im.identity.val ≤ p.1.val ∧ p.1.val < undo.dense.val) ∧
    (∀ j, im.identity.val ≤ j → j < undo.dense.val → ∀ x,
      sessionReplayIndexDense (undo.replacements.val.drop replStart)
        (sessionIndexMapDenseGet im.identity.val im.dense.val) j = some x →
      x.val < bound) ∧
    (∀ k v,
      sessionReplayIndexSparse (undo.sparse.val.drop sparseStart)
        im.sparse.contents.lookup k = some v →
      v.val < bound)

/-! ### Private Arithmetic, Frame, and Collection Helpers -/

private theorem usize_max_eq_sl (w64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, w64]

private theorem usize_size_eq_sl (w64 : System.Platform.numBits = 64) :
    UScalar.size .Usize = 2 ^ 64 := by
  rw [UScalar.size_def]
  simp [UScalarTy.numBits, w64]

private theorem usize_wrapping_add_val_sl (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val + b.val < 2 ^ 64) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  change (UScalar.wrapping_add a b).val = _
  rw [UScalar.wrapping_add_val_eq, usize_size_eq_sl w64]
  exact Nat.mod_eq_of_lt h

private theorem usize_wrapping_sub_val_sl (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have ha : a.val < 2 ^ 64 := by
    have := a.hBounds; simp only [UScalarTy.numBits, w64] at this; exact this
  change (UScalar.wrapping_sub a b).val = _
  rw [UScalar.wrapping_sub_val_eq, usize_size_eq_sl w64,
    show a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_sub_lt_val_sl (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : a.val < b.val) :
    (core.num.Usize.wrapping_sub a b).val = 2 ^ 64 + a.val - b.val := by
  have hb : b.val < 2 ^ 64 := by
    have := b.hBounds; simp only [UScalarTy.numBits, w64] at this; exact this
  change (UScalar.wrapping_sub a b).val = _
  rw [UScalar.wrapping_sub_val_eq, usize_size_eq_sl w64,
    show a.val + (2 ^ 64 - b.val) = 2 ^ 64 + a.val - b.val by omega]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_cast_usize_val_sl (w64 : System.Platform.numBits = 64) (u : Std.U32) :
    (UScalar.cast .Usize u).val = u.val := by
  have hnum : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have hu : u.val < 2 ^ 32 := by
    have := u.hBounds; simpa [UScalarTy.U32_numBits_eq] using this
  simp only [UScalar.cast_val_eq, hnum]
  exact Nat.mod_eq_of_lt (by omega)

private theorem vec_pop_getLast_sl {T : Type} {v v' : alloc.vec.Vec T} {o : Option T}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (o, v')) :
    o = v.val.getLast? ∧ v'.val = v.val.dropLast := by
  simp only [alloc.vec.Vec.pop] at h
  cases hl : v.val.getLast? with
  | none =>
    simp only [hl] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [alloc.vec.Vec.from_val, List.dropLast_eq_take]⟩
  | some x =>
    simp only [hl] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [alloc.vec.Vec.from_val, List.dropLast_eq_take]⟩

private theorem vec_index_ok_sl {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
    Slice.getElem?_Usize_eq] at h
  cases hg : v.slice.val[i.val]? with
  | none => simp [hg] at h
  | some y =>
    simp only [hg] at h
    cases Result.ok_injective h
    exact hg

private theorem vec_len_val_sl {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len, Usize.ofNatCore, UScalar.ofNatCore_val_eq]

private theorem vec_index_mut_ok_sl {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = .ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index_mut at h
  rcases bind_eq_ok h with ⟨⟨x0, sb⟩, hs, h⟩
  dsimp only at h
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  unfold Slice.index_mut_usize at hs
  rcases bind_eq_ok hs with ⟨x1, hix, hs⟩
  rcases Prod.mk.inj (Result.ok_injective hs) with ⟨rfl, rfl⟩
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hix
  cases hg : v.slice.val[i.val]? with
  | none => simp [hg] at hix
  | some y =>
    simp only [hg] at hix
    cases Result.ok_injective hix
    exact ⟨hg, fun z => Slice.set_val_eq v.slice i z⟩

private theorem list_clone_u32_ok_sl {l : List Std.U32}
    {r : { l' : List Std.U32 // l'.length = l.length }}
    (h : List.clone core.clone.CloneU32.clone l = .ok r) :
    r.val = l := by
  have hs := List.clone_spec (clone := core.clone.CloneU32.clone) (l := l) (fun _ _ => rfl)
  rw [h] at hs
  simp only [Std.WP.spec_ok] at hs
  exact hs.1

private theorem arc_exclusive_mut_ok_sl {T : Type} {a : alloc.sync.Arc T} {t : T}
    {back : T → alloc.sync.Arc T}
    (h : Kernel.verified_exclusive.arc_exclusive_mut a = .ok (t, back)) :
    t = a ∧ ∀ y, back y = y := by
  unfold Kernel.verified_exclusive.arc_exclusive_mut at h
  rcases bind_eq_ok h with ⟨⟨o, gb⟩, hgm, h⟩
  rcases alloc.sync.Arc.get_mut.law _ a o gb hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · rcases bind_eq_ok h with ⟨_, hexp, _⟩
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · rcases bind_eq_ok h with ⟨⟨t0, eb⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun y => hback y⟩

/-- Frame equivalence on all fields observed by `SessionCoreWF`, `SessionArenaFlatOK`, `clique`,
and `env.written`. -/
private def SessionLifecycleFrameEq (a b : Kernel.parse.Input) : Prop :=
  b.env.names = a.env.names ∧
  b.env.name_keys = a.env.name_keys ∧
  b.env.name_intern = a.env.name_intern ∧
  b.env.compact_name_intern = a.env.compact_name_intern ∧
  b.env.written = a.env.written ∧
  b.clique = a.clique ∧
  b.names = a.names ∧
  b.views.local = a.views.local

private theorem sessionLifecycleFrameEq_refl (a : Kernel.parse.Input) :
    SessionLifecycleFrameEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sessionLifecycleFrameEq_trans {a b c : Kernel.parse.Input}
    (h1 : SessionLifecycleFrameEq a b) (h2 : SessionLifecycleFrameEq b c) :
    SessionLifecycleFrameEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

private theorem sessionCoreWF_of_lifecycleFrameEq {a b : Kernel.parse.Input}
    (hwf : SessionCoreWF a) (hf : SessionLifecycleFrameEq a b) :
    SessionCoreWF b := by
  rcases hwf with ⟨hn, hk, hlen, hpos, hcl, him, hvl, hni, hcni⟩
  rcases hf with ⟨en, ek, eni, ecni, _, ecl, eim, evl⟩
  refine ⟨en ▸ hn, ek ▸ hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ek, en]; exact hlen
  · rw [en]; exact hpos
  · unfold SessionCliqueBoundsInv at hcl ⊢
    rw [ecl, en]; exact hcl
  · rw [eim, en]; exact him
  · rw [evl, en]; exact hvl
  · rw [eni, en]; exact hni
  · rw [ecni, en]; exact hcni

private theorem sessionArenaFlatOK_of_lifecycleFrameEq {a b : Kernel.parse.Input}
    (hfn : SessionArenaFlatOK a.env.names) (hfk : SessionArenaFlatOK a.env.name_keys)
    (hf : SessionLifecycleFrameEq a b) :
    SessionArenaFlatOK b.env.names ∧ SessionArenaFlatOK b.env.name_keys :=
  ⟨hf.1 ▸ hfn, hf.2.1 ▸ hfk⟩

/-! ### Arena Freeze, Fork, Retire, and Truncate -/

private theorem arena_index_iff_try_get_sl {T : Type} (inst : Kernel.storage.PageRecord T)
    (a : Kernel.verified_arena.Arena T) (i : Std.Usize) (v : T) :
    Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inst a i = .ok v ↔
    Kernel.verified_arena.Arena.try_get inst a i = .ok (some v) := by
  unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    Kernel.verified_arena.Arena.get Kernel.verified_arena.Arena.try_get
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok]
  constructor
  · intro h
    rcases bind_eq_ok h with ⟨o, ho, h⟩
    cases o with
    | none => simp [core.option.Option.expect] at h
    | some x =>
      simp [core.option.Option.expect] at h
      subst h
      exact ho
  · intro h
    simp [h, core.option.Option.expect]

private theorem try_get_eq_sl {T : Type _} (inst : Kernel.storage.PageRecord T)
    (a : Kernel.verified_arena.Arena T) (i : Std.Usize) :
    Kernel.verified_arena.Arena.try_get inst a i =
      match a.base.values.val[i.val]? with
      | some x => .ok (some x)
      | none =>
        match a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? with
        | some y => .ok (some y)
        | none => Kernel.storage.Base.get_packed inst a.base i := by
  unfold Kernel.verified_arena.Arena.try_get Kernel.storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, Std.bind_ok, alloc.vec.Vec.deref, Slice.from_val,
    core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  cases a.base.values.val[i.val]? with
  | some x => rfl
  | none =>
    simp only
    cases a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? <;> rfl

private theorem get_packed_none_sl {T : Type _} (inst : Kernel.storage.PageRecord T)
    {b : Kernel.storage.Base T} (hf : b.flat = none) (i : Std.Usize) :
    Kernel.storage.Base.get_packed inst b i = .ok none := by
  unfold Kernel.storage.Base.get_packed
  simp [hf, core.option.Option.as_ref]

private theorem get_packed_ge_sealed_sl (w64 : System.Platform.numBits = 64)
    {T : Type _} (inst : Kernel.storage.PageRecord T)
    {b : Kernel.storage.Base T} {fl : Kernel.storage.Flat T}
    (hf : b.flat = some fl) {i : Std.Usize} (hi : fl.sealed_len.val ≤ i.val) :
    Kernel.storage.Base.get_packed inst b i = .ok (fl.tail.val[i.val - fl.sealed_len.val]?) := by
  have hge : i ≥ fl.sealed_len := by rw [ge_iff_le, UScalar.le_equiv]; exact hi
  have hw := usize_wrapping_sub_val_sl w64 i fl.sealed_len hi
  unfold Kernel.storage.Base.get_packed
  simp only [hf, core.option.Option.as_ref, Std.bind_ok, hge, ↓reduceIte, lift,
    alloc.vec.Vec.deref, Slice.from_val, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, hw]

private theorem get_packed_lt_sealed_congr_sl {T : Type _} (inst : Kernel.storage.PageRecord T)
    {b1 b2 : Kernel.storage.Base T} {fl1 fl2 : Kernel.storage.Flat T}
    (hf1 : b1.flat = some fl1) (hf2 : b2.flat = some fl2)
    (hseal : fl2.sealed_len = fl1.sealed_len)
    (hpref : fl2.prefix_len = fl1.prefix_len)
    (hpages : fl2.pages = fl1.pages)
    (hchunks : fl2.chunks = fl1.chunks)
    {i : Std.Usize} (hi : i.val < fl1.sealed_len.val) :
    Kernel.storage.Base.get_packed inst b2 i = Kernel.storage.Base.get_packed inst b1 i := by
  have hng1 : ¬ (i ≥ fl1.sealed_len) := by rw [ge_iff_le, UScalar.le_equiv]; omega
  have hng2 : ¬ (i ≥ fl2.sealed_len) := by rw [hseal]; exact hng1
  unfold Kernel.storage.Base.get_packed
  simp only [hf1, hf2, core.option.Option.as_ref, Std.bind_ok, hng1, hng2, ↓reduceIte,
    hpref, hpages, hchunks]

theorem base_append_spec_sl (w64 : System.Platform.numBits = 64) {T : Type _}
    {b b' : Kernel.storage.Base T} {tail tail' : alloc.vec.Vec T}
    (hbound : b.len.val + tail.val.length < 2 ^ 64)
    (h : Kernel.storage.Base.append b tail = .ok (b', tail')) :
    b'.len.val = b.len.val + tail.val.length ∧
    tail'.val = [] ∧
    ((b.flat = none ∧ b'.flat = none ∧ b'.values.val = b.values.val ++ tail.val) ∨
     (∃ fl t', b.flat = some fl ∧ b'.values = b.values ∧
       b'.flat = some { fl with tail := t' } ∧ t'.val = fl.tail.val ++ tail.val)) := by
  have hlen' : (Std.Usize.wrapping_add b.len (alloc.vec.Vec.len tail)).val =
      b.len.val + tail.val.length := by
    apply usize_wrapping_add_val_sl w64
    simpa [alloc.vec.Vec.len] using hbound
  unfold Kernel.storage.Base.append at h
  cases hf : b.flat with
  | none =>
    simp only [hf, lift, Std.bind_ok] at h
    rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    have heq : isEmp = b.values.val.isEmpty := (Result.ok_injective hisEmp).symm
    rw [heq] at h
    by_cases he : b.values.val.isEmpty = true
    · have hnil : b.values.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      split at h
      · simp only [core.mem.swap] at h
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨hlen', hnil, .inl ⟨rfl, rfl, by simp [hnil]⟩⟩
      · rcases bind_eq_ok h with ⟨⟨v1, t1⟩, happ, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
          exact ⟨hlen', rfl, .inl ⟨rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
        · simp at happ
    · have hne : b.values.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨⟨v1, t1⟩, happ, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
        exact ⟨hlen', rfl, .inl ⟨rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
      · simp at happ
  | some fl =>
    simp only [hf, lift, Std.bind_ok] at h
    rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    have heq : isEmp = fl.tail.val.isEmpty := (Result.ok_injective hisEmp).symm
    rw [heq] at h
    by_cases he : fl.tail.val.isEmpty = true
    · have hnil : fl.tail.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      split at h
      · simp only [core.mem.swap] at h
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨hlen', hnil, .inr ⟨fl, tail, rfl, rfl, rfl, by simp [hnil]⟩⟩
      · rcases bind_eq_ok h with ⟨⟨v1, t1⟩, happ, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
          exact ⟨hlen', rfl, .inr ⟨fl, _, rfl, rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
        · simp at happ
    · have hne : fl.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨⟨v1, t1⟩, happ, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
        exact ⟨hlen', rfl, .inr ⟨fl, _, rfl, rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
      · simp at happ

/-- `Arena.freeze` preserves `sessionArenaLen` on both `true` and `false` returns, assuming `w64`
and `sessionArenaLen a < 2 ^ 64` so `Base.append` does not wrap. -/
theorem session_arena_freeze_len_eq (w64 : System.Platform.numBits = 64) {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {b : Bool}
    (hlen : sessionArenaLen a < 2 ^ 64)
    (h : Kernel.verified_arena.Arena.freeze a = .ok (b, a')) :
    sessionArenaLen a' = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.freeze at h
  rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
  by_cases he : isEmp = true
  · simp only [he, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
  have hne : isEmp = false := Bool.eq_false_iff.mpr he
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hpriv : a.private = true
  · simp only [hpriv, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
  have hprivF : a.private = false := Bool.eq_false_iff.mpr hpriv
  simp only [hprivF, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlease : a.leases > 0#usize
  · simp only [hlease, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
  simp only [hlease, ↓reduceIte] at h
  rcases bind_eq_ok h with ⟨⟨base0, back⟩, hex, h⟩
  rcases arc_exclusive_mut_ok_sl hex with ⟨rfl, hback⟩
  rcases bind_eq_ok h with ⟨⟨b1, v1⟩, happ, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  simp only [hback]
  have hbound : (alloc.sync.Arc.deref a.base).len.val + a.tail.val.length < 2 ^ 64 := by
    simpa [sessionArenaLen] using hlen
  rcases base_append_spec_sl w64 hbound happ with ⟨hl1, hv1, _⟩
  simp only [sessionArenaLen, alloc.sync.Arc.deref, hl1, hv1, List.length_nil]
  omega

/-- Normal-return preservation of `SessionArenaWF`, `SessionArenaFlatOK`, and `sessionArenaLen`
across `verified_arena.Arena.freeze` when it succeeds (`true`). -/
theorem session_arena_freeze_wf (w64 : System.Platform.numBits = 64) {T : Type _}
    {inst : Kernel.storage.PageRecord T} {a a' : Kernel.verified_arena.Arena T}
    (hwf : SessionArenaWF inst a) (hflat : SessionArenaFlatOK a)
    (h : Kernel.verified_arena.Arena.freeze a = .ok (true, a')) :
    SessionArenaWF inst a' ∧ SessionArenaFlatOK a' ∧ sessionArenaLen a' = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.freeze at h
  rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
  simp only [alloc.vec.Vec.is_empty] at hisEmp
  have heq : isEmp = a.tail.val.isEmpty := (Result.ok_injective hisEmp).symm
  rw [heq] at h
  by_cases he : a.tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hflat, rfl⟩
  have hne : a.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hpriv : a.private = true
  · simp only [hpriv, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  have hprivF : a.private = false := Bool.eq_false_iff.mpr hpriv
  simp only [hprivF, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlease : a.leases > 0#usize
  · simp only [hlease, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [hlease, ↓reduceIte] at h
  rcases bind_eq_ok h with ⟨⟨base0, back⟩, hex, h⟩
  rcases arc_exclusive_mut_ok_sl hex with ⟨rfl, hback⟩
  rcases bind_eq_ok h with ⟨⟨b1, v1⟩, happ, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  simp only [hback]
  rcases base_append_spec_sl w64 hwf.1 happ with ⟨hl1, hv1, hshape⟩
  have hlenEq : sessionArenaLen { base := b1, tail := v1, «private» := false, leases := a.leases } = sessionArenaLen a := by
    simp only [sessionArenaLen, alloc.sync.Arc.deref, hl1, hv1, List.length_nil]
    omega
  have hwrap : ∀ i : Std.Usize, i.val < a.base.len.val →
      a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none := by
    intro i hi
    rw [usize_wrapping_sub_lt_val_sl w64 i a.base.len hi]
    apply List.getElem?_eq_none
    have hlt := hwf.1
    simp only [sessionArenaLen, alloc.sync.Arc.deref] at hlt
    omega
  rcases hshape with ⟨hf0, hf1, hvals⟩ | ⟨fl, t', hf0, hvals, hf1, ht'⟩
  · have hflat' : SessionArenaFlatOK { base := b1, tail := v1, «private» := false, leases := a.leases } := by
      intro fl' hfl'; simp [hf1] at hfl'
    have hwf' : SessionArenaWF inst { base := b1, tail := v1, «private» := false, leases := a.leases } := by
      refine ⟨by rw [hlenEq]; exact hwf.1, fun i hi => ?_⟩
      rw [hlenEq] at hi
      have hlenLe : a.base.len.val ≤ a.base.values.val.length := by
        by_contra hlt
        have hidxLt : a.base.values.val.length < a.base.len.val := by omega
        have hlt64 : a.base.values.val.length < 2 ^ 64 := by
          have := a.base.len.hBounds; simp only [UScalarTy.numBits, w64] at this; omega
        let idx : Std.Usize := UScalar.ofNatCore a.base.values.val.length
          (by simp [UScalarTy.numBits, w64]; omega)
        have hidxVal : idx.val = a.base.values.val.length := by
          simp [idx, UScalar.ofNatCore_val_eq]
        have hidxIn : idx.val < sessionArenaLen a := by
          simp only [sessionArenaLen, alloc.sync.Arc.deref]; omega
        obtain ⟨v, hv⟩ := hwf.2 idx hidxIn
        rw [arena_index_iff_try_get_sl, try_get_eq_sl] at hv
        simp only [alloc.sync.Arc.deref] at hf0
        rw [List.getElem?_eq_none (by omega), hwrap idx (by omega), get_packed_none_sl inst hf0] at hv
        cases Result.ok_injective hv
      have hiLen : i.val < b1.values.val.length := by
        rw [hvals, List.length_append]
        simp only [sessionArenaLen, alloc.sync.Arc.deref] at hi ⊢
        omega
      refine ⟨b1.values.val[i.val], ?_⟩
      rw [arena_index_iff_try_get_sl, try_get_eq_sl]
      simp [List.getElem?_eq_getElem hiLen]
    exact ⟨hwf', hflat', hlenEq⟩
  · have hfl0 := hflat fl hf0
    simp only [alloc.sync.Arc.deref] at hf0
    have hflat' : SessionArenaFlatOK { base := b1, tail := v1, «private» := false, leases := a.leases } := by
      intro fl' hfl'
      simp only [hf1, Option.some.injEq] at hfl'
      subst hfl'
      simp only [alloc.sync.Arc.deref] at hl1 ⊢
      rw [hl1, ht', List.length_append]
      omega
    have hwf' : SessionArenaWF inst { base := b1, tail := v1, «private» := false, leases := a.leases } := by
      refine ⟨by rw [hlenEq]; exact hwf.1, fun i hi => ?_⟩
      rw [hlenEq] at hi
      by_cases hlt : i.val < a.base.len.val
      · obtain ⟨v, hv⟩ := hwf.2 i hi
        rw [arena_index_iff_try_get_sl, try_get_eq_sl] at hv
        refine ⟨v, ?_⟩
        rw [arena_index_iff_try_get_sl, try_get_eq_sl]
        simp only [alloc.sync.Arc.deref, hvals, hv1] at hv ⊢
        cases hval : a.base.values.val[i.val]? with
        | some x =>
          simp only [hval] at hv ⊢
          exact hv
        | none =>
          simp only [hval, hwrap i hlt] at hv
          simp only [List.getElem?_nil]
          by_cases hseal : i.val < fl.sealed_len.val
          · rw [get_packed_lt_sealed_congr_sl inst hf0 hf1 rfl rfl rfl rfl hseal]
            exact hv
          · rw [get_packed_ge_sealed_sl w64 inst hf0 (by omega)] at hv
            rw [get_packed_ge_sealed_sl w64 inst hf1
              (show ({ fl with tail := t' }).sealed_len.val ≤ i.val by dsimp only; omega)]
            have hget : fl.tail.val[i.val - fl.sealed_len.val]? = some v := Result.ok_injective hv
            have hidxLt : i.val - fl.sealed_len.val < fl.tail.val.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hget
              cases hget
            dsimp only
            rw [ht', List.getElem?_append_left hidxLt, hget]
      · cases hval : b1.values.val[i.val]? with
        | some x =>
          refine ⟨x, ?_⟩
          rw [arena_index_iff_try_get_sl, try_get_eq_sl]
          simp [hval]
        | none =>
          have hge : fl.sealed_len.val ≤ i.val := by omega
          have hidxLt : i.val - fl.sealed_len.val < t'.val.length := by
            rw [ht', List.length_append]
            simp only [sessionArenaLen, alloc.sync.Arc.deref] at hi
            omega
          refine ⟨t'.val[i.val - fl.sealed_len.val], ?_⟩
          rw [arena_index_iff_try_get_sl, try_get_eq_sl]
          simp only [hval, hv1, List.getElem?_nil]
          rw [get_packed_ge_sealed_sl w64 inst hf1 hge]
          simp [List.getElem?_eq_getElem hidxLt]
    exact ⟨hwf', hflat', hlenEq⟩

/-- Normal-return preservation of `SessionArenaWF`, `SessionArenaFlatOK`, and `sessionArenaLen`
across `verified_arena.Arena.fork_leased`. -/
theorem session_arena_fork_leased_wf {T : Type _}
    {inst : Kernel.storage.PageRecord T} {a child a' : Kernel.verified_arena.Arena T}
    {lease : Kernel.verified_arena.ArenaLease}
    (hwf : SessionArenaWF inst a) (hflat : SessionArenaFlatOK a)
    (h : Kernel.verified_arena.Arena.fork_leased a = .ok ((child, lease), a')) :
    SessionArenaWF inst a' ∧ SessionArenaFlatOK a' ∧ sessionArenaLen a' = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.fork_leased at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  refine ⟨⟨hwf.1, fun i hi => ?_⟩, hflat, rfl⟩
  obtain ⟨v, hv⟩ := hwf.2 i hi
  exact ⟨v, by simpa only [arena_index_iff_try_get_sl, try_get_eq_sl] using hv⟩

/-- Normal-return preservation of `SessionArenaWF`, `SessionArenaFlatOK`, and `sessionArenaLen`
across `verified_arena.Arena.retire`. -/
theorem session_arena_retire_wf {T : Type _}
    {inst : Kernel.storage.PageRecord T} {a a' : Kernel.verified_arena.Arena T}
    {lease : Kernel.verified_arena.ArenaLease}
    (hwf : SessionArenaWF inst a) (hflat : SessionArenaFlatOK a)
    (h : Kernel.verified_arena.Arena.retire a lease = .ok a') :
    SessionArenaWF inst a' ∧ SessionArenaFlatOK a' ∧ sessionArenaLen a' = sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.retire at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  refine ⟨⟨hwf.1, fun i hi => ?_⟩, hflat, rfl⟩
  obtain ⟨v, hv⟩ := hwf.2 i hi
  exact ⟨v, by simpa only [arena_index_iff_try_get_sl, try_get_eq_sl] using hv⟩

/-- Normal-return preservation of `SessionArenaWF` and `SessionArenaFlatOK` across
`verified_arena.Arena.truncate` when it succeeds (`true`), setting the logical length to
`min n.val (sessionArenaLen a)`. -/
theorem session_arena_truncate_wf (w64 : System.Platform.numBits = 64) {T : Type _}
    {inst : Kernel.storage.PageRecord T} {a a' : Kernel.verified_arena.Arena T} {n : Std.Usize}
    (hwf : SessionArenaWF inst a) (hflat : SessionArenaFlatOK a)
    (h : Kernel.verified_arena.Arena.truncate a n = .ok (true, a')) :
    SessionArenaWF inst a' ∧ SessionArenaFlatOK a' ∧
    sessionArenaLen a' = min n.val (sessionArenaLen a) := by
  unfold Kernel.verified_arena.Arena.truncate at h
  rcases bind_eq_ok h with ⟨b0, hb0, h⟩
  simp only [lift, alloc.sync.Arc.deref] at hb0
  cases Result.ok_injective hb0
  rcases bind_eq_ok h with ⟨blen, hblen, h⟩
  simp only [Kernel.storage.Base.impl.len] at hblen
  cases Result.ok_injective hblen
  by_cases hge : n ≥ a.base.len
  · simp only [hge, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, hb1, h⟩
    simp only [lift, alloc.sync.Arc.deref] at hb1
    cases Result.ok_injective hb1
    rcases bind_eq_ok h with ⟨_, hbl1, h⟩
    simp only [Kernel.storage.Base.impl.len] at hbl1
    cases Result.ok_injective hbl1
    rcases bind_eq_ok h with ⟨sub, hsub, h⟩
    simp only [lift] at hsub
    cases Result.ok_injective hsub
    rcases bind_eq_ok h with ⟨v, hv, h⟩
    have hvVal : v.val = a.tail.val.take (Std.Usize.wrapping_sub n a.base.len).val := by
      simp only [alloc.vec.Vec.truncate] at hv
      cases Result.ok_injective hv
      simp [alloc.vec.Vec.from_val]
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    have hle : a.base.len.val ≤ n.val := by rw [ge_iff_le, UScalar.le_equiv] at hge; exact hge
    have hsubVal : (Std.Usize.wrapping_sub n a.base.len).val = n.val - a.base.len.val :=
      usize_wrapping_sub_val_sl w64 n a.base.len hle
    have hlen' : sessionArenaLen { a with tail := v } = min n.val (sessionArenaLen a) := by
      simp only [sessionArenaLen, alloc.sync.Arc.deref, hvVal, List.length_take, hsubVal]
      omega
    refine ⟨⟨by rw [hlen']; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hwf.1, ?_⟩, hflat, hlen'⟩
    intro i hi
    rw [hlen'] at hi
    obtain ⟨val, hval⟩ := hwf.2 i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
    refine ⟨val, ?_⟩
    rw [arena_index_iff_try_get_sl, try_get_eq_sl] at hval ⊢
    cases hbv : a.base.values.val[i.val]? with
    | some x =>
      simp only [hbv] at hval ⊢
      exact hval
    | none =>
      simp only [hbv] at hval ⊢
      by_cases hilt : i.val < a.base.len.val
      · have hwrap1 : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none := by
          rw [usize_wrapping_sub_lt_val_sl w64 i a.base.len hilt]
          apply List.getElem?_eq_none
          have hlt := hwf.1; simp only [sessionArenaLen, alloc.sync.Arc.deref] at hlt; omega
        have hwrap2 : v.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none := by
          rw [hvVal, usize_wrapping_sub_lt_val_sl w64 i a.base.len hilt]
          apply List.getElem?_eq_none
          rw [List.length_take]
          have hlt := hwf.1; simp only [sessionArenaLen, alloc.sync.Arc.deref] at hlt; omega
        simp only [hwrap1, hwrap2] at hval ⊢
        exact hval
      · have hige : a.base.len.val ≤ i.val := by omega
        have hwi : (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val :=
          usize_wrapping_sub_val_sl w64 i a.base.len hige
        have hltTake : i.val - a.base.len.val < (Std.Usize.wrapping_sub n a.base.len).val := by
          rw [hsubVal]; omega
        simp only [hvVal, hwi, List.getElem?_take_of_lt hltTake]
        rw [hwi] at hval
        exact hval
  · simp only [hge, ↓reduceIte] at h
    have hnlt : n.val < a.base.len.val := by rw [ge_iff_le, UScalar.le_equiv] at hge; omega
    by_cases hpriv : a.private = true
    · simp only [hpriv, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    have hprivF : a.private = false := Bool.eq_false_iff.mpr hpriv
    simp only [hprivF, Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    have heq : isEmp = a.tail.val.isEmpty := (Result.ok_injective hisEmp).symm
    rw [heq] at h
    by_cases he : a.tail.val.isEmpty = true
    · have hnil : a.tail.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h
      by_cases hlease : a.leases > 0#usize
      · simp only [hlease, ↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      simp only [hlease, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨⟨base0, back⟩, hex, h⟩
      rcases arc_exclusive_mut_ok_sl hex with ⟨rfl, hback⟩
      rcases bind_eq_ok h with ⟨canR, _, h⟩
      by_cases hcr : canR = true
      · simp only [hcr, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨base1, htr, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        simp only [hback]
        unfold Kernel.storage.Base.truncate at htr
        have hminVal : (core.cmp.impls.OrdUsize.min a.base.len n).val = n.val := by
          simp only [core.cmp.impls.OrdUsize.min]
          split
          · rfl
          · rename_i hlt; rw [UScalar.lt_equiv] at hlt; omega
        cases hf : a.base.flat with
        | none =>
          simp only [hf] at htr
          rcases bind_eq_ok htr with ⟨v, hv, htr⟩
          have hvVal : v.val = a.base.values.val.take n.val := by
            simp only [alloc.vec.Vec.truncate] at hv
            cases Result.ok_injective hv
            simp [alloc.vec.Vec.from_val]
          rcases bind_eq_ok htr with ⟨m, hm, htr⟩
          simp only [lift] at hm
          cases Result.ok_injective hm
          cases Result.ok_injective htr
          let bNew : Kernel.storage.Base T :=
            { values := v, len := core.cmp.impls.OrdUsize.min a.base.len n, flat := none }
          have hlen' : sessionArenaLen
              { base := bNew, tail := a.tail, «private» := false, leases := a.leases } =
              min n.val (sessionArenaLen a) := by
            simp only [sessionArenaLen, alloc.sync.Arc.deref, bNew, hminVal, hnil, List.length_nil]
            omega
          refine ⟨⟨by rw [hlen']; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hwf.1, ?_⟩, ?_, hlen'⟩
          · intro i hi
            rw [hlen'] at hi
            obtain ⟨val, hval⟩ := hwf.2 i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
            refine ⟨val, ?_⟩
            rw [arena_index_iff_try_get_sl, try_get_eq_sl] at hval ⊢
            rw [hnil, List.getElem?_nil, get_packed_none_sl inst hf] at hval
            rw [hnil, List.getElem?_nil, get_packed_none_sl inst (b := bNew) rfl]
            simp only [hvVal, List.getElem?_take_of_lt (show i.val < n.val by omega)]
            exact hval
          · intro fl' hfl'; simp at hfl'
        | some fl =>
          simp only [hf] at htr
          rcases bind_eq_ok htr with ⟨o, ho, htr⟩
          simp only [lift] at ho
          cases Result.ok_injective ho
          rcases bind_eq_ok htr with ⟨sub, hsub, htr⟩
          have hcs := Usize.checked_sub_bv_spec n fl.sealed_len
          cases hco : Usize.checked_sub n fl.sealed_len with
          | none => simp [hco, core.option.Option.expect] at hsub
          | some sub0 =>
            simp only [hco, core.option.Option.expect] at hsub
            have hsubEq : sub0 = sub := Result.ok_injective hsub
            subst hsubEq
            simp only [hco] at hcs
            rcases bind_eq_ok htr with ⟨v, hv, htr⟩
            have hvVal : v.val = fl.tail.val.take sub0.val := by
              simp only [alloc.vec.Vec.truncate] at hv
              cases Result.ok_injective hv
              simp [alloc.vec.Vec.from_val]
            rcases bind_eq_ok htr with ⟨m, hm, htr⟩
            simp only [lift] at hm
            cases Result.ok_injective hm
            cases Result.ok_injective htr
            have hfl0 := hflat fl hf
            let bNew : Kernel.storage.Base T :=
              { a.base with
                len := core.cmp.impls.OrdUsize.min a.base.len n,
                flat := some { fl with tail := v } }
            have hlen' : sessionArenaLen
                { base := bNew, tail := a.tail, «private» := false, leases := a.leases } =
                min n.val (sessionArenaLen a) := by
              simp only [sessionArenaLen, alloc.sync.Arc.deref, bNew, hminVal, hnil, List.length_nil]
              omega
            refine ⟨⟨by rw [hlen']; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hwf.1, ?_⟩, ?_, hlen'⟩
            · intro i hi
              rw [hlen'] at hi
              obtain ⟨val, hval⟩ := hwf.2 i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
              refine ⟨val, ?_⟩
              rw [arena_index_iff_try_get_sl, try_get_eq_sl] at hval ⊢
              simp only [hnil, List.getElem?_nil] at hval ⊢
              cases hbv : a.base.values.val[i.val]? with
              | some x =>
                simp only [hbv] at hval ⊢
                exact hval
              | none =>
                simp only [hbv] at hval ⊢
                by_cases hseal : i.val < fl.sealed_len.val
                · rw [get_packed_lt_sealed_congr_sl inst hf (b2 := bNew) rfl rfl rfl rfl rfl hseal]
                  exact hval
                · rw [get_packed_ge_sealed_sl w64 inst hf (by omega)] at hval
                  rw [get_packed_ge_sealed_sl w64 inst (b := bNew) rfl (show fl.sealed_len.val ≤ i.val by omega)]
                  simp only [hvVal,
                    List.getElem?_take_of_lt (show i.val - fl.sealed_len.val < sub0.val by omega)]
                  exact hval
            · intro fl' hfl'
              simp only [Option.some.injEq] at hfl'
              subst hfl'
              simp only [hminVal, hvVal, List.length_take]
              omega
      · have hcrF : canR = false := Bool.eq_false_iff.mpr hcr
        simp only [hcrF, Bool.false_eq_true, ↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
    · have hne : a.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-! ## Section 2: Read Lifecycle, Flush, and Ingest-Table Release (`begin_read`, `flush`, `release_ingest_tables`) -/

private theorem sessionCoreWF_of_env_same_arenas_sl {self : Kernel.parse.Input}
    {e' : Kernel.env.Environment}
    (hwf : SessionCoreWF self)
    (hn : e'.names = self.env.names) (hk : e'.name_keys = self.env.name_keys)
    (hni : SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names))
    (hcni : OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names)) :
    SessionCoreWF { self with env := e' } := by
  rcases hwf with ⟨han, hak, hlen, hpos, hcl, him, hvl, _, _⟩
  refine ⟨hn ▸ han, hk ▸ hak, ?_, ?_, ?_, ?_, ?_, hni, hcni⟩
  · rw [hk, hn]; exact hlen
  · rw [hn]; exact hpos
  · unfold SessionCliqueBoundsInv at hcl ⊢; dsimp only; rw [hn]; exact hcl
  · rw [hn]; exact him
  · rw [hn]; exact hvl

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.Input.begin_read`. -/
theorem parse_input_begin_read_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {size : Option Std.U64} {drop_ingest : Bool}
    {r : core.result.Result (Bool × Bool) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.begin_read self size drop_ingest = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.begin_read at h
  rcases bind_eq_ok h with ⟨re, _, h⟩
  cases re with
  | Err e =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨self1, hself1, h⟩
    have h1 : SessionCoreWF self1 ∧ SessionArenaFlatOK self1.env.names ∧
        SessionArenaFlatOK self1.env.name_keys ∧
        self1.clique = self.clique ∧ self1.env.written = self.env.written := by
      cases size with
      | none =>
        by_cases hd : drop_ingest = true
        · simp only [hd, ↓reduceIte] at hself1
          rcases bind_eq_ok hself1 with ⟨e, he, hself1⟩
          cases Result.ok_injective hself1
          by_cases ht : core.option.Option.is_none self.transaction = true
          · simp only [ht, ↓reduceIte] at he
            rcases env_enable_compact_name_intern_wf w64 hwf.1 hwf.2.2.2.2.2.2.2.1
              hwf.2.2.2.2.2.2.2.2 he with ⟨hen, hek, hew, hni, hcni, _⟩
            exact ⟨sessionCoreWF_of_env_same_arenas_sl hwf hen hek hni hcni,
              hen ▸ hfn, hek ▸ hfk, rfl, hew⟩
          · have htF : core.option.Option.is_none self.transaction = false :=
              Bool.eq_false_iff.mpr ht
            simp only [htF, Bool.false_eq_true, ↓reduceIte] at he
            cases Result.ok_injective he
            exact ⟨hwf, hfn, hfk, rfl, rfl⟩
        · have hdF : drop_ingest = false := Bool.eq_false_iff.mpr hd
          simp only [hdF, Bool.false_eq_true, ↓reduceIte] at hself1
          cases Result.ok_injective hself1
          exact ⟨hwf, hfn, hfk, rfl, rfl⟩
      | some size1 =>
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨_, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨t, _, hself1⟩
        rcases bind_eq_ok hself1 with ⟨e, he, hself1⟩
        cases Result.ok_injective hself1
        rcases env_reserve_for_export_wf w64 hwf.1 hwf.2.2.2.2.2.2.2.1
          hwf.2.2.2.2.2.2.2.2 he with ⟨hen, hek, hew, hni, hcni, _⟩
        have hwfE := sessionCoreWF_of_env_same_arenas_sl hwf hen hek hni hcni
        exact ⟨session_core_wf_with_terms t hwfE, hen ▸ hfn, hek ▸ hfk, rfl, hew⟩
    rcases h1 with ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
    rcases bind_eq_ok h with ⟨md, _, h⟩
    have hframe : SessionLifecycleFrameEq self1 self' := by
      split at h
      · cases size with
        | none =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact sessionLifecycleFrameEq_refl self1
        | some _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact sessionLifecycleFrameEq_refl self1
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact sessionLifecycleFrameEq_refl self1
    obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfn1 hfk1 hframe
    exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf1 hframe, hfn', hfk',
      hframe.2.2.2.2.2.1.trans hcl1, hframe.2.2.2.2.1.trans hw1⟩

/-- Normal-return preservation across `env.Environment.snapshot_for_checking`: preserves
`SessionArenaWF`, `SessionArenaFlatOK`, and `sessionArenaLen` on `names` and `name_keys`, and
leaves `name_intern`, `compact_name_intern`, and `written` unchanged. -/
theorem env_snapshot_for_checking_session_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment} {snap : alloc.sync.Arc Kernel.env.Environment}
    {lease : Kernel.env.SnapshotLease}
    (hn : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hk : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (h : Kernel.env.Environment.snapshot_for_checking e = .ok ((snap, lease), e')) :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys ∧
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.snapshot_for_checking at h
  rcases bind_eq_ok h with ⟨⟨b, a⟩, hfr1, h1⟩
  dsimp only at h1
  rcases bind_eq_ok h1 with ⟨_, hmb, h2⟩
  cases b with
  | false => simp [massert] at hmb
  | true =>
    rcases bind_eq_ok h2 with ⟨⟨b1, a1⟩, hfr2, h3⟩
    rcases bind_eq_ok h3 with ⟨_, hmb1, h4⟩
    cases b1 with
    | false => simp [massert] at hmb1
    | true =>
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases bind_eq_ok h4 with ⟨⟨⟨_, _⟩, a3⟩, hfl1, h4⟩
      rcases bind_eq_ok h4 with ⟨⟨⟨_, _⟩, a4⟩, hfl2, h4⟩
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases bind_eq_ok h4 with ⟨_, _, h4⟩
      rcases Prod.mk.inj (Result.ok_injective h4) with ⟨-, rfl⟩
      rcases session_arena_freeze_wf w64 hn hfn hfr1 with ⟨hna, hfna, hlena⟩
      rcases session_arena_freeze_wf w64 hk hfk hfr2 with ⟨hka1, hfka1, hlena1⟩
      rcases session_arena_fork_leased_wf hna hfna hfl1 with ⟨hn3, hfn3, hlen3⟩
      rcases session_arena_fork_leased_wf hka1 hfka1 hfl2 with ⟨hk4, hfk4, hlen4⟩
      exact ⟨hn3, hk4, hfn3, hfk4, hlen3.trans hlena, hlen4.trans hlena1, rfl, rfl, rfl⟩

/-- Normal-return preservation across `env.Environment.retire_snapshot`. -/
theorem env_retire_snapshot_session_wf
    {e e' : Kernel.env.Environment} {lease : Kernel.env.SnapshotLease}
    (hn : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hk : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (h : Kernel.env.Environment.retire_snapshot e lease = .ok e') :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys ∧
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.retire_snapshot at h
  rcases bind_eq_ok h with ⟨a, hr1, h⟩
  rcases bind_eq_ok h with ⟨a1, hr2, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  rcases session_arena_retire_wf hn hfn hr1 with ⟨hna, hfna, hlena⟩
  rcases session_arena_retire_wf hk hfk hr2 with ⟨hka1, hfka1, hlena1⟩
  exact ⟨hna, hka1, hfna, hfka1, hlena, hlena1, rfl, rfl, rfl⟩

private theorem pooled_store_frameEq_sl {self self' : Kernel.parse.Input} {store : Kernel.nbe.Store}
    (h : Kernel.parse.Input.pooled_store self = .ok (store, self')) :
    SessionLifecycleFrameEq self self' := by
  unfold Kernel.parse.Input.pooled_store at h
  rcases bind_eq_ok h with ⟨⟨o, _⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact sessionLifecycleFrameEq_refl self
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact sessionLifecycleFrameEq_refl self

private theorem join_abandoned_loop_frameEq_sl :
    ∀ (iter : alloc.vec.into_iter.IntoIter Kernel.parse.Dispatched)
      (self self' : Kernel.parse.Input),
      Kernel.parse.Input.join_abandoned_loop iter self = .ok self' →
      SessionLifecycleFrameEq self self' := by
  partial_induct Kernel.parse.Input.join_abandoned_loop
  intro loop ih iter self self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact sessionLifecycleFrameEq_refl self
  | some d =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, store, _, _, _⟩, _, h1⟩
    cases store with
    | none =>
      have hrec := ih iter1 _ self' h1
      exact sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ self' h1
      exact sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrec

private theorem join_abandoned_frameEq_sl {self self' : Kernel.parse.Input}
    {dispatched : alloc.vec.Vec Kernel.parse.Dispatched}
    (h : Kernel.parse.Input.join_abandoned self dispatched = .ok self') :
    SessionLifecycleFrameEq self self' := by
  unfold Kernel.parse.Input.join_abandoned at h
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact join_abandoned_loop_frameEq_sl iter self self' h

private theorem if_eq_ok_sl {A : Type} {P : Prop} [Decidable P] {t e : Result A} {x : A}
    (h : (if P then t else e) = .ok x) : (P ∧ t = .ok x) ∨ (¬ P ∧ e = .ok x) := by
  by_cases hP : P
  · exact Or.inl ⟨hP, by simpa [hP] using h⟩
  · exact Or.inr ⟨hP, by simpa [hP] using h⟩

private theorem dispatch_loop_frameEq_sl {T0 : Type}
    (inst : core.ops.function.FnMut T0 (Std.Usize × Kernel.term.Terms × Kernel.nbe.Store) Kernel.parse.Work) :
    ∀ (iter : core.ops.range.Range Std.Usize) (self : Kernel.parse.Input) (work : T0)
      (dispatched : alloc.vec.Vec Kernel.parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec Kernel.parse.Dispatched) String)
      (self' : Kernel.parse.Input),
      Kernel.parse.Input.dispatch_loop inst iter self work dispatched = .ok (r, self') →
      SessionLifecycleFrameEq self self' := by
  partial_induct Kernel.parse.Input.dispatch_loop
  intro loop ih iter self work dispatched r self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact sessionLifecycleFrameEq_refl self
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, t⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
    have hpsF := pooled_store_frameEq_sl hps
    have hf1 : SessionLifecycleFrameEq self self1 :=
      sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpsF
    rcases bind_eq_ok h with ⟨⟨_, work1⟩, _, h⟩
    rcases bind_eq_ok h with ⟨res, _, h⟩
    cases res with
    | Ok _ =>
      rcases bind_eq_ok h with ⟨dispatched1, _, h⟩
      exact sessionLifecycleFrameEq_trans hf1 (ih iter1 self1 work1 dispatched1 r self' h)
    | Err _ =>
      rcases bind_eq_ok h with ⟨t1, _, h⟩
      rcases bind_eq_ok h with ⟨self2, hj, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hjF := join_abandoned_frameEq_sl hj
      exact sessionLifecycleFrameEq_trans hf1
        (sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hjF)

private theorem dispatch_frameEq_sl {T0 : Type}
    {inst : core.ops.function.FnMut T0 (Std.Usize × Kernel.term.Terms × Kernel.nbe.Store) Kernel.parse.Work}
    {self self' : Kernel.parse.Input} {workers : Std.Usize} {work : T0}
    {r : core.result.Result (alloc.vec.Vec Kernel.parse.Dispatched) String}
    (h : Kernel.parse.Input.dispatch inst self workers work = .ok (r, self')) :
    SessionLifecycleFrameEq self self' := by
  unfold Kernel.parse.Input.dispatch at h
  exact dispatch_loop_frameEq_sl inst _ self work _ r self' h

private theorem release_batch_session_wf {self self' : Kernel.parse.Input}
    {batch : Kernel.parse.Batch}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.release_batch self batch = .ok self') :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.release_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  cases Result.ok_injective h
  rcases hwf with ⟨hn, hk, hlen, hpos, hcl, him, hvl, hni, hcni⟩
  rcases env_retire_snapshot_session_wf hn hk hfn hfk he with
    ⟨hn', hk', hfn', hfk', hln', hlk', hni', hcni', hw'⟩
  refine ⟨⟨hn', hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfn', hfk', rfl, hw'⟩
  · rw [hlk', hln']; exact hlen
  · rw [hln']; exact hpos
  · unfold SessionCliqueBoundsInv at hcl ⊢
    dsimp only
    rw [hln']; exact hcl
  · rw [hln']; exact him
  · rw [hln']; exact hvl
  · rw [hni', hln']; exact hni
  · rw [hcni', hln']; exact hcni

private theorem dispatch_batch_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {p : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result ((alloc.vec.Vec Kernel.parse.Dispatched) × Kernel.parse.Batch)
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.dispatch_batch self p use_ns_lex = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.dispatch_batch at h
  rcases bind_eq_ok h with ⟨t, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨sm, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨v3, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, e⟩, hsnap, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, dispatched⟩, hdisp, h⟩
  have hwfSnap : SessionCoreWF { self with t, env := e, jobs := v3, stream_memo := sm } ∧
      SessionArenaFlatOK e.names ∧ SessionArenaFlatOK e.name_keys ∧
      e.written = self.env.written := by
    rcases hwf with ⟨hn, hk, hlen, hpos, hcl, him, hvl, hni, hcni⟩
    rcases env_snapshot_for_checking_session_wf w64 hn hk hfn hfk hsnap with
      ⟨hn', hk', hfn', hfk', hln', hlk', hni', hcni', hw'⟩
    refine ⟨⟨hn', hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfn', hfk', hw'⟩
    · rw [hlk', hln']; exact hlen
    · rw [hln']; exact hpos
    · unfold SessionCliqueBoundsInv at hcl ⊢
      dsimp only
      rw [hln']; exact hcl
    · rw [hln']; exact him
    · rw [hln']; exact hvl
    · rw [hni', hln']; exact hni
    · rw [hcni', hln']; exact hcni
  have hf1 : SessionLifecycleFrameEq { self with t, env := e, jobs := v3, stream_memo := sm } self1 := by
    split at hdisp
    · rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      exact dispatch_frameEq_sl hd
    · rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      exact dispatch_frameEq_sl hd
  have hwf1 : SessionCoreWF self1 := sessionCoreWF_of_lifecycleFrameEq hwfSnap.1 hf1
  obtain ⟨hfn1, hfk1⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hwfSnap.2.1 hwfSnap.2.2.1 hf1
  have hcl1 : self1.clique = self.clique := hf1.2.2.2.2.2.1
  have hw1 : self1.env.written = self.env.written := hf1.2.2.2.2.1.trans hwfSnap.2.2.2
  cases dispatched with
  | Ok _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
  | Err _ =>
    rcases bind_eq_ok h with ⟨self2, hrel, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    rcases release_batch_session_wf hwf1 hfn1 hfk1 hrel with ⟨hwf2, hfn2, hfk2, hcl2, hw2⟩
    exact ⟨hwf2, hfn2, hfk2, hcl2.trans hcl1, hw2.trans hw1⟩

private theorem settle_batch_loop_frameEq_sl (b : Kernel.parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Kernel.parse.Dispatched)
      (self : Kernel.parse.Input)
      (seen : alloc.vec.Vec Bool) (cc : Std.Usize) (okB : Bool)
      (earl pan : Option (Std.Usize × Kernel.error_ast.Error Kernel.error.Diagnostic))
      (self' : Kernel.parse.Input) (seen' : alloc.vec.Vec Bool) (cc' : Std.Usize) (okB' : Bool)
      (earl' pan' : Option (Std.Usize × Kernel.error_ast.Error Kernel.error.Diagnostic)),
      Kernel.parse.Input.settle_batch_loop iter self b seen cc okB earl pan =
        .ok (self', seen', cc', okB', earl', pan') →
      SessionLifecycleFrameEq self self' := by
  partial_induct Kernel.parse.Input.settle_batch_loop
  intro loop ih iter self seen cc okB earl pan self' seen' cc' okB' earl' pan' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    exact sessionLifecycleFrameEq_refl self
  | some d =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _, _, _, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h1⟩
    cases o1 with
    | none =>
      have hrec := ih iter1 _ _ cc false _ _ self' seen' cc' okB' earl' pan' h1
      exact sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ _ _ okB _ _ self' seen' cc' okB' earl' pan' h1
      exact sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrec

private theorem recheck_frameEq_sl {self self' : Kernel.parse.Input} {batch : Kernel.parse.Batch}
    {seen : Slice Bool} {before : Std.Usize}
    {o : Option (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.recheck self batch seen before = .ok (o, self')) :
    SessionLifecycleFrameEq self self' := by
  unfold Kernel.parse.Input.recheck at h
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
  have hpsF := pooled_store_frameEq_sl hps
  have hf1 : SessionLifecycleFrameEq self self1 :=
    sessionLifecycleFrameEq_trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpsF
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨res, _⟩, _, h⟩
  cases res with
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hf1
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hf1

private theorem settle_batch_session_wf {self self' : Kernel.parse.Input}
    {dispatched : alloc.vec.Vec Kernel.parse.Dispatched} {batch : Kernel.parse.Batch}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.settle_batch self dispatched batch = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.settle_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, seen1, cc1, ok1, earl, pan⟩, hloop, h1⟩
  have hf1 := settle_batch_loop_frameEq_sl batch _ self _ _ _ _ _ _ _ _ _ _ _ hloop
  have hwf1 := sessionCoreWF_of_lifecycleFrameEq hwf hf1
  obtain ⟨hfn1, hfk1⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfn hfk hf1
  have finish : ∀ (s : Kernel.parse.Input) (hr : SessionLifecycleFrameEq self1 s)
      (res : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)),
      (do
        let self2 ← Kernel.parse.Input.release_batch s batch
        let (r0, c) ←
          Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1
            res self2.t
        Result.ok (r0, { self2 with t := c })) = .ok (r, self') →
      SessionCoreWF self' ∧ SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
      self'.clique = self.clique ∧ self'.env.written = self.env.written := by
    intro s hr res hm
    rcases bind_eq_ok hm with ⟨self2, hrel, hm⟩
    rcases bind_eq_ok hm with ⟨⟨_, c⟩, _, hm⟩
    rcases Prod.mk.inj (Result.ok_injective hm) with ⟨-, rfl⟩
    have hfS := sessionLifecycleFrameEq_trans hf1 hr
    have hwfS := sessionCoreWF_of_lifecycleFrameEq hwf hfS
    obtain ⟨hfnS, hfkS⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfn hfk hfS
    rcases release_batch_session_wf hwfS hfnS hfkS hrel with ⟨hwf2, hfn2, hfk2, hcl2, hw2⟩
    exact ⟨session_core_wf_with_terms c hwf2, hfn2, hfk2,
      hcl2.trans hfS.2.2.2.2.2.1, hw2.trans hfS.2.2.2.2.1⟩
  cases pan with
  | some _ =>
    exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1
  | none =>
    cases earl with
    | none =>
      cases ok1 with
      | true =>
        rcases if_eq_ok_sl h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨⟨_, _⟩, _, h1⟩
          rcases if_eq_ok_sl h1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1
          · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
            exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1
      | false =>
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1
    | some p =>
      rcases p with ⟨err_idx, err⟩
      rcases if_eq_ok_sl h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · rcases if_eq_ok_sl h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨⟨_, self2⟩, hrc, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self2 (recheck_frameEq_sl hrc) _ h1
        · exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1
      · exact finish self1 (sessionLifecycleFrameEq_refl self1) _ h1

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.Input.check_queued_with_order`. -/
theorem parse_input_check_queued_with_order_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.check_queued_with_order self budget use_ns_lex = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.check_queued_with_order at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  split at h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩
  · unfold Kernel.parse.Input.guarded at h
    rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hcall, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    unfold Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic
      Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once at hcall
    dsimp only at hcall
    rcases bind_eq_ok hcall with ⟨⟨rd, self2⟩, hdb, hcall⟩
    have hwf0 : SessionCoreWF { self with transaction_failed := true } :=
      sessionCoreWF_of_lifecycleFrameEq hwf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases dispatch_batch_session_wf w64 hwf0 hfn hfk hdb with ⟨hwf2, hfn2, hfk2, hcl2, hw2⟩
    cases rd with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
      exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hfn2, hfk2, hcl2, hw2⟩
    | Ok val =>
      rcases settle_batch_session_wf hwf2 hfn2 hfk2 hcall with ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
      exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hfn1, hfk1, hcl1.trans hcl2, hw1.trans hw2⟩

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.Input.flush_with_order`. -/
theorem parse_input_flush_with_order_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {use_ns_lex : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.flush_with_order self use_ns_lex = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.Input.flush_with_order at h
  rcases bind_eq_ok h with ⟨rt, _, h⟩
  cases rt with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hcq, h⟩
    rcases bind_eq_ok h with ⟨res, _, h⟩
    rcases parse_input_check_queued_with_order_session_wf w64 hwf hfn hfk hcq with
      ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
    unfold Kernel.parse.transaction.Input.transaction_result at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h <;>
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hfn1, hfk1, hcl1, hw1⟩

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.Input.flush`. -/
theorem parse_input_flush_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.flush self = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written :=
  parse_input_flush_with_order_session_wf w64 hwf hfn hfk h

private theorem release_ingest_tables_flatOK_sl {self self' : Kernel.parse.Input}
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.release_ingest_tables self = .ok self') :
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys := by
  unfold Kernel.parse.Input.release_ingest_tables at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  cases Result.ok_injective h
  unfold Kernel.env.Environment.drop_intern_for_checking at he
  rcases bind_eq_ok he with ⟨_, _, he⟩
  cases Result.ok_injective he
  exact ⟨hfn, hfk⟩

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `sessionArenaLen`,
`clique`, `env.written`, `env.compact_name_intern = none`, and `transaction_failed` across
`parse.Input.release_ingest_tables`. -/
theorem parse_input_release_ingest_tables_lifecycle_wf
    {self self' : Kernel.parse.Input}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.release_ingest_tables self = .ok self') :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = none ∧
    self'.transaction_failed = self.transaction_failed := by
  rcases parse_input_release_ingest_tables_session_wf hwf h with
    ⟨hwf', hlen', hcl', hw', hcni', htf'⟩
  obtain ⟨hfn', hfk'⟩ := release_ingest_tables_flatOK_sl hfn hfk h
  exact ⟨hwf', hfn', hfk', hlen', hcl', hw', hcni', htf'⟩

/-! ## Section 3: Module Views Lifecycle (`clear_view`, `select_all`, `enter_module_view`, `enter_root_view`) -/

private theorem storage_map_default_values_bounded_sl {K : Type}
    {m : Kernel.storage.Map K Std.U32} (bound : Nat)
    (h : Kernel.storage.Map.Insts.CoreDefaultDefault.default K Std.U32 = .ok m) :
    SessionMapValuesBounded m bound := by
  unfold Kernel.storage.Map.Insts.CoreDefaultDefault.default at h
  rcases bind_eq_ok h with ⟨hm, hhm, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  rcases bind_eq_ok hhm with ⟨_, _, hhm⟩
  cases Result.ok_injective hhm
  exact ⟨fun p hp => by simp [KernelModel.FiniteMap.empty] at hp, rfl⟩

private theorem storage_map_insert_values_bounded_sl {K : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : Kernel.storage.StableHash K}
    {C : core.clone.Clone K} {P : Kernel.storage.PageRecord (K × Std.U32)}
    {m m' : Kernel.storage.Map K Std.U32} {k : K} {v : Std.U32} {bound : Nat}
    (hb : SessionMapValuesBounded m bound) (hv : v.val < bound)
    (h : Kernel.storage.Map.insert H E S C P m k v = .ok m') :
    SessionMapValuesBounded m' bound := by
  have hhm : ∀ {hm hm' : std.collections.hash.map.HashMap K Std.U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
      {old : Option Std.U32},
      (∀ p ∈ hm.contents.entries, p.2.val < bound) →
      std.collections.hash.map.HashMap.insert E H
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher hm k v = .ok (old, hm') →
      ∀ p ∈ hm'.contents.entries, p.2.val < bound := by
    intro hm hm' old hprev hi
    unfold std.collections.hash.map.HashMap.insert at hi
    rcases bind_eq_ok hi with ⟨found, _, hi⟩
    rcases bind_eq_ok hi with ⟨hm1, hwc, hi⟩
    rcases Prod.mk.inj (Result.ok_injective hi) with ⟨-, rfl⟩
    unfold KernelModel.withContents at hwc
    split_ifs at hwc
    · cases Result.ok_injective hwc
      intro p hp
      simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase,
        List.mem_cons, List.mem_filter] at hp
      rcases hp with rfl | ⟨hp, _⟩
      · exact hv
      · exact hprev p hp
    · simp at hwc
  unfold Kernel.storage.Map.insert at h
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr m0 =>
    cases Result.ok_injective h
    split at hs
    · change (if core.option.Option.is_none m.undo = true then _ else _) = _ at hs
      split at hs
      · rcases bind_eq_ok hs with ⟨⟨_, hm⟩, hins, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ⟨hhm hb.1 hins, hb.2⟩
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨uk, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, hm⟩, hins, h⟩
    cases uk with
    | none =>
      cases Result.ok_injective h
      exact ⟨hhm hb.1 hins, hb.2⟩
    | some _ =>
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact ⟨hhm hb.1 hins, hb.2⟩

/-- Normal-return preservation across `parse.views.ModuleViews.clear_view`: resets `views.local`
to an empty local-only map, satisfying `SessionMapValuesBounded mv'.local bound` for every
`bound`. -/
theorem parse_views_clear_view_session_wf
    {mv mv' : Kernel.parse.views.ModuleViews} (bound : Nat)
    (h : Kernel.parse.views.ModuleViews.clear_view mv = .ok mv') :
    SessionMapValuesBounded mv'.local bound := by
  unfold Kernel.parse.views.ModuleViews.clear_view at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨m, hm, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact storage_map_default_values_bounded_sl bound hm
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨m, hm, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact storage_map_default_values_bounded_sl bound hm
    · rcases bind_eq_ok h with ⟨m, hm, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact storage_map_default_values_bounded_sl bound hm

private theorem select_loop_mem_copies_sl
    (mv : Kernel.parse.views.ModuleViews) (t : Kernel.term.Terms) (env1 : Kernel.env.Environment)
    (display : Std.U32) (copies : alloc.vec.Vec Std.U32) :
    ∀ (ranks : Option (alloc.vec.Vec Std.Usize))
      (chosen : Option Std.U32) (i : Std.Usize)
      (r : core.result.Result (Option Std.U32) (Kernel.error_ast.Error Kernel.error.Diagnostic))
      (ranks' : Option (alloc.vec.Vec Std.Usize)),
      (∀ c, chosen = some c → c ∈ copies.val) →
      Kernel.parse.views.ModuleViews.select_loop mv t env1 display ranks copies chosen i =
        .ok (r, ranks') →
      ∀ c, r = .Ok (some c) → c ∈ copies.val := by
  partial_induct Kernel.parse.views.ModuleViews.select_loop
  intro loop ih ranks chosen i r ranks' hch h
  dsimp only at h
  split at h
  · rcases bind_eq_ok h with ⟨c, hc, h⟩
    have hcmem : c ∈ copies.val := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq] at hc
      cases hget : copies.slice.val[i.val]? with
      | none => simp [hget] at hc
      | some x =>
        simp only [hget] at hc
        cases Result.ok_injective hc
        exact List.mem_of_getElem? hget
    rcases bind_eq_ok h with ⟨i2, _, h⟩
    rcases bind_eq_ok h with ⟨b, _, h⟩
    split at h
    · cases chosen with
      | none =>
        exact ih ranks (some c) i2 r ranks' (fun x hx => by cases hx; exact hcmem) h
      | some prev =>
        rcases bind_eq_ok h with ⟨b1, _, h⟩
        split at h
        · rcases bind_eq_ok h with ⟨b2, _, h⟩
          split at h
          · rcases bind_eq_ok h with ⟨ranks1, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            split at h
            · exact ih ranks1 (some c) i2 r ranks'
                (fun x hx => by cases hx; exact hcmem) h
            · exact ih ranks1 (some prev) i2 r ranks' hch h
          · exact ih ranks (some c) i2 r ranks'
              (fun x hx => by cases hx; exact hcmem) h
        · rcases bind_eq_ok h with ⟨b2, _, h⟩
          split at h
          · exact ih ranks (some prev) i2 r ranks' hch h
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
            intro _ hcontra; cases hcontra
    · exact ih ranks chosen i2 r ranks' hch h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    intro c hc
    exact hch c (core.result.Result.Ok.inj hc)

private theorem select_all_loop_bounded_sl
    (self : Kernel.parse.views.ModuleViews) (t : Kernel.term.Terms) (env1 : Kernel.env.Environment)
    (bound : Nat) (hcop : SessionCopiesValuesBounded self.copies bound) :
    ∀ (loc : Kernel.storage.Map Std.U32 Std.U32) (i : Std.Usize)
      (ranks : Option (alloc.vec.Vec Std.Usize))
      (res : Sum (core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic) ×
          Kernel.parse.views.ModuleViews)
        (Kernel.parse.views.ModuleViews × Kernel.storage.Map Std.U32 Std.U32)),
      SessionMapValuesBounded loc bound →
      Kernel.parse.views.ModuleViews.select_all_loop self t env1 loc i ranks = .ok res →
      match res with
      | .inl (_, mv') => mv' = self
      | .inr (mv', loc') => mv' = self ∧ SessionMapValuesBounded loc' bound := by
  partial_induct Kernel.parse.views.ModuleViews.select_all_loop
  intro loop ih loc i ranks res hloc h
  dsimp only at h
  rcases bind_eq_ok h with ⟨i1, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨display, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r, ranks1⟩, hsel, h⟩
    cases r with
    | Err e =>
      cases Result.ok_injective h
      rfl
    | Ok val =>
      rcases bind_eq_ok h with ⟨loc1, hloc1, h⟩
      rcases bind_eq_ok h with ⟨i2, _, h⟩
      have hloc1B : SessionMapValuesBounded loc1 bound := by
        cases val with
        | none =>
          cases Result.ok_injective hloc1
          exact hloc
        | some chosen =>
          have hchosenLt : chosen.val < bound := by
            unfold Kernel.parse.views.ModuleViews.select at hsel
            rcases bind_eq_ok hsel with ⟨copies, hidx, hsel⟩
            have hmem := select_loop_mem_copies_sl self t env1 display copies ranks none 0#usize
              (.Ok (some chosen)) ranks1 (fun _ hx => by cases hx) hsel chosen rfl
            exact hcop display copies hidx chosen hmem
          by_cases hne : chosen != display
          · simp only [hne, ↓reduceIte] at hloc1
            exact storage_map_insert_values_bounded_sl hloc hchosenLt hloc1
          · have hneF : (chosen != display) = false := Bool.eq_false_iff.mpr hne
            simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hloc1
            cases Result.ok_injective hloc1
            exact hloc
      exact ih loc1 i2 ranks1 res hloc1B h
  · cases Result.ok_injective h
    exact ⟨rfl, hloc⟩

/-- Normal-return preservation of `SessionMapValuesBounded mv'.local bound` across
`parse.views.ModuleViews.select_all` (on `Ok`, rebuilds `local` from `mv.copies`; on `Err`,
leaves `mv` unchanged). -/
theorem parse_views_select_all_session_wf
    {mv mv' : Kernel.parse.views.ModuleViews} {t : Kernel.term.Terms}
    {env1 : Kernel.env.Environment} {bound : Nat}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hloc : SessionMapValuesBounded mv.local bound)
    (hcop : SessionCopiesValuesBounded mv.copies bound)
    (h : Kernel.parse.views.ModuleViews.select_all mv t env1 = .ok (r, mv')) :
    SessionMapValuesBounded mv'.local bound := by
  unfold Kernel.parse.views.ModuleViews.select_all at h
  rcases bind_eq_ok h with ⟨loc0, hdef, h1⟩
  rcases bind_eq_ok h1 with ⟨s, hloop, h2⟩
  have hres := select_all_loop_bounded_sl mv t env1 bound hcop loc0 0#usize none s
    (storage_map_default_values_bounded_sl bound hdef) hloop
  cases s with
  | inl p =>
    dsimp only at h2
    rcases Prod.mk.inj (Result.ok_injective h2) with ⟨-, rfl⟩
    rw [hres]
    exact hloc
  | inr p =>
    rcases p with ⟨mv1, loc1⟩
    dsimp only at h2
    rcases hres with ⟨rfl, hloc1⟩
    rcases bind_eq_ok h2 with ⟨_, _, h2⟩
    split at h2
    · rcases bind_eq_ok h2 with ⟨_, _, h2⟩
      rcases bind_eq_ok h2 with ⟨_, _, h2⟩
      rcases Prod.mk.inj (Result.ok_injective h2) with ⟨-, rfl⟩
      exact hloc1
    · rcases Prod.mk.inj (Result.ok_injective h2) with ⟨-, rfl⟩
      exact hloc1

private theorem env_replace_view_declaration_eq_sl {e e' : Kernel.env.Environment}
    {d : alloc.sync.Arc Kernel.env.Decl}
    (h : Kernel.env.Environment.replace_view_declaration e d = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧ e'.name_intern = e.name_intern ∧
    e'.compact_name_intern = e.compact_name_intern ∧ e'.written = e.written := by
  unfold Kernel.env.Environment.replace_view_declaration at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem module_views_restore_partial_loop_eq_sl :
    ∀ (iter : alloc.vec.drain.Drain (alloc.sync.Arc Kernel.env.Decl) alloc.alloc.Global)
      (e e' : Kernel.env.Environment),
      Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter e = .ok e' →
      e'.names = e.names ∧ e'.name_keys = e.name_keys ∧ e'.name_intern = e.name_intern ∧
      e'.compact_name_intern = e.compact_name_intern ∧ e'.written = e.written := by
  partial_induct Kernel.parse.views.ModuleViews.restore_partial_definitions_loop
  intro loop ih iter e e' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some d =>
    rcases bind_eq_ok h with ⟨e1, hrep, h⟩
    rcases env_replace_view_declaration_eq_sl hrep with ⟨h1, h2, h3, h4, h5⟩
    rcases ih iter1 e1 e' h with ⟨g1, g2, g3, g4, g5⟩
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5⟩

/-- `parse.views.ModuleViews.restore_partial_definitions` preserves `views.{local, copies,
copy_of, minted}` and `env.{names, name_keys, name_intern, compact_name_intern, written}`. -/
theorem module_views_restore_partial_eq
    {mv mv' : Kernel.parse.views.ModuleViews} {e e' : Kernel.env.Environment}
    (h : Kernel.parse.views.ModuleViews.restore_partial_definitions mv e = .ok (mv', e')) :
    mv'.local = mv.local ∧ mv'.copies = mv.copies ∧
    mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted ∧
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧ e'.name_intern = e.name_intern ∧
    e'.compact_name_intern = e.compact_name_intern ∧ e'.written = e.written := by
  unfold Kernel.parse.views.ModuleViews.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨⟨iter, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨e2, hloop, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  rcases module_views_restore_partial_loop_eq_sl iter e e2 hloop with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5⟩

private theorem refresh_context_frameEq_sl {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    SessionLifecycleFrameEq self self' := by
  unfold Kernel.parse.views.Input.refresh_context at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact sessionLifecycleFrameEq_refl self
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · cases Result.ok_injective h
      exact sessionLifecycleFrameEq_refl self
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact sessionLifecycleFrameEq_refl self

private theorem clear_dependencies_frameEq_sl {self self' : Kernel.parse.Input}
    (h : Kernel.parse.Input.clear_dependencies self = .ok self') :
    SessionLifecycleFrameEq self self' := by
  unfold Kernel.parse.Input.clear_dependencies at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact sessionLifecycleFrameEq_refl self

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.views.Input.restore_partial_definitions`. -/
theorem parse_views_restore_partial_definitions_session_wf
    {self self' : Kernel.parse.Input}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.views.Input.restore_partial_definitions self = .ok self') :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.views.Input.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨⟨mv, e⟩, hres, h⟩
    rcases module_views_restore_partial_eq hres with ⟨hl, _, _, _, h1, h2, h3, h4, h5⟩
    have hf1 : SessionLifecycleFrameEq self { self with env := e, views := mv } :=
      ⟨h1, h2, h3, h4, h5, rfl, rfl, hl⟩
    unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at h
    have hf := sessionLifecycleFrameEq_trans hf1 (refresh_context_frameEq_sl h)
    obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfn hfk hf
    exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf hf, hfn', hfk', hf.2.2.2.2.2.1, hf.2.2.2.2.1⟩
  · cases Result.ok_injective h
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩

private theorem add_module_loop_eq_sl (imports : Slice Std.U32)
    (mv : Kernel.parse.views.ModuleViews) (modId : Std.U32) :
    ∀ (cl : alloc.vec.Vec Std.U64) (par : alloc.vec.Vec Std.U32) (i : Std.Usize)
      (res : Sum (Kernel.error_ast.Error Kernel.error.Diagnostic × Kernel.parse.views.ModuleViews)
        (Kernel.parse.views.ModuleViews × alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U32)),
      Kernel.parse.views.ModuleViews.add_module_loop imports mv modId cl par i = .ok res →
      match res with
      | .inl (_, mv') => mv' = mv
      | .inr (mv', _, _) => mv' = mv := by
  partial_induct Kernel.parse.views.ModuleViews.add_module_loop
  intro loop ih cl par i res h
  dsimp only at h
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      rfl
    | some _ =>
      rcases bind_eq_ok h with ⟨par1, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨i3, _, h⟩
      exact ih _ par1 i3 res h
  · cases Result.ok_injective h
    rfl

private theorem add_module_local_copies_eq_sl
    {mv mv' : Kernel.parse.views.ModuleViews} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32}
    {r : core.result.Result Std.U32 (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.ModuleViews.add_module mv modId modName imports = .ok (r, mv')) :
    mv'.local = mv.local ∧ mv'.copies = mv.copies := by
  unfold Kernel.parse.views.ModuleViews.add_module at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with
      | Err _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨rfl, rfl⟩
      | Ok val =>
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
        rcases bind_eq_ok h with ⟨s, hs, h1⟩
        have hsEq := add_module_loop_eq_sl imports mv modId _ _ 0#usize s hs
        cases s with
        | inl p =>
          rcases p with ⟨e0, mv1⟩
          dsimp only at hsEq h1
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, rfl⟩
          rw [hsEq]; exact ⟨rfl, rfl⟩
        | inr t =>
          rcases t with ⟨mv1, _, _⟩
          dsimp only at hsEq h1; subst hsEq
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, rfl⟩
          exact ⟨rfl, rfl⟩

private theorem select_partial_axioms_loop_eq_sl (cur : Std.U32) :
    ∀ (iter : core.slice.iter.Iter (Std.U32 × Std.U32))
      (mv : Kernel.parse.views.ModuleViews) (e : Kernel.env.Environment)
      (r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic))
      (mv' : Kernel.parse.views.ModuleViews) (e' : Kernel.env.Environment),
      Kernel.parse.views.ModuleViews.select_partial_axioms_loop iter mv e cur =
        .ok (r, mv', e') →
      mv'.local = mv.local ∧ mv'.copies = mv.copies ∧
      mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted ∧
      e'.names = e.names ∧ e'.name_keys = e.name_keys ∧ e'.name_intern = e.name_intern ∧
      e'.compact_name_intern = e.compact_name_intern ∧ e'.written = e.written := by
  partial_induct Kernel.parse.views.ModuleViews.select_partial_axioms_loop
  intro loop ih iter mv e r mv' e' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    rcases p with ⟨mod0, disp0⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r0, _, h1⟩
    cases r0 with
    | Err _ =>
      dsimp only at h1
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Ok val =>
      dsimp only at h1
      split at h1
      · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        split at h1
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨r1, _, h2⟩
          cases r1 with
          | Err _ =>
            dsimp only at h2
            rcases bind_eq_ok h2 with ⟨_, _, h2⟩
            rcases Prod.mk.inj (Result.ok_injective h2) with ⟨-, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | Ok val1 =>
            dsimp only at h2
            rcases bind_eq_ok h2 with ⟨_, _, h2⟩
            rcases bind_eq_ok h2 with ⟨_, _, h2⟩
            rcases bind_eq_ok h2 with ⟨r2, _, h3⟩
            cases r2 with
            | Err _ =>
              dsimp only at h3
              rcases bind_eq_ok h3 with ⟨_, _, h3⟩
              rcases Prod.mk.inj (Result.ok_injective h3) with ⟨-, hrest⟩
              rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | Ok val2 =>
              dsimp only at h3
              rcases bind_eq_ok h3 with ⟨_, _, h3⟩
              split at h3
              · rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases bind_eq_ok h3 with ⟨e2, hrep, h3⟩
                rcases env_replace_view_declaration_eq_sl hrep with ⟨h1', h2', h3', h4', h5'⟩
                rcases ih iter1 _ e2 r mv' e' h3 with ⟨g0, gc, gco, gm, g1, g2, g3, g4, g5⟩
                exact ⟨g0, gc, gco, gm, g1.trans h1', g2.trans h2', g3.trans h3',
                  g4.trans h4', g5.trans h5'⟩
              · rcases bind_eq_ok h3 with ⟨_, _, h3⟩
                rcases Prod.mk.inj (Result.ok_injective h3) with ⟨-, hrest⟩
                rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `parse.views.ModuleViews.select_partial_axioms` preserves `views.{local, copies, copy_of,
minted}` and `env.{names, name_keys, name_intern, compact_name_intern, written}` on both inner
`Ok` and inner `Err` returns. -/
theorem module_views_select_partial_axioms_eq
    {mv mv' : Kernel.parse.views.ModuleViews} {e e' : Kernel.env.Environment}
    {axioms : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.ModuleViews.select_partial_axioms mv e axioms = .ok (r, mv', e')) :
    mv'.local = mv.local ∧ mv'.copies = mv.copies ∧
    mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted ∧
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧ e'.name_intern = e.name_intern ∧
    e'.compact_name_intern = e.compact_name_intern ∧ e'.written = e.written := by
  unfold Kernel.parse.views.ModuleViews.select_partial_axioms at h
  rcases bind_eq_ok h with ⟨cur, _, h⟩
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact select_partial_axioms_loop_eq_sl cur iter mv e r mv' e' h

/-- `parse.views.ModuleViews.select_opaque_mask` preserves `views.{local, copies, copy_of,
minted}` on both inner `Ok` and inner `Err` returns. -/
theorem module_views_select_opaque_mask_eq
    {mv mv' : Kernel.parse.views.ModuleViews} {expose_all : Bool}
    {expose_private_of : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.ModuleViews.select_opaque_mask mv expose_all expose_private_of =
      .ok (r, mv')) :
    mv'.local = mv.local ∧ mv'.copies = mv.copies ∧
    mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted := by
  unfold Kernel.parse.views.ModuleViews.select_opaque_mask at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Ok _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem remove_last_module_local_eq_sl
    {mv mv' : Kernel.parse.views.ModuleViews} {modId : Std.U32}
    (h : Kernel.parse.views.ModuleViews.remove_last_module mv modId = .ok mv') :
    mv'.local = mv.local := by
  unfold Kernel.parse.views.ModuleViews.remove_last_module at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  cases Result.ok_injective h
  rfl

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.views.Input.enter_module_view` under `SessionCopiesValuesBounded`. -/
theorem parse_views_enter_module_view_session_wf
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {expose_all : Bool} {expose_private_of : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hcop : SessionCopiesValuesBounded self.views.copies (sessionArenaLen self.env.names))
    (h : Kernel.parse.views.Input.enter_module_view self modId modName imports partial_axioms
      expose_all expose_private_of = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.views.Input.enter_module_view at h
  change (if core.option.Option.is_none self.transaction = true then _ else _) = _ at h
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩
  · change (if core.option.Option.is_some self.views.current = true then _ else _) = _ at h
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hwf, hfn, hfk, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        have hp : p.2 = self := by
          split at hs
          · cases Result.ok_injective hs
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            split at hs
            · cases Result.ok_injective hs
            · rcases bind_eq_ok hs with ⟨_, _, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              rfl
        rw [hp]; exact ⟨hwf, hfn, hfk, rfl, rfl⟩
      | inl _ =>
        rcases bind_eq_ok h with ⟨s1, hs1, h⟩
        cases s1 with
        | inr p =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          have hp : p.2 = self := by
            split at hs1
            · cases Result.ok_injective hs1
            · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
              rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
              rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
              cases s2 with
              | inl _ => cases Result.ok_injective hs1
              | inr q =>
                cases Sum.inr.inj (Result.ok_injective hs1)
                split at hs2
                · cases Result.ok_injective hs2
                · rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                  split at hs2
                  · cases Result.ok_injective hs2
                  · rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    cases Sum.inr.inj (Result.ok_injective hs2)
                    rfl
          rw [hp]; exact ⟨hwf, hfn, hfk, rfl, rfl⟩
        | inl _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          split at h
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨hwf, hfn, hfk, rfl, rfl⟩
          · rcases bind_eq_ok h with ⟨⟨r0, mv⟩, hadd, h⟩
            rcases add_module_local_copies_eq_sl hadd with ⟨hmvl, hmvc⟩
            cases r0 with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
              have hf : SessionLifecycleFrameEq self { self with views := mv } :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmvl⟩
              exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf hf, hfn, hfk, rfl, rfl⟩
            | Ok val =>
              rcases bind_eq_ok h with ⟨⟨r1, mv1, e⟩, hspa, h⟩
              rcases module_views_select_partial_axioms_eq hspa with
                ⟨hmv1l, hmv1c, _, _, he1, he2, he3, he4, he5⟩
              rcases bind_eq_ok h with ⟨⟨r2, c0⟩, hand1, h⟩
              have hmv2Eq : c0.1.local = mv1.local ∧ c0.1.copies = mv1.copies := by
                unfold Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at hand1
                rcases bind_eq_ok hand1 with ⟨⟨r_at, b_at, back⟩, hbr, hand1⟩
                have hc0 : c0.1 = back := by
                  cases b_at with
                  | true =>
                    rcases Prod.mk.inj (Result.ok_injective hand1) with ⟨-, rfl⟩; rfl
                  | false =>
                    rcases Prod.mk.inj (Result.ok_injective hand1) with ⟨-, rfl⟩; rfl
                rw [hc0]
                cases r1 with
                | Err _ =>
                  rcases Prod.mk.inj (Result.ok_injective hbr) with ⟨-, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                  exact ⟨rfl, rfl⟩
                | Ok _ =>
                  rcases bind_eq_ok hbr with ⟨⟨_, c1⟩, hcall, hbr⟩
                  rcases Prod.mk.inj (Result.ok_injective hbr) with ⟨-, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                  unfold Kernel.parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
                  rcases bind_eq_ok hcall with ⟨⟨_, mv2⟩, hom, hcall⟩
                  rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
                  rcases module_views_select_opaque_mask_eq hom with ⟨hl2, hc2, _, _⟩
                  exact ⟨hl2, hc2⟩
              rcases bind_eq_ok h with ⟨⟨selected, c⟩, hand, h⟩
              have hmv3B : SessionMapValuesBounded c.2.2.local (sessionArenaLen e.names) := by
                unfold Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_2 at hand
                rcases bind_eq_ok hand with ⟨⟨r_at, b_at, back⟩, hbr, hand⟩
                have hc : c.2.2 = back := by
                  cases b_at with
                  | true =>
                    rcases Prod.mk.inj (Result.ok_injective hand) with ⟨-, rfl⟩; rfl
                  | false =>
                    rcases Prod.mk.inj (Result.ok_injective hand) with ⟨-, rfl⟩; rfl
                rw [hc]
                cases r2 with
                | Err _ =>
                  rcases Prod.mk.inj (Result.ok_injective hbr) with ⟨-, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                  rw [hmv2Eq.1, hmv1l, hmvl, he1]; exact hwf.2.2.2.2.2.2.1
                | Ok _ =>
                  rcases bind_eq_ok hbr with ⟨⟨rsel, c1⟩, hcall, hbr⟩
                  rcases Prod.mk.inj (Result.ok_injective hbr) with ⟨-, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                  unfold Kernel.parse.views.Input.enter_module_view.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
                  rcases bind_eq_ok hcall with ⟨⟨_, mv3⟩, hselall, hcall⟩
                  rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
                  exact parse_views_select_all_session_wf
                    (by rw [hmv2Eq.1, hmv1l, hmvl, he1]; exact hwf.2.2.2.2.2.2.1)
                    (by rw [hmv2Eq.2, hmv1c, hmvc, he1]; exact hcop) hselall
              have hwfMid : SessionCoreWF { self with env := e, views := c.2.2 } := by
                rcases hwf with ⟨hn, hk, hlen, hpos, hcl, him, _, hni, hcni⟩
                refine ⟨he1 ▸ hn, he2 ▸ hk, ?_, ?_, ?_, ?_, hmv3B, ?_, ?_⟩
                · rw [he2, he1]; exact hlen
                · rw [he1]; exact hpos
                · unfold SessionCliqueBoundsInv at hcl ⊢; dsimp only; rw [he1]; exact hcl
                · rw [he1]; exact him
                · rw [he3, he1]; exact hni
                · rw [he4, he1]; exact hcni
              have hfnE : SessionArenaFlatOK e.names := he1 ▸ hfn
              have hfkE : SessionArenaFlatOK e.name_keys := he2 ▸ hfk
              cases selected with
              | Ok _ =>
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨v, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                have hwfV : SessionCoreWF
                    { self with env := e, views := { c.2.2 with direct_imports := v } } :=
                  sessionCoreWF_of_lifecycleFrameEq hwfMid
                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                split at h
                · rcases bind_eq_ok h with ⟨self1, hcm, h⟩
                  rcases bind_eq_ok h with ⟨self2, hcd, h⟩
                  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                  unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at hcm
                  have hf := sessionLifecycleFrameEq_trans (refresh_context_frameEq_sl hcm)
                    (clear_dependencies_frameEq_sl hcd)
                  obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfnE hfkE hf
                  exact ⟨sessionCoreWF_of_lifecycleFrameEq hwfV hf, hfn', hfk',
                    hf.2.2.2.2.2.1, hf.2.2.2.2.1.trans he5⟩
                · change (if core.option.Option.is_some c.2.2.current_opaque = true then _ else _) = _ at h
                  split at h
                  · rcases bind_eq_ok h with ⟨self1, hcm, h⟩
                    rcases bind_eq_ok h with ⟨self2, hcd, h⟩
                    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                    unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at hcm
                    have hf := sessionLifecycleFrameEq_trans (refresh_context_frameEq_sl hcm)
                      (clear_dependencies_frameEq_sl hcd)
                    obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfnE hfkE hf
                    exact ⟨sessionCoreWF_of_lifecycleFrameEq hwfV hf, hfn', hfk',
                      hf.2.2.2.2.2.1, hf.2.2.2.2.1.trans he5⟩
                  · rcases bind_eq_ok h with ⟨self1, hrc, h⟩
                    rcases bind_eq_ok h with ⟨self2, hcd, h⟩
                    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                    have hf := sessionLifecycleFrameEq_trans (refresh_context_frameEq_sl hrc)
                      (clear_dependencies_frameEq_sl hcd)
                    obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfnE hfkE hf
                    exact ⟨sessionCoreWF_of_lifecycleFrameEq hwfV hf, hfn', hfk',
                      hf.2.2.2.2.2.1, hf.2.2.2.2.1.trans he5⟩
              | Err _ =>
                rcases bind_eq_ok h with ⟨⟨mv3, e1⟩, hres, h⟩
                rcases bind_eq_ok h with ⟨mv4, hrem, h⟩
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                rcases module_views_restore_partial_eq hres with ⟨hl3, _, _, _, g1, g2, g3, g4, g5⟩
                have hl4 := remove_last_module_local_eq_sl hrem
                have hf : SessionLifecycleFrameEq { self with env := e, views := c.2.2 }
                    { self with env := e1, views := mv4 } :=
                  ⟨g1, g2, g3, g4, g5, rfl, rfl, hl4.trans hl3⟩
                obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfnE hfkE hf
                exact ⟨sessionCoreWF_of_lifecycleFrameEq hwfMid hf, hfn', hfk', rfl, g5.trans he5⟩

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.views.Input.enter_root_view` under `SessionCopiesValuesBounded`. -/
theorem parse_views_enter_root_view_session_wf
    {self self' : Kernel.parse.Input} {modId : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {expose_all : Bool} {expose_private_of : Slice Std.U32}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hcop : SessionCopiesValuesBounded self.views.copies (sessionArenaLen self.env.names))
    (h : Kernel.parse.views.Input.enter_root_view self modId modName imports partial_axioms
      expose_all expose_private_of = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.views.Input.enter_root_view at h
  rcases bind_eq_ok h with ⟨rt, _, h⟩
  cases rt with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩
  | Ok _ =>
    by_cases hroot : self.root = true
    · simp only [hroot, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨o, _, h⟩
      change (if core.option.Option.is_some o = true then _ else _) = _ at h
      split at h
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hwf, hfn, hfk, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hemv, h⟩
        rcases parse_views_enter_module_view_session_wf hwf hfn hfk hcop hemv with
          ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
        cases r1 with
        | Ok _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hfn1, hfk1, hcl1, hw1⟩
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
    · have hrootF : self.root = false := Bool.eq_false_iff.mpr hroot
      simp only [hrootF, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hwf, hfn, hfk, rfl, rfl⟩

/-! ## Section 4: Transaction Lifecycle (`checkpoint`, `commit_checkpoint`, `rollback`) -/

private theorem finiteMap_mem_iff_lookup_sl {K V : Type _} (m : KernelModel.FiniteMap K V)
    (k : K) (v : V) :
    (k, v) ∈ m.entries ↔ m.lookup k = some v := by
  have go : ∀ (l : List (K × V)), (l.map Prod.fst).Nodup →
      ((k, v) ∈ l ↔
        (l.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))).map Prod.snd = some v) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd'⟩
      simp only [List.find?_cons]
      by_cases hp : p.1 = k
      · simp only [hp, decide_true, Option.map_some, Option.some.injEq, List.mem_cons]
        constructor
        · intro hmem
          rcases hmem with hEq | hIn
          · cases hEq; rfl
          · exfalso
            apply hnot
            exact List.mem_map.mpr ⟨(k, v), hIn, hp.symm⟩
        · intro hv
          left
          cases p; dsimp only at hp hv; subst hp; subst hv; rfl
      · simp only [hp, decide_false, List.mem_cons]
        constructor
        · intro hmem
          rcases hmem with hEq | hIn
          · exfalso; exact hp (congrArg Prod.fst hEq).symm
          · exact (ih hnd').mp hIn
        · intro hfind
          exact Or.inr ((ih hnd').mpr hfind)
  exact go m.entries m.unique

private def LawfulEqSL {K : Type _} (E : core.cmp.Eq K) : Prop :=
  ∀ a b : K, E.partialEqInst.eq a b = .ok (@decide (a = b) (Classical.propDecidable _))

private theorem lawfulEq_nameKey_sl : LawfulEqSL Kernel.env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [Kernel.env.NameKey.Insts.CoreCmpPartialEqNameKey.eq,
      Kernel.env.NameKey.read_discriminant, lift, alloc.sync.Arc.eq,
      core.cmp.impls.PartialEqU32.eq, Str.Insts.CoreCmpPartialEqStr.eq,
      num_bigint.biguint.BigUint.ext_iff] <;>
    split_ifs <;> simp_all

private theorem lawfulEq_ingestIndex_sl : LawfulEqSL Kernel.ingest.Index.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [Kernel.ingest.Index.Insts.CoreCmpPartialEqIndex.eq,
      Kernel.ingest.Index.read_discriminant, lift,
      core.cmp.impls.PartialEqU64.eq,
      num_bigint.biguint.BigUint.ext_iff]

private theorem finiteMap_search_lawful_sl {K V : Type} {E : core.cmp.Eq K}
    (hE : LawfulEqSL E) (q : K) :
    ∀ (l : List (K × V)),
      KernelModel.FiniteMap.search ⟨fun k => Result.ok k⟩ E q l =
        .ok (l.find? (fun p => @decide (p.1 = q) (Classical.propDecidable _)))
  | [] => rfl
  | p :: ps => by
    unfold KernelModel.FiniteMap.search
    simp only [Std.bind_ok, hE p.1 q, List.find?_cons]
    by_cases hp : p.1 = q
    · simp [hp]
    · simp [hp, finiteMap_search_lawful_sl hE q ps]

private theorem hashmap_insert_lookup_sl {K V S A Hs : Type}
    {E : core.cmp.Eq K} {H : core.hash.Hash K} {B : core.hash.BuildHasher S Hs}
    (hE : LawfulEqSL E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert E H B m k v = .ok (old, m')) :
    old = m.contents.lookup k ∧
    m'.contents.lookup =
      letI := Classical.decEq K
      Function.update m.contents.lookup k (some v) := by
  unfold std.collections.hash.map.HashMap.insert at h
  have hs := finiteMap_search_lawful_sl hE k m.contents.entries
  rw [hs] at h
  simp only [Std.bind_ok] at h
  rcases bind_eq_ok h with ⟨m1, hwc, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  unfold KernelModel.withContents at hwc
  split_ifs at hwc
  · cases Result.ok_injective hwc
    refine ⟨rfl, ?_⟩
    funext q
    dsimp only
    split
    · let _ := Classical.decEq K
      by_cases hq : q = k
      · subst hq; rw [Function.update_self]; exact KernelModel.FiniteMap.lookup_put_same m.contents q v
      · rw [Function.update_of_ne hq]; exact KernelModel.FiniteMap.lookup_put_other m.contents k q v hq
    · rename_i p hf
      have hp : p.1 = k := by have := List.find?_some hf; simpa using this
      rw [hp]
      let _ := Classical.decEq K
      by_cases hq : q = k
      · subst hq; rw [Function.update_self]; exact KernelModel.FiniteMap.lookup_put_same m.contents q v
      · rw [Function.update_of_ne hq]; exact KernelModel.FiniteMap.lookup_put_other m.contents k q v hq
  · simp at hwc

private theorem hashmap_remove_lookup_sl {K V S A Hs : Type}
    {E : core.cmp.Eq K} {H : core.hash.Hash K} {B : core.hash.BuildHasher S Hs}
    (hE : LawfulEqSL E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {old : Option V}
    (h : std.collections.hash.map.HashMap.remove E H B (core.borrow.Borrow.Blanket K) H E m k =
      .ok (old, m')) :
    old = m.contents.lookup k ∧
    m'.contents.lookup =
      letI := Classical.decEq K
      Function.update m.contents.lookup k none := by
  unfold std.collections.hash.map.HashMap.remove at h
  have hs : KernelModel.FiniteMap.search (core.borrow.Borrow.Blanket K) E k m.contents.entries =
      .ok (m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _))) :=
    finiteMap_search_lawful_sl hE k m.contents.entries
  rw [hs] at h
  simp only [Std.bind_ok] at h
  cases hf : m.contents.entries.find? (fun p => @decide (p.1 = k) (Classical.propDecidable _)) with
  | none =>
    simp only [hf] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    refine ⟨by simp [KernelModel.FiniteMap.lookup, hf], ?_⟩
    funext q
    let _ := Classical.decEq K
    by_cases hq : q = k
    · subst hq; simp [KernelModel.FiniteMap.lookup, hf]
    · simp [hq]
  | some p =>
    simp only [hf] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hp : p.1 = k := by have := List.find?_some hf; simpa using this
    subst hp
    refine ⟨by simp [KernelModel.FiniteMap.lookup, hf], ?_⟩
    funext q
    let _ := Classical.decEq K
    by_cases hq : q = p.1
    · subst hq; simp [KernelModel.FiniteMap.lookup_erase_same]
    · simp only [Function.update_of_ne hq, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.erase]
      congr 1
      rw [List.find?_filter]
      congr 1
      funext x
      by_cases hx : x.1 = q
      · simp [hx, hq]
      · simp [hx]

private theorem sessionReplayMap_append_sl {K V : Type _}
    (l1 l2 : List (K × Option V × Bool)) (f : K → Option V) :
    sessionReplayMap (l1 ++ l2) f = sessionReplayMap l1 (sessionReplayMap l2 f) := by
  unfold sessionReplayMap
  exact List.foldr_append

private theorem storage_map_rollback_loop_lookup_sl {K V : Type}
    (H : core.hash.Hash K) (E : core.cmp.Eq K) (C : core.clone.Clone K) (hE : LawfulEqSL E)
    (start : Std.Usize) :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
      (hs : std.collections.hash.set.HashSet K rustc_hash.FxBuildHasher alloc.alloc.Global)
      (mu : Kernel.storage.MapUndo K V)
      (hm' : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global)
      (hs' : std.collections.hash.set.HashSet K rustc_hash.FxBuildHasher alloc.alloc.Global)
      (mu' : Kernel.storage.MapUndo K V),
      start.val ≤ mu.entries.val.length →
      Kernel.storage.Map.rollback_loop H E C hm hs mu start = .ok (hm', hs', mu') →
      hm'.contents.lookup =
        sessionReplayMap (mu.entries.val.drop start.val) hm.contents.lookup := by
  partial_induct Kernel.storage.Map.rollback_loop
  intro loop ih hm hs mu hm' hs' mu' hst h
  dsimp only at h
  by_cases hgt : alloc.vec.Vec.len mu.entries > start
  · simp only [hgt, ↓reduceIte] at h
    have hgtNat : start.val < mu.entries.val.length := by
      simpa [alloc.vec.Vec.len, UScalar.ofNatCore_val_eq, gt_iff_lt, UScalar.lt_equiv] using hgt
    rcases bind_eq_ok h with ⟨⟨o, v⟩, hpop, h⟩
    have hnonnil : mu.entries.val ≠ [] := by
      intro hnil; simp [hnil] at hgtNat
    have hsplit : mu.entries.val = mu.entries.val.dropLast ++ [mu.entries.val.getLast hnonnil] :=
      (List.dropLast_append_getLast hnonnil).symm
    rcases vec_pop_getLast_sl hpop with ⟨hoEq, hvVal⟩
    rw [List.getLast?_eq_some_getLast hnonnil] at hoEq
    subst hoEq
    rcases bind_eq_ok h with ⟨⟨key, old, rem⟩, hunw, h⟩
    simp only [core.option.Option.unwrap] at hunw
    have hlastEq : mu.entries.val.getLast hnonnil = (key, old, rem) := Result.ok_injective hunw
    rcases bind_eq_ok h with ⟨hs1, _, h⟩
    rcases bind_eq_ok h with ⟨hm1, hhm1, h⟩
    have hhm1Look : hm1.contents.lookup =
        letI := Classical.decEq K
        Function.update hm.contents.lookup key old := by
      cases old with
      | none =>
        rcases bind_eq_ok hhm1 with ⟨⟨_, hm2⟩, hrm, hhm1⟩
        cases Result.ok_injective hhm1
        exact (hashmap_remove_lookup_sl hE hrm).2
      | some val =>
        rcases bind_eq_ok hhm1 with ⟨⟨_, hm2⟩, hins, hhm1⟩
        cases Result.ok_injective hhm1
        exact (hashmap_insert_lookup_sl hE hins).2
    have hvLen : v.val.length = mu.entries.val.length - 1 := by
      rw [hvVal, List.length_dropLast]
    have hih := ih hm1 hs1 { mu with entries := v } hm' hs' mu'
      (show start.val ≤ v.val.length by omega) h
    rw [hih, hhm1Look]
    have hdrop : mu.entries.val.drop start.val =
        v.val.drop start.val ++ [(key, old, rem)] := by
      conv_lhs => rw [hsplit]
      rw [List.drop_append_of_le_length (by rw [List.length_dropLast]; omega), ← hvVal, hlastEq]
    rw [hdrop, sessionReplayMap_append_sl]
    rfl
  · simp only [hgt, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    have hle : mu.entries.val.length ≤ start.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, vec_len_val_sl] at hgt
      omega
    rw [List.drop_eq_nil_of_le hle]
    rfl

/-- Normal-return preservation of `SessionMapValuesBounded` across `storage.Map.rollback` for
`env.NameKey` under `SessionMapRollbackBounded`. -/
theorem storage_map_rollback_values_bounded_nameKey
    {m m' : Kernel.storage.Map Kernel.env.NameKey Std.U32} {bound : Nat}
    (hb : SessionMapRollbackBounded m bound)
    (h : Kernel.storage.Map.rollback Kernel.env.NameKey.Insts.CoreHashHash
      Kernel.env.NameKey.Insts.CoreCmpEq
      Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash
      Kernel.env.NameKey.Insts.CoreCloneClone m = .ok m') :
    SessionMapValuesBounded m' bound := by
  unfold Kernel.storage.Map.rollback at h
  rcases bind_eq_ok h with ⟨⟨o, _⟩, hasm, h⟩
  cases hu : m.undo with
  | none =>
    simp only [core.option.Option.as_mut, hu] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨_, hexp, _⟩
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  | some undo =>
    simp only [core.option.Option.as_mut, hu] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨⟨undo0, _⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨⟨cp, v⟩, hpop, h⟩
    have hcpEq : cp = undo.checkpoints.val.getLast? := (vec_pop_getLast_sl hpop).1
    rcases bind_eq_ok h with ⟨⟨len, start⟩, hunw, h⟩
    simp only [lift, core.option.Option.unwrap_or] at hunw
    have hstEq : start = ((undo.checkpoints.val.getLast?).getD (undo.len, 0#usize)).2 := by
      rw [hcpEq] at hunw
      cases hgl : undo.checkpoints.val.getLast? with
      | none =>
        simp only [hgl] at hunw
        exact (Prod.mk.inj (Result.ok_injective hunw)).2.symm
      | some p =>
        simp only [hgl] at hunw
        exact (Prod.mk.inj (Result.ok_injective hunw)).2.symm
    rcases hb.2 undo hu with ⟨hstLe, hrepB⟩
    rcases bind_eq_ok h with ⟨⟨hm, hs, mu⟩, hloop, h⟩
    have hhmLook := storage_map_rollback_loop_lookup_sl
      Kernel.env.NameKey.Insts.CoreHashHash Kernel.env.NameKey.Insts.CoreCmpEq
      Kernel.env.NameKey.Insts.CoreCloneClone lawfulEq_nameKey_sl start
      m.local m.removed { undo with checkpoints := v } hm hs mu
      (by rw [hstEq]; exact hstLe) hloop
    have hm'Spec : m'.local = hm ∧ m'.flat = m.flat := by
      change (if core.option.Option.is_none cp = true then _ else _) = _ at h
      split at h <;> · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    refine ⟨fun p hp => ?_, hm'Spec.2.trans hb.1⟩
    rw [hm'Spec.1] at hp
    have hlook : hm.contents.lookup p.1 = some p.2 := (finiteMap_mem_iff_lookup_sl hm.contents p.1 p.2).mp hp
    rw [hhmLook, hstEq] at hlook
    exact hrepB p.1 p.2 hlook

/-- `storage.Map.begin` establishes `SessionMapRollbackBounded` from `SessionMapValuesBounded`. -/
theorem storage_map_begin_rollback_bounded {K : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K Std.U32} {bound : Nat}
    (hb : SessionMapValuesBounded m bound)
    (h : Kernel.storage.Map.begin H E S m = .ok m') :
    SessionMapRollbackBounded m' bound := by
  unfold Kernel.storage.Map.begin at h
  cases hu : m.undo with
  | none =>
    simp only [hu] at h
    cases Result.ok_injective h
    refine ⟨hb.2, fun undo hundo => ?_⟩
    cases Option.some.inj hundo
    refine ⟨by simp [alloc.vec.Vec.new], fun k v hlook => ?_⟩
    simp only [alloc.vec.Vec.new, sessionReplayMap] at hlook
    exact hb.1 (k, v) ((finiteMap_mem_iff_lookup_sl m.local.contents k v).mpr hlook)
  | some undo0 =>
    simp only [hu] at h
    rcases bind_eq_ok h with ⟨v, hv, h⟩
    cases Result.ok_injective h
    have hvVal : v.val = undo0.checkpoints.val ++ [(m.len, alloc.vec.Vec.len undo0.entries)] := by
      simp only [alloc.vec.Vec.push] at hv
      split at hv
      · cases Result.ok_injective hv
        simp [alloc.vec.Vec.from_val, List.concat_eq_append]
      · simp at hv
    refine ⟨hb.2, fun undo hundo => ?_⟩
    cases Option.some.inj hundo
    have hlast : v.val.getLast? = some (m.len, alloc.vec.Vec.len undo0.entries) := by
      rw [hvVal, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
    have hlenVal : (alloc.vec.Vec.len undo0.entries).val = undo0.entries.val.length :=
      vec_len_val_sl undo0.entries
    refine ⟨by simp [hlast, hlenVal], fun k v' hlook => ?_⟩
    simp only [hlast, Option.getD_some, hlenVal, List.drop_length,
      sessionReplayMap, List.foldr_nil] at hlook
    exact hb.1 (k, v') ((finiteMap_mem_iff_lookup_sl m.local.contents k v').mpr hlook)

/-- `storage.Map.insert` preserves `SessionMapRollbackBounded` for `env.NameKey` regardless of
the inserted handle value (e.g., new names created after the checkpoint). -/
theorem storage_map_insert_rollback_bounded_nameKey
    {m m' : Kernel.storage.Map Kernel.env.NameKey Std.U32} {k : Kernel.env.NameKey}
    {v : Std.U32} {bound : Nat}
    (hb : SessionMapRollbackBounded m bound)
    (h : Kernel.storage.Map.insert Kernel.env.NameKey.Insts.CoreHashHash
      Kernel.env.NameKey.Insts.CoreCmpEq
      Kernel.env.NameKey.Insts.Leap_kernelStorageStableHash
      Kernel.env.NameKey.Insts.CoreCloneClone
      Kernel.PairNameKeyU32.Insts.Leap_kernelStoragePageRecord m k v = .ok m') :
    SessionMapRollbackBounded m' bound := by
  have hclone : ∀ x : Kernel.env.NameKey,
      Kernel.env.NameKey.Insts.CoreCloneClone.clone x = .ok x := by
    intro x
    cases x with
    | Root => rfl
    | Str a b =>
      simp [Kernel.env.NameKey.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone]
    | Num a b =>
      simp [Kernel.env.NameKey.Insts.CoreCloneClone.clone, lift,
        num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone]
  unfold Kernel.storage.Map.insert at h
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr m0 =>
    cases Result.ok_injective h
    split at hs
    · change (if core.option.Option.is_none m.undo = true then _ else _) = _ at hs
      split at hs
      · rcases bind_eq_ok hs with ⟨⟨_, hm⟩, _, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        cases hu : m.undo with
        | none => exact ⟨hb.1, fun undo hundo => by simp at hundo⟩
        | some _ => simp [hu, core.option.Option.is_none] at *
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o, ho, h⟩
    simp only [core.option.Option.as_ref] at ho
    cases Result.ok_injective ho
    rcases bind_eq_ok h with ⟨uk, huk, h⟩
    rcases bind_eq_ok h with ⟨⟨rem, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨old, hm⟩, hins, h⟩
    rcases hashmap_insert_lookup_sl lawfulEq_nameKey_sl hins with ⟨hold, hhmLook⟩
    cases hu : m.undo with
    | none =>
      simp only [hu, core.option.Option.map] at huk
      cases Result.ok_injective huk
      cases Result.ok_injective h
      exact ⟨hb.1, fun undo hundo => by simp [hu] at hundo⟩
    | some undo0 =>
      simp only [hu, core.option.Option.map,
        Kernel.storage.Map.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MapUndoK.call_once,
        hclone] at huk
      rcases bind_eq_ok huk with ⟨k1, hk1, huk⟩
      cases Result.ok_injective hk1
      cases Result.ok_injective huk
      dsimp only at h
      rcases bind_eq_ok h with ⟨⟨o1, asmb⟩, hasm, h⟩
      simp only [core.option.Option.as_mut, hu] at hasm
      rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨⟨mu, unwb⟩, hunw, h⟩
      simp only [core.option.Option.unwrapMut0T0] at hunw
      rcases Prod.mk.inj (Result.ok_injective hunw) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨ve, hpush, h⟩
      cases Result.ok_injective h
      have hve : ve.val = undo0.entries.val ++ [(k, old, rem)] := by
        simp only [alloc.vec.Vec.push] at hpush
        split at hpush
        · cases Result.ok_injective hpush
          simp [alloc.vec.Vec.from_val, List.concat_eq_append]
        · simp at hpush
      rcases hb.2 undo0 hu with ⟨hstLe, hrepB⟩
      refine ⟨hb.1, fun undo hundo => ?_⟩
      cases Option.some.inj hundo
      simp only [Option.getD_some]
      refine ⟨by rw [hve, List.length_append]; omega, fun q val hlook => ?_⟩
      rw [hve, List.drop_append_of_le_length hstLe, sessionReplayMap_append_sl] at hlook
      have hcancel : sessionReplayMap [(k, old, rem)] hm.contents.lookup = m.local.contents.lookup := by
        unfold sessionReplayMap
        simp only [List.foldr_cons, List.foldr_nil, hhmLook, hold]
        funext x
        let _ := Classical.decEq Kernel.env.NameKey
        by_cases hx : x = k
        · subst hx; simp
        · simp [hx]
      rw [hcancel] at hlook
      exact hrepB q val hlook

private theorem index_map_rollback_loop0_get_sl (w64 : System.Platform.numBits = 64)
    (id repl : Std.Usize) :
    ∀ (v : alloc.vec.Vec Std.U32) (iu : Kernel.parse.IndexUndo)
      (v' : alloc.vec.Vec Std.U32) (iu' : Kernel.parse.IndexUndo),
      repl.val ≤ iu.replacements.val.length →
      (∀ p ∈ iu.replacements.val.drop repl.val, id.val ≤ p.1.val) →
      Kernel.parse.IndexMap.rollback_loop0 id v iu repl = .ok (v', iu') →
      v'.val.length = v.val.length ∧
      ∀ j, id.val ≤ j →
        sessionIndexMapDenseGet id.val v'.val j =
        sessionReplayIndexDense (iu.replacements.val.drop repl.val)
          (sessionIndexMapDenseGet id.val v.val) j := by
  partial_induct Kernel.parse.IndexMap.rollback_loop0
  intro loop ih v iu v' iu' hle hge h
  dsimp only at h
  by_cases hgt : alloc.vec.Vec.len iu.replacements > repl
  · simp only [hgt, ↓reduceIte] at h
    have hgtNat : repl.val < iu.replacements.val.length := by
      simpa [alloc.vec.Vec.len, UScalar.ofNatCore_val_eq, gt_iff_lt, UScalar.lt_equiv] using hgt
    rcases bind_eq_ok h with ⟨⟨o, v1⟩, hpop, h⟩
    have hnonnil : iu.replacements.val ≠ [] := by intro hnil; simp [hnil] at hgtNat
    have hsplit : iu.replacements.val =
        iu.replacements.val.dropLast ++ [iu.replacements.val.getLast hnonnil] :=
      (List.dropLast_append_getLast hnonnil).symm
    rcases vec_pop_getLast_sl hpop with ⟨hoEq, hv1Val⟩
    rw [List.getLast?_eq_some_getLast hnonnil] at hoEq
    subst hoEq
    rcases bind_eq_ok h with ⟨⟨n, value⟩, hunw, h⟩
    simp only [core.option.Option.unwrap] at hunw
    have hlastEq : iu.replacements.val.getLast hnonnil = (n, value) := Result.ok_injective hunw
    have hdrop : iu.replacements.val.drop repl.val = v1.val.drop repl.val ++ [(n, value)] := by
      conv_lhs => rw [hsplit]
      rw [List.drop_append_of_le_length (by rw [List.length_dropLast]; omega), ← hv1Val, hlastEq]
    have hnGe : id.val ≤ n.val :=
      hge (n, value) (by rw [hdrop]; simp)
    have hgeRest : ∀ p ∈ v1.val.drop repl.val, id.val ≤ p.1.val :=
      fun p hp => hge p (by rw [hdrop]; exact List.mem_append_left _ hp)
    rcases bind_eq_ok h with ⟨i2, hi2, h⟩
    simp only [lift] at hi2
    cases Result.ok_injective hi2
    have hi2Val : (Std.Usize.wrapping_sub n id).val = n.val - id.val :=
      usize_wrapping_sub_val_sl w64 n id hnGe
    rcases bind_eq_ok h with ⟨⟨_, idxBack⟩, hidx, h⟩
    rcases vec_index_mut_ok_sl hidx with ⟨hget, hback⟩
    have hidxLt : n.val - id.val < v.val.length := by
      rw [hi2Val] at hget
      exact (List.getElem?_eq_some_iff.mp hget).1
    have hv1Len : v1.val.length = iu.replacements.val.length - 1 := by
      rw [hv1Val, List.length_dropLast]
    rcases ih (idxBack value) { iu with replacements := v1 } v' iu'
      (show repl.val ≤ v1.val.length by omega) hgeRest h with
      ⟨hlen', hget'⟩
    refine ⟨by rw [hlen', hback]; simp, fun j hj => ?_⟩
    rw [hget' j hj, hdrop]
    unfold sessionReplayIndexDense
    rw [List.foldr_append]
    dsimp only
    refine congrFun (congrArg
      (fun (f : Nat → Option Std.U32) =>
        List.foldr (fun (p : Std.Usize × Std.U32) (g : Nat → Option Std.U32) =>
          Function.update g p.1.val (some p.2)) f (v1.val.drop repl.val))
      ?_) j
    funext q
    simp only [List.foldr_cons, List.foldr_nil, sessionIndexMapDenseGet, hback]
    by_cases hq : q = n.val
    · subst hq
      have hnotlt : ¬ (n.val < id.val) := by omega
      simp [hnotlt, hi2Val, hidxLt]
    · by_cases hqlt : q < id.val
      · simp [sessionIndexMapDenseGet, hq, hqlt]
      · have hneSub : n.val - id.val ≠ q - id.val := by omega
        simp only [sessionIndexMapDenseGet, Function.update_of_ne hq, hqlt, ↓reduceIte, hi2Val,
          List.getElem?_set_ne hneSub]
  · simp only [hgt, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hle' : iu.replacements.val.length ≤ repl.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, vec_len_val_sl] at hgt
      omega
    rw [List.drop_eq_nil_of_le hle']
    exact ⟨rfl, fun _ _ => rfl⟩

private theorem index_map_rollback_loop1_lookup_sl (sp : Std.Usize) :
    ∀ (hm : std.collections.hash.map.HashMap Kernel.ingest.Index Std.U32
        rustc_hash.FxBuildHasher alloc.alloc.Global)
      (iu : Kernel.parse.IndexUndo)
      (hm' : std.collections.hash.map.HashMap Kernel.ingest.Index Std.U32
        rustc_hash.FxBuildHasher alloc.alloc.Global)
      (iu' : Kernel.parse.IndexUndo),
      sp.val ≤ iu.sparse.val.length →
      Kernel.parse.IndexMap.rollback_loop1 hm iu sp = .ok (hm', iu') →
      hm'.contents.lookup =
        sessionReplayIndexSparse (iu.sparse.val.drop sp.val) hm.contents.lookup := by
  partial_induct Kernel.parse.IndexMap.rollback_loop1
  intro loop ih hm iu hm' iu' hle h
  dsimp only at h
  by_cases hgt : alloc.vec.Vec.len iu.sparse > sp
  · simp only [hgt, ↓reduceIte] at h
    have hgtNat : sp.val < iu.sparse.val.length := by
      simpa [alloc.vec.Vec.len, UScalar.ofNatCore_val_eq, gt_iff_lt, UScalar.lt_equiv] using hgt
    rcases bind_eq_ok h with ⟨⟨o, v⟩, hpop, h⟩
    have hnonnil : iu.sparse.val ≠ [] := by intro hnil; simp [hnil] at hgtNat
    have hsplit : iu.sparse.val = iu.sparse.val.dropLast ++ [iu.sparse.val.getLast hnonnil] :=
      (List.dropLast_append_getLast hnonnil).symm
    rcases vec_pop_getLast_sl hpop with ⟨hoEq, hvVal⟩
    rw [List.getLast?_eq_some_getLast hnonnil] at hoEq
    subst hoEq
    rcases bind_eq_ok h with ⟨⟨key, old⟩, hunw, h⟩
    simp only [core.option.Option.unwrap] at hunw
    have hlastEq : iu.sparse.val.getLast hnonnil = (key, old) := Result.ok_injective hunw
    have hdrop : iu.sparse.val.drop sp.val = v.val.drop sp.val ++ [(key, old)] := by
      conv_lhs => rw [hsplit]
      rw [List.drop_append_of_le_length (by rw [List.length_dropLast]; omega), ← hvVal, hlastEq]
    have hvLen : v.val.length = iu.sparse.val.length - 1 := by
      rw [hvVal, List.length_dropLast]
    cases old with
    | none =>
      rcases bind_eq_ok h with ⟨⟨_, hm1⟩, hrm, h⟩
      have hih := ih hm1 { iu with sparse := v } hm' iu' (show sp.val ≤ v.val.length by omega) h
      rw [hih, (hashmap_remove_lookup_sl lawfulEq_ingestIndex_sl hrm).2, hdrop]
      unfold sessionReplayIndexSparse
      rw [List.foldr_append]; rfl
    | some value =>
      rcases bind_eq_ok h with ⟨⟨_, hm1⟩, hins, h⟩
      have hih := ih hm1 { iu with sparse := v } hm' iu' (show sp.val ≤ v.val.length by omega) h
      rw [hih, (hashmap_insert_lookup_sl lawfulEq_ingestIndex_sl hins).2, hdrop]
      unfold sessionReplayIndexSparse
      rw [List.foldr_append]; rfl
  · simp only [hgt, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have hle' : iu.sparse.val.length ≤ sp.val := by
      rw [gt_iff_lt, UScalar.lt_equiv, vec_len_val_sl] at hgt
      omega
    rw [List.drop_eq_nil_of_le hle']
    rfl

private theorem index_map_rollback_loop0_sparse_eq_sl (id r0 : Std.Usize) :
    ∀ (w : alloc.vec.Vec Std.U32) (u : Kernel.parse.IndexUndo)
      (w' : alloc.vec.Vec Std.U32) (u' : Kernel.parse.IndexUndo),
      Kernel.parse.IndexMap.rollback_loop0 id w u r0 = .ok (w', u') →
      u'.sparse = u.sparse := by
  partial_induct Kernel.parse.IndexMap.rollback_loop0
  intro loop ih w u w' u' hl
  dsimp only at hl
  split at hl
  · rcases bind_eq_ok hl with ⟨⟨_, _⟩, _, hl⟩
    rcases bind_eq_ok hl with ⟨⟨_, _⟩, _, hl⟩
    rcases bind_eq_ok hl with ⟨_, _, hl⟩
    rcases bind_eq_ok hl with ⟨⟨_, idxBack⟩, _, hl⟩
    have hrec := ih _ _ w' u' hl
    exact hrec
  · rcases Prod.mk.inj (Result.ok_injective hl) with ⟨-, rfl⟩; rfl

/-- Normal-return preservation of `SessionIndexMapValuesBounded` across `parse.IndexMap.rollback`
under `SessionIndexMapRollbackBounded`. -/
theorem parse_index_map_rollback_values_bounded (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {bound : Nat}
    (hb : SessionIndexMapRollbackBounded im bound)
    (h : Kernel.parse.IndexMap.rollback im = .ok im') :
    SessionIndexMapValuesBounded im' bound := by
  unfold Kernel.parse.IndexMap.rollback at h
  rcases bind_eq_ok h with ⟨⟨o, _⟩, hasm, h⟩
  cases hu : im.undo with
  | none =>
    simp only [core.option.Option.as_mut, hu] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨_, hexp, _⟩
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  | some undo =>
    simp only [core.option.Option.as_mut, hu] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨⟨undo0, _⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨⟨cp, v⟩, hpop, h⟩
    have hcpEq : cp = undo.checkpoints.val.getLast? := (vec_pop_getLast_sl hpop).1
    rcases bind_eq_ok h with ⟨⟨pd, repl, sp⟩, hunw, h⟩
    simp only [lift, core.option.Option.unwrap_or] at hunw
    have hcutEq : (pd, repl, sp) =
        (undo.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize) := by
      rw [hcpEq] at hunw
      cases hgl : undo.checkpoints.val.getLast? with
      | none => simp only [hgl] at hunw; exact (Result.ok_injective hunw).symm
      | some t => simp only [hgl] at hunw; exact (Result.ok_injective hunw).symm
    have hreplEq : repl = ((undo.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)).2.1 := by
      rw [← hcutEq]
    have hspEq : sp = ((undo.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)).2.2 := by
      rw [← hcutEq]
    rcases hb undo hu with ⟨hreplLe, hspLe, hminLe, hdenseLe, hgeId, hrepDense, hrepSparse⟩
    rcases bind_eq_ok h with ⟨⟨v1, iu⟩, hloop0, h⟩
    rcases index_map_rollback_loop0_get_sl w64 im.identity repl im.dense { undo with checkpoints := v }
      v1 iu (by rw [hreplEq]; exact hreplLe)
      (by rw [hreplEq]; exact fun p hp => (hgeId p hp).1) hloop0 with
      ⟨hv1Len, hv1Get⟩
    rcases bind_eq_ok h with ⟨⟨id', v2⟩, htrunc, h⟩
    rcases bind_eq_ok h with ⟨⟨hm, iu1⟩, hloop1, h⟩
    have hspiu : iu.sparse = undo.sparse :=
      index_map_rollback_loop0_sparse_eq_sl im.identity repl im.dense { undo with checkpoints := v }
        v1 iu hloop0
    have hhmLook : hm.contents.lookup =
        sessionReplayIndexSparse (undo.sparse.val.drop sp.val) im.sparse.contents.lookup := by
      have h1 := index_map_rollback_loop1_lookup_sl sp im.sparse iu hm iu1
        (by rw [hspiu, hspEq]; exact hspLe) hloop1
      rw [hspiu] at h1
      exact h1
    have him'Fields : im'.identity = id' ∧ im'.dense = v2 ∧ im'.sparse = hm := by
      change (if core.option.Option.is_some cp = true then _ else _) = _ at h
      split at h <;> · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
    have hidv2 : id'.val ≤ bound ∧ ∀ x ∈ v2.val, x.val < bound := by
      by_cases hle : undo.dense ≤ im.identity
      · simp only [hle, ↓reduceIte] at htrunc
        rcases bind_eq_ok htrunc with ⟨v3, hclr, htrunc⟩
        simp only [alloc.vec.Vec.clear] at hclr
        cases Result.ok_injective hclr
        rcases Prod.mk.inj (Result.ok_injective htrunc) with ⟨rfl, rfl⟩
        have hleNat : undo.dense.val ≤ im.identity.val := by rwa [UScalar.le_equiv] at hle
        exact ⟨by omega, fun x hx => by simp [alloc.vec.Vec.new] at hx⟩
      · simp only [hle, ↓reduceIte] at htrunc
        rcases bind_eq_ok htrunc with ⟨i1, hi1, htrunc⟩
        simp only [lift] at hi1
        cases Result.ok_injective hi1
        rcases bind_eq_ok htrunc with ⟨v3, htr, htrunc⟩
        simp only [alloc.vec.Vec.truncate] at htr
        cases Result.ok_injective htr
        rcases Prod.mk.inj (Result.ok_injective htrunc) with ⟨rfl, rfl⟩
        have hltNat : im.identity.val < undo.dense.val := by
          rw [UScalar.le_equiv] at hle; omega
        have hi1Val : (Std.Usize.wrapping_sub undo.dense im.identity).val =
            undo.dense.val - im.identity.val :=
          usize_wrapping_sub_val_sl w64 undo.dense im.identity (by omega)
        refine ⟨by omega, fun x hx => ?_⟩
        simp only [alloc.vec.Vec.from_val] at hx
        obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
        rw [List.length_take] at hk
        rw [List.getElem_take] at hxk
        have hkLt : k < undo.dense.val - im.identity.val := by omega
        have hgetV1 : sessionIndexMapDenseGet im.identity.val v1.val (im.identity.val + k) = some x := by
          simp only [sessionIndexMapDenseGet, show ¬ (im.identity.val + k < im.identity.val) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem (by omega), hxk]
        rw [hv1Get (im.identity.val + k) (by omega), hreplEq] at hgetV1
        exact hrepDense (im.identity.val + k) (by omega) (by omega) x hgetV1
    refine ⟨by rw [him'Fields.1]; exact hidv2.1,
      by rw [him'Fields.2.1]; exact hidv2.2, fun p hp => ?_⟩
    rw [him'Fields.2.2] at hp
    have hlook := (finiteMap_mem_iff_lookup_sl hm.contents p.1 p.2).mp hp
    rw [hhmLook, hspEq] at hlook
    exact hrepSparse p.1 p.2 hlook

/-- `parse.IndexMap.begin` establishes `SessionIndexMapRollbackBounded` from
`SessionIndexMapValuesBounded`. -/
theorem parse_index_map_begin_rollback_bounded (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {bound : Nat}
    (hb : SessionIndexMapValuesBounded im bound)
    (h : Kernel.parse.IndexMap.begin im = .ok im') :
    SessionIndexMapRollbackBounded im' bound := by
  unfold Kernel.parse.IndexMap.begin at h
  rcases bind_eq_ok h with ⟨len, hlen, h⟩
  unfold Kernel.parse.IndexMap.len at hlen
  cases Result.ok_injective hlen
  have hlenLe : (Std.Usize.wrapping_add im.identity (alloc.vec.Vec.len im.dense)).val ≤
      im.identity.val + im.dense.val.length := by
    change (UScalar.wrapping_add im.identity (alloc.vec.Vec.len im.dense)).val ≤ _
    rw [UScalar.wrapping_add_val_eq, usize_size_eq_sl w64]
    exact Nat.mod_le _ _
  cases hu : im.undo with
  | none =>
    simp only [hu] at h
    rcases bind_eq_ok h with ⟨iu, hiu, h⟩
    cases Result.ok_injective h
    unfold Kernel.parse.IndexUndo.Insts.CoreDefaultDefault.default at hiu
    rcases bind_eq_ok hiu with ⟨vr, hvr, hiu⟩
    rcases bind_eq_ok hiu with ⟨vs, hvs, hiu⟩
    rcases bind_eq_ok hiu with ⟨vc, hvc, hiu⟩
    cases Result.ok_injective hiu
    have hvr0 : vr.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvr
      cases Result.ok_injective hvr; rfl
    have hvs0 : vs.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvs
      cases Result.ok_injective hvs; rfl
    have hvc0 : vc.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvc
      cases Result.ok_injective hvc; rfl
    intro undo hundo
    cases Option.some.inj hundo
    refine ⟨by simp [hvr0, hvc0], by simp [hvs0, hvc0],
      Nat.le_trans (Nat.min_le_right _ _) hb.1, hlenLe,
      fun p hp => by simp [hvr0] at hp, fun j hj _ x hx => ?_, fun k v hlook => ?_⟩
    · dsimp only at hj hx
      have hnotlt : ¬ (j < im.identity.val) := by omega
      simp only [hvr0, List.drop_nil, sessionReplayIndexDense, List.foldr_nil,
        sessionIndexMapDenseGet, hnotlt, ↓reduceIte] at hx
      exact hb.2.1 x (List.mem_of_getElem? hx)
    · simp only [hvs0, List.drop_nil, sessionReplayIndexSparse, List.foldr_nil] at hlook
      exact hb.2.2 (k, v) ((finiteMap_mem_iff_lookup_sl im.sparse.contents k v).mpr hlook)
  | some undo0 =>
    simp only [hu] at h
    rcases bind_eq_ok h with ⟨v, hv, h⟩
    cases Result.ok_injective h
    have hvVal : v.val = undo0.checkpoints.val ++
        [(undo0.dense, alloc.vec.Vec.len undo0.replacements, alloc.vec.Vec.len undo0.sparse)] := by
      simp only [alloc.vec.Vec.push] at hv
      split at hv
      · cases Result.ok_injective hv
        simp [alloc.vec.Vec.from_val, List.concat_eq_append]
      · simp at hv
    intro undo hundo
    cases Option.some.inj hundo
    have hlast : v.val.getLast? =
        some (undo0.dense, alloc.vec.Vec.len undo0.replacements, alloc.vec.Vec.len undo0.sparse) := by
      rw [hvVal, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
    have hlenR : (alloc.vec.Vec.len undo0.replacements).val = undo0.replacements.val.length :=
      vec_len_val_sl undo0.replacements
    have hlenS : (alloc.vec.Vec.len undo0.sparse).val = undo0.sparse.val.length :=
      vec_len_val_sl undo0.sparse
    refine ⟨by simp [hlast, hlenR], by simp [hlast, hlenS],
      Nat.le_trans (Nat.min_le_right _ _) hb.1, hlenLe,
      fun p hp => by simp [hlast, hlenR] at hp, fun j hj _ x hx => ?_, fun k v' hlook => ?_⟩
    · dsimp only at hj hx
      have hnotlt : ¬ (j < im.identity.val) := by omega
      simp only [hlast, Option.getD_some, hlenR, List.drop_length,
        sessionReplayIndexDense, List.foldr_nil, sessionIndexMapDenseGet,
        hnotlt, ↓reduceIte] at hx
      exact hb.2.1 x (List.mem_of_getElem? hx)
    · simp only [hlast, Option.getD_some, hlenS, List.drop_length,
        sessionReplayIndexSparse, List.foldr_nil] at hlook
      exact hb.2.2 (k, v') ((finiteMap_mem_iff_lookup_sl im.sparse.contents k v').mpr hlook)

private theorem materialize_identity_loop_spec_sl (w64 : System.Platform.numBits = 64)
    (im : Kernel.parse.IndexMap) :
    ∀ (dense : alloc.vec.Vec Std.U32) (i : Std.Usize) (dense' : alloc.vec.Vec Std.U32),
      i.val ≤ im.identity.val →
      dense.val.length = i.val →
      (∀ k, k < i.val → dense.val[k]? = some (sessionU32OfNat k)) →
      Kernel.parse.IndexMap.materialize_identity_loop im dense i = .ok dense' →
      dense'.val.length = im.identity.val ∧
      ∀ k, k < im.identity.val → dense'.val[k]? = some (sessionU32OfNat k) := by
  partial_induct Kernel.parse.IndexMap.materialize_identity_loop
  intro loop ih dense i dense' hle hlen hget h
  dsimp only at h
  by_cases hlt : i < im.identity
  · simp only [hlt, ↓reduceIte] at h
    have hltNat : i.val < im.identity.val := by rwa [UScalar.lt_equiv] at hlt
    have hiLt64 : i.val + 1 < 2 ^ 64 := by
      have := im.identity.hBounds; simp only [UScalarTy.numBits, w64] at this; omega
    rcases bind_eq_ok h with ⟨i1, hi1, h⟩
    simp only [lift] at hi1
    cases Result.ok_injective hi1
    rcases bind_eq_ok h with ⟨dense1, hpush, h⟩
    have hd1 : dense1.val = dense.val ++ [UScalar.cast .U32 i] := by
      simp only [alloc.vec.Vec.push] at hpush
      split at hpush
      · cases Result.ok_injective hpush
        simp [alloc.vec.Vec.from_val, List.concat_eq_append]
      · simp at hpush
    rcases bind_eq_ok h with ⟨i2, hi2, h⟩
    simp only [lift] at hi2
    cases Result.ok_injective hi2
    have hi2Val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val_sl w64 i 1#usize hiLt64
    have hcast : UScalar.cast .U32 i = sessionU32OfNat i.val := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      simp only [sessionU32OfNat, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq]
    refine ih dense1 (Std.Usize.wrapping_add i 1#usize) dense' (by omega)
      (by rw [hd1, List.length_append, hlen, hi2Val]; rfl) (fun k hk => ?_) h
    rw [hi2Val] at hk
    rw [hd1]
    by_cases hki : k < i.val
    · rw [List.getElem?_append_left (by omega)]
      exact hget k hki
    · have hkEq : k = i.val := by omega
      subst hkEq
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, hcast]
      rfl
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have heq : i.val = im.identity.val := by rw [UScalar.lt_equiv] at hlt; omega
    exact ⟨by omega, fun k hk => hget k (by omega)⟩

private theorem materialize_identity_spec_sl (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap}
    (h : Kernel.parse.IndexMap.materialize_identity im = .ok im') :
    im'.identity = 0#usize ∧
    im'.sparse = im.sparse ∧ im'.undo = im.undo ∧
    im'.dense.val.length = im.identity.val + im.dense.val.length ∧
    sessionIndexMapDenseGet 0 im'.dense.val = sessionIndexMapDenseGet im.identity.val im.dense.val := by
  unfold Kernel.parse.IndexMap.materialize_identity at h
  by_cases hz : im.identity = 0#usize
  · simp only [hz, ↓reduceIte] at h
    cases Result.ok_injective h
    refine ⟨hz, rfl, rfl, by simp [hz], ?_⟩
    funext j; simp [sessionIndexMapDenseGet, hz]
  · simp only [hz, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨dense1, hloop, h⟩
    rcases materialize_identity_loop_spec_sl w64 im _ 0#usize dense1
      (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity])
      (fun k hk => by simp at hk) hloop with ⟨hd1Len, hd1Get⟩
    rcases bind_eq_ok h with ⟨dense2, hext, h⟩
    cases Result.ok_injective h
    have hd2 : dense2.val = dense1.val ++ im.dense.val := by
      unfold alloc.vec.Vec.extend_from_slice at hext
      split_ifs at hext
      · rcases bind_eq_ok hext with ⟨s', hs', hext⟩
        cases Result.ok_injective hext
        have hval := list_clone_u32_ok_sl hs'
        simp only [alloc.vec.Vec.from_val, hval, alloc.vec.Vec.deref, Slice.from_val]
      · simp at hext
    refine ⟨rfl, rfl, rfl, by rw [hd2, List.length_append, hd1Len], ?_⟩
    funext j
    simp only [sessionIndexMapDenseGet, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hd2]
    by_cases hj : j < im.identity.val
    · simp only [hj, ↓reduceIte]
      rw [List.getElem?_append_left (by omega)]
      exact hd1Get j hj
    · simp only [hj, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hd1Len]

private theorem sessionReplayIndexDense_append_sl
    (l1 l2 : List (Std.Usize × Std.U32)) (f : Nat → Option Std.U32) :
    sessionReplayIndexDense (l1 ++ l2) f = sessionReplayIndexDense l1 (sessionReplayIndexDense l2 f) := by
  unfold sessionReplayIndexDense
  exact List.foldr_append

private theorem sessionReplayIndexSparse_append_sl
    (l1 l2 : List (Kernel.ingest.Index × Option Std.U32)) (f : Kernel.ingest.Index → Option Std.U32) :
    sessionReplayIndexSparse (l1 ++ l2) f =
      sessionReplayIndexSparse l1 (sessionReplayIndexSparse l2 f) := by
  unfold sessionReplayIndexSparse
  exact List.foldr_append

private theorem index_map_insert_sparse_rollback_bounded_sl
    {im im' : Kernel.parse.IndexMap} {idx1 : Kernel.ingest.Index} {value : Std.U32} {bound : Nat}
    (hb : SessionIndexMapRollbackBounded im bound)
    (hs :
      (do
        let o ← core.option.Option.as_ref im.undo
        let undo_key ←
          core.option.Option.map
            Kernel.parse.IndexMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0IndexUndoIndex
            o idx1
        let (old, hm) ←
          std.collections.hash.map.HashMap.insert Kernel.ingest.Index.Insts.CoreCmpEq
            Kernel.ingest.Index.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher im.sparse idx1 value
        match undo_key with
        | none => Result.ok { im with sparse := hm }
        | some key =>
          let (o1, as_mut_back) ← core.option.Option.as_mut im.undo
          let (iu, unwrap_back) ← core.option.Option.unwrapMut0T0 o1
          let v ← alloc.vec.Vec.push iu.sparse (key, old)
          let o2 := unwrap_back { iu with sparse := v }
          let o3 := as_mut_back o2
          Result.ok { im with sparse := hm, undo := o3 }) = .ok im') :
    SessionIndexMapRollbackBounded im' bound := by
  have hcloneIdx : ∀ x : Kernel.ingest.Index,
      Kernel.ingest.Index.Insts.CoreCloneClone.clone x = .ok x := by
    intro x
    cases x with
    | Small a => simp [Kernel.ingest.Index.Insts.CoreCloneClone.clone, lift]
    | Big b =>
      simp [Kernel.ingest.Index.Insts.CoreCloneClone.clone,
        num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone]
  rcases bind_eq_ok hs with ⟨o, ho, hs⟩
  simp only [core.option.Option.as_ref] at ho
  cases Result.ok_injective ho
  rcases bind_eq_ok hs with ⟨uk, huk, hs⟩
  rcases bind_eq_ok hs with ⟨⟨old, hm⟩, hins, hs⟩
  rcases hashmap_insert_lookup_sl lawfulEq_ingestIndex_sl hins with ⟨hold, hhmLook⟩
  dsimp only at hs
  cases hu : im.undo with
  | none =>
    simp only [hu, core.option.Option.map] at huk
    cases Result.ok_injective huk
    cases Result.ok_injective hs
    intro undo hundo; simp [hu] at hundo
  | some undo0 =>
    simp only [hu, core.option.Option.map,
      Kernel.parse.IndexMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0IndexUndoIndex.call_once] at huk
    rcases bind_eq_ok huk with ⟨k1, hk1, huk⟩
    rw [hcloneIdx] at hk1
    cases Result.ok_injective hk1
    cases Result.ok_injective huk
    dsimp only at hs
    rcases bind_eq_ok hs with ⟨⟨o1, asmb⟩, hasm, hs⟩
    simp only [core.option.Option.as_mut, hu] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
    rcases bind_eq_ok hs with ⟨⟨iu, unwb⟩, hunw, hs⟩
    simp only [core.option.Option.unwrapMut0T0] at hunw
    rcases Prod.mk.inj (Result.ok_injective hunw) with ⟨rfl, rfl⟩
    rcases bind_eq_ok hs with ⟨vs, hpush, hs⟩
    cases Result.ok_injective hs
    have hvs : vs.val = undo0.sparse.val ++ [(idx1, old)] := by
      simp only [alloc.vec.Vec.push] at hpush
      split at hpush
      · cases Result.ok_injective hpush
        simp [alloc.vec.Vec.from_val, List.concat_eq_append]
      · simp at hpush
    rcases hb undo0 hu with ⟨hrLe, hsLe, hminLe, hdLe, hgeId, hrepD, hrepS⟩
    intro undo hundo
    cases Option.some.inj hundo
    simp only [Option.getD_some]
    refine ⟨hrLe, by rw [hvs, List.length_append]; omega, hminLe, hdLe, hgeId, hrepD,
      fun k val hlook => ?_⟩
    rw [hvs, List.drop_append_of_le_length hsLe, sessionReplayIndexSparse_append_sl] at hlook
    have hcancel : sessionReplayIndexSparse [(idx1, old)] hm.contents.lookup =
        im.sparse.contents.lookup := by
      unfold sessionReplayIndexSparse
      simp only [List.foldr_cons, List.foldr_nil, hhmLook, hold]
      funext x
      let _ := Classical.decEq Kernel.ingest.Index
      by_cases hx : x = idx1
      · subst hx; simp
      · simp [hx]
    rw [hcancel] at hlook
    exact hrepS k val hlook

private theorem index_map_push_fresh_rollback_bounded_sl (w64 : System.Platform.numBits = 64)
    {im1 im2 : Kernel.parse.IndexMap} {value : Std.U32} {bound : Nat}
    (hb1 : SessionIndexMapRollbackBounded im1 bound)
    (hpf : Kernel.parse.IndexMap.push_fresh im1 value = .ok im2) :
    SessionIndexMapRollbackBounded im2 bound := by
  have hpushVec : ∀ (v2 : alloc.vec.Vec Std.U32),
      alloc.vec.Vec.push im1.dense value = .ok v2 →
      SessionIndexMapRollbackBounded { im1 with dense := v2 } bound := by
    intro v2 hpush
    have hv2 : v2.val = im1.dense.val ++ [value] := by
      simp only [alloc.vec.Vec.push] at hpush
      split at hpush
      · cases Result.ok_injective hpush
        simp [alloc.vec.Vec.from_val, List.concat_eq_append]
      · simp at hpush
    intro undo hundo
    rcases hb1 undo hundo with ⟨hrLe, hsLe, hminLe, hdLe, hgeId, hrepD, hrepS⟩
    refine ⟨hrLe, hsLe, hminLe, by dsimp only; rw [hv2, List.length_append, List.length_singleton]; omega, hgeId,
      fun j hj hju x hx => ?_, hrepS⟩
    dsimp only at hj hju hx
    have hnotlt : ¬ (j < im1.identity.val) := by omega
    have heqJ : sessionIndexMapDenseGet im1.identity.val v2.val j =
        sessionIndexMapDenseGet im1.identity.val im1.dense.val j := by
      simp only [sessionIndexMapDenseGet, hnotlt, ↓reduceIte, hv2]
      rw [List.getElem?_append_left (by omega)]
    have hrepEq : ∀ (rs : List (Std.Usize × Std.U32)) (f1 f2 : Nat → Option Std.U32),
        f1 j = f2 j → sessionReplayIndexDense rs f1 j = sessionReplayIndexDense rs f2 j := by
      intro rs f1 f2 hf
      induction rs with
      | nil => exact hf
      | cons p ps ih =>
        unfold sessionReplayIndexDense at ih ⊢
        simp only [List.foldr_cons]
        by_cases hjp : j = p.1.val
        · subst hjp; simp
        · rw [Function.update_of_ne hjp, Function.update_of_ne hjp]; exact ih
    rw [hrepEq _ _ _ heqJ] at hx
    exact hrepD j hj hju x hx
  unfold Kernel.parse.IndexMap.push_fresh at hpf
  rcases bind_eq_ok hpf with ⟨isEmp, hisEmp, hpf⟩
  simp only [alloc.vec.Vec.is_empty] at hisEmp
  have hisEmpEq : isEmp = im1.dense.val.isEmpty := (Result.ok_injective hisEmp).symm
  rw [hisEmpEq] at hpf
  by_cases hemp : im1.dense.val.isEmpty = true
  · have hnil : im1.dense.val = [] := List.isEmpty_iff.mp hemp
    simp only [hemp, ↓reduceIte] at hpf
    rcases bind_eq_ok hpf with ⟨ic, hic, hpf⟩
    simp only [lift] at hic
    cases Result.ok_injective hic
    by_cases heq : UScalar.cast .Usize value = im1.identity
    · simp only [heq, ↓reduceIte] at hpf
      rcases bind_eq_ok hpf with ⟨i1, hi1, hpf⟩
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      cases Result.ok_injective hpf
      have hidLt : im1.identity.val < 2 ^ 32 := by
        have hval := value.hBounds
        simp only [UScalarTy.U32_numBits_eq] at hval
        have hcast : (UScalar.cast .Usize value).val = value.val := by
          rw [UScalar.cast_val_eq]
          simp only [UScalarTy.numBits, w64]
          exact Nat.mod_eq_of_lt (by omega)
        rw [← heq, hcast]; exact hval
      have hi1Val : (Std.Usize.wrapping_add im1.identity 1#usize).val =
          im1.identity.val + 1 :=
        usize_wrapping_add_val_sl w64 im1.identity 1#usize
          (by change im1.identity.val + 1 < 2 ^ 64; omega)
      intro undo hundo
      rcases hb1 undo hundo with ⟨hrLe, hsLe, hminLe, hdLe, hgeId, hrepD, hrepS⟩
      rw [hnil, List.length_nil, Nat.add_zero] at hdLe
      refine ⟨hrLe, hsLe, by dsimp only; rw [hi1Val]; omega,
        by dsimp only; rw [hi1Val, hnil, List.length_nil]; omega,
        fun p hp => by dsimp only; rw [hi1Val]; rcases hgeId p hp with ⟨h1, h2⟩; exfalso; omega,
        fun j hj hju => by dsimp only at hj; rw [hi1Val] at hj; exfalso; omega, hrepS⟩
    · simp only [heq, ↓reduceIte] at hpf
      rcases bind_eq_ok hpf with ⟨v2, hpush, hpf⟩
      cases Result.ok_injective hpf
      exact hpushVec v2 hpush
  · have hne : im1.dense.val.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpf
    rcases bind_eq_ok hpf with ⟨v2, hpush, hpf⟩
    cases Result.ok_injective hpf
    exact hpushVec v2 hpush

/-- `parse.IndexMap.insert` preserves `SessionIndexMapRollbackBounded` under the nonwrap length
bound `im.identity.val + im.dense.val.length < 2 ^ 64`, regardless of the inserted handle value. -/
theorem parse_index_map_insert_rollback_bounded (w64 : System.Platform.numBits = 64)
    {im im' : Kernel.parse.IndexMap} {index : Kernel.ingest.Index} {value : Std.U32}
    {bound : Nat}
    (hb : SessionIndexMapRollbackBounded im bound)
    (hnonwrap : im.identity.val + im.dense.val.length < 2 ^ 64)
    (h : Kernel.parse.IndexMap.insert im index value = .ok im') :
    SessionIndexMapRollbackBounded im' bound := by
  unfold Kernel.parse.IndexMap.insert at h
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inl idx1 => exact index_map_insert_sparse_rollback_bounded_sl hb h
  | inr im0 =>
    cases Result.ok_injective h
    cases index with
    | Big _ => cases Result.ok_injective hs
    | Small n =>
      rcases bind_eq_ok hs with ⟨r, _, hs⟩
      cases r with
      | Err _ => cases Result.ok_injective hs
      | Ok n1 =>
        rcases bind_eq_ok hs with ⟨len, hlen, hs⟩
        unfold Kernel.parse.IndexMap.len at hlen
        cases Result.ok_injective hlen
        have hlenVal : (Std.Usize.wrapping_add im.identity (alloc.vec.Vec.len im.dense)).val =
            im.identity.val + im.dense.val.length := by
          have hdl : (alloc.vec.Vec.len im.dense).val = im.dense.val.length :=
            vec_len_val_sl im.dense
          rw [usize_wrapping_add_val_sl w64 im.identity (alloc.vec.Vec.len im.dense)
            (by rw [hdl]; exact hnonwrap), hdl]
        by_cases hlt : n1 < Std.Usize.wrapping_add im.identity (alloc.vec.Vec.len im.dense)
        · simp only [hlt, ↓reduceIte] at hs
          have hn1Lt : n1.val < im.identity.val + im.dense.val.length := by
            rw [UScalar.lt_equiv, hlenVal] at hlt; exact hlt
          rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
          cases s1 with
          | inr imRet =>
            cases Sum.inr.inj (Result.ok_injective hs)
            split at hs1
            · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
              split at hs1
              · cases Sum.inr.inj (Result.ok_injective hs1); exact hb
              · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩; cases Result.ok_injective hs1
            · cases Result.ok_injective hs1
          | inl self1 =>
            have hself1Spec :
                self1.identity.val ≤ n1.val ∧
                self1.identity.val ≤ im.identity.val ∧
                self1.sparse = im.sparse ∧ self1.undo = im.undo ∧
                self1.identity.val + self1.dense.val.length = im.identity.val + im.dense.val.length ∧
                sessionIndexMapDenseGet self1.identity.val self1.dense.val =
                  sessionIndexMapDenseGet im.identity.val im.dense.val := by
              by_cases hni : n1 < im.identity
              · simp only [hni, ↓reduceIte] at hs1
                rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
                split at hs1
                · cases Result.ok_injective hs1
                · rcases bind_eq_ok hs1 with ⟨m1, hmat, hs1⟩
                  cases Sum.inl.inj (Result.ok_injective hs1)
                  rcases materialize_identity_spec_sl w64 hmat with ⟨hid0, hsp, hun, hdl, hget⟩
                  exact ⟨by simp [hid0], by simp [hid0], hsp, hun, by simp [hid0, hdl],
                    by simpa [hid0] using hget⟩
              · simp only [hni, ↓reduceIte] at hs1
                cases Sum.inl.inj (Result.ok_injective hs1)
                have hge : im.identity.val ≤ n1.val := by rw [UScalar.lt_equiv] at hni; omega
                exact ⟨hge, le_rfl, rfl, rfl, rfl, rfl⟩
            rcases hself1Spec with ⟨hn1Ge, hidLe, hspEq, hunEq, htotLen, hdenseFn⟩
            rcases bind_eq_ok hs with ⟨off, hoff, hs⟩
            simp only [lift] at hoff
            cases Result.ok_injective hoff
            have hoffVal : (Std.Usize.wrapping_sub n1 self1.identity).val =
                n1.val - self1.identity.val :=
              usize_wrapping_sub_val_sl w64 n1 self1.identity hn1Ge
            cases hu : self1.undo with
            | none =>
              simp only [hu] at hs
              rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              intro undo hundo; simp at hundo
            | some undo0 =>
              simp only [hu] at hs
              have huIm : im.undo = some undo0 := by rw [← hunEq, hu]
              rcases hb undo0 huIm with ⟨hrLe, hsLe, hminLe, hdLe, hgeId, hrepD, hrepS⟩
              have hdenseAtN1 : ∀ x,
                  sessionIndexMapDenseGet self1.identity.val self1.dense.val n1.val = some x →
                  self1.dense.val[n1.val - self1.identity.val]? = some x := by
                intro x hx
                simpa [sessionIndexMapDenseGet, show ¬ (n1.val < self1.identity.val) by omega] using hx
              by_cases hnu : n1 < undo0.dense
              · simp only [hnu, ↓reduceIte] at hs
                rcases bind_eq_ok hs with ⟨ov, holdV, hs⟩
                have hgetO := vec_index_ok_sl holdV
                rcases bind_eq_ok hs with ⟨vr, hpush, hs⟩
                have hvr : vr.val = undo0.replacements.val ++ [(n1, ov)] := by
                  simp only [alloc.vec.Vec.push] at hpush
                  split at hpush
                  · cases Result.ok_injective hpush
                    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
                  · simp at hpush
                rcases bind_eq_ok hs with ⟨⟨_, idxBack⟩, hidxm, hs⟩
                rcases vec_index_mut_ok_sl hidxm with ⟨_, hidxBack⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                intro undo hundo
                cases Option.some.inj hundo
                dsimp only
                have hltDense : n1.val - self1.identity.val < self1.dense.val.length := by
                  rw [hoffVal] at hgetO; exact (List.getElem?_eq_some_iff.mp hgetO).1
                refine ⟨by rw [hvr, List.length_append, List.length_singleton]; omega, hsLe,
                  by omega, by rw [hidxBack, List.length_set]; omega, fun p hp => ?_,
                  fun j hj hju x hx => ?_, ?_⟩
                · rw [hvr, List.drop_append_of_le_length hrLe] at hp
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · exact ⟨Nat.le_trans hidLe (hgeId p hp1).1, (hgeId p hp1).2⟩
                  · simp only [List.mem_singleton] at hp2; subst hp2
                    have hn1LtU : n1.val < undo0.dense.val := by rwa [UScalar.lt_equiv] at hnu
                    exact ⟨hn1Ge, hn1LtU⟩
                · rw [hvr, List.drop_append_of_le_length hrLe, sessionReplayIndexDense_append_sl,
                    hidxBack] at hx
                  have hcancel : sessionReplayIndexDense [(n1, ov)]
                      (sessionIndexMapDenseGet self1.identity.val
                        (self1.dense.val.set (Std.Usize.wrapping_sub n1 self1.identity).val value)) =
                      sessionIndexMapDenseGet im.identity.val im.dense.val := by
                    rw [← hdenseFn]
                    funext q
                    unfold sessionReplayIndexDense
                    simp only [List.foldr_cons, List.foldr_nil, sessionIndexMapDenseGet]
                    by_cases hq : q = n1.val
                    · subst hq
                      have hnotlt : ¬ (n1.val < self1.identity.val) := by omega
                      simp only [Function.update_self, hnotlt, ↓reduceIte]
                      rw [hoffVal] at hgetO
                      exact hgetO.symm
                    · simp only [Function.update_of_ne hq]
                      by_cases hqlt : q < self1.identity.val
                      · simp [sessionIndexMapDenseGet, hqlt]
                      · simp only [sessionIndexMapDenseGet, hqlt, ↓reduceIte]
                        rw [hoffVal, List.getElem?_set_ne (show n1.val - self1.identity.val ≠ q - self1.identity.val by omega)]
                  rw [hcancel] at hx
                  by_cases hji : im.identity.val ≤ j
                  · exact hrepD j hji hju x hx
                  · have hjlt : j < im.identity.val := by omega
                    have hfix : sessionReplayIndexDense
                        (undo0.replacements.val.drop ((undo0.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)).2.1.val)
                        (sessionIndexMapDenseGet im.identity.val im.dense.val) j =
                        sessionIndexMapDenseGet im.identity.val im.dense.val j := by
                      have go : ∀ (rs : List (Std.Usize × Std.U32)) (f : Nat → Option Std.U32),
                          (∀ p ∈ rs, im.identity.val ≤ p.1.val) →
                          sessionReplayIndexDense rs f j = f j := by
                        intro rs f hrs
                        induction rs with
                        | nil => rfl
                        | cons p ps ih =>
                          unfold sessionReplayIndexDense at ih ⊢
                          simp only [List.foldr_cons]
                          have hpne : j ≠ p.1.val := by
                            have := hrs p (by simp); omega
                          rw [Function.update_of_ne hpne]
                          exact ih (fun q hq => hrs q (List.mem_cons_of_mem _ hq))
                      exact go _ _ (fun p hp => (hgeId p hp).1)
                    rw [hfix] at hx
                    simp only [sessionIndexMapDenseGet, hjlt, ↓reduceIte, Option.some.injEq] at hx
                    subst hx
                    have hmod : (sessionU32OfNat j).val ≤ j := by
                      simp only [sessionU32OfNat, UScalar.val]
                      exact Nat.mod_le _ _
                    omega
                · rw [hspEq]; exact hrepS
              · simp only [hnu, ↓reduceIte] at hs
                have hn1GeU : undo0.dense.val ≤ n1.val := by rw [UScalar.lt_equiv] at hnu; omega
                rcases bind_eq_ok hs with ⟨⟨_, idxBack⟩, hidxm, hs⟩
                rcases vec_index_mut_ok_sl hidxm with ⟨_, hidxBack⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                intro undo hundo
                cases Option.some.inj hundo
                dsimp only
                refine ⟨hrLe, hsLe, by omega, by rw [hidxBack, List.length_set]; omega,
                  fun p hp => ⟨Nat.le_trans hidLe (hgeId p hp).1, (hgeId p hp).2⟩, fun j hj hju x hx => ?_, ?_⟩
                · have hsetEq : ∀ q, q < undo0.dense.val →
                      sessionIndexMapDenseGet self1.identity.val
                        (self1.dense.val.set (Std.Usize.wrapping_sub n1 self1.identity).val value) q =
                      sessionIndexMapDenseGet im.identity.val im.dense.val q := by
                    intro q hq
                    rw [← hdenseFn]
                    simp only [sessionIndexMapDenseGet]
                    by_cases hqlt : q < self1.identity.val
                    · simp [hqlt]
                    · simp only [hqlt, ↓reduceIte]
                      rw [hoffVal, List.getElem?_set_ne (show n1.val - self1.identity.val ≠ q - self1.identity.val by omega)]
                  have hrepEq : ∀ (rs : List (Std.Usize × Std.U32)) (f1 f2 : Nat → Option Std.U32),
                      f1 j = f2 j → sessionReplayIndexDense rs f1 j = sessionReplayIndexDense rs f2 j := by
                    intro rs f1 f2 hf
                    induction rs with
                    | nil => exact hf
                    | cons p ps ih =>
                      unfold sessionReplayIndexDense at ih ⊢
                      simp only [List.foldr_cons]
                      by_cases hjp : j = p.1.val
                      · subst hjp; simp
                      · rw [Function.update_of_ne hjp, Function.update_of_ne hjp]; exact ih
                  rw [hidxBack, hrepEq _ _ _ (hsetEq j hju)] at hx
                  by_cases hji : im.identity.val ≤ j
                  · exact hrepD j hji hju x hx
                  · have hjlt : j < im.identity.val := by omega
                    have hfix : ∀ (rs : List (Std.Usize × Std.U32)) (f : Nat → Option Std.U32),
                        (∀ p ∈ rs, im.identity.val ≤ p.1.val) →
                        sessionReplayIndexDense rs f j = f j := by
                      intro rs f hrs
                      induction rs with
                      | nil => rfl
                      | cons p ps ih =>
                        unfold sessionReplayIndexDense at ih ⊢
                        simp only [List.foldr_cons]
                        have hpne : j ≠ p.1.val := by have := hrs p (by simp); omega
                        rw [Function.update_of_ne hpne]
                        exact ih (fun q hq => hrs q (List.mem_cons_of_mem _ hq))
                    rw [hfix _ _ (fun p hp => (hgeId p hp).1)] at hx
                    simp only [sessionIndexMapDenseGet, hjlt, ↓reduceIte, Option.some.injEq] at hx
                    subst hx
                    have hmod : (sessionU32OfNat j).val ≤ j := by
                      simp only [sessionU32OfNat, UScalar.val]
                      exact Nat.mod_le _ _
                    omega
                · rw [hspEq]; exact hrepS
        · simp only [hlt, ↓reduceIte] at hs
          by_cases heq : n1 = Std.Usize.wrapping_add im.identity (alloc.vec.Vec.len im.dense)
          · simp only [heq, ↓reduceIte] at hs
            split at hs <;> [skip; cases Result.ok_injective hs]
            rcases bind_eq_ok hs with ⟨⟨old, hm⟩, hrm, hs⟩
            rcases hashmap_remove_lookup_sl lawfulEq_ingestIndex_sl hrm with ⟨hold, hhmLook⟩
            cases hu : im.undo with
            | none =>
              simp only [hu] at hs
              rcases bind_eq_ok hs with ⟨self1, hpf, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              exact index_map_push_fresh_rollback_bounded_sl w64
                (im1 := { im with sparse := hm, undo := none })
                (fun undo hundo => by simp at hundo) hpf
            | some undo0 =>
              simp only [hu] at hs
              rcases hb undo0 hu with ⟨hrLe, hsLe, hminLe, hdLe, hgeId, hrepD, hrepS⟩
              cases old with
              | some oldVal =>
                simp only [core.option.Option.is_some] at hs
                rcases bind_eq_ok hs with ⟨vs, hpush, hs⟩
                have hvs : vs.val = undo0.sparse.val ++ [(Kernel.ingest.Index.Small n, some oldVal)] := by
                  simp only [alloc.vec.Vec.push] at hpush
                  split at hpush
                  · cases Result.ok_injective hpush
                    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
                  · simp at hpush
                rcases bind_eq_ok hs with ⟨self1, hpf, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                refine index_map_push_fresh_rollback_bounded_sl w64
                  (im1 := { im with sparse := hm, undo := some { undo0 with sparse := vs } })
                  (fun undo hundo => ?_) hpf
                cases Option.some.inj hundo
                dsimp only
                refine ⟨hrLe, by rw [hvs, List.length_append, List.length_singleton]; omega,
                  hminLe, hdLe, hgeId, hrepD, fun k val hlook => ?_⟩
                rw [hvs, List.drop_append_of_le_length hsLe, sessionReplayIndexSparse_append_sl] at hlook
                have hcancel : sessionReplayIndexSparse [(Kernel.ingest.Index.Small n, some oldVal)]
                    hm.contents.lookup = im.sparse.contents.lookup := by
                  unfold sessionReplayIndexSparse
                  simp only [List.foldr_cons, List.foldr_nil, hhmLook, hold]
                  funext x
                  let _ := Classical.decEq Kernel.ingest.Index
                  by_cases hx : x = Kernel.ingest.Index.Small n
                  · subst hx; simp
                  · simp [hx]
                rw [hcancel] at hlook
                exact hrepS k val hlook
              | none =>
                simp only [core.option.Option.is_some] at hs
                rcases bind_eq_ok hs with ⟨self1, hpf, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                refine index_map_push_fresh_rollback_bounded_sl w64
                  (im1 := { im with sparse := hm, undo := some undo0 })
                  (fun undo hundo => ?_) hpf
                cases Option.some.inj hundo
                have hhmEq : hm.contents.lookup = im.sparse.contents.lookup := by
                  rw [hhmLook]
                  funext x
                  let _ := Classical.decEq Kernel.ingest.Index
                  by_cases hx : x = Kernel.ingest.Index.Small n
                  · subst hx; rw [Function.update_self, ← hold]
                  · exact Function.update_of_ne hx _ _
                exact ⟨hrLe, hsLe, hminLe, hdLe, hgeId, hrepD,
                  fun k val hlook => hrepS k val (by rwa [← hhmEq])⟩
          · simp only [heq, ↓reduceIte] at hs
            cases Result.ok_injective hs

private theorem storage_map_begin_fields_sl {K V : Type _}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K V}
    (h : Kernel.storage.Map.begin H E S m = .ok m') :
    m'.local = m.local ∧ m'.flat = m.flat := by
  unfold Kernel.storage.Map.begin at h
  cases hu : m.undo with
  | none =>
    simp only [hu] at h; cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  | some _ =>
    simp only [hu] at h; rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem storage_map_commit_fields_sl {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K V}
    (h : Kernel.storage.Map.commit H E S m = .ok m') :
    m'.local = m.local ∧ m'.flat = m.flat := by
  unfold Kernel.storage.Map.commit at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h⟩
  change (if core.option.Option.is_none o1 = true then _ else _) = _ at h
  split at h <;> · cases Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem index_map_begin_fields_sl {im im' : Kernel.parse.IndexMap}
    (h : Kernel.parse.IndexMap.begin im = .ok im') :
    im'.identity = im.identity ∧ im'.dense = im.dense ∧ im'.sparse = im.sparse := by
  unfold Kernel.parse.IndexMap.begin at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases hu : im.undo with
  | none =>
    simp only [hu] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    simp only [hu] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

private theorem index_map_commit_fields_sl {im im' : Kernel.parse.IndexMap}
    (h : Kernel.parse.IndexMap.commit im = .ok im') :
    im'.identity = im.identity ∧ im'.dense = im.dense ∧ im'.sparse = im.sparse := by
  unfold Kernel.parse.IndexMap.commit at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h⟩
  cases o1 with
  | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

private theorem module_views_begin_fields_sl
    {mv mv' : Kernel.parse.views.ModuleViews} {mark : Kernel.parse.views.ViewsMark}
    (h : Kernel.parse.views.ModuleViews.begin mv = .ok (mark, mv')) :
    mv'.local = mv.local ∧ mark.current = mv.current := by
  unfold Kernel.parse.views.ModuleViews.begin at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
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

/-- `parse.views.ModuleViews.clear_unexposed_undo` preserves `views.{local, copies, copy_of,
minted}`. -/
theorem module_views_clear_unexposed_undo_eq
    {mv mv' : Kernel.parse.views.ModuleViews}
    (h : Kernel.parse.views.ModuleViews.clear_unexposed_undo mv = .ok mv') :
    mv'.local = mv.local ∧ mv'.copies = mv.copies ∧
    mv'.copy_of = mv.copy_of ∧ mv'.minted = mv.minted := by
  unfold Kernel.parse.views.ModuleViews.clear_unexposed_undo at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem module_views_commit_values_bounded_sl
    {mv mv' : Kernel.parse.views.ModuleViews} {mark : Kernel.parse.views.ViewsMark} {bound : Nat}
    (hb : SessionMapValuesBounded mv.local bound)
    (h : Kernel.parse.views.ModuleViews.commit mv mark = .ok mv') :
    SessionMapValuesBounded mv'.local bound := by
  unfold Kernel.parse.views.ModuleViews.commit at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  dsimp only at h
  split at h
  · split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      exact parse_views_clear_view_session_wf bound h
    · cases Result.ok_injective h; exact hb
  · cases Result.ok_injective h; exact hb

/-- Normal-return preservation across `env.Environment.begin_transaction`: preserves
`SessionArenaWF`, `SessionArenaFlatOK`, `sessionArenaLen`, `SessionMapValuesBounded name_intern`,
and `written`; on `Ok n`, records `n.val = sessionArenaLen e'.names`, `e'.compact_name_intern = none`,
and `SessionMapRollbackBounded e'.name_intern n.val`. -/
theorem env_begin_transaction_session_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {r : core.result.Result Std.Usize (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hn : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hk : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (hni : SessionMapValuesBounded e.name_intern (sessionArenaLen e.names))
    (h : Kernel.env.Environment.begin_transaction e = .ok (r, e')) :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
    e'.compact_name_intern = none ∧ e'.written = e.written ∧
    (∀ n, r = .Ok n →
      n.val = sessionArenaLen e'.names ∧
      SessionMapRollbackBounded e'.name_intern n.val) := by
  unfold Kernel.env.Environment.begin_transaction at h
  rcases bind_eq_ok h with ⟨_, hmb, h⟩
  have hcni : e.compact_name_intern = none := by
    cases hc : e.compact_name_intern with
    | none => rfl
    | some _ => simp [hc, core.option.Option.is_none, massert] at hmb
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hn, hk, hfn, hfk, rfl, rfl, hni, hcni, rfl, fun _ hok => by cases hok⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨hn, hk, hfn, hfk, rfl, rfl, hni, hcni, rfl, fun _ hok => by cases hok⟩
    · rcases bind_eq_ok h with ⟨⟨b3, a⟩, hfr1, h1⟩
      rcases bind_eq_ok h1 with ⟨_, hmb3, h2⟩
      cases b3 with
      | false => simp [massert] at hmb3
      | true =>
        rcases bind_eq_ok h2 with ⟨⟨b4, a1⟩, hfr2, h3⟩
        rcases bind_eq_ok h3 with ⟨_, hmb4, h4⟩
        cases b4 with
        | false => simp [massert] at hmb4
        | true =>
          rcases bind_eq_ok h4 with ⟨⟨_, _⟩, _, h4⟩
          rcases bind_eq_ok h4 with ⟨_, _, h4⟩
          rcases bind_eq_ok h4 with ⟨⟨_, _⟩, _, h4⟩
          rcases bind_eq_ok h4 with ⟨_, _, h4⟩
          rcases bind_eq_ok h4 with ⟨m4, hm4, h4⟩
          rcases bind_eq_ok h4 with ⟨ilen, hilen, h4⟩
          rcases Prod.mk.inj (Result.ok_injective h4) with ⟨rfl, rfl⟩
          rcases session_arena_freeze_wf w64 hn hfn hfr1 with ⟨hna, hfna, hlena⟩
          rcases session_arena_freeze_wf w64 hk hfk hfr2 with ⟨hka1, hfka1, hlena1⟩
          rcases storage_map_begin_fields_sl hm4 with ⟨hlm4, hfm4⟩
          have hni' : SessionMapValuesBounded m4 (sessionArenaLen a) := by
            refine ⟨?_, hfm4.trans hni.2⟩
            rw [hlm4, hlena]; exact hni.1
          have hilenVal : ilen.val = sessionArenaLen a := by
            unfold Kernel.verified_arena.Arena.len at hilen
            rcases bind_eq_ok hilen with ⟨_, hd, hilen⟩
            simp only [lift, alloc.sync.Arc.deref] at hd
            cases Result.ok_injective hd
            rcases bind_eq_ok hilen with ⟨_, hl, hilen⟩
            simp only [Kernel.storage.Base.impl.len] at hl
            cases Result.ok_injective hl
            cases Result.ok_injective hilen
            exact usize_wrapping_add_val_sl w64 a.base.len (alloc.vec.Vec.len a.tail) hna.1
          refine ⟨hna, hka1, hfna, hfka1, hlena, hlena1, hni', hcni, rfl, fun n hok => ?_⟩
          cases core.result.Result.Ok.inj hok
          refine ⟨hilenVal, storage_map_begin_rollback_bounded ?_ hm4⟩
          rw [hilenVal, hlena]; exact hni

/-- Normal-return preservation across `env.Environment.commit_transaction`. -/
theorem env_commit_transaction_session_wf
    {e e' : Kernel.env.Environment}
    (h : Kernel.env.Environment.commit_transaction e = .ok e') :
    e'.names = e.names ∧ e'.name_keys = e.name_keys ∧
    e'.name_intern.local = e.name_intern.local ∧ e'.name_intern.flat = e.name_intern.flat ∧
    e'.compact_name_intern = e.compact_name_intern ∧ e'.written = e.written := by
  unfold Kernel.env.Environment.commit_transaction at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m4, hm4, h⟩
  cases Result.ok_injective h
  rcases storage_map_commit_fields_sl hm4 with ⟨hl, hf⟩
  exact ⟨rfl, rfl, hl, hf, rfl, rfl⟩

/-- Normal-return preservation across `parse.transaction.Input.checkpoint_after_flush`: preserves
`SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and `env.written`; on `Ok cp`, also establishes
`cp.names.val = sessionArenaLen self'.env.names`, `0 < cp.names.val`,
`self'.env.compact_name_intern = none`, `cp.views.current = self.views.current`,
`SessionMapRollbackBounded self'.env.name_intern cp.names.val`, and
`SessionIndexMapRollbackBounded self'.names cp.names.val`. -/
theorem parse_transaction_checkpoint_after_flush_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (∀ cp, r = .Ok cp →
      cp.names.val = sessionArenaLen self'.env.names ∧
      0 < cp.names.val ∧
      self'.env.compact_name_intern = none ∧
      cp.views.current = self.views.current ∧
      SessionMapRollbackBounded self'.env.name_intern cp.names.val ∧
      SessionIndexMapRollbackBounded self'.names cp.names.val) := by
  unfold Kernel.parse.transaction.Input.checkpoint_after_flush at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl, fun _ hok => by cases hok⟩
  | Ok val =>
    rcases bind_eq_ok h with ⟨t, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, e⟩, hbt, h⟩
    rcases hwf with ⟨hn, hk, hlen, hpos, hcl, him, hvl, hni, hcni⟩
    rcases env_begin_transaction_session_wf w64 hn hk hfn hfk hni hbt with
      ⟨hn', hk', hfn', hfk', hln', hlk', hni', hcni', hw', hokE⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      refine ⟨⟨hn', hk', ?_, ?_, ?_, ?_, ?_, hni', ?_⟩, hfn', hfk', rfl, hw',
        fun _ hok => by cases hok⟩
      · rw [hlk', hln']; exact hlen
      · rw [hln']; exact hpos
      · unfold SessionCliqueBoundsInv at hcl ⊢; dsimp only; rw [hln']; exact hcl
      · rw [hln']; exact him
      · rw [hln']; exact hvl
      · rw [hcni']; trivial
    | Ok val1 =>
      rcases bind_eq_ok h with ⟨im, himB, h⟩
      rcases bind_eq_ok h with ⟨im1, _, h⟩
      rcases bind_eq_ok h with ⟨im2, _, h⟩
      rcases bind_eq_ok h with ⟨⟨vw, mv⟩, hmvB, h⟩
      rcases bind_eq_ok h with ⟨⟨_, otx⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      rcases index_map_begin_fields_sl himB with ⟨himId, himD, himS⟩
      rcases module_views_begin_fields_sl hmvB with ⟨hmvl, hvwc⟩
      rcases hokE val1 rfl with ⟨hval1, hmapRb⟩
      have himBnd : SessionIndexMapValuesBounded im (sessionArenaLen e.names) := by
        unfold SessionIndexMapValuesBounded at him ⊢
        rw [himId, himD, himS, hln']; exact him
      have hwf' : SessionCoreWF
          { self with
            t, env := e, names := im, levels := im1, exprs := im2,
            transaction := otx, views := mv } := by
        refine ⟨hn', hk', ?_, ?_, ?_, himBnd, ?_, hni', ?_⟩
        · rw [hlk', hln']; exact hlen
        · rw [hln']; exact hpos
        · unfold SessionCliqueBoundsInv at hcl ⊢; dsimp only; rw [hln']; exact hcl
        · rw [hmvl, hln']; exact hvl
        · rw [hcni']; trivial
      refine ⟨hwf', hfn', hfk', rfl, hw', fun cp hok => ?_⟩
      cases core.result.Result.Ok.inj hok
      refine ⟨hval1, by rw [hval1, hln']; exact hpos, hcni', hvwc, hmapRb,
        parse_index_map_begin_rollback_bounded w64 ?_ himB⟩
      rw [hval1, hln']; exact him

/-- Normal-return preservation across `parse.transaction.Input.checkpoint`. -/
theorem parse_transaction_checkpoint_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.transaction.Input.checkpoint self = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (∀ cp, r = .Ok cp →
      cp.names.val = sessionArenaLen self'.env.names ∧
      0 < cp.names.val ∧
      self'.env.compact_name_intern = none ∧
      SessionMapRollbackBounded self'.env.name_intern cp.names.val ∧
      SessionIndexMapRollbackBounded self'.names cp.names.val) := by
  unfold Kernel.parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨rf, self1⟩, hfl, h⟩
  rcases parse_input_flush_session_wf w64 hwf hfn hfk hfl with ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
  cases rf with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hwf1, hfn1, hfk1, hcl1, hw1, fun _ hok => by cases hok⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases parse_transaction_checkpoint_after_flush_session_wf w64 hwf1 hfn1 hfk1 h with
      ⟨hwf', hfn', hfk', hcl', hw', hok⟩
    exact ⟨hwf', hfn', hfk', hcl'.trans hcl1, hw'.trans hw1,
      fun cp hc => let ⟨h1, h2, h3, _, h5, h6⟩ := hok cp hc; ⟨h1, h2, h3, h5, h6⟩⟩

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, `clique`, and
`env.written` across `parse.transaction.Input.commit_checkpoint`. -/
theorem parse_transaction_commit_checkpoint_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written := by
  unfold Kernel.parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨cm, _, h⟩
    rcases bind_eq_ok h with ⟨⟨self0, _⟩, hho, h⟩
    have hself0 : self = self0 := by
      split at hho
      · exact (Prod.mk.inj (Result.ok_injective hho)).1
      · exact (Prod.mk.inj (Result.ok_injective hho)).1
    subst hself0
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr p =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hp : p.2 = self := by
        split at hs
        · rcases bind_eq_ok hs with ⟨_, _, hs⟩
          split at hs
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs); rfl
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      rw [hp]; exact ⟨hwf, hfn, hfk, rfl, rfl⟩
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
      rcases parse_input_flush_session_wf w64 hwf hfn hfk hfl with ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hwf1, hfn1, hfk1, hcl1, hw1⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨self2, hself2, h⟩
        have h2 : SessionCoreWF self2 ∧ SessionArenaFlatOK self2.env.names ∧
            SessionArenaFlatOK self2.env.name_keys ∧
            self2.clique = self1.clique ∧ self2.env.written = self1.env.written := by
          split at hself2
          · exact parse_views_restore_partial_definitions_session_wf hwf1 hfn1 hfk1 hself2
          · cases Result.ok_injective hself2
            exact ⟨hwf1, hfn1, hfk1, rfl, rfl⟩
        rcases h2 with ⟨hwf2, hfn2, hfk2, hcl2, hw2⟩
        rcases bind_eq_ok h with ⟨e, he, h⟩
        rcases bind_eq_ok h with ⟨im, himC, h⟩
        rcases bind_eq_ok h with ⟨im1, _, h⟩
        rcases bind_eq_ok h with ⟨im2, _, h⟩
        rcases bind_eq_ok h with ⟨mv, hmvC, h⟩
        rcases env_commit_transaction_session_wf he with ⟨hen, hek, henil, henif, hecni, hew⟩
        rcases index_map_commit_fields_sl himC with ⟨himId, himD, himS⟩
        have hwfMid : SessionCoreWF
            { self2 with env := e, names := im, levels := im1, exprs := im2, views := mv } := by
          rcases hwf2 with ⟨hn, hk, hlen, hpos, hcl, him, hvl, hni, hcni⟩
          refine ⟨hen ▸ hn, hek ▸ hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hek, hen]; exact hlen
          · rw [hen]; exact hpos
          · unfold SessionCliqueBoundsInv at hcl ⊢; dsimp only; rw [hen]; exact hcl
          · unfold SessionIndexMapValuesBounded at him ⊢; rw [himId, himD, himS, hen]; exact him
          · rw [hen]; exact module_views_commit_values_bounded_sl hvl hmvC
          · unfold SessionMapValuesBounded at hni ⊢; rw [henil, henif, hen]; exact hni
          · rw [hecni, hen]; exact hcni
        have hfnMid : SessionArenaFlatOK e.names := hen ▸ hfn2
        have hfkMid : SessionArenaFlatOK e.name_keys := hek ▸ hfk2
        rcases bind_eq_ok h with ⟨self3, hself3, h⟩
        have hf3 : SessionLifecycleFrameEq
            { self2 with env := e, names := im, levels := im1, exprs := im2, views := mv } self3 := by
          split at hself3
          · rcases bind_eq_ok hself3 with ⟨self4, hcd, hself3⟩
            exact sessionLifecycleFrameEq_trans (clear_dependencies_frameEq_sl hcd)
              (refresh_context_frameEq_sl hself3)
          · cases Result.ok_injective hself3
            exact sessionLifecycleFrameEq_refl _
        have hwf3 := sessionCoreWF_of_lifecycleFrameEq hwfMid hf3
        obtain ⟨hfn3, hfk3⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfnMid hfkMid hf3
        have hfEnd : SessionLifecycleFrameEq self3 self' := by
          dsimp only at h
          split at h
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨mv1, hcuu, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (module_views_clear_unexposed_undo_eq hcuu).1⟩
          · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hfn', hfk'⟩ := sessionArenaFlatOK_of_lifecycleFrameEq hfn3 hfk3 hfEnd
        exact ⟨sessionCoreWF_of_lifecycleFrameEq hwf3 hfEnd, hfn', hfk',
          (hfEnd.2.2.2.2.2.1.trans hf3.2.2.2.2.2.1).trans (hcl2.trans hcl1),
          (hfEnd.2.2.2.2.1.trans hf3.2.2.2.2.1).trans (hew.trans (hw2.trans hw1))⟩

/-- Normal-return preservation across `env.Environment.rollback_transaction`: truncates both
`names` and `name_keys` to `names_cut` (when `0 < names_cut.val ≤ sessionArenaLen e.names`),
rolls back `name_intern` under `SessionMapRollbackBounded`, and preserves
`OptionCompactNameInternWF` and `written`. -/
theorem env_rollback_transaction_session_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment} {names_cut : Std.Usize}
    (hn : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hk : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (hlen : sessionArenaLen e.name_keys = sessionArenaLen e.names)
    (hpos : 0 < names_cut.val) (hle : names_cut.val ≤ sessionArenaLen e.names)
    (hni : SessionMapRollbackBounded e.name_intern names_cut.val)
    (hcni : OptionCompactNameInternWF e.compact_name_intern names_cut.val)
    (h : Kernel.env.Environment.rollback_transaction e names_cut = .ok e') :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e'.names = names_cut.val ∧
    sessionArenaLen e'.name_keys = names_cut.val ∧
    0 < sessionArenaLen e'.names ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
    OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names) ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.rollback_transaction at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m4, hm4, h⟩
  rcases bind_eq_ok h with ⟨⟨b2, a⟩, hfr1, h1⟩
  rcases bind_eq_ok h1 with ⟨_, hmb2, h2⟩
  cases b2 with
  | false => simp [massert] at hmb2
  | true =>
    rcases bind_eq_ok h2 with ⟨⟨b3, a1⟩, hfr2, h3⟩
    rcases bind_eq_ok h3 with ⟨_, hmb3, h4⟩
    cases b3 with
    | false => simp [massert] at hmb3
    | true =>
      rcases bind_eq_ok h4 with ⟨⟨b4, a2⟩, htr1, h5⟩
      rcases bind_eq_ok h5 with ⟨_, hmb4, h6⟩
      cases b4 with
      | false => simp [massert] at hmb4
      | true =>
        rcases bind_eq_ok h6 with ⟨⟨b5, a3⟩, htr2, h7⟩
        rcases bind_eq_ok h7 with ⟨_, hmb5, h8⟩
        cases b5 with
        | false => simp [massert] at hmb5
        | true =>
          cases Result.ok_injective h8
          rcases session_arena_freeze_wf w64 hn hfn hfr1 with ⟨hna, hfna, hlena⟩
          rcases session_arena_freeze_wf w64 hk hfk hfr2 with ⟨hka1, hfka1, hlena1⟩
          rcases session_arena_truncate_wf w64 hna hfna htr1 with ⟨hna2, hfna2, hlena2⟩
          rcases session_arena_truncate_wf w64 hka1 hfka1 htr2 with ⟨hka3, hfka3, hlena3⟩
          have hcutN : sessionArenaLen a2 = names_cut.val := by
            rw [hlena2, hlena]; exact Nat.min_eq_left hle
          have hcutK : sessionArenaLen a3 = names_cut.val := by
            rw [hlena3, hlena1, hlen]; exact Nat.min_eq_left hle
          have hni' : SessionMapValuesBounded m4 (sessionArenaLen a2) := by
            rw [hcutN]; exact storage_map_rollback_values_bounded_nameKey hni hm4
          refine ⟨hna2, hka3, hfna2, hfka3, hcutN, hcutK, by rw [hcutN]; exact hpos, hni', ?_, rfl⟩
          rw [hcutN]; exact hcni

/-- Normal-return preservation across `parse.views.ModuleViews.rollback`: resets `views.local` via
`clear_view`, and when `mark.current.isSome` rebuilds `views.local` via `select_all` under
`SessionCopiesValuesBounded` on the rolled-back `copies` map. -/
theorem parse_views_module_views_rollback_session_wf
    {mv mv' : Kernel.parse.views.ModuleViews} {t : Kernel.term.Terms}
    {e : Kernel.env.Environment} {mark : Kernel.parse.views.ViewsMark} {bound : Nat}
    (hcop : mark.current.isSome →
      ∀ copies',
        Kernel.storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 mv.copies = .ok copies' →
        SessionCopiesValuesBounded copies' bound)
    (h : Kernel.parse.views.ModuleViews.rollback mv t e mark = .ok mv') :
    SessionMapValuesBounded mv'.local bound := by
  unfold Kernel.parse.views.ModuleViews.rollback at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m3, hm3, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨self1, hclr, h⟩
  have hloc1 : SessionMapValuesBounded self1.local bound :=
    parse_views_clear_view_session_wf bound hclr
  have hself1Fields : self1.current = mark.current ∧ self1.copies = m3 := by
    unfold Kernel.parse.views.ModuleViews.clear_view at hclr
    rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
    split at hclr
    · rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
      rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
      rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
      rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
      cases Result.ok_injective hclr; exact ⟨rfl, rfl⟩
    · rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
      split at hclr
      · rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
        rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
        rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
        rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
        cases Result.ok_injective hclr; exact ⟨rfl, rfl⟩
      · rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
        rcases bind_eq_ok hclr with ⟨_, _, hclr⟩
        cases Result.ok_injective hclr; exact ⟨rfl, rfl⟩
  by_cases hcur : core.option.Option.is_some self1.current = true
  · simp only [hcur, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨⟨_, self2⟩, hsel, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    have hisSome : mark.current.isSome = true := by
      rw [← hself1Fields.1]
      cases hc : self1.current <;> simp [hc, core.option.Option.is_some] at hcur ⊢
    exact parse_views_select_all_session_wf hloc1
      (by rw [hself1Fields.2]; exact hcop hisSome m3 hm3) hsel
  · have hcurF : core.option.Option.is_some self1.current = false :=
      Bool.eq_false_iff.mpr hcur
    simp only [hcurF, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hloc1

/-- Normal-return preservation of `SessionCoreWF`, `SessionArenaFlatOK`, and `env.written` across
`parse.transaction.Input.rollback`; distinguishes owner mismatch (`Err e → self' = self`, leaving
state and `clique` unchanged) from successful rollback (`Ok () → sessionArenaLen self'.env.names =
cp.names.val ∧ self'.clique = none`). -/
theorem parse_transaction_rollback_session_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hpos : 0 < cp.names.val) (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hni : SessionMapRollbackBounded self.env.name_intern cp.names.val)
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (him : SessionIndexMapRollbackBounded self.names cp.names.val)
    (hcop : cp.views.current.isSome →
      ∀ copies',
        Kernel.storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 self.views.copies = .ok copies' →
        SessionCopiesValuesBounded copies' cp.names.val)
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.env.written = self.env.written ∧
    (∀ e, r = .Err e → self' = self) ∧
    (r = .Ok () → sessionArenaLen self'.env.names = cp.names.val ∧ self'.clique = none) := by
  unfold Kernel.parse.transaction.Input.rollback at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hwf, hfn, hfk, rfl, fun _ _ => rfl, fun hok => by cases hok⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self1, hccs, h⟩
    have hccsEq : self1.env = self.env ∧ self1.names = self.names ∧
        self1.views = self.views := by
      unfold Kernel.parse.transaction.Input.clear_checking_stores at hccs
      rcases bind_eq_ok hccs with ⟨_, _, hccs⟩
      rcases bind_eq_ok hccs with ⟨_, _, hccs⟩
      cases Result.ok_injective hccs; exact ⟨rfl, rfl, rfl⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self2, hff, h⟩
    have hffEq : self2.env = self.env ∧ self2.names = self.names ∧
        self2.views = self.views := by
      unfold Kernel.declaration.identical.Input.forget_fingerprints at hff
      rcases bind_eq_ok hff with ⟨_, _, hff⟩
      cases Result.ok_injective hff; exact hccsEq
    rcases bind_eq_ok h with ⟨e, he, h⟩
    rcases bind_eq_ok h with ⟨im, himR, h⟩
    rcases bind_eq_ok h with ⟨im1, _, h⟩
    rcases bind_eq_ok h with ⟨im2, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨mv, hmvR, h⟩
    rcases bind_eq_ok h with ⟨self3, hrc, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    rw [hffEq.1] at he
    rw [hffEq.2.1] at himR
    rw [hffEq.2.2] at hmvR
    rcases hwf with ⟨hn, hk, hlen, _, _, _, _, _, _⟩
    rcases env_rollback_transaction_session_wf w64 hn hk hfn hfk hlen hpos hle hni hcni he with
      ⟨hn', hk', hfn', hfk', hlenN', hlenK', hpos', hni', hcni', hw'⟩
    have him' : SessionIndexMapValuesBounded im (sessionArenaLen e.names) := by
      rw [hlenN']; exact parse_index_map_rollback_values_bounded w64 him himR
    have hmv' : SessionMapValuesBounded mv.local (sessionArenaLen e.names) := by
      rw [hlenN']; exact parse_views_module_views_rollback_session_wf hcop hmvR
    have hrcF := refresh_context_frameEq_sl hrc
    have hwf' : SessionCoreWF { self3 with transaction := cp.parent, transaction_failed := false, clique := none } := by
      refine ⟨hrcF.1 ▸ hn', hrcF.2.1 ▸ hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrcF.2.1, hrcF.1, hlenK', hlenN']
      · rw [hrcF.1]; exact hpos'
      · unfold SessionCliqueBoundsInv; trivial
      · rw [hrcF.2.2.2.2.2.2.1, hrcF.1]; exact him'
      · rw [hrcF.2.2.2.2.2.2.2, hrcF.1]; exact hmv'
      · rw [hrcF.2.2.1, hrcF.1]; exact hni'
      · rw [hrcF.2.2.2.1, hrcF.1]; exact hcni'
    refine ⟨hwf', hrcF.1 ▸ hfn', hrcF.2.1 ▸ hfk', hrcF.2.2.2.2.1.trans hw',
      (fun _ herr => by cases herr), fun _ => ?_⟩
    exact ⟨by rw [hrcF.1, hlenN'], rfl⟩

/-! ## Section 5: Non-Compact `name_record` Rollback Preservation and Normal-Return Transaction Chain -/

private theorem arena_push_flatOK_len_sl {T : Type} {a a' : Kernel.verified_arena.Arena T} {x : T}
    (hflat : SessionArenaFlatOK a)
    (h : Kernel.verified_arena.Arena.push a x = .ok a') :
    SessionArenaFlatOK a' ∧ sessionArenaLen a' = sessionArenaLen a + 1 := by
  unfold Kernel.verified_arena.Arena.push at h
  rcases bind_eq_ok h with ⟨v, hv, h⟩
  cases Result.ok_injective h
  have hvVal : v.val = a.tail.val ++ [x] := by
    simp only [alloc.vec.Vec.push] at hv
    split at hv
    · cases Result.ok_injective hv
      simp [alloc.vec.Vec.from_val, List.concat_eq_append]
    · simp at hv
  refine ⟨hflat, ?_⟩
  simp only [sessionArenaLen, alloc.sync.Arc.deref, hvVal, List.length_append, List.length_singleton]
  omega

private theorem record_new_name_rollback_meta_sl {e e' : Kernel.env.Environment}
    {n : Std.U32} {key : Kernel.env.NameKey} {display : alloc.sync.Arc Str} {track : Bool} {res : Std.U32}
    (h : Kernel.env.Environment.record_new_name e n key display track = .ok (res, e'))
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys) :
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e.names ≤ sessionArenaLen e'.names ∧
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern := by
  unfold Kernel.env.Environment.record_new_name at h
  rcases bind_eq_ok h with ⟨ak, hak, h⟩
  obtain ⟨hfk', _⟩ := arena_push_flatOK_len_sl hfk hak
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr p =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    split at hs
    · cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      split at hs
      · cases Result.ok_injective hs
      · rcases bind_eq_ok hs with ⟨an, han, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        obtain ⟨hfn', hlen'⟩ := arena_push_flatOK_len_sl hfn han
        exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩
  | inl _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨an, han, h⟩
    obtain ⟨hfn', hlen'⟩ := arena_push_flatOK_len_sl hfn han
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      split at h
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨⟨_, nmb⟩, hnm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        unfold Kernel.env.Environment.name_map_mut at hnm
        rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
        rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
        dsimp only at hnm
        rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨-, rfl⟩
        exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨⟨o, _⟩, _, h⟩
      cases o with
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        split at h
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩
        · rcases bind_eq_ok h with ⟨⟨_, nmb⟩, hnm, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          unfold Kernel.env.Environment.name_map_mut at hnm
          rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
          rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
          dsimp only at hnm
          rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨-, rfl⟩
          exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩
      | some _ =>
        rcases bind_eq_ok h with ⟨⟨b1, map1⟩, _, h⟩
        dsimp only at h
        cases b1 with
        | true =>
          rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩
        | false =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hfn', hfk', by dsimp only; omega, rfl, rfl⟩

private theorem intern_name_in_rollback_bounded_sl {e e' : Kernel.env.Environment}
    {key : Kernel.env.NameKey} {buf buf' : String} {track : Bool} {n : Std.U32} {bound : Nat}
    (h : Kernel.env.Environment.intern_name_in e key buf track = .ok (n, e', buf'))
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (hni : SessionMapRollbackBounded e.name_intern bound)
    (hcni : e.compact_name_intern = none) :
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e.names ≤ sessionArenaLen e'.names ∧
    SessionMapRollbackBounded e'.name_intern bound ∧
    e'.compact_name_intern = none := by
  unfold Kernel.env.Environment.intern_name_in at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨n0, _, h⟩
  rcases bind_eq_ok h with ⟨⟨ent, entBack⟩, hent, h⟩
  dsimp only at h
  cases hu : e.name_intern.undo with
  | none =>
    have hniNone : ∀ m : Kernel.storage.Map Kernel.env.NameKey Std.U32,
        m.flat = none → m.undo = none → SessionMapRollbackBounded m bound :=
      fun m hf hnu => ⟨hf, fun _ h1 => by simp [hnu] at h1⟩
    unfold Kernel.storage.Map.entry at hent
    simp only [hni.1, hu, core.option.Option.is_none] at hent
    unfold Kernel.storage.Map.local_entry at hent
    rcases bind_eq_ok hent with ⟨⟨hmEnt, hmBack⟩, _, hent⟩
    dsimp only at hent
    cases hmEnt with
    | Occupied _ =>
      rcases bind_eq_ok hent with ⟨_, _, hent⟩
      rcases bind_eq_ok hent with ⟨_, _, hent⟩
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, -⟩
      exact ⟨hfn, hfk, le_rfl, hniNone _ hni.1 hu, hcni⟩
    | Vacant ve =>
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨⟨⟨key1, ent1⟩, _⟩, _, h⟩
      dsimp only at h
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr t =>
        dsimp only at h
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, -⟩
        cases key1 with
        | Root =>
          rcases Sum.inr.inj (Result.ok_injective hs) with rfl
          exact ⟨hfn, hfk, le_rfl, hniNone _ hni.1 hu, hcni⟩
        | Str _ _ => rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩; cases Result.ok_injective hs
        | Num _ _ => rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩; cases Result.ok_injective hs
      | inl t =>
        dsimp only at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, e1⟩, hrnn, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, -⟩
        rcases record_new_name_rollback_meta_sl hrnn hfn hfk with
          ⟨hfn', hfk', hlen', hniEq, hcniEq⟩
        exact ⟨hfn', hfk', hlen', hniEq ▸ hniNone _ hni.1 hu, hcniEq.trans hcni⟩
  | some undo0 =>
    unfold Kernel.storage.Map.entry at hent
    simp only [hni.1, hu, core.option.Option.is_none] at hent
    unfold Kernel.storage.Map.overlay_entry at hent
    rcases bind_eq_ok hent with ⟨og, _, hent⟩
    cases og with
    | some val =>
      rcases bind_eq_ok hent with ⟨_, _, hent⟩
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, -⟩
      exact ⟨hfn, hfk, le_rfl, hni, hcni⟩
    | none =>
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨⟨⟨key1, ent1⟩, wkBack⟩, hwk, h⟩
      dsimp only at h
      unfold Kernel.storage.VacantEntry.with_key at hwk
      rcases bind_eq_ok hwk with ⟨_, _, hwk⟩
      rcases Prod.mk.inj (Result.ok_injective hwk) with ⟨hpair, rfl⟩
      rcases Prod.mk.inj hpair with ⟨_, rfl⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr t =>
        dsimp only at h
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, -⟩
        cases key1 with
        | Root =>
          rcases Sum.inr.inj (Result.ok_injective hs) with rfl
          exact ⟨hfn, hfk, le_rfl, hni, hcni⟩
        | Str _ _ => rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩; cases Result.ok_injective hs
        | Num _ _ => rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩; cases Result.ok_injective hs
      | inl t =>
        dsimp only at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨ent2, hent2, h⟩
        unfold Kernel.storage.VacantEntry.insert at hent2
        rcases bind_eq_ok hent2 with ⟨m1, hm1, hent2⟩
        cases Result.ok_injective hent2
        have hni1 : SessionMapRollbackBounded m1 bound :=
          storage_map_insert_rollback_bounded_nameKey hni hm1
        rcases bind_eq_ok h with ⟨⟨_, e1⟩, hrnn, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, -⟩
        rcases record_new_name_rollback_meta_sl hrnn hfn hfk with
          ⟨hfn', hfk', hlen', hniEq, hcniEq⟩
        exact ⟨hfn', hfk', hlen', hniEq ▸ hni1, hcniEq.trans hcni⟩

/-- Normal-return preservation of rollback-boundedness across `parse.Input.name_record` when
`compact_name_intern = none` (as inside an active transaction) and `self.names` satisfies the
nonwrap length bound. -/
theorem parse_input_name_record_rollback_bounded (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {id pre : Kernel.ingest.Index} {part : Kernel.ingest.NamePart}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)} {bound : Nat}
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hni : SessionMapRollbackBounded self.env.name_intern bound)
    (hcni : self.env.compact_name_intern = none)
    (him : SessionIndexMapRollbackBounded self.names bound)
    (hnonwrap : self.names.identity.val + self.names.dense.val.length < 2 ^ 64)
    (h : Kernel.parse.Input.name_record self id pre part = .ok (r, self')) :
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    SessionMapRollbackBounded self'.env.name_intern bound ∧
    self'.env.compact_name_intern = none ∧
    SessionIndexMapRollbackBounded self'.names bound ∧
    self'.views.copies = self.views.copies := by
  unfold Kernel.parse.Input.name_record at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hfn, hfk, le_rfl, hni, hcni, him, rfl⟩
  · rcases bind_eq_ok h with ⟨rn, _, h⟩
    cases rn with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hfn, hfk, le_rfl, hni, hcni, him, rfl⟩
    | Ok val =>
      cases part with
      | Str part1 =>
        rcases bind_eq_ok h with ⟨self1, hread, h⟩
        have hreadEq : self1.env = self.env ∧ self1.names = self.names ∧
            self1.views.copies = self.views.copies := by
          unfold Kernel.parse.views.Input.read_name_part at hread
          rcases bind_eq_ok hread with ⟨_, _, hread⟩
          rcases bind_eq_ok hread with ⟨_, _, hread⟩
          split at hread
          · rcases bind_eq_ok hread with ⟨_, _, hread⟩
            split at hread
            · cases Result.ok_injective hread; exact ⟨rfl, rfl, rfl⟩
            · cases Result.ok_injective hread; exact ⟨rfl, rfl, rfl⟩
          · cases Result.ok_injective hread; exact ⟨rfl, rfl, rfl⟩
        rcases bind_eq_ok h with ⟨⟨n, e⟩, hstr, h⟩
        rcases bind_eq_ok h with ⟨im, himI, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rw [hreadEq.1] at hstr
        rw [hreadEq.2.1] at himI
        unfold Kernel.env.Environment.str_name at hstr
        rcases bind_eq_ok hstr with ⟨_, _, hstr⟩
        rcases bind_eq_ok hstr with ⟨⟨_, e1, _⟩, hsin, hstr⟩
        rcases Prod.mk.inj (Result.ok_injective hstr) with ⟨-, rfl⟩
        unfold Kernel.env.Environment.str_name_in at hsin
        rcases bind_eq_ok hsin with ⟨⟨_, _⟩, hasm, hsin⟩
        simp only [core.option.Option.as_mut, hcni] at hasm
        rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
        simp only at hsin
        rcases bind_eq_ok hsin with ⟨_, _, hsin⟩
        rcases intern_name_in_rollback_bounded_sl hsin hfn hfk hni rfl with
          ⟨hfn', hfk', hlen', hni', hcni'⟩
        exact ⟨hfn', hfk', hlen', hni', hcni',
          parse_index_map_insert_rollback_bounded w64 him hnonwrap himI, hreadEq.2.2⟩
      | Num num1 =>
        rcases bind_eq_ok h with ⟨⟨n, e⟩, hnum, h⟩
        rcases bind_eq_ok h with ⟨im, himI, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        unfold Kernel.env.Environment.num_name at hnum
        rcases bind_eq_ok hnum with ⟨_, _, hnum⟩
        rcases bind_eq_ok hnum with ⟨⟨_, e1, _⟩, hnin, hnum⟩
        rcases Prod.mk.inj (Result.ok_injective hnum) with ⟨-, rfl⟩
        unfold Kernel.env.Environment.num_name_in at hnin
        rcases bind_eq_ok hnin with ⟨⟨_, _⟩, hasm, hnin⟩
        simp only [core.option.Option.as_mut, hcni] at hasm
        rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
        simp only at hnin
        rcases intern_name_in_rollback_bounded_sl hnin hfn hfk hni rfl with
          ⟨hfn', hfk', hlen', hni', hcni'⟩
        exact ⟨hfn', hfk', hlen', hni', hcni',
          parse_index_map_insert_rollback_bounded w64 him hnonwrap himI, rfl⟩

private theorem parse_input_new_meta_sl (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input}
    (hnew : Kernel.parse.Input.new threads = .ok s0) :
    s0.views.current = none ∧ s0.names.identity.val + s0.names.dense.val.length < 2 ^ 64 := by
  unfold Kernel.parse.Input.new at hnew
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨im, him, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  rcases bind_eq_ok hnew with ⟨mv, hmv, hnew⟩
  rcases bind_eq_ok hnew with ⟨_, _, hnew⟩
  cases Result.ok_injective hnew
  have hmvCur : mv.current = none := by
    unfold Kernel.parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨o, ho, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    rcases bind_eq_ok hmv with ⟨_, _, hmv⟩
    cases Result.ok_injective hmv
    unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
    exact (Result.ok_injective ho).symm
  have himLen : im.identity.val + im.dense.val.length < 2 ^ 64 := by
    unfold Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at him
    rcases bind_eq_ok him with ⟨im0, him0, him⟩
    rcases bind_eq_ok him with ⟨iter0, hiter0, him⟩
    unfold Kernel.parse.IndexMap.Insts.CoreDefaultDefault.default at him0
    rcases bind_eq_ok him0 with ⟨v0, hv0, him0⟩
    rcases bind_eq_ok him0 with ⟨hm0, _, him0⟩
    rcases bind_eq_ok him0 with ⟨o0, ho0, him0⟩
    cases Result.ok_injective him0
    have hv0' : v0.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv0
      cases Result.ok_injective hv0; rfl
    have hiter0' : iter0 = ⟨[(Kernel.ingest.Index.Small 0#u64, 0#u32)]⟩ := by
      unfold Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
        Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at hiter0
      exact (Result.ok_injective hiter0).symm
    subst hiter0'
    rw [Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at him
    simp only [Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
      Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok] at him
    rcases bind_eq_ok him with ⟨im1, hins1, him⟩
    rw [Kernel.parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at him
    simp only [StdModel.arrayNext, Std.bind_ok] at him
    cases Result.ok_injective him
    have hdef0 : (core.default.DefaultUsize.default : Std.Usize).val = 0 := rfl
    unfold Kernel.parse.IndexMap.insert at hins1
    rcases bind_eq_ok hins1 with ⟨s, hs, hins1⟩
    cases s with
    | inl _ =>
      rcases bind_eq_ok hins1 with ⟨_, _, hins1⟩
      rcases bind_eq_ok hins1 with ⟨uk, _, hins1⟩
      rcases bind_eq_ok hins1 with ⟨⟨_, _⟩, _, hins1⟩
      cases uk with
      | none =>
        cases Result.ok_injective hins1
        dsimp only; rw [hdef0, hv0']; simp
      | some _ =>
        rcases bind_eq_ok hins1 with ⟨⟨_, _⟩, _, hins1⟩
        rcases bind_eq_ok hins1 with ⟨⟨_, _⟩, _, hins1⟩
        rcases bind_eq_ok hins1 with ⟨_, _, hins1⟩
        cases Result.ok_injective hins1
        dsimp only; rw [hdef0, hv0']; simp
    | inr _ =>
      cases Result.ok_injective hins1
      rcases bind_eq_ok hs with ⟨r, _, hs⟩
      cases r with
      | Err _ => cases Result.ok_injective hs
      | Ok n1 =>
        rcases bind_eq_ok hs with ⟨len, hlen, hs⟩
        unfold Kernel.parse.IndexMap.len at hlen
        cases Result.ok_injective hlen
        have hlen0 : (Std.Usize.wrapping_add core.default.DefaultUsize.default (alloc.vec.Vec.len v0)).val = 0 := by
          have hvl : (alloc.vec.Vec.len v0).val = 0 := by rw [vec_len_val_sl, hv0']; rfl
          rw [usize_wrapping_add_val_sl w64 _ _ (by rw [hdef0, hvl]; omega), hdef0, hvl]
        by_cases hlt : n1 < Std.Usize.wrapping_add core.default.DefaultUsize.default (alloc.vec.Vec.len v0)
        · rw [UScalar.lt_equiv, hlen0] at hlt; omega
        · simp only [hlt, ↓reduceIte] at hs
          by_cases heq : n1 = Std.Usize.wrapping_add core.default.DefaultUsize.default (alloc.vec.Vec.len v0)
          · simp only [heq, ↓reduceIte] at hs
            split at hs <;> [skip; cases Result.ok_injective hs]
            rcases bind_eq_ok hs with ⟨⟨old0, _⟩, _, hs⟩
            have hpfLen : ∀ {imA imB : Kernel.parse.IndexMap},
                imA.identity.val = 0 → imA.dense.val = [] →
                Kernel.parse.IndexMap.push_fresh imA 0#u32 = .ok imB →
                imB.identity.val + imB.dense.val.length < 2 ^ 64 := by
              intro imA imB hidA hdA hpf
              unfold Kernel.parse.IndexMap.push_fresh at hpf
              rcases bind_eq_ok hpf with ⟨isEmp, hisEmp, hpf⟩
              simp only [alloc.vec.Vec.is_empty, hdA, List.isEmpty_nil] at hisEmp
              cases Result.ok_injective hisEmp
              simp only [↓reduceIte] at hpf
              rcases bind_eq_ok hpf with ⟨_, _, hpf⟩
              split at hpf
              · rcases bind_eq_ok hpf with ⟨_, hi1, hpf⟩
                simp only [lift] at hi1; cases Result.ok_injective hi1
                cases Result.ok_injective hpf
                dsimp only
                rw [usize_wrapping_add_val_sl w64 imA.identity 1#usize
                  (by rw [hidA]; change 0 + 1 < 2 ^ 64; omega), hidA, hdA]
                simp
              · rcases bind_eq_ok hpf with ⟨v2, hpush, hpf⟩
                cases Result.ok_injective hpf
                simp only [alloc.vec.Vec.push] at hpush
                split at hpush
                · cases Result.ok_injective hpush
                  dsimp only
                  rw [hidA]; simp [alloc.vec.Vec.from_val, hdA]
                · simp at hpush
            cases o0 with
            | none =>
              rcases bind_eq_ok hs with ⟨imB, hpf, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              exact hpfLen hdef0 hv0' hpf
            | some _ =>
              cases old0 with
              | some _ =>
                simp only [core.option.Option.is_some] at hs
                rcases bind_eq_ok hs with ⟨_, _, hs⟩
                rcases bind_eq_ok hs with ⟨imB, hpf, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                exact hpfLen hdef0 hv0' hpf
              | none =>
                simp only [core.option.Option.is_some] at hs
                rcases bind_eq_ok hs with ⟨imB, hpf, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                exact hpfLen hdef0 hv0' hpf
          · simp only [heq, ↓reduceIte] at hs; cases Result.ok_injective hs
  exact ⟨hmvCur, himLen⟩

private theorem checkpoint_after_flush_ok_fields_sl (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {cp : Kernel.parse.transaction.Checkpoint}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hcp : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (.Ok cp, self')) :
    cp.names.val = sessionArenaLen self.env.names ∧
    self'.names.identity = self.names.identity ∧
    self'.names.dense = self.names.dense := by
  unfold Kernel.parse.transaction.Input.checkpoint_after_flush at hcp
  rcases bind_eq_ok hcp with ⟨ro, _, hcp⟩
  cases ro with
  | Err _ => rcases bind_eq_ok hcp with ⟨_, _, hcp⟩; cases (Prod.mk.inj (Result.ok_injective hcp)).1
  | Ok _ =>
    rcases bind_eq_ok hcp with ⟨_, _, hcp⟩
    rcases bind_eq_ok hcp with ⟨⟨r1, e⟩, hbt, hcp⟩
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hcp)).1
    | Ok val1 =>
      rcases bind_eq_ok hcp with ⟨im, himB, hcp⟩
      rcases bind_eq_ok hcp with ⟨_, _, hcp⟩
      rcases bind_eq_ok hcp with ⟨_, _, hcp⟩
      rcases bind_eq_ok hcp with ⟨⟨_, _⟩, _, hcp⟩
      rcases bind_eq_ok hcp with ⟨⟨_, _⟩, _, hcp⟩
      rcases bind_eq_ok hcp with ⟨_, _, hcp⟩
      rcases bind_eq_ok hcp with ⟨_, _, hcp⟩
      rcases Prod.mk.inj (Result.ok_injective hcp) with ⟨hok, rfl⟩
      cases core.result.Result.Ok.inj hok
      rcases env_begin_transaction_session_wf w64 hwf.1 hwf.2.1 hfn hfk
        hwf.2.2.2.2.2.2.2.1 hbt with ⟨_, _, _, _, hleE, _, _, _, _, hokE⟩
      rcases index_map_begin_fields_sl himB with ⟨hid, hd, _⟩
      exact ⟨(hokE val1 rfl).1.trans hleE, hid, hd⟩

/-- Normal-return transaction lifecycle chain: given normal returns of `parse.Input.new`,
`checkpoint_after_flush` (`Ok cp`), `name_record`, and `rollback` (`Ok ()`), establishes
`SessionCoreWF` at every intermediate and final state, `cp.names.val = 1`, and restoration of
`SessionArenaFlatOK`, `sessionArenaLen s3.env.names = 1`, `s3.clique = none`, and
`s3.env.written = none`. This is a normal-return implication chaining the four extracted
transitions; it does not construct the `.ok` executions of those calls. -/
theorem transaction_lifecycle_chain_new_checkpoint_name_record_rollback (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 s1 s2 s3 : Kernel.parse.Input} {owner : Option Std.U64}
    {cp : Kernel.parse.transaction.Checkpoint}
    {id pre : Kernel.ingest.Index} {part : Kernel.ingest.NamePart}
    {r_nr : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hnew : Kernel.parse.Input.new threads = .ok s0)
    (hcp : Kernel.parse.transaction.Input.checkpoint_after_flush s0 owner = .ok (.Ok cp, s1))
    (hnr : Kernel.parse.Input.name_record s1 id pre part = .ok (r_nr, s2))
    (hrb : Kernel.parse.transaction.Input.rollback s2 cp = .ok (.Ok (), s3)) :
    SessionCoreWF s1 ∧ SessionCoreWF s2 ∧ SessionCoreWF s3 ∧
    SessionArenaFlatOK s3.env.names ∧ SessionArenaFlatOK s3.env.name_keys ∧
    cp.names.val = 1 ∧
    sessionArenaLen s3.env.names = 1 ∧
    s3.clique = none ∧
    s3.env.written = none := by
  rcases parse_input_new_meta_sl w64 hnew with ⟨hcur0, hnw0⟩
  rcases parse_input_new_session_wf w64 hnew with
    ⟨hwf0, hlen0, _, _, _, hw0, _, _, _, _, _, hnFlat0, _, _, _, _, hkFlat0, _, _, _, _, _⟩
  have hfn0 : SessionArenaFlatOK s0.env.names := fun _ hfl => by
    simp only [alloc.sync.Arc.deref] at hnFlat0; rw [hnFlat0] at hfl; cases hfl
  have hfk0 : SessionArenaFlatOK s0.env.name_keys := fun _ hfl => by
    simp only [alloc.sync.Arc.deref] at hkFlat0; rw [hkFlat0] at hfl; cases hfl
  rcases parse_transaction_checkpoint_after_flush_session_wf w64 hwf0 hfn0 hfk0 hcp with
    ⟨hwf1, hfn1, hfk1, _, hw1, hokCp⟩
  rcases hokCp cp rfl with ⟨hcpN, hcpPos, hcni1, hcpCur, hmapRb1, himRb1⟩
  rcases checkpoint_after_flush_ok_fields_sl w64 hwf0 hfn0 hfk0 hcp with ⟨hcpN0, hs1Id, hs1Den⟩
  have hcpN1 : cp.names.val = 1 := hcpN0.trans hlen0
  have hs1Nonwrap : s1.names.identity.val + s1.names.dense.val.length < 2 ^ 64 := by
    rw [hs1Id, hs1Den]; exact hnw0
  rcases parse_input_name_record_session_wf w64 hwf1 hnr with ⟨hwf2, _, _, hw2, _⟩
  rcases parse_input_name_record_rollback_bounded w64 hfn1 hfk1 hmapRb1 hcni1 himRb1 hs1Nonwrap hnr with
    ⟨hfn2, hfk2, hlen12, hmapRb2, hcni2, himRb2, _⟩
  have hcurNone : cp.views.current = none := hcpCur.trans hcur0
  rcases parse_transaction_rollback_session_wf w64 hwf2 hfn2 hfk2 hcpPos (by omega) hmapRb2
    (by rw [hcni2]; trivial) himRb2 (fun hs => by simp [hcurNone] at hs) hrb with
    ⟨hwf3, hfn3, hfk3, hw3, _, hokRb⟩
  rcases hokRb rfl with ⟨hlen3, hcl3⟩
  exact ⟨hwf1, hwf2, hwf3, hfn3, hfk3, hcpN1, by omega, hcl3,
    hw3.trans (hw2.trans (hw1.trans hw0))⟩

end LeapRefinement.Reader
