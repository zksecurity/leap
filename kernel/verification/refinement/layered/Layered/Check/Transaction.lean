import Layered.Check.EnvTransaction
import Layered.Check.EntryPointsSoundness

/-!
# Input Transactions (`parse/transaction.rs`)

`Terms::rewind` (`term.rs:174-180`) to the mark of an earlier `Terms` whose arenas are prefixes of
the current ones gives back exactly those arenas, with the free-name cache restricted to them and
the other caches emptied, so the term-store invariants of the earlier `Terms` hold again.
`Input::checkpoint`, `Input::commit_checkpoint` and `Input::rollback` are described by their frames:
the flush, the terms' freeze and mark, the environment's and the module views' transaction calls. A
rollback with no batch in flight gives back the checkpoint input's static world and invariants.

The checkpoint identities come from `CHECKPOINTS` and `next_checkpoint`, which the extraction turns
into closed pure externals (`generated/Kernel/FunsExternal.lean`). In the extracted model two
`checkpoint()` calls therefore draw the same owner, and `owns_checkpoint` cannot tell an outer
checkpoint's token from an inner one's. A law asking for distinct identities would contradict this
model, since `next_checkpoint` is a pure function of a constant. The theorems here take the token a caller
passes as given and claim nothing about rejecting stale tokens: that needs an extraction in which the
checkpoint counter is state.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

private theorem usize_sub_ok' {x y z : Usize} (h : x - y = Result.ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := UScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact ⟨hs.1, by omega⟩

/-- A successful `Arena::drain_from` keeps the first `n` cells of an in-memory arena. -/
theorem arena_drain_from_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α} (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.drain_from a n = Result.ok (some rem, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hb := hwf.baseLen
  have hbd := hwf.bounded
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hsub := usize_sub_ok' hi2
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
      refine ⟨⟨hwf.unpacked, hb, ?_⟩, ?_⟩
      · simp only [arenaLen, alloc.vec.Vec.from_val, List.length_take] at hbd ⊢
        omega
      · simp only [arenaVals, alloc.vec.Vec.from_val]
        rw [List.take_append, List.take_of_length_le (l := a.base.values.val) (i := n.val) (by omega), hsub.2, hb]
    · simp at hsp
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          simp only [storage.Base.can_rewind, hwf.unpacked] at hb2
          cases Result.ok_injective hb2
          simp only [↓reduceIte] at h
          obtain ⟨⟨v, base1⟩, hsp, h⟩ := bind_eq_ok h
          simp only [storage.Base.split_off, hwf.unpacked] at hsp
          obtain ⟨⟨r, v'⟩, hvs, hsp⟩ := bind_eq_ok hsp
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
          unfold alloc.vec.Vec.split_off at hvs
          split at hvs
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hvs)
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            rw [hback]
            refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
            · simp only [alloc.vec.Vec.from_val, List.length_take]
              omega
            · simp only [arenaLen, htail] at hbd ⊢
              omega
            · simp only [arenaVals, alloc.vec.Vec.from_val, htail, List.append_nil]
          · simp at hvs
      · cases Result.ok_injective h

/-- `Storage::rewind_loop` only pops term hints. -/
theorem rewind_loop_frame : ∀ (rem : alloc.vec.Vec expr_ast.Node) (st st' : scope_backend.Storage) (len : Usize),
    scope_backend.Storage.rewind_loop rem st len = Result.ok (Sum.inl st') →
    st'.nodes = st.nodes ∧ st'.«meta» = st.«meta» ∧ st'.free_names = st.free_names ∧
      st'.subst_cache = st.subst_cache ∧ st'.abstract_cache = st.abstract_cache ∧
      st'.block_cache = st.block_cache ∧ st'.values = st.values := by
  intro rem st st' len hrl
  induction rem using WellFounded.induction (r := fun a b : alloc.vec.Vec expr_ast.Node => a.val.length < b.val.length)
    (InvImage.wf (fun x : alloc.vec.Vec expr_ast.Node => x.val.length) Nat.lt_wfRel.wf) generalizing st with
  | h rem ih =>
    unfold scope_backend.Storage.rewind_loop at hrl
    obtain ⟨⟨o, rem1⟩, hpop, hrl⟩ := bind_eq_ok hrl
    cases o with
    | none =>
      have := Sum.inl.inj (Result.ok_injective hrl)
      subst this
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some nd =>
      have hlt : rem1.val.length < rem.val.length := by
        rw [(vec_pop_last hpop).1, List.length_dropLast]
        have := (vec_pop_last hpop).2
        cases hr : rem.val with
        | nil => rw [hr] at this; cases this
        | cons _ _ => simp
      obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
      obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
      simp only [lift, bind_ok] at hrl
      obtain ⟨⟨b0, th0⟩, _, hrl⟩ := bind_eq_ok hrl
      cases b0 with
      | true => exact ih rem1 hlt { st with hints := th0 } hrl
      | false => cases Result.ok_injective hrl

/-- `Storage::rewind` to `n` keeps the first `n` node and metadata cells, restricts the free-name
cache to them and empties the other caches. -/
theorem storage_rewind_vals (hArc : ArcGetMutLaw) {s s' : scope_backend.Storage} {n : Usize}
    (hwn : InMemoryArenaWF s.nodes) (hwm : InMemoryArenaWF s.«meta»)
    (h : scope_backend.Storage.rewind s n = Result.ok (true, s')) :
    InMemoryArenaWF s'.nodes ∧ arenaVals s'.nodes = (arenaVals s.nodes).take n.val ∧
      InMemoryArenaWF s'.«meta» ∧ arenaVals s'.«meta» = (arenaVals s.«meta»).take n.val ∧
      s'.subst_cache.data.contents.entries = [] ∧ s'.abstract_cache.data.contents.entries = [] ∧
      s'.block_cache.data.contents.entries = [] ∧ s'.values.val = [] ∧
      verified_cache.Cache.retain_below s.free_names n = Result.ok s'.free_names := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨c0, hc0, h⟩ := bind_eq_ok h
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
  obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
  have hv0E : v0.val = [] := by unfold alloc.vec.Vec.clear at hv0; cases Result.ok_injective hv0; rfl
  have hc0E := cache_release_empty hc0
  have hc1E := cache_release_empty hc1
  have hc2E := cache_release_empty hc2
  obtain ⟨sum0, hsum0, h⟩ := bind_eq_ok h
  cases sum0 with
  | inr p =>
    cases Result.ok_injective h
    split at hsum0
    · split at hsum0
      · obtain ⟨⟨bn, an⟩, htn, hsum0⟩ := bind_eq_ok hsum0
        cases bn with
        | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
        | true =>
          obtain ⟨⟨bm, am⟩, htm, hsum0⟩ := bind_eq_ok hsum0
          cases bm with
          | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
          | true =>
            obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
            obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
            obtain ⟨c3, hc3, hsum0⟩ := bind_eq_ok hsum0
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))
            obtain ⟨hwn', hvn⟩ := arena_truncate_vals hArc hwn htn
            obtain ⟨hwm', hvm⟩ := arena_truncate_vals hArc hwm htm
            exact ⟨hwn', hvn, hwm', hvm, hc0E, hc1E, hc2E, hv0E, hc3⟩
      · cases Result.ok_injective hsum0
    · cases Result.ok_injective hsum0
  | inl _ =>
    obtain ⟨⟨on, an⟩, hdn, h⟩ := bind_eq_ok h
    cases on with
    | none => cases (Prod.mk.inj (Result.ok_injective h)).1
    | some remN =>
      obtain ⟨⟨bm, am⟩, htm, h⟩ := bind_eq_ok h
      cases bm with
      | false => cases (Prod.mk.inj (Result.ok_injective h)).1
      | true =>
        obtain ⟨c3, hc3, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases s1 with
        | inr _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | inl s2 =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv⟩ := rewind_loop_frame remN _ s2 n hs1
          obtain ⟨hwn', hvn⟩ := arena_drain_from_vals hArc hwn hdn
          obtain ⟨hwm', hvm⟩ := arena_truncate_vals hArc hwm htm
          rw [hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv]
          exact ⟨hwn', hvn, hwm', hvm, hc0E, hc1E, hc2E, hv0E, hc3⟩

/-- `Terms::rewind` to the mark of a `Terms` whose arenas are prefixes of the current ones restores
its arenas and its term-store invariants, with emptied instantiation memos. -/
theorem terms_rewind_restores (hArc : ArcGetMutLaw) {t0 t t' : term.Terms} {mark : Usize × Usize}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hpN : arenaVals t0.scope.nodes <+: arenaVals t.scope.nodes)
    (hpM : arenaVals t0.scope.«meta» <+: arenaVals t.scope.«meta»)
    (hpL : arenaVals t0.u.levels <+: arenaVals t.u.levels)
    (hmN : mark.1.val = arenaLen t0.scope.nodes) (hmL : mark.2.val = arenaLen t0.u.levels)
    (h : term.Terms.rewind t mark = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaVals t'.scope.nodes = arenaVals t0.scope.nodes ∧
      arenaVals t'.scope.«meta» = arenaVals t0.scope.«meta» ∧
      arenaVals t'.u.levels = arenaVals t0.u.levels := by
  obtain ⟨n1, n2⟩ := mark
  unfold term.Terms.rewind at h
  obtain ⟨self1, hrewN, h⟩ := bind_eq_ok h
  obtain ⟨u', hur, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Terms.rewind_nodes at hrewN
  obtain ⟨hm', hhm', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨vp', hvp', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨vl', hvl', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨⟨bs, s'⟩, hsr, hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨_, hmbs, hrewN⟩ := bind_eq_ok hrewN
  rw [Layered.Terms.massert_ok hmbs] at hsr
  cases Result.ok_injective hrewN
  have hhmE : hm'.contents.entries = [] := by
    unfold std.collections.hash.map.HashMap.clear at hhm'
    cases Result.ok_injective hhm'
    rfl
  have hvlE : vl'.val = [] := by
    unfold alloc.vec.Vec.clear at hvl'
    cases Result.ok_injective hvl'
    rfl
  unfold term.Universes.rewind at hur
  obtain ⟨⟨bu, al', im'⟩, hvr, hur⟩ := bind_eq_ok hur
  obtain ⟨_, hmbu, hur⟩ := bind_eq_ok hur
  rw [Layered.Terms.massert_ok hmbu] at hvr
  cases Result.ok_injective hur
  unfold verified_level_store.rewind at hvr
  obtain ⟨⟨orem, al1⟩, hdrL, hvr⟩ := bind_eq_ok hvr
  cases orem with
  | none => cases (Prod.mk.inj (Result.ok_injective hvr)).1
  | some remL =>
    obtain ⟨_, _, hvr⟩ := bind_eq_ok hvr
    have hinjL := Result.ok_injective hvr
    simp only [Prod.mk.injEq] at hinjL
    obtain ⟨_, rfl, _⟩ := hinjL
    obtain ⟨hwl', hvl⟩ := arena_drain_from_vals hArc hlw.mem hdrL
    obtain ⟨hwn', hvn, hwm', hvm, hScE, hAcE, hBcE, hValE, hRet⟩ :=
      storage_rewind_vals hArc hok.terms.nodesWF hok.terms.metasWF hsr
    have hlenN : n1.val = (arenaVals t0.scope.nodes).length := by
      rw [hmN, arenaVals_length hok0.terms.nodesWF]
    have hlenM : n1.val = (arenaVals t0.scope.«meta»).length := by
      rw [hmN, ← hok0.terms.len, arenaVals_length hok0.terms.metasWF]
    have hlenL : n2.val = (arenaVals t0.u.levels).length := by
      rw [hmL, arenaVals_length hlw0.mem]
    have hvN : arenaVals s'.nodes = arenaVals t0.scope.nodes := by
      rw [hvn, hlenN]
      exact (List.prefix_iff_eq_take.mp hpN).symm
    have hvM : arenaVals s'.«meta» = arenaVals t0.scope.«meta» := by
      rw [hvm, hlenM]
      exact (List.prefix_iff_eq_take.mp hpM).symm
    have hvL : arenaVals al1 = arenaVals t0.u.levels := by
      rw [hvl, hlenL]
      exact (List.prefix_iff_eq_take.mp hpL).symm
    have hcn' : ∀ k, arenaCell s'.nodes k = arenaCell t0.scope.nodes k := fun k => by
      rw [arenaCell_eq_vals hwn', arenaCell_eq_vals hok0.terms.nodesWF, hvN]
    have hcm' : ∀ k, arenaCell s'.«meta» k = arenaCell t0.scope.«meta» k := fun k => by
      rw [arenaCell_eq_vals hwm', arenaCell_eq_vals hok0.terms.metasWF, hvM]
    have hcl' : ∀ k, arenaCell al1 k = arenaCell t0.u.levels k := fun k => by
      rw [arenaCell_eq_vals hwl', arenaCell_eq_vals hlw0.mem, hvL]
    have hln' : arenaLen s'.nodes = arenaLen t0.scope.nodes := by
      rw [← arenaVals_length hwn', ← arenaVals_length hok0.terms.nodesWF, hvN]
    have hlm' : arenaLen s'.«meta» = arenaLen t0.scope.«meta» := by
      rw [← arenaVals_length hwm', ← arenaVals_length hok0.terms.metasWF, hvM]
    have hll' : arenaLen al1 = arenaLen t0.u.levels := by
      rw [← arenaVals_length hwl', ← arenaVals_length hlw0.mem, hvL]
    have hSameBelow : ∀ k, k < n1.val → arenaCell t.scope.nodes k = arenaCell t0.scope.nodes k := by
      intro k hk
      rw [arenaCell_eq_vals hok.terms.nodesWF, arenaCell_eq_vals hok0.terms.nodesWF,
        List.prefix_iff_eq_take.mp hpN, List.getElem?_take_of_lt (by omega)]
    have hFreeNames' : FreeNamesOK s' := by
      obtain ⟨outC, houtEq, houtLu⟩ := Leap.Refinement.Models.cache_retain_below_order_indep t.scope.free_names n1
      rw [hRet] at houtEq
      cases Result.ok_injective houtEq
      constructor
      · intro v idx ⟨k, hk, hl⟩
        rw [houtLu k] at hl
        cases h0 : t.scope.free_names.data.contents.lookup k with
        | none => simp only [h0] at hl; cases hl
        | some v0 =>
          simp only [h0] at hl
          split at hl
          · rename_i hlt
            cases Option.some.inj hl
            have hnd := hok.freeNames.sound v idx ⟨k, hk, h0⟩
            rw [hSameBelow idx.val hlt] at hnd
            rw [hcn']
            exact hnd
          · cases hl
      · intro e v hce
        rw [hcn'] at hce
        have hlt : e.val < n1.val := by
          rw [hmN]
          exact arenaCell_some_lt hok0.terms.nodesWF hce
        have hceVal : arenaCell t.scope.nodes e.val = some (.Free v) := by
          rw [hSameBelow e.val hlt]
          exact hce
        obtain ⟨k, hk, hl⟩ := hok.freeNames.complete e v hceVal
        refine ⟨k, hk, ?_⟩
        rw [houtLu k, hl]
        simp [hlt]
    have hok' : StoreOK al1 s' :=
      { terms := arenasOK_of_cells_eq hok0.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
        freeNames := hFreeNames'
        abstracts := fun _ _ _ _ hch => (cache_has_of_empty hAcE hch).elim
        substs := fun _ _ _ _ hch => (cache_has_of_empty hScE hch).elim
        blocks := fun _ _ _ hch => (cache_has_of_empty hBcE hch).elim
        values := fun _ hmem => by rw [hValE] at hmem; cases hmem }
    refine ⟨hok', levelArenaWF_of_cells_eq hlw0 hwl' hcl', ⟨[], by simp [hvlE], fun e r hl => ?_⟩, hvN, hvM, hvL⟩
    simp [KernelModel.FiniteMap.lookup, hhmE] at hl

#print axioms terms_rewind_restores

theorem arenaVals_eq_of_cells {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hc : ∀ k, arenaCell b k = arenaCell a k) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun k => by rw [← arenaCell_eq_vals hwb, ← arenaCell_eq_vals hwa, hc]

/-- `Result::map_err` on an `Ok` verdict returns it and leaves the closure's terms untouched. -/
def MapErrOkLaw : Prop :=
  ∀ t, core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok ()) t =
    Result.ok (.Ok (), t)

theorem settle_batch_loop_empty (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms) (b : Bool)
      (v : alloc.vec.Vec nbe.Store) (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic))) out,
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 = Result.ok out → iter.val = [] →
        out = (t, b, v, seen, earliest, panic1) := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 out h hemp
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next hnext with ⟨rfl, -⟩ | ⟨d, -, hcons⟩
  · simp only at h
    exact (Result.ok_injective h).symm
  · rw [hemp] at hcons
    cases hcons

/-- `Input::finish` with no batch in flight keeps the terms and the environment. -/
theorem finish_idle (hMapErr : MapErrOkLaw) {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
      inp'.views = inp.views ∧ inp'.jobs = inp.jobs ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r1, self1⟩, hset, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, hpb, Aeneas.Std.uncurry_apply_pair,
    core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  unfold core.mem.take at htake
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
  obtain ⟨hv, hv1⟩ := Prod.mk.inj (Result.ok_injective htake)
  have hv1' : v1.val = [] := by rw [← hv1]; rfl
  subst hv
  obtain ⟨iter, hit, hset⟩ := bind_eq_ok hset
  unfold alloc.vec.IntoIteratorVec.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  cases settle_batch_loop_empty none _ _ _ _ _ _ _ _ hloop hp
  · obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
    simp only at hmatch
    obtain ⟨it2, hit2, hmatch⟩ := bind_eq_ok hmatch
    unfold core.slice.Slice.iter at hit2
    cases Result.ok_injective hit2
    obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
    cases ball with
    | false => simp [massert] at hmatch
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
      have hmInj := Result.ok_injective hmatch
      simp only [Prod.mk.injEq] at hmInj
      obtain ⟨rfl, rfl, rfl⟩ := hmInj
      simp only [Aeneas.Std.uncurry_apply_pair] at hset
      rw [hMapErr inp.t] at hset
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hset
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact ⟨rfl, rfl, hv1', rfl, rfl, rfl, rfl⟩

/-- `Input::flush` (`parse.rs`) on a drained input keeps its terms, environment, views and transaction. -/
theorem flush_idle (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.jobs.val = [] ∧ inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false := by
  obtain ⟨-, hfl, -, -, -, -, -, -, inp1, inp2, hf1, hcase, hf2⟩ := flush_ok hMapErrOk h
  obtain ⟨ht1, he1, hp1, hb1, hv1, hj1, htr1⟩ := finish_idle hMapErr hp hpb hf1
  have h12 : inp2 = inp1 := by
    rcases hcase with ⟨-, h⟩ | ⟨hne, -⟩
    · exact h
    · rw [hj1, hj] at hne
      exact absurd rfl hne
  subst h12
  obtain ⟨ht2, he2, hp2, hb2, hv2, hj2, htr2⟩ := finish_idle hMapErr hp1 hb1 hf2
  exact ⟨ht2.trans ht1, he2.trans he1, by rw [hj2, hj1, hj], hp2, hb2, hv2.trans hv1, htr2.trans htr1, hfl⟩

#print axioms flush_idle

/-- `Input::rollback` (`parse/transaction.rs:558-588`) with no batch in flight, to a checkpoint
whose terms `t0` and environment `e0` the current ones extend, restores `t0`'s arenas and term-store
invariants and an environment that agrees with `e0`, closing the checkpoint. -/
theorem input_rollback_restores (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw) {inp inp' : parse.Input}
    {cp : parse.transaction.Checkpoint} {t0 : term.Terms} {e0 : env.Environment}
    {snaps : List env.Environment}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hpN : arenaVals t0.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals t0.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals t0.u.levels <+: arenaVals inp.t.u.levels)
    (hmN : cp.terms.1.val = arenaLen t0.scope.nodes) (hmL : cp.terms.2.val = arenaLen t0.u.levels)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hwfN : InMemoryArenaWF inp.env.names)
    (hwfK : InMemoryArenaWF inp.env.name_keys) (hn : cp.names.val = (arenaVals e0.names).length)
    (hnk : cp.names.val = (arenaVals e0.name_keys).length)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      arenaVals inp'.t.scope.nodes = arenaVals t0.scope.nodes ∧
      arenaVals inp'.t.scope.«meta» = arenaVals t0.scope.«meta» ∧
      arenaVals inp'.t.u.levels = arenaVals t0.u.levels ∧
      EnvJournaled inp'.env snaps ∧ EnvAgrees inp'.env e0 ∧ InMemoryArenaWF inp'.env.names ∧
      InMemoryArenaWF inp'.env.name_keys ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    simp only at h
    obtain ⟨⟨_, self1⟩, hfin, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hvE : v.val = [] := by unfold alloc.vec.Vec.clear at hv; cases Result.ok_injective hv; rfl
    obtain ⟨self2, hcl, h⟩ := bind_eq_ok h
    obtain ⟨t, hfr, h⟩ := bind_eq_ok h
    obtain ⟨t1, hrw, h⟩ := bind_eq_ok h
    obtain ⟨self3, hff, h⟩ := bind_eq_ok h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    obtain ⟨im, -, h⟩ := bind_eq_ok h
    obtain ⟨im1, -, h⟩ := bind_eq_ok h
    obtain ⟨im2, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨iter, v1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v2, -, h⟩ := bind_eq_ok h
    obtain ⟨v3, -, h⟩ := bind_eq_ok h
    obtain ⟨v4, -, h⟩ := bind_eq_ok h
    obtain ⟨v5, -, h⟩ := bind_eq_ok h
    obtain ⟨mv, hmv, h⟩ := bind_eq_ok h
    obtain ⟨-, hev⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨ht1, he1, hp1, hb1, hvw1, -, -⟩ := finish_idle hMapErr hp hpb hfin
    unfold parse.transaction.Input.clear_checking_stores at hcl
    obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
    obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
    cases Result.ok_injective hcl
    unfold declaration.identical.Input.forget_fingerprints at hff
    obtain ⟨_, -, hff⟩ := bind_eq_ok hff
    cases Result.ok_injective hff
    rw [ht1] at hfr
    rw [he1] at he
    obtain ⟨hokF, hlwF, -, hcnF, hcmF, hclF, -⟩ :=
      terms_freeze_ok hok hlw hinst (fun x o back hg => hArc x o back hg) hfr
    have hvN := arenaVals_eq_of_cells hok.terms.nodesWF hokF.terms.nodesWF hcnF
    have hvM := arenaVals_eq_of_cells hok.terms.metasWF hokF.terms.metasWF hcmF
    have hvL := arenaVals_eq_of_cells hlw.mem hlwF.mem hclF
    obtain ⟨hok', hlw', hinst', hN, hM, hL⟩ := terms_rewind_restores hArc hok0 hlw0 hokF hlwF
      (hvN ▸ hpN) (hvM ▸ hpM) (hvL ▸ hpL) hmN hmL hrw
    obtain ⟨hj', hag, hwN', hwK', hC⟩ := env_rollback_journaled hArc hj hwfN hwfK hn hnk he
    have hmv' : parse.views.ModuleViews.rollback inp.views t1 e cp.views = Result.ok mv := by
      rw [← hvw1]
      exact hmv
    subst hev
    exact ⟨hok', hlw', hinst', hN, hM, hL, hj', hag, hwN', hwK', hC, rfl, rfl, hp1, hb1, hvE, hmv'⟩

#print axioms input_rollback_restores

theorem EnvAgrees.refl (ev : env.Environment) : EnvAgrees ev ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvAgrees.symm {ev e : env.Environment} (h : EnvAgrees ev e) : EnvAgrees e ev :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm⟩

theorem EnvAgrees.trans {a b c : env.Environment} (h : EnvAgrees a b) (h' : EnvAgrees b c) : EnvAgrees a c :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7, h8.trans g8⟩

theorem terms_checkpoint_spec {t : term.Terms} {mark : Usize × Usize}
    (h : term.Terms.checkpoint t = Result.ok mark) :
    mark.1.val = arenaLen t.scope.nodes ∧ mark.2.val = arenaLen t.u.levels := by
  unfold term.Terms.checkpoint term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨arena_len_spec hi1, arena_len_spec hi2⟩

/-! ### Module views across transactions -/

theorem clear_view_current {v v' : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.clear_view v = Result.ok v') : v'.current = v.current := by
  unfold parse.views.ModuleViews.clear_view at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
    rfl
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    split at h1
    · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
      rfl
    · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      cases Result.ok_injective h2
      rfl

/-- `ModuleViews::begin` keeps the current view and records it in the mark. -/
theorem views_begin_current {v v' : parse.views.ModuleViews} {mk : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mk, v')) : mk.current = v.current ∧ v'.current = v.current := by
  unfold parse.views.ModuleViews.begin at h
  iterate 9 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-- `ModuleViews::commit` outside a view stays outside one. -/
theorem views_commit_current {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.commit v mark = Result.ok v') (hv : v.current = none) : v'.current = none := by
  unfold parse.views.ModuleViews.commit at h
  iterate 7 obtain ⟨_, -, h⟩ := bind_eq_ok h
  have hs : core.option.Option.is_some v.current = false := by rw [hv]; rfl
  by_cases hc : core.option.Option.is_none mark.current = true
  · simp only [hc, hs, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hv
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hv

/-- `ModuleViews::rollback` to a mark taken outside a view leaves no current view. -/
theorem views_rollback_current {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v')
    (hm : mark.current = none) : v'.current = none := by
  unfold parse.views.ModuleViews.rollback at h
  iterate 13 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨self1, hcv, h2⟩ := bind_eq_ok h1
  have hc1 : self1.current = none := (clear_view_current hcv).trans hm
  have hs : core.option.Option.is_some self1.current = false := by rw [hc1]; rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2
  cases Result.ok_injective h2
  exact hc1

#print axioms views_rollback_current

/-- `Input::checkpoint` (`parse/transaction.rs:495-516`) flushes, freezes the terms, begins the
environment's transaction and the module views' journal, and records the terms' mark, the name-arena
length and the enclosing transaction. -/
theorem input_checkpoint_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp')) :
    ∃ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      term.Terms.freeze inp1.t = Result.ok inp'.t ∧
      env.Environment.begin_transaction inp1.env = Result.ok (.Ok cp.names, inp'.env) ∧
      term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
      parse.views.ModuleViews.begin inp1.views = Result.ok (cp.views, inp'.views) ∧
      cp.parent = inp1.transaction ∧ inp'.transaction = some cp.owner ∧
      inp'.pending = inp1.pending ∧ inp'.pending_batch = inp1.pending_batch ∧
      inp'.transaction_failed = inp1.transaction_failed ∧ inp'.jobs = inp1.jobs := by
  unfold parse.transaction.Input.checkpoint at h
  obtain ⟨⟨r, self1⟩, hfl, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    simp only at h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      simp only at h
      obtain ⟨e1, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      simp only at h
      obtain ⟨t, hfr, h⟩ := bind_eq_ok h
      obtain ⟨⟨r2, e⟩, hbg, h⟩ := bind_eq_ok h
      cases r2 with
      | Err e1 =>
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨im, -, h⟩ := bind_eq_ok h
        obtain ⟨im1, -, h⟩ := bind_eq_ok h
        obtain ⟨im2, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨views, mv⟩, hvb, h⟩ := bind_eq_ok h
        obtain ⟨⟨parent, o1⟩, hrep, h⟩ := bind_eq_ok h
        obtain ⟨p, hp, h⟩ := bind_eq_ok h
        obtain ⟨hcp, hinp⟩ := Prod.mk.inj (Result.ok_injective h)
        simp only [core.option.Option.replace] at hrep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrep)
        cases hcp
        subst hinp
        exact ⟨self1, hfl, hfr, hbg, hp, hvb, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Input::commit_checkpoint` (`parse/transaction.rs:529-550`) flushes, restores the partial
definitions exactly when it closes a module, commits the environment's transaction and the module
views' journal, and reopens the enclosing transaction. -/
theorem input_commit_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp')) :
    ∃ (inp1 inp2 : parse.Input) (closes : Bool), parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      (closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true) ∧
      (closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2) ∧
      (closes = false → inp2 = inp1) ∧
      env.Environment.commit_transaction inp2.env = Result.ok inp'.env ∧
      parse.views.ModuleViews.commit inp2.views cp.views = Result.ok inp'.views ∧
      inp'.t = inp2.t ∧ inp'.pending = inp2.pending ∧ inp'.pending_batch = inp2.pending_batch ∧
      inp'.jobs = inp2.jobs ∧ inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  unfold parse.transaction.Input.commit_checkpoint at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    simp only at h
    obtain ⟨cm, hcm, h⟩ := bind_eq_ok h
    obtain ⟨sRoot, hsRoot, h⟩ := bind_eq_ok h
    cases sRoot with
    | inr p =>
      have hp := (Prod.mk.inj (Result.ok_injective h)).1
      have hErr : ∃ e, p.1 = .Err e := by
        split at hsRoot
        · obtain ⟨b1, -, hsRoot⟩ := bind_eq_ok hsRoot
          split at hsRoot
          · obtain ⟨e, -, hsRoot⟩ := bind_eq_ok hsRoot
            cases Sum.inr.inj (Result.ok_injective hsRoot); exact ⟨e, rfl⟩
          · cases Result.ok_injective hsRoot
        · cases Result.ok_injective hsRoot
      obtain ⟨_, he⟩ := hErr; rw [he] at hp; cases hp
    | inl _ =>
    obtain ⟨⟨r1, self1⟩, hfl, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u1 =>
      cases u1
      obtain ⟨self2, hs2, h⟩ := bind_eq_ok h
      obtain ⟨e, he, h⟩ := bind_eq_ok h
      obtain ⟨im, -, h⟩ := bind_eq_ok h
      obtain ⟨im1, -, h⟩ := bind_eq_ok h
      obtain ⟨im2, -, h⟩ := bind_eq_ok h
      obtain ⟨mv, hmv, h⟩ := bind_eq_ok h
      obtain ⟨self3, hs3, h⟩ := bind_eq_ok h
      have h3 : self3.t = self2.t ∧ self3.env = e ∧ self3.views = mv ∧ self3.pending = self2.pending ∧
          self3.pending_batch = self2.pending_batch ∧ self3.jobs = self2.jobs := by
        split at hs3
        · unfold parse.Input.clear_dependencies at hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases Result.ok_injective hs3
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hfin : inp'.t = self3.t ∧ inp'.env = self3.env ∧ inp'.views = self3.views ∧
          inp'.pending = self3.pending ∧ inp'.pending_batch = self3.pending_batch ∧ inp'.jobs = self3.jobs ∧
          inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
        by_cases hc : core.option.Option.is_none cp.parent = true
        · simp only [hc, ↓reduceIte] at h
          obtain ⟨v, -, h⟩ := bind_eq_ok h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨ht3, he3, hv3, hp3, hb3, hj3⟩ := h3
      obtain ⟨htf, hef, hvf, hpf, hbf, hjf, htrf, hflf⟩ := hfin
      refine ⟨self1, self2, cm, hfl, ?_, fun hc => ?_, fun hc => ?_, ?_, ?_, htf.trans ht3, hpf.trans hp3,
        hbf.trans hb3, hjf.trans hj3, htrf, hflf⟩
      · by_cases hc : core.option.Option.is_none cp.views.current = true
        · simp only [hc, ↓reduceIte, parse.views.Input.in_module] at hcm
          have hv := Result.ok_injective hcm
          exact ⟨fun h1 => ⟨hc, hv.trans h1⟩, fun h1 => hv.symm.trans h1.2⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcm
          have hv := Result.ok_injective hcm
          exact ⟨fun h1 => (by rw [← hv] at h1; cases h1), fun h1 => absurd h1.1 hc⟩
      · subst hc
        simpa using hs2
      · subst hc
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        exact (Result.ok_injective hs2).symm
      · rw [hef, he3]
        exact he
      · rw [hvf, hv3]
        exact hmv

#print axioms input_checkpoint_frame
#print axioms input_commit_frame

/-! ### Agreeing inputs read the same world -/

theorem arena_index_agree {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hv : arenaVals b = arenaVals a) (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index b i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i := by
  have ha := arena_try_get_eq_append i hwa
  have hb := arena_try_get_eq_append i hwb
  unfold verified_arena.Arena.try_get at ha hb
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at ha hb
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  rw [ha, hb]
  simp only [arenaVals] at hv
  rw [hv]

theorem arenaCell_agree {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hv : arenaVals b = arenaVals a) : arenaCell b = arenaCell a :=
  funext fun k => by rw [arenaCell_eq_vals hwb, arenaCell_eq_vals hwa, hv]

theorem arenaLen_agree {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hv : arenaVals b = arenaVals a) : arenaLen b = arenaLen a := by
  rw [← arenaVals_length hwb, ← arenaVals_length hwa, hv]

theorem lookupDeclInMap_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (n : U32) :
    lookupDeclInMap ev'.decls n = lookupDeclInMap ev.decls n :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
    (congrArg Prod.fst hE.1) hE.2.1 n

theorem nameGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (q : Str) :
    nameGet ev' q = nameGet ev q :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.BorrowArc Str) (fun _ => rfl) lawfulEq_str
    (congrArg Prod.fst hE.2.2.1) hE.2.2.2.1 q

theorem internGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (k : env.NameKey) :
    internGet ev' k = internGet ev k :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket env.NameKey) (fun _ => rfl) lawfulEq_nameKey
    (congrArg Prod.fst hE.2.2.2.2.1) hE.2.2.2.2.2.1 k

theorem resolve_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (ctx : synthetic.Context) (text : Str) :
    synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  have := nameGet_agree hE text
  unfold nameGet at this
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [this]

/-- Agreeing environments have the same rows when the second has no checking cache or the first's. -/
theorem EnvRows.agree {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache) :
    EnvRows ev' rows where
  map n := by rw [lookupDeclInMap_agree hE]; exact h.map n
  names := h.names
  dense c ds e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.dense c ds (hc ▸ e)
  metaAbsent c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaAbsent c ms (hc ▸ e)
  metaClass c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaClass c ms (hc ▸ e)
  metaNonrec c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaNonrec c ms (hc ▸ e)
  metaPresent c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaPresent c ms (hc ▸ e)

/-- The environment invariant holds again over agreeing terms and an agreeing environment that has no
checking cache or the same one. -/
theorem EnvOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows)
    (hcN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes) (hlL : arenaLen t'.u.levels = arenaLen t.u.levels)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache)
    (hwN' : InMemoryArenaWF ev'.names) : EnvOK t' ev' ctx rows where
  table := h.table.agree hE hc
  tyClosed n d hd := by unfold TermClosed; rw [hcN]; exact h.tyClosed n d hd
  valueClosed n d v hs hd hk := by unfold TermClosed; rw [hcN]; exact h.valueClosed n d v hs hd hk
  rhsClosed n d np ni nm nmin rules k ind r hd hk hr := by
    unfold TermClosed; rw [hcN]; exact h.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
  resLevel n d np ni ctors rec refl nst all res idx hd hk := by
    rw [hlL]; exact h.resLevel n d np ni ctors rec refl nst all res idx hd hk
  ctorFields := h.ctorFields
  reservedSafe n d text hd hn ht := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1] at hn
    exact h.reservedSafe n d text hd hn ht
  reservedNamed text n ht hr := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.reservedNamed text n ht (by rw [← resolve_agree hE]; exact hr)
  rowsNamed n d hd := by
    rw [arenaLen_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.rowsNamed n d hd
  namesWF := hwN'
  quotKind := h.quotKind

theorem keyDisplay_agree {ev ev' : env.Environment} (hw : InMemoryArenaWF ev.names)
    (hw' : InMemoryArenaWF ev'.names) (hv : arenaVals ev'.names = arenaVals ev.names) (k : env.NameKey) :
    keyDisplay ev' k = keyDisplay ev k := by
  have hidx := arena_index_agree hw hw' hv
  cases k with
  | Root => rfl
  | Str pre part => simp only [keyDisplay, joinDisplay, hidx]
  | Num pre i => simp only [keyDisplay, joinDisplay, hidx]

/-- The name tables stay consistent in an agreeing environment. -/
theorem NameTablesOK.agree {ev ev' : env.Environment} (h : NameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : InMemoryArenaWF ev'.names) (hwK' : InMemoryArenaWF ev'.name_keys) : NameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hintern, hkeys, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun k n hk => ?_, fun i k hk => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [internGet_agree hE] at hk; rw [hcK]; exact hintern k n hk
  · rw [hcK] at hk
    obtain ⟨n, hn, hg⟩ := hkeys i k hk
    exact ⟨n, hn, by rw [internGet_agree hE]; exact hg⟩
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

/-- The same names match a reference package over in-memory term stores with the same cells and an
agreeing environment without a checking cache. -/
def AuthorizedAgrees : Prop :=
  ∀ (t t' : term.Terms) (ev ev' : env.Environment) (ctx : synthetic.Context) (n : U32),
    StoreOK t.u.levels t.scope → StoreOK t'.u.levels t'.scope →
    LevelArenaWF t.u.levels → LevelArenaWF t'.u.levels →
    arenaCell t'.scope.nodes = arenaCell t.scope.nodes → arenaCell t'.scope.«meta» = arenaCell t.scope.«meta» →
    arenaCell t'.u.levels = arenaCell t.u.levels → EnvAgrees ev' ev →
    ev'.checking_cache = none → ev.checking_cache = none →
    InMemoryArenaWF ev.names → InMemoryArenaWF ev'.names →
    InMemoryArenaWF ev.name_keys → InMemoryArenaWF ev'.name_keys →
    (NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n)

theorem authorizedAgrees : AuthorizedAgrees := by
  intro t t' ev ev' ctx n _ _ _ _ hcN _ hcL hE _ _ hwN hwN' hwK hwK'
  have hcM := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  have hget : ∀ q, nameGet ev' q = nameGet ev q := nameGet_agree hE
  constructor
  · exact NativeMatch.mono (arenaExtends_of_cells fun k => (congrFun hcN k).symm)
      (arenaExtends_of_cells fun k => (congrFun hcL k).symm)
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => (congrFun hcK k).symm))
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => (congrFun hcM k).symm))
      (fun text m h => (resolve_congr hget ctx text).symm.trans h)
      (fun m d h => (lookupDeclInMap_agree hE m).symm.trans h)
  · exact NativeMatch.mono (arenaExtends_of_cells fun k => congrFun hcN k)
      (arenaExtends_of_cells fun k => congrFun hcL k)
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => congrFun hcK k))
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => congrFun hcM k))
      (fun text m h => (resolve_congr hget ctx text).trans h)
      (fun m d h => (lookupDeclInMap_agree hE m).trans h)

#print axioms authorizedAgrees

theorem declRead_iff (x : Result (core.result.Result env.Decl (error_ast.Error error.Diagnostic))) (d : env.Decl) :
    (do
      let r ← x
      match r with
      | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
      | core.result.Result.Err e => do
        let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
        Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (core.result.Result.Ok d) ↔
      x = Result.ok (.Ok d) := by
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Ok v =>
      cases Result.ok_injective h
      exact hr
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
  · intro h
    rw [h]
    simp only [bind_ok]

theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β}
    (hx : x = Result.ok a) (hf : f a = Result.ok y) : (do let a ← x; f a) = Result.ok y := by
  subst hx
  simpa using hf

open Classical in
theorem dite_exists_congr {α β : Type} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) (f : α → β) :
    (if h : ∃ a, P a then some (f h.choose) else none) = (if h : ∃ a, Q a then some (f h.choose) else none) := by
  have : P = Q := funext fun a => propext (h a)
  subst this
  rfl

/-- Terms with the same node and level cells and an agreeing environment without a checking cache
read the same world, given that the names matching a reference package agree. -/
theorem staticWorld_agree {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok : StoreOK t.u.levels t.scope) (hok' : StoreOK t'.u.levels t'.scope)
    (hlw : LevelArenaWF t.u.levels) (hlw' : LevelArenaWF t'.u.levels)
    (hcN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes)
    (hcM : arenaCell t'.scope.«meta» = arenaCell t.scope.«meta»)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels) (hE : EnvAgrees ev' ev)
    (hc' : ev'.checking_cache = none) (hc : ev.checking_cache = none) (hrows : EnvRows ev rows)
    (hwN : InMemoryArenaWF ev.names) (hwN' : InMemoryArenaWF ev'.names)
    (hwK : InMemoryArenaWF ev.name_keys) (hwK' : InMemoryArenaWF ev'.name_keys) :
    staticWorld t' ev' ctx kn = staticWorld t ev ctx kn := by
  have hidx := arena_index_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hauth : ∀ n, (NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n) :=
    fun n => authorizedAgrees t t' ev ev' ctx n hok hok' hlw hlw' hcN hcM hcL hE hc' hc hwN hwN' hwK hwK'
  have hrows' := hrows.agree hE (.inl hc')
  have hdecl : ∀ n d, env.Environment.get ev' n = Result.ok (.Ok d) ↔
      env.Environment.get ev n = Result.ok (.Ok d) := fun n d => by
    rw [env_get_rows hrows', env_get_rows hrows]
  classical
  unfold staticWorld
  rw [hcN, hcL]
  congr 1
  case e_decl =>
    funext n
    refine dite_exists_congr (fun d => ⟨fun h => ?_, fun h => ?_⟩) declInfo
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        cases Result.ok_injective h
        exact bind_ok_of ((hdecl n d).mp hr) rfl
      | Err e =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        cases Result.ok_injective h
        exact bind_ok_of ((hdecl n d).mpr hr) rfl
      | Err e =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
  case e_natOp =>
    funext n
    refine dite_exists_congr (f := id) (fun op => exists_congr fun s => and_congr_left' ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, ← hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))
  case e_authorized =>
    funext n
    refine propext (and_congr (exists_congr fun op => exists_congr fun s => and_congr_left'
      ⟨fun h => ?_, fun h => ?_⟩) (hauth n))
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))
    · obtain ⟨a, ha, h1⟩ := bind_eq_ok h
      obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
      obtain ⟨a1, ha1, h3⟩ := bind_eq_ok h2
      unfold env.Environment.impl.names at ha
      rw [← Result.ok_injective ha, ← hidx] at ha1
      exact bind_ok_of rfl (bind_ok_of hi (bind_ok_of ha1 h3))

#print axioms staticWorld_agree
#print axioms EnvOK.agree
#print axioms NameTablesOK.agree

/-- `Input::rollback` with no batch in flight, to the checkpoint taken at `inpC`, gives back `inpC`'s
static world, environment invariant, name tables and term-store invariants, with the checkpoint closed
(`parse/transaction.rs:558-588`). The checkpoint's journal entry `e0` agrees with `inpC`'s environment,
as `env_begin_journaled` gives. -/
theorem input_rollback_world (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hokC : StoreOK inpC.t.u.levels inpC.t.scope) (hlwC : LevelArenaWF inpC.t.u.levels)
    (hEC : EnvOK inpC.t inpC.env ctx rows) (hNC : NameTablesOK inpC.env)
    (hCC : inpC.env.checking_cache = none)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names) (hKC : nbe.Known.new inpC.env ctx = Result.ok kn)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    staticWorld inp'.t inp'.env ctx kn = staticWorld inpC.t inpC.env ctx kn ∧
      nbe.Known.new inp'.env ctx = Result.ok kn ∧
      arenaVals inp'.t.scope.nodes = arenaVals inpC.t.scope.nodes ∧
      arenaVals inp'.t.scope.«meta» = arenaVals inpC.t.scope.«meta» ∧
      arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels ∧
      EnvAgrees inp'.env e0 ∧ EnvAgrees inp'.env inpC.env ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views ∧
      EnvOK inp'.t inp'.env ctx rows ∧ NameTablesOK inp'.env ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvJournaled inp'.env snaps ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  have hwNC := hNC.1
  have hwKC := hNC.2.1
  have hlenC := hNC.2.2.1
  obtain ⟨hmN, hmL⟩ := terms_checkpoint_spec hcp
  have hn0 : cp.names.val = (arenaVals e0.names).length := by
    rw [hn, ← arenaVals_length hwNC, hag0.2.2.2.2.2.2.1]
  have hnk0 : cp.names.val = (arenaVals e0.name_keys).length := by
    rw [hn, hlenC, ← arenaVals_length hwKC, hag0.2.2.2.2.2.2.2]
  obtain ⟨hok', hlw', hinst', hN, hM, hL, hj', hag', hwN', hwK', hC', htr, hfl, hp', hb', hjb', hvw'⟩ :=
    input_rollback_restores hArc hMapErr hp hpb hok hlw hinst hokC hlwC hpN hpM hpL hmN hmL hj hwfN hwfK
      hn0 hnk0 h
  have hagC : EnvAgrees inp'.env inpC.env := hag'.trans hag0.symm
  have hcN := arenaCell_agree hokC.terms.nodesWF hok'.terms.nodesWF hN
  have hcM := arenaCell_agree hokC.terms.metasWF hok'.terms.metasWF hM
  have hcL := arenaCell_agree hlwC.mem hlw'.mem hL
  have hlL := arenaLen_agree hlwC.mem hlw'.mem hL
  have hK' : nbe.Known.new inp'.env ctx = Result.ok kn := by
    rw [known_new_of_texts (fun K _ => nameGet_agree hagC (toStr K)) ctx]
    exact hKC
  refine ⟨staticWorld_agree hokC hok' hlwC hlw' hcN hcM hcL hagC hC' hCC hEC.table hwNC hwN' hwKC hwK',
    hK', hN, hM, hL, hag', hagC, hp', hb', hjb', hvw', hEC.agree hcN hlL hagC (.inl hC') hwN', ?_, hok', hlw', hinst', hj', hC', htr, hfl⟩
  exact NameTablesOK.agree hNC hagC hwN' hwK'

#print axioms input_rollback_world

#print axioms finish_idle
#print axioms terms_checkpoint_spec
#print axioms EnvRows.agree
#print axioms arena_drain_from_vals
#print axioms storage_rewind_vals
#print axioms clear_view_current
#print axioms views_begin_current
#print axioms views_commit_current

/-! ### A nested transaction from a fresh input -/

/-- A run of the builder calls `Input::str_name`, `Input::num_name`, `Input::level` and `Input::node`
(`parse.rs`), each node built over well-formed children. -/
inductive BuilderRun : parse.Input → parse.Input → Prop
  | refl (inp : parse.Input) : BuilderRun inp inp
  | strName {inp inp1 inp' : parse.Input} {pre n : U32} {part : Str}
      (h : parse.Input.str_name inp pre part = Result.ok (n, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | numName {inp inp1 inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
      (h : parse.Input.num_name inp pre part = Result.ok (n, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | level {inp inp1 inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
      (h : parse.Input.level inp lv = Result.ok (idx, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | node {inp inp1 inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {raw : RawTerm}
      (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
      (h : parse.Input.node inp nd = Result.ok (idx, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'

/-- Builder calls keep the term-store, environment and name-table invariants and the environment's
journal, extend the term arenas and change nothing but the terms and the environment. -/
theorem builderRun_inv {rows : U32 → Option env.Decl} {inp inp' : parse.Input} {snaps : List env.Environment}
    (hr : BuilderRun inp inp') (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hnt : NameTablesOK inp.env)
    (hj : EnvJournaled inp.env snaps) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvOK inp'.t inp'.env synthetic.Context.LIVE rows ∧ NameTablesOK inp'.env ∧ EnvJournaled inp'.env snaps ∧
      arenaVals inp.t.scope.nodes <+: arenaVals inp'.t.scope.nodes ∧
      arenaVals inp.t.scope.«meta» <+: arenaVals inp'.t.scope.«meta» ∧
      arenaVals inp.t.u.levels <+: arenaVals inp'.t.u.levels ∧
      inp' = { inp with t := inp'.t, env := inp'.env } := by
  induction hr with
  | refl inp => exact ⟨hok, hlw, hinst, hE, hnt, hj, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, rfl⟩
  | strName h r ih =>
    obtain ⟨-, -, -, -, -, -, hnt1, hE1, -⟩ := input_str_name_sound hnt hE h
    unfold parse.Input.str_name at h
    obtain ⟨⟨i, e⟩, hs, h2⟩ := bind_eq_ok h
    cases Result.ok_injective h2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      ih hok hlw hinst hE1 hnt1 (str_name_journaled hj hs)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  | numName h r ih =>
    obtain ⟨-, -, -, -, -, -, hnt1, hE1, -⟩ := input_num_name_sound hnt hE h
    unfold parse.Input.num_name at h
    obtain ⟨⟨i, e⟩, hs, h2⟩ := bind_eq_ok h
    cases Result.ok_injective h2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      ih hok hlw hinst hE1 hnt1 (num_name_journaled hj hs)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  | @level inp inp1 inp' lv idx h r ih =>
    obtain ⟨heq, ht, hok1, hlw1, hinst1, hx, -, hE1⟩ := input_level_sound hok hlw hinst hE h
    have henv : inp1.env = inp.env := by rw [heq]
    rw [← henv] at hnt hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hok1 hlw1 hinst1 hE1 hnt hj
    have hsc : inp1.t.scope = inp.t.scope := by rw [ht]
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, (arenaVals_prefix_of_extends hlw.mem hlw1.mem hx).trans h9, ?_⟩
    · rw [← hsc]
      exact h7
    · rw [← hsc]
      exact h8
    · rw [h10, heq]
  | @node inp inp1 inp' nd idx raw hraw h r ih =>
    obtain ⟨heq, ht, hok1, hlw1, hinst1, hxn, hxm, -, hE1⟩ := input_node_sound hok hlw hinst hE hraw h
    have henv : inp1.env = inp.env := by rw [heq]
    rw [← henv] at hnt hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih hok1 hlw1 hinst1 hE1 hnt hj
    have hu : inp1.t.u = inp.t.u := by rw [ht]
    refine ⟨h1, h2, h3, h4, h5, h6,
      (arenaVals_prefix_of_extends hok.terms.nodesWF hok1.terms.nodesWF hxn).trans h7,
      (arenaVals_prefix_of_extends hok.terms.metasWF hok1.terms.metasWF hxm).trans h8, ?_, ?_⟩
    · rw [← hu]
      exact h9
    · rw [h10, heq]

#print axioms builderRun_inv

theorem input_new_env {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : parse.Input.new threads = Result.ok inp) : env.Environment.new = Result.ok inp.env := by
  unfold parse.Input.new at h
  obtain ⟨t, -, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  iterate 11 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
  cases Result.ok_injective h2
  exact he

/-- A nested transaction over a fresh input, on the path with no batch in flight
(`parse.rs`, `parse/transaction.rs:495-588`): after `Input::new`, a checkpoint, builder calls, an inner
checkpoint, builder calls, the inner commit, builder calls and the rollback of the outer checkpoint, the
input reads the static world it read right after the outer checkpoint, keeps its invariants and is
outside any transaction again. -/
theorem nested_transaction_trace (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {i0 i1 i2 i3 i4 i5 i6 i7 : parse.Input} {cp cq : parse.transaction.Checkpoint} {kn0 kn : nbe.Known}
    (hnew : parse.Input.new threads = Result.ok i0) (hkn0 : nbe.Known.new i0.env i0.context = Result.ok kn0)
    (hc1 : parse.transaction.Input.checkpoint i0 = Result.ok (.Ok cp, i1)) (hb1 : BuilderRun i1 i2)
    (hc2 : parse.transaction.Input.checkpoint i2 = Result.ok (.Ok cq, i3)) (hb2 : BuilderRun i3 i4)
    (hcm : parse.transaction.Input.commit_checkpoint i4 cq = Result.ok (.Ok (), i5)) (hb3 : BuilderRun i5 i6)
    (hrb : parse.transaction.Input.rollback i6 cp = Result.ok (.Ok (), i7))
    (hkn : nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn) :
    staticWorld i7.t i7.env synthetic.Context.LIVE kn = staticWorld i1.t i1.env synthetic.Context.LIVE kn ∧
      nbe.Known.new i7.env synthetic.Context.LIVE = Result.ok kn ∧
      EnvOK i7.t i7.env synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK i7.env ∧
      StoreOK i7.t.u.levels i7.t.scope ∧ LevelArenaWF i7.t.u.levels ∧ InstOK i7.t ∧
      EnvJournaled i7.env List.nil ∧ i7.transaction = none ∧ i7.transaction_failed = false ∧
      i7.pending.val = [] ∧ i7.pending_batch = none ∧ i7.jobs.val = [] := by
  have hArcB : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y) := fun x o back hg => hArc x o back hg
  -- the fresh input
  obtain ⟨hjb0, hp0, hpb0, -, -, htr0, hv0, -, -, -, -, hok0, hlw0, hinst0, -, hE0, -, hnt0, -⟩ :=
    input_new_entry_sound (K := fun _ => False) hnew hkn0
  have hJ0 : EnvJournaled i0.env List.nil := env_new_journaled (input_new_env hnew)
  -- the outer checkpoint
  obtain ⟨f0, hfl0, hfr1, hbg1, hcp1, hvb1, hpar1, -, hpe1, hpb1, -, hjb1⟩ := input_checkpoint_frame hc1
  obtain ⟨hft0, hfe0, hfj0, hfp0, hfpb0, hfv0, hftr0, -⟩ := flush_idle hMapErr hMapErrOk hjb0 hp0 hpb0 hfl0
  rw [hft0] at hfr1
  rw [hfe0] at hbg1
  obtain ⟨hok1, hlw1, hinst1, hcn1, hcm1, hcl1, -, hll1, -⟩ := terms_freeze_ok hok0 hlw0 hinst0 hArcB hfr1
  obtain ⟨hJ1, hag1, hn1, hwN1, hwK1, hC1⟩ := env_begin_journaled hArc hJ0 hnt0.1 hnt0.2.1 hbg1
  have hE1 : EnvOK i1.t i1.env synthetic.Context.LIVE (fun _ => none) :=
    hE0.agree (funext hcn1) hll1 hag1 (.inl hC1) hwN1
  have hnt1 := hnt0.agree hag1 hwN1 hwK1
  obtain ⟨-, hcur1⟩ := views_begin_current hvb1
  have hj1 : i1.jobs.val = [] := by rw [hjb1]; exact hfj0
  have hcurr1 : i1.views.current = none := by rw [hcur1, hfv0]; exact hv0
  -- builder calls inside the outer transaction
  obtain ⟨hok2, hlw2, hinst2, hE2, hnt2, hJ2, hpN2, hpM2, hpL2, heq2⟩ :=
    builderRun_inv hb1 hok1 hlw1 hinst1 hE1 hnt1 hJ1
  have hj2 : i2.jobs.val = [] := by rw [heq2]; exact hj1
  have hp2 : i2.pending.val = [] := by rw [heq2, hpe1]; exact hfp0
  have hpb2 : i2.pending_batch = none := by rw [heq2, hpb1]; exact hfpb0
  have hcurr2 : i2.views.current = none := by rw [heq2]; exact hcurr1
  -- the inner checkpoint
  obtain ⟨f2, hfl2, hfr3, hbg3, -, hvb3, -, -, hpe3, hpb3, -, hjb3⟩ := input_checkpoint_frame hc2
  obtain ⟨hft2, hfe2, hfj2, hfp2, hfpb2, hfv2, -, -⟩ := flush_idle hMapErr hMapErrOk hj2 hp2 hpb2 hfl2
  rw [hft2] at hfr3
  rw [hfe2] at hbg3
  obtain ⟨hok3, hlw3, hinst3, hcn3, hcm3, hcl3, -, hll3, -⟩ := terms_freeze_ok hok2 hlw2 hinst2 hArcB hfr3
  obtain ⟨hJ3, hag3, -, hwN3, hwK3, hC3⟩ := env_begin_journaled hArc hJ2 hnt2.1 hnt2.2.1 hbg3
  have hE3 : EnvOK i3.t i3.env synthetic.Context.LIVE (fun _ => none) :=
    hE2.agree (funext hcn3) hll3 hag3 (.inl hC3) hwN3
  have hnt3 := hnt2.agree hag3 hwN3 hwK3
  have hvN3 := arenaVals_eq_of_cells hok2.terms.nodesWF hok3.terms.nodesWF hcn3
  have hvM3 := arenaVals_eq_of_cells hok2.terms.metasWF hok3.terms.metasWF hcm3
  have hvL3 := arenaVals_eq_of_cells hlw2.mem hlw3.mem hcl3
  obtain ⟨-, hcur3⟩ := views_begin_current hvb3
  have hj3 : i3.jobs.val = [] := by rw [hjb3]; exact hfj2
  have hcurr3 : i3.views.current = none := by rw [hcur3, hfv2]; exact hcurr2
  -- builder calls inside the inner transaction
  obtain ⟨hok4, hlw4, hinst4, hE4, hnt4, hJ4, hpN4, hpM4, hpL4, heq4⟩ :=
    builderRun_inv hb2 hok3 hlw3 hinst3 hE3 hnt3 hJ3
  have hj4 : i4.jobs.val = [] := by rw [heq4]; exact hj3
  have hp4 : i4.pending.val = [] := by rw [heq4, hpe3]; exact hfp2
  have hpb4 : i4.pending_batch = none := by rw [heq4, hpb3]; exact hfpb2
  have hcurr4 : i4.views.current = none := by rw [heq4]; exact hcurr3
  -- the inner commit
  obtain ⟨f4, g4, closes, hfl4, hiff, -, hncl, hct, -, ht5, hp5, hpb5, -, -, -⟩ := input_commit_frame hcm
  obtain ⟨hft4, hfe4, -, hfp4, hfpb4, -, -, -⟩ := flush_idle hMapErr hMapErrOk hj4 hp4 hpb4 hfl4
  have hcl0 : closes = false := by
    cases hc : closes
    · rfl
    · have := (hiff.mp hc).2
      rw [hcurr4] at this
      cases this
  have hg4 := hncl hcl0
  subst hg4
  rw [hfe4] at hct
  obtain ⟨hJ5, hag5, hN5, hK5, hC5⟩ := env_commit_journaled hArc hJ4 hct
  have ht5' : i5.t = i4.t := ht5.trans hft4
  have hwN5 : InMemoryArenaWF i5.env.names := by rw [hN5]; exact hnt4.1
  have hwK5 : InMemoryArenaWF i5.env.name_keys := by rw [hK5]; exact hnt4.2.1
  have hE5 : EnvOK i5.t i5.env synthetic.Context.LIVE (fun _ => none) := by
    rw [ht5']
    exact hE4.agree rfl rfl hag5 (.inr hC5) hwN5
  have hnt5 := hnt4.agree hag5 hwN5 hwK5
  have hok5 : StoreOK i5.t.u.levels i5.t.scope := by rw [ht5']; exact hok4
  have hlw5 : LevelArenaWF i5.t.u.levels := by rw [ht5']; exact hlw4
  have hinst5 : InstOK i5.t := by rw [ht5']; exact hinst4
  -- builder calls after the commit, in the outer transaction
  obtain ⟨hok6, hlw6, hinst6, -, hnt6, hJ6, hpN6, hpM6, hpL6, heq6⟩ :=
    builderRun_inv hb3 hok5 hlw5 hinst5 hE5 hnt5 hJ5
  have hp6 : i6.pending.val = [] := by rw [heq6, hp5]; exact hfp4
  have hpb6 : i6.pending_batch = none := by rw [heq6, hpb5]; exact hfpb4
  have hpN : arenaVals i1.t.scope.nodes <+: arenaVals i6.t.scope.nodes := by
    have h45 : arenaVals i5.t.scope.nodes = arenaVals i4.t.scope.nodes := by rw [ht5']
    have h24 : arenaVals i2.t.scope.nodes <+: arenaVals i4.t.scope.nodes := by rw [← hvN3]; exact hpN4
    have h46 : arenaVals i4.t.scope.nodes <+: arenaVals i6.t.scope.nodes := by rw [← h45]; exact hpN6
    exact (hpN2.trans h24).trans h46
  have hpM : arenaVals i1.t.scope.«meta» <+: arenaVals i6.t.scope.«meta» := by
    have h45 : arenaVals i5.t.scope.«meta» = arenaVals i4.t.scope.«meta» := by rw [ht5']
    have h24 : arenaVals i2.t.scope.«meta» <+: arenaVals i4.t.scope.«meta» := by rw [← hvM3]; exact hpM4
    have h46 : arenaVals i4.t.scope.«meta» <+: arenaVals i6.t.scope.«meta» := by rw [← h45]; exact hpM6
    exact (hpM2.trans h24).trans h46
  have hpL : arenaVals i1.t.u.levels <+: arenaVals i6.t.u.levels := by
    have h45 : arenaVals i5.t.u.levels = arenaVals i4.t.u.levels := by rw [ht5']
    have h24 : arenaVals i2.t.u.levels <+: arenaVals i4.t.u.levels := by rw [← hvL3]; exact hpL4
    have h46 : arenaVals i4.t.u.levels <+: arenaVals i6.t.u.levels := by rw [← h45]; exact hpL6
    exact (hpL2.trans h24).trans h46
  have hn1' : cp.names.val = arenaLen i1.env.names :=
    hn1.trans (arenaLen_agree hnt0.1 hwN1 hag1.2.2.2.2.2.2.1).symm
  have hC0 : i0.env.checking_cache = none := env_new_cache (input_new_env hnew)
  -- the outer rollback
  obtain ⟨hsw, hK7, -, -, -, -, -, hp7, hpb7, hj7, -, hE7, hnt7, hok7, hlw7, hinst7, hJ7, -, htr7, hfl7⟩ :=
    input_rollback_world hArc hMapErr (e0 := i0.env) (snaps := []) hp6 hpb6 hok6 hlw6 hinst6 hnt6.1 hnt6.2.1
      hok1 hlw1 hE1 hnt1 hC1 hpN hpM hpL hcp1 hJ6 hag1 hn1' hkn hrb
  refine ⟨hsw, hK7, hE7, hnt7, hok7, hlw7, hinst7, hJ7, ?_, hfl7, hp7, hpb7, hj7⟩
  rw [htr7, hpar1, hftr0]
  exact htr0

#print axioms nested_transaction_trace
#print axioms input_new_env

end Layered.Check
