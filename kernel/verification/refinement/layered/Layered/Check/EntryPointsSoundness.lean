import Layered.Check.ParseSoundness
import Layered.Check.InstallFrame
import Layered.Check.InductiveEndToEnd
import Layered.Check.CtorFieldsWF
import Layered.Check.CtorWorld
import Layered.Check.QuotientDeclareSound
import Layered.Check.InternName
import Layered.Check.ValidateAll
import Layered.Check.EnvOKSteps
import Layered.Check.NativeAuthorization
import Layered.Check.Scoping
import Layered.Terms.Abstract
import LeapRefinement.Models.Host

/-!
# End-to-End M1 Entry-Point Soundness (`parse::Input` & `declaration::Input`)

This module closes the outer Rust entry-point boundary of the M1 kernel API
(`parse.Input.new`, `parse.Input.str_name`, `parse.Input.num_name`, `parse.Input.level`,
`parse.Input.node`, `declaration.Input.declare`, and `parse.Input.flush`), proving all framing
and batch-execution lemmas directly from `Kernel.Funs` using only explicit per-call contracts
(`poolRunAndWaitLaw`, `catchWorkerLaw`, the `Arc.get_mut` contract `hArcGetMut` already used by
`Leap.Refinement.Terms.arena_freeze_spec`, and the `Result.map_err` settle-batch contract
`hMapErrOk`) — never touching `EndStatement/Statement.lean` and never relying on
`finishBatchLaws` or `submitBatchLaws`.

## Organization

1. **§1 `parse.Input.new`:**
   - `input_new_entry_sound`: establishes initial drained state (`jobs = []`, `pending = []`,
     `pending_batch = none`, `stores = []`, `transaction_failed = false`, `views.current = none`,
     `views.local` empty, `context.live = false`, `generations = 0`, `context.generation = 0`),
     `StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`, `EnvOK` at BOTH
     `inp.context` and `synthetic.Context.LIVE` over empty rows, `KnownOK`, `∀ W' ev', StoreInv`,
     `WorldAgreesC` on `initLogicalWorld`, and `ForallEnv (StepOK Entry.SetSupported) .refl`.
2. **§2 Term / Level / Name Builders (`str_name`, `num_name`, `level`, `node`):**
   - `input_str_name_sound`, `input_num_name_sound`: framing (`inp' = { inp with env := inp'.env }`,
     `DeclsKept`, `NamesGrow`, `NamesKeep`, `NewCells`, `ArenaExtends`), `NameTablesOK`, `EnvOK`,
     and `StoreInv` preservation.
   - `input_level_sound`, `input_node_sound`: framing
     (`inp' = { inp with t := inp'.t }`), `StoreOK`, `LevelArenaWF`, `InstOK`, `ArenaExtends`,
     cell/denotation postconditions, and `EnvOK` preservation.
   - `worldAgreesC_of_builder_step`: automatic `WorldAgreesC` + `DeclStreamStep` preservation
     across pure arena / name-table builder steps.
3. **§3 Arena Freeze/Fork/Rewind, Snapshot Framing, and `submit_jobs` / `submit` / `flush`:**
   - `arena_freeze_ok`, `arena_fork_leased_ok`, `arena_retire_ok`,
     `terms_retire_ok`, `arena_truncate_private_at_base`, `arena_drain_from_private_at_base`,
     `terms_freeze_ok`, `terms_fork_leased_ok`, `terms_rewind_private_at_base`,
     `snapshot_for_checking_framing`, `retire_snapshot_framing`, `finish_framing`.
   - `dispatch_loop_workers_ok`, `submit_jobs_ok`, `builtins_validate_nonreserved_eq`,
     `BatchWorkerInv`, `batchWorkerInv_of_fork`, `batchWorkerInv_step`,
     `finish_batch_metalean_sound`, `submit_ok`, `flush_ok`, and `flush_metalean_sound`:
     composes the full `flush` pipeline directly from `Kernel.Funs`, preserving `StorePoolEntryOK`
     across batches and yielding `DeclMetaleanSound` for every queued safe job.
4. **§4 Declaration Submission (`parse.Input.install`, `finish_package`, `declare_ok_dispatch`,
   Quotients & Inductives):**
   - `signature_into_decl_ok`, `views_context_ok`, `input_install_views_frame`,
     `input_install_safe_ok`, `inductive_add_typed_outer_eq`, `finish_package_ok`,
     `declare_inner_views_frame`, and `declare_ok_dispatch` (taking only `inp.views.current = none`).
   - `quotient_declare_entry_sound`: composes `declare_ok_dispatch_with` +
     `quotient_declare_metalean_sound` + `finish_package_ok`, exporting all chaining fields,
     `EnvOK` at both `LIVE` and `inp'.context`, `NameTablesOK`, `StoreInv`, and the closed
     Metalean typing derivation.
   - `inductive_declare_entry_sound`: composes `declare_ok_dispatch_with` +
     `inductive_add_typed_metalean_sound` + `inductive_add_typed_outer_eq` + `finish_package_ok`,
     exporting all chaining fields and the full `inductive_add_typed_metalean_sound` conclusion.
5. **§5 End-to-End M1 Entry-Point Stream Soundness, Classical Model & Consistency:**
   - `M1Target`, `M1InputCoupled` (pinned directly to `inp.context` with full physical invariants,
     `StorePoolEntryOK`, and settled safe declaration coverage `M1InputCoupled.settled_coverage`),
     `FlushBatchAdmit` / `FlushBatchAdmit.run`, `M1EntryStep` / `M1EntryStep.toDeclStep` (deriving
     `EnvWF`, `InductiveBlockWF`, `WorldAgreesC`, `M1InputCoupled`, `DeclStreamStep`, and
     `ForallEnv (StepOK Entry.SetSupported)` from the Rust entry-point executions and explicit
     per-step binding/type/framing premises — including `hReservedStep`/`hPropProj`/`hHeadTy`,
     `hStoreAuth`/`hAuthEq`/`hCkBridge`, the admission premise `hIndAdmit` and the inductive frames of
     `declareInductive`, and scoping to non-auto-submit safe non-reserved declarations),
     `M1EntryTrace` / `M1EntryTrace.toDeclStream`, `m1_entry_stream_sound`,
     `m1_entry_stream_classical_model_exists`, and `m1_entry_stream_consistent`.
6. **§6 Concrete Compile-Time End-to-End Chaining Tests:**
   - `m1_chain_new_level_node_declare_flush`: compiles an explicit `M1EntryTrace` through
     `new → str_name → level → level → node → node → declare (Definition) → flush` (parameterized
     by the framing/worker obligations `hAuthStr`, `hNoAuth6`, etc.) and proves `M1InputCoupled`,
     `WorldAgreesC`, logical consistency (`E.Con ∧ ¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy`), and settled
     coverage (`∃ occ, T₇.B.resolve nm = some occ`) of the declared definition.
   - `m1_chain_declare_quot_type`: concrete single-step quotient chaining witness exercising
     `M1EntryStep.declareQuotType` through `M1EntryStep.toDeclStep`, mechanically discharging
     `hCkBridge`/`hHeadTy`/`hPropProj`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-! ### 1. `parse.Input.new` Entry-Point Soundness -/

private theorem usize_sub_eq_ok {x y z : Usize} (h : x - y = Result.ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := UScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact ⟨hs.1, by omega⟩

theorem levelArenaWF_of_cells_eq {a a' : verified_arena.Arena level_ast.Univ}
    (hlw : LevelArenaWF a) (hwf' : InMemoryArenaWF a')
    (hcells : ∀ k, arenaCell a' k = arenaCell a k) :
    LevelArenaWF a' :=
  { mem := hwf'
    earlier := fun i u hi => by
      rw [hcells] at hi
      exact hlw.earlier i u hi
    zeroAt0 := by rw [hcells]; exact hlw.zeroAt0 }

theorem arenasOK_of_cells_eq
    {L L' : verified_arena.Arena level_ast.Univ}
    {nodes nodes' : verified_arena.Arena expr_ast.Node}
    {metas metas' : verified_arena.Arena scope_backend.Meta}
    (h : ArenasOK L nodes metas)
    (hwl' : InMemoryArenaWF L') (hwn' : InMemoryArenaWF nodes') (hwm' : InMemoryArenaWF metas')
    (hll' : arenaLen L' = arenaLen L) (hln' : arenaLen nodes' = arenaLen nodes)
    (hlm' : arenaLen metas' = arenaLen metas)
    (hcl' : ∀ k, arenaCell L' k = arenaCell L k)
    (hcn' : ∀ k, arenaCell nodes' k = arenaCell nodes k)
    (hcm' : ∀ k, arenaCell metas' k = arenaCell metas k) :
    ArenasOK L' nodes' metas' := by
  have hfnN : arenaCell nodes' = arenaCell nodes := funext hcn'
  have hfnL : arenaCell L' = arenaCell L := funext hcl'
  refine
    { levelsWF := hwl'
      nodesWF := hwn'
      metasWF := hwm'
      len := by rw [hlm', hln']; exact h.len
      decodes := fun e he => by rw [hfnN]; exact h.decodes e (hln' ▸ he)
      exact := fun e m raw hm hr => by
        rw [hcm'] at hm; rw [hfnN] at hr; exact h.exact e m raw hm hr
      poly := fun e m raw hm hr hp => by
        rw [hcm'] at hm; rw [hfnN] at hr; rw [hfnL]; exact h.poly e m raw hm hr hp
      levelsIn := fun e nd hn => by
        rw [hcn'] at hn; rw [hll']; exact h.levelsIn e nd hn }

private theorem envOK_change_ctx {t : term.Terms} {ev : env.Environment}
    {ctx ctx' : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hRN : ∀ text n, text ∈ reservedTexts → synthetic.resolve ev ctx' text = Result.ok (some n) →
      arenaCell ev.names n.val = some text) :
    EnvOK t ev ctx' rows :=
  { hE with reservedNamed := hRN }

theorem envOK_live_of_nameTablesOK {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (hnt : NameTablesOK ev) :
    EnvOK t ev synthetic.Context.LIVE rows :=
  envOK_change_ctx hE fun text n _ hr => by
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
    obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    exact hnt.2.2.2.2.2.1 text n ho

private theorem nameTablesOK_of_cells_eq {ev ev' : env.Environment}
    (hnt : NameTablesOK ev)
    (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hwn' : InMemoryArenaWF ev'.names) (hwk' : InMemoryArenaWF ev'.name_keys)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hlk' : arenaLen ev'.name_keys = arenaLen ev.name_keys)
    (hcn' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hck' : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    NameTablesOK ev' := by
  obtain ⟨hwn, hwk, hlen, hroot, hempty, hng, hig, hkey, hdisp⟩ := hnt
  have hNG : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  have hIG : ∀ k, internGet ev' k = internGet ev k := fun k => by unfold internGet; rw [hi]
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev'.names i = Result.ok (arenaCell ev'.names i.val) := by
      rw [arena_try_get_eq_append i hwn', arenaCell_eq_append hwn']
    have h2 : verified_arena.Arena.try_get ev.names i = Result.ok (arenaCell ev.names i.val) := by
      rw [arena_try_get_eq_append i hwn, arenaCell_eq_append hwn]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcn']
  have hJD : ∀ pre a, joinDisplay ev' pre a = joinDisplay ev pre a := by
    intro pre a
    unfold joinDisplay
    by_cases hp : pre = 0#u32
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hcast : ∀ i1 : Usize,
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i1 =
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i1 := hIdxN
      congr 1; funext i1; rw [hcast i1]
  have hKD : ∀ k, keyDisplay ev' k = keyDisplay ev k := by
    intro k; cases k <;> simp only [keyDisplay, hJD]
  refine ⟨hwn', hwk', by rw [hln', hlk']; exact hlen,
    by rw [hck']; exact hroot, by rw [hcn']; exact hempty,
    fun q n hq => by rw [hcn']; exact hng q n (hNG q ▸ hq),
    fun k n hk => by rw [hck']; exact hig k n (hIG k ▸ hk),
    fun i k hc => by rw [hck'] at hc; obtain ⟨n, hn, h0⟩ := hkey i k hc; exact ⟨n, hn, (hIG k).trans h0⟩,
    fun i k hpos hc => by
      rw [hck'] at hc
      obtain ⟨d, hd, h0⟩ := hdisp i k hpos hc
      exact ⟨d, (hKD k).trans hd, by rw [hcn']; exact h0⟩⟩

theorem flushNameTablesOK_of_cells_eq {ev ev' : env.Environment}
    (hnt : FlushNameTablesOK ev)
    (hm : ev'.name_map = ev.name_map)
    (hwn' : InMemoryArenaWF ev'.names) (hwk' : InMemoryArenaWF ev'.name_keys)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hlk' : arenaLen ev'.name_keys = arenaLen ev.name_keys)
    (hcn' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hck' : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    FlushNameTablesOK ev' := by
  obtain ⟨hwn, hwk, hlen, hroot, hempty, hng, hdisp⟩ := hnt
  have hNG : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev'.names i = Result.ok (arenaCell ev'.names i.val) := by
      rw [arena_try_get_eq_append i hwn', arenaCell_eq_append hwn']
    have h2 : verified_arena.Arena.try_get ev.names i = Result.ok (arenaCell ev.names i.val) := by
      rw [arena_try_get_eq_append i hwn, arenaCell_eq_append hwn]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcn']
  have hJD : ∀ pre a, joinDisplay ev' pre a = joinDisplay ev pre a := by
    intro pre a
    unfold joinDisplay
    by_cases hp : pre = 0#u32
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hcast : ∀ i1 : Usize,
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names i1 =
          verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i1 := hIdxN
      congr 1; funext i1; rw [hcast i1]
  have hKD : ∀ k, keyDisplay ev' k = keyDisplay ev k := by
    intro k; cases k <;> simp only [keyDisplay, hJD]
  refine ⟨hwn', hwk', by rw [hln', hlk']; exact hlen,
    by rw [hck']; exact hroot, by rw [hcn']; exact hempty,
    fun q n hq => by rw [hcn']; exact hng q n (hNG q ▸ hq),
    fun i k hpos hc => by
      rw [hck'] at hc
      obtain ⟨d, hd, h0⟩ := hdisp i k hpos hc
      exact ⟨d, (hKD k).trans hd, by rw [hcn']; exact h0⟩⟩

private theorem envOK_of_cells_eq {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows)
    (hdecls : ev'.decls = ev.decls) (hnm : ev'.name_map = ev.name_map)
    (hcc : ev'.checking_cache = ev.checking_cache)
    (hwn' : InMemoryArenaWF ev'.names)
    (hln' : arenaLen ev'.names = arenaLen ev.names)
    (hcnE' : ∀ k, arenaCell ev'.names k = arenaCell ev.names k)
    (hcnT' : ∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k)
    (hllT' : arenaLen t'.u.levels = arenaLen t.u.levels) :
    EnvOK t' ev' ctx rows := by
  have hfnN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes := funext hcnT'
  have hResEq : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve env.Environment.impl.name_map
    rw [hnm]
  refine
    { table :=
        { map := fun n => by unfold Leap.EndStatement.lookupDeclInMap; rw [hdecls]; exact hE.table.map n
          names := hE.table.names
          dense := fun c ds hc => hE.table.dense c ds (hcc ▸ hc)
          metaAbsent := fun c ms hc => hE.table.metaAbsent c ms (hcc ▸ hc)
          metaClass := fun c ms hc => hE.table.metaClass c ms (hcc ▸ hc)
          metaNonrec := fun c ms hc => hE.table.metaNonrec c ms (hcc ▸ hc)
          metaPresent := fun c ms hc => hE.table.metaPresent c ms (hcc ▸ hc) }
      tyClosed := fun n d hd => by
        obtain ⟨raw, hr, hb⟩ := hE.tyClosed n d hd
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      valueClosed := fun n d val hints hd hk => by
        obtain ⟨raw, hr, hb⟩ := hE.valueClosed n d val hints hd hk
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr' => by
        obtain ⟨raw, hr, hb⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr'
        exact ⟨raw, by rw [hfnN]; exact hr, hb⟩
      resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
        rw [hllT']; exact hE.resLevel n d np ni ctors rec refl nst all res idx hd hk
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht => hE.reservedSafe n d text hd (by rw [← hcnE']; exact hc) ht
      reservedNamed := fun text n ht hr => by
        rw [hcnE']; exact hE.reservedNamed text n ht ((hResEq text).symm.trans hr)
      rowsNamed := fun n d hd => by rw [hln']; exact hE.rowsNamed n d hd
      namesWF := hwn'
      quotKind := hE.quotKind }

private theorem array_repeat_none_index {n idx : Usize} {res : Option U32}
    (h : Array.index_usize (Array.repeat n (none : Option U32)) idx = Result.ok res) :
    res = none := by
  have hget : (Array.repeat n (none : Option U32)).val[idx.val]? = some res := by
    unfold Array.index_usize at h
    split at h
    · simp at h
    · rename_i v hv
      cases Result.ok_injective h
      exact hv
  rw [Array.repeat_val, List.getElem?_replicate] at hget
  split at hget
  · exact (Option.some.inj hget).symm
  · cases hget

private theorem synthetic_resolve_repeat_none {ev : env.Environment} {ctx : synthetic.Context}
    (hlive : ctx.live = false) (hnames : ctx.names = Array.repeat 120#usize none)
    {text : Str} {res : Option U32}
    (h : synthetic.resolve ev ctx text = Result.ok res) :
    res = none := by
  unfold synthetic.resolve at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  rw [hlive] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases o with
  | none =>
    unfold core.option.Option.and_then at h
    exact (Result.ok_injective h).symm
  | some idx =>
    unfold core.option.Option.and_then
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at h
    dsimp only at h
    rw [hnames] at h
    exact array_repeat_none_index h

private theorem synthetic_resolve_eq_context_new_call {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) 120#usize} {k0 : nbe.Known} {text : Str} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

private theorem knownOK_of_context_new {ev : env.Environment} {gen : U64}
    {names : Array (Option U32) 120#usize} {c : synthetic.Context}
    (hc : synthetic.Context.new gen names = Result.ok c) :
    c.live = false ∧ c.generation = gen ∧ c.names = names ∧ KnownOK ev c c.known ∧
    synthetic.resolve ev c nbe.EAGER_REDUCE_NAME = Result.ok c.known.eager_reduce ∧
    synthetic.resolve ev c (toStr "And") = Result.ok c.known.and := by
  unfold synthetic.Context.new at hc
  obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  unfold nbe.Known.resolved at hk0
  obtain ⟨o0, ho0, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o1, ho1, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o2, ho2, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o3, ho3, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o4, ho4, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o5, ho5, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o6, ho6, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o7, ho7, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o8, ho8, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o9, ho9, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o10, ho10, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o11, ho11, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o12, ho12, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o13, ho13, hk0⟩ := bind_eq_ok hk0
  cases Result.ok_injective hk0
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro slot text hmem
    simp only [knownSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [synthetic_resolve_eq_context_new_call]; exact ho0
    · rw [synthetic_resolve_eq_context_new_call]; exact ho1
    · rw [synthetic_resolve_eq_context_new_call]; exact ho2
    · rw [synthetic_resolve_eq_context_new_call]; exact ho3
    · rw [synthetic_resolve_eq_context_new_call]; exact ho4
    · rw [synthetic_resolve_eq_context_new_call]; exact ho5
    · rw [synthetic_resolve_eq_context_new_call]; exact ho6
    · rw [synthetic_resolve_eq_context_new_call]; exact ho7
    · rw [synthetic_resolve_eq_context_new_call]; exact ho8
    · rw [synthetic_resolve_eq_context_new_call]; exact ho9
    · rw [synthetic_resolve_eq_context_new_call]; exact ho10
    · rw [synthetic_resolve_eq_context_new_call]; exact ho11
  · rw [synthetic_resolve_eq_context_new_call]; exact ho12
  · rw [synthetic_resolve_eq_context_new_call]; exact ho13

private theorem arena_default_wf_local {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ arenaLen a = 0 ∧ (∀ k, arenaCell a k = none) := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  cases Result.ok_injective h
  unfold storage.Base.new at hb
  cases Result.ok_injective hb
  have hwf : InMemoryArenaWF
      { base := { flat := none, values := alloc.vec.Vec.new α, len := 0#usize },
        tail := alloc.vec.Vec.new α, «private» := false, leases := 0#usize } :=
    ⟨rfl, rfl, by simp [arenaLen, alloc.vec.Vec.new]⟩
  refine ⟨hwf, rfl, fun k => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.vec.Vec.new]

private theorem cache_default_empty {c : verified_cache.Cache}
    (h : verified_cache.Cache.Insts.CoreDefaultDefault.default = Result.ok c) :
    c.data.contents.entries = [] := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rfl

theorem cache_release_empty {c c' : verified_cache.Cache}
    (h : verified_cache.Cache.release c = Result.ok c') :
    c'.data.contents.entries = [] := by
  unfold verified_cache.Cache.release at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMap.clear at hcl
    cases Result.ok_injective hcl
    rfl
  · obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl

theorem cache_has_of_empty {c : verified_cache.Cache} (he : c.data.contents.entries = [])
    {a b d r : U32} (hc : CacheHas c a b d r) : False := by
  obtain ⟨k, _, hl⟩ := hc
  simp [KernelModel.FiniteMap.lookup, he] at hl

theorem terms_new_invariants {t : term.Terms}
    (ht : term.Terms.new = Result.ok t) :
    StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
    (∀ k, arenaCell t.scope.nodes k = none) ∧
    (∀ k, arenaCell t.u.levels k = inputNewSrcLevels k) := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨st, hst, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  obtain ⟨hm, hhm, ht⟩ := bind_eq_ok ht
  obtain ⟨vp0, hvp0, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  have hvp0E : vp0.val = [] := by
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvp0
    cases Result.ok_injective hvp0
    rfl
  have hlw : LevelArenaWF u.levels := universes_default_wf hu
  have huCells : ∀ k, arenaCell u.levels k = inputNewSrcLevels k := by
    intro k
    cases k with
    | zero => exact hlw.zeroAt0
    | succ k' =>
      simp only [inputNewSrcLevels]
      unfold term.Universes.Insts.CoreDefaultDefault.default at hu
      obtain ⟨al, hal, hu⟩ := bind_eq_ok hu
      obtain ⟨im, _, hu⟩ := bind_eq_ok hu
      obtain ⟨⟨_, u1⟩, hlv, hu⟩ := bind_eq_ok hu
      cases Result.ok_injective hu
      obtain ⟨hwf0, hlen0, hnone0⟩ := arena_default_wf_local hal
      unfold term.Universes.level at hlv
      obtain ⟨⟨i0, al1, im1⟩, hlv1, hlv⟩ := bind_eq_ok hlv
      obtain ⟨i1, hi1, hlv⟩ := bind_eq_ok hlv
      cases (Prod.mk.inj (Result.ok_injective hlv)).2
      cases hi0 : i0 with
      | none =>
        rw [hi0] at hi1
        simp [core.option.Option.expect, ofOption] at hi1
      | some idx0 =>
        rw [hi0] at hlv1
        unfold verified_level_store.intern at hlv1
        obtain ⟨len0, hlenVal, hlv1⟩ := bind_eq_ok hlv1
        have hlen0Val : len0.val = 0 := (arena_len_spec hlenVal).trans hlen0
        obtain ⟨bfits, _, hlv1⟩ := bind_eq_ok hlv1
        split at hlv1
        · obtain ⟨o, _, hlv1⟩ := bind_eq_ok hlv1
          obtain ⟨s, hs, hlv1⟩ := bind_eq_ok hlv1
          have hsInl : s = Sum.inl () := by
            cases o with
            | none => exact (Result.ok_injective hs).symm
            | some idx =>
              simp only [lift, bind_ok] at hs
              obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
              have ho1None : o1 = none := by
                have htg := arena_try_get ho1 hwf0
                rw [hnone0] at htg; exact htg
              rw [ho1None] at hs
              obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs1
              exact (Result.ok_injective hs).symm
          simp only [hsInl] at hlv1
          split at hlv1
          · cases (Prod.mk.inj (Result.ok_injective hlv1)).1
          · simp only [lift, bind_ok] at hlv1
            split at hlv1
            · cases (Prod.mk.inj (Result.ok_injective hlv1)).1
            · obtain ⟨al2, hal2, hlv1⟩ := bind_eq_ok hlv1
              obtain ⟨_, _, hlv1⟩ := bind_eq_ok hlv1
              have hinj := Result.ok_injective hlv1
              simp only [Prod.mk.injEq] at hinj
              obtain ⟨_, rfl, _⟩ := hinj
              have hbd : arenaLen al + 1 ≤ Usize.max + 1 := by rw [hlen0]; omega
              obtain ⟨_, _, _, _, hpushGt⟩ := arena_push_spec hwf0 hbd hal2
              rw [hpushGt (k' + 1) (by omega)]
              exact hnone0 (k' + 1)
        · cases (Prod.mk.inj (Result.ok_injective hlv1)).1
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hst
  obtain ⟨an, han, hst⟩ := bind_eq_ok hst
  obtain ⟨am, ham, hst⟩ := bind_eq_ok hst
  obtain ⟨th, _, hst⟩ := bind_eq_ok hst
  obtain ⟨cfn, hcfn, hst⟩ := bind_eq_ok hst
  cases Result.ok_injective hst
  obtain ⟨hwn, hln, hnn⟩ := arena_default_wf_local han
  obtain ⟨hwm, hlm, hnm⟩ := arena_default_wf_local ham
  have hfnE := cache_default_empty hcfn
  have hhmE : hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  let sc0 : scope_backend.Storage :=
    { nodes := an, «meta» := am, hints := th, free_names := cfn,
      subst_cache := cfn, abstract_cache := cfn, block_cache := cfn,
      values := alloc.vec.Vec.new U32, base_len := 0#usize }
  have hTSOK : TermStoreOK u.levels sc0 :=
    { levelsWF := hlw.mem
      nodesWF := hwn
      metasWF := hwm
      len := by simp [sc0, hln, hlm]
      decodes := fun e he => by simp [sc0, hln] at he
      exact := fun e m _ hm _ => by simp [sc0, hnm] at hm
      poly := fun e m _ hm _ _ => by simp [sc0, hnm] at hm
      levelsIn := fun i nd hi => by simp [sc0, hnn] at hi }
  have hSOK : StoreOK u.levels sc0 :=
    { terms := hTSOK
      freeNames := ⟨fun _ _ hc => (cache_has_of_empty hfnE hc).elim,
                    fun e _ hc => by simp [sc0, hnn] at hc⟩
      abstracts := fun _ _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      substs := fun _ _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      blocks := fun _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      values := fun _ hmem => by cases hmem }
  let t0 : term.Terms :=
    { scope := sc0, u := u, instantiated := hm,
      instance_params := vp0, instance_levels := vp0 }
  have hInst : InstOK t0 := by
    refine ⟨[], by simp [t0, hvp0E], fun e r hl => ?_⟩
    simp [t0, KernelModel.FiniteMap.lookup, hhmE] at hl
  exact ⟨hSOK, hlw, hInst, hnn, huCells⟩

private theorem storage_map_default_empty {K V : Type}
    {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) :
    m.flat = none ∧ m.«local».contents.entries = [] ∧ m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl, rfl⟩

private theorem env_new_invariants {e : env.Environment} {t : term.Terms}
    (he : env.Environment.new = Result.ok e) :
    EnvOK t e synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK e ∧
    (∀ q n, nameGet e q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32) := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  obtain ⟨a0, ha0, he⟩ := bind_eq_ok he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨mInt, hmInt, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
  obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  have ha0Eq : a0 = toStr "" := by
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at ha0
    cases Result.ok_injective ha0
    rfl
  subst ha0Eq
  unfold env.Environment.name_map_mut at hnm
  obtain ⟨⟨lab, lab1⟩, _, hnm⟩ := bind_eq_ok hnm
  obtain ⟨⟨m1', mkBack⟩, hmk, hnm⟩ := bind_eq_ok hnm
  unfold alloc.sync.Arc.make_mut at hmk
  have hmkEq := Result.ok_injective hmk
  simp only [Prod.mk.injEq] at hmkEq
  obtain ⟨rfl, rfl⟩ := hmkEq
  have hnmEq := Result.ok_injective hnm
  simp only [Prod.mk.injEq] at hnmEq
  obtain ⟨rfl, rfl⟩ := hnmEq
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨ad, had, he0⟩ := bind_eq_ok he0
  obtain ⟨an, han, he0⟩ := bind_eq_ok he0
  obtain ⟨anm, hanm, he0⟩ := bind_eq_ok he0
  obtain ⟨ank, hank, he0⟩ := bind_eq_ok he0
  obtain ⟨ani, hani, he0⟩ := bind_eq_ok he0
  obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
  obtain ⟨ml, _, he0⟩ := bind_eq_ok he0
  obtain ⟨ow, _, he0⟩ := bind_eq_ok he0
  have he0Eq := Result.ok_injective he0
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hocc
  cases Result.ok_injective hocc
  unfold alloc.sync.Arc.default at had hanm
  dsimp only [storage.Map.Insts.CoreDefaultDefault] at had hanm
  obtain ⟨hdF, hdE, _⟩ := storage_map_default_empty had
  obtain ⟨hnmF, hnmE, _⟩ := storage_map_default_empty hanm
  obtain ⟨hniF, hniE, _⟩ := storage_map_default_empty hani
  rw [← he0Eq] at ha1 ha2 hmInt hm2
  obtain ⟨hwn0, hln0, _⟩ := arena_default_wf_local han
  obtain ⟨hwk0, hlk0, hnoneK0⟩ := arena_default_wf_local hank
  obtain ⟨hwn1, _, hln1, hpushN0, _⟩ := arena_push_spec hwn0 (by rw [hln0]; omega) ha1
  obtain ⟨hwk1, _, hlk1, hpushK0, hpushKGt⟩ := arena_push_spec hwk0 (by rw [hlk0]; omega) ha2
  rw [hln0] at hpushN0 hln1
  rw [hlk0] at hpushK0 hpushKGt hlk1
  let eFinal : env.Environment := { e0 with
    names := a1, name_keys := a2, name_intern := mInt, name_map := m2,
    checking_cache := none, names_ledger := { e0.names_ledger with label := lab }, last_label := lab1 }
  have heFinalDecls : eFinal.decls = ad := by dsimp [eFinal]; rw [← he0Eq]
  have hTableEmpty : EnvRows eFinal (fun _ => none) :=
    { map := fun n => by
        unfold Leap.EndStatement.lookupDeclInMap
        rw [heFinalDecls]
        unfold storage.Map.get
        simp only [hdF]
        unfold std.collections.hash.map.HashMap.get
        rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩]
        simp [hdE]
      names := fun _ _ h => by cases h
      dense := fun _ _ hcc => by cases hcc
      metaAbsent := fun _ _ hcc => by cases hcc
      metaClass := fun _ _ hcc => by cases hcc
      metaNonrec := fun _ _ hcc => by cases hcc
      metaPresent := fun _ _ hcc => by cases hcc }
  have hNameGet : ∀ q n, nameGet eFinal q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
    intro q n hq
    unfold nameGet at hq
    dsimp only [eFinal] at hq
    rw [show alloc.sync.Arc.deref m2 = m2 from rfl,
      map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
        (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hm2 q] at hq
    by_cases hqq : q = toStr ""
    · subst hqq
      simp only [ite_true] at hq
      exact ⟨rfl, (Option.some.inj (Result.ok_injective hq)).symm⟩
    · simp only [hqq, ite_false] at hq
      exfalso
      unfold storage.Map.get at hq
      simp only [hnmF] at hq
      unfold std.collections.hash.map.HashMap.get at hq
      rw [KernelModel.search_spec _ _ (fun x : alloc.sync.Arc Str => x)
        ⟨fun _ => rfl, fun a b => by rw [lawfulEq_str a b]; congr 2⟩] at hq
      simp [hnmE] at hq
  have hInternGet : ∀ k n, internGet eFinal k = Result.ok (some n) ↔ k = env.NameKey.Root ∧ n = 0#u32 := by
    intro k n
    unfold internGet
    dsimp only [eFinal]
    rw [map_get_insert _ _ _ _ _ _ env.NameKey.Insts.CoreCloneClone lawfulEq_nameKey
      (B := core.borrow.Borrow.Blanket env.NameKey) (f := id) (fun _ => rfl) lawfulEq_nameKey hmInt k]
    constructor
    · intro hk
      by_cases hkr : k = env.NameKey.Root
      · subst hkr
        simp at hk
        exact ⟨rfl, hk.symm⟩
      · simp [hkr] at hk
        exfalso
        unfold storage.Map.get at hk
        simp only [hniF] at hk
        unfold std.collections.hash.map.HashMap.get at hk
        rw [KernelModel.search_spec _ _ id
          ⟨fun _ => rfl, fun a b => by rw [lawfulEq_nameKey a b]; congr 2⟩] at hk
        simp [hniE] at hk
    · rintro ⟨rfl, rfl⟩
      simp
  change EnvOK t eFinal synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK eFinal ∧
    (∀ q n, nameGet eFinal q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32)
  refine ⟨?_, ?_, hNameGet⟩
  · refine
      { table := hTableEmpty
        tyClosed := fun _ _ h => by cases h
        valueClosed := fun _ _ _ _ h => by cases h
        rhsClosed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
        resLevel := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
        ctorFields := fun _ _ _ _ _ h => by cases h
        reservedSafe := fun _ _ _ h => by cases h
        reservedNamed := fun text n _ hr => by
          rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
          obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          obtain ⟨rfl, rfl⟩ := hNameGet text n ho
          exact hpushN0
        rowsNamed := fun _ _ h => by cases h
        namesWF := hwn1
        quotKind := fun _ _ _ h => by cases h }
  · refine ⟨hwn1, hwk1, by rw [hln1, hlk1], hpushK0, hpushN0, ?_, ?_, ?_, ?_⟩
    · intro q n hq
      obtain ⟨rfl, rfl⟩ := hNameGet q n hq
      exact hpushN0
    · intro k n hk
      obtain ⟨rfl, rfl⟩ := (hInternGet k n).mp hk
      exact hpushK0
    · intro i k hk
      cases i with
      | zero =>
        rw [hpushK0] at hk
        cases Option.some.inj hk
        exact ⟨0#u32, rfl, (hInternGet .Root 0#u32).mpr ⟨rfl, rfl⟩⟩
      | succ i' =>
        rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
        cases hk
    · intro i k hpos hk
      cases i with
      | zero => omega
      | succ i' =>
        rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
        cases hk

/-- **§1 Headline Theorem (`parse.Input.new` Entry-Point Soundness):**
`parse.Input.new threads = Result.ok inp` produces a drained `parse.Input` with full physical
invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK` at BOTH `inp.context` and
`synthetic.Context.LIVE`, `KnownOK` at `inp.context`, `NameTablesOK`, `StoreInv`) and
couples directly to `initLogicalWorld` at `inp.context` with `WorldAgreesC` and
`ForallEnv (StepOK Entry.SetSupported)`. -/
theorem input_new_entry_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.jobs.val = [] ∧
    inp.pending.val = [] ∧
    inp.pending_batch = none ∧
    inp.stores.val = [] ∧
    inp.transaction_failed = false ∧
    inp.transaction = none ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.context.live = false ∧
    inp.generations = 0#u64 ∧
    inp.context.generation = 0#u64 ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    EnvOK inp.t inp.env inp.context (fun _ => none) ∧
    EnvOK inp.t inp.env synthetic.Context.LIVE (fun _ => none) ∧
    KnownOK inp.env inp.context inp.context.known ∧
    NameTablesOK inp.env ∧
    (∀ W' ev', StoreInv W' Ghost.init inp.checks ev') ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) ∧
    (initLogicalWorld inputNewSrcLevels).nodes = arenaCell inp.t.scope.nodes ∧
    (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (initLogicalWorld inputNewSrcLevels).E.as ⟶
        (initLogicalWorld inputNewSrcLevels).E.as) := by
  have hWA := input_new_worldAgreesC (K := K) hnew hkn
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, hs, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
  obtain ⟨hm, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨hm1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨f, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have hmvCur : mv.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash mv.«local» = Result.ok 0#usize := by
    unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
    obtain ⟨m, hm, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨o, ho, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    cases Result.ok_injective hmv
    unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
    obtain ⟨hmF, hmE, _⟩ := storage_map_default_empty hm
    refine ⟨(Result.ok_injective ho).symm, ?_⟩
    unfold storage.Map.impl.len std.collections.hash.map.HashMap.len
    simp [hmF, hmE, core.option.Option.is_none]
    rfl
  obtain ⟨hclive, hcgen, hcnames, hKnownOK, _, _⟩ := knownOK_of_context_new (ev := e) hc
  obtain ⟨hok, hlw, hinst, hnd0, hlv0⟩ := terms_new_invariants ht
  obtain ⟨hELive, hnt, _⟩ := env_new_invariants (t := t) he
  have hECtx : EnvOK t e c (fun _ => none) :=
    envOK_change_ctx hELive fun text n _ hr => by
      cases synthetic_resolve_repeat_none hclive hcnames hr
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmvCur.1, hmvCur.2, hclive, rfl, hcgen, hok, hlw, hinst, hECtx, hELive,
    hKnownOK, hnt, fun W' ev' => (store_default_inv hs).1, hWA, ?_, ?_, .refl⟩
  · funext k; exact (hnd0 k).symm
  · funext k; exact (hlv0 k).symm

/-! ### 2. Term / Level / Name Builder Entry Points (`str_name`, `num_name`, `level`, `node`) -/

private theorem storeInv_of_same_rows {W : World} {G : Ghost} {s : nbe.Store}
    {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    have h2 := (contains_decl_rows hE'.table hb).mpr h1
    rwa [h2] at hb

/-- `parse.Input.str_name` frames all non-environment fields, keeps `DeclsKept`, preserves
`NameTablesOK`, `EnvOK`, `StoreInv`, and extends `env.names`. -/
theorem input_str_name_sound {inp inp' : parse.Input} {pre n : U32} {part : Str}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    (∀ W G, StoreInv W G inp.checks inp.env → StoreInv W G inp'.checks inp'.env) := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hnt', _, _, _⟩ := str_name_tables hnt hs
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hs
  have hE' := hE.intern hk hg hkeep hc
  exact ⟨rfl, hk, hg, hkeep, hc, (hkeep hE.namesWF).2, hnt', hE',
    fun _ _ hst => storeInv_of_same_rows hst hE hE'⟩

/-- `parse.Input.num_name` frames all non-environment fields, keeps `DeclsKept`, preserves
`NameTablesOK`, `EnvOK`, `StoreInv`, and extends `env.names`. -/
theorem input_num_name_sound {inp inp' : parse.Input} {pre n : U32}
    {part : num_bigint.biguint.BigUint} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    (∀ W G, StoreInv W G inp.checks inp.env → StoreInv W G inp'.checks inp'.env) := by
  unfold parse.Input.num_name env.Environment.num_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hnt', _, _, _⟩ := intern_name_tables hnt hs
  have hk := intern_name_kept hs
  have hg := intern_name_grow hs
  have hkeep := intern_name_keep hs
  have hc := intern_name_cells hs
  have hE' := hE.intern hk hg hkeep hc
  exact ⟨rfl, hk, hg, hkeep, hc, (hkeep hE.namesWF).2, hnt', hE',
    fun _ _ hst => storeInv_of_same_rows hst hE hE'⟩

/-- `parse.Input.level` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.u.levels`, and installs `lv` at `idx`. -/
theorem input_level_sound {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with u := inp'.t.u } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
    arenaCell inp'.t.u.levels idx.val = some lv ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have hStep : term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.level at h
    cases lv with
    | Zero =>
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Param nm =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Succ _ | Max _ _ | IMax _ _ =>
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
  obtain ⟨hl, hinp'⟩ := hStep
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  refine ⟨hinp', ht', hok', hlw', hinst', hxL, hcell, ?_⟩
  rw [hinp']
  exact hE.grow (by rw [hsc]; exact ArenaExtends.refl _) hlw.mem hlw'.mem hxL

/-- `parse.Input.node` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.scope.nodes` and `t.scope.meta`, and denotes `raw` at `idx`. -/
theorem input_node_sound {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    {raw : RawTerm} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with scope := inp'.t.scope } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
    ArenaExtends inp.t.scope.«meta» inp'.t.scope.«meta» ∧
    RawTermDenotes (arenaCell inp'.t.scope.nodes) idx raw ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have hStep : term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.node at h
    cases nd with
    | Const _ _ | Proj _ _ _ =>
      simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
  obtain ⟨hn, hinp'⟩ := hStep
  obtain ⟨hok', hxN, huEq, hden⟩ := terms_node_store_ok hok hraw hn
  obtain ⟨_, _, _, _, hxM, _⟩ := terms_node_spec hok.terms.wf hn
  have hsc : inp'.t = { inp.t with scope := inp'.t.scope } := terms_node_scope hn
  have hinst' : InstOK inp'.t := by
    obtain ⟨vals, hv, hc⟩ := hinst
    refine ⟨vals, ?_, ?_⟩
    · rw [hsc]; exact hv
    · rw [hsc]; exact hc.mono hxN (ArenaExtends.refl _)
  refine ⟨hinp', hsc, hok', by rw [huEq]; exact hlw, hinst', hxN, hxM, hden, ?_⟩
  rw [hinp']
  exact hE.grow hxN hlw.mem (by rw [huEq]; exact hlw.mem) (by rw [huEq]; exact ArenaExtends.refl _)

private theorem staticWorld_decl_of_envOK_local {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {d : DeclInfo}
    (hd : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ dRaw, rows n = some dRaw ∧ d = declInfo dRaw := by
  classical
  simp only [staticWorld] at hd
  split at hd
  · rename_i hex
    cases Option.some.inj hd
    obtain ⟨r, hr, hok⟩ := bind_eq_ok hex.choose_spec
    cases r with
    | Err e =>
      obtain ⟨e1, _, hok2⟩ := bind_eq_ok hok
      cases Result.ok_injective hok2
    | Ok dRaw =>
      have hdEq : dRaw = hex.choose := core.result.Result.Ok.inj (Result.ok_injective hok)
      rw [hdEq] at hr
      exact ⟨hex.choose, (env_get_rows hE.table n hex.choose).mp hr, rfl⟩
  · cases hd

private theorem cRowEdge_back_of_envOK {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n m : U32} (he : CRowEdge (staticWorld t₁ ev₁ ctx kn) n m) :
    CRowEdge (staticWorld t₀ ev₀ ctx kn) n m := by
  have hxNode : ∀ e nd, (staticWorld t₀ ev₀ ctx kn).node e = some nd →
      (staticWorld t₁ ev₁ ctx kn).node e = some nd := fun e nd h => hxN e.val nd h
  have hRowOf : ∀ k d, (staticWorld t₀ ev₀ ctx kn).decl k = some d →
      ∃ dRaw, rows k = some dRaw ∧ d = declInfo dRaw := fun k d hd =>
    staticWorld_decl_of_envOK_local hE₀ hd
  cases he with
  | ty hd htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.tyClosed n dRaw hr
    exact .ty hd₀ (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | defVal hd hs hk htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.valueClosed n dRaw _ _ hr hk
    exact .defVal hd₀ hs hk (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | recRuleCtor hd hk hmem =>
    exact .recRuleCtor ((hDeclEq n).symm.trans hd) hk hmem
  | recRuleRhs hd hk hmem htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.rhsClosed n dRaw _ _ _ _ _ _ _ _ hr hk hmem
    exact .recRuleRhs hd₀ hk hmem (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | ctorInduct hd hk => exact .ctorInduct ((hDeclEq n).symm.trans hd) hk
  | recInduct hd hk => exact .recInduct ((hDeclEq n).symm.trans hd) hk
  | indCtor hd hk hmem => exact .indCtor ((hDeclEq n).symm.trans hd) hk hmem
  | indAll hd hk hmem => exact .indAll ((hDeclEq n).symm.trans hd) hk hmem

private theorem cFootprint_back_of_envOK {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g : GenContextC} {K : U32 → Prop}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n : U32} (hfp : CFootprint (staticWorld t₁ ev₁ ctx kn) g K n) :
    CFootprint (staticWorld t₀ ev₀ ctx kn) g K n := by
  induction hfp with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ hedge ih => exact .step ih (cRowEdge_back_of_envOK hE₀ hDeclEq hxN hedge)

/-- Preserves `WorldAgreesC` and yields a reflexive `DeclStreamStep` across any pure
arena / name-table builder step (`str_name`, `num_name`, `level`, `node`) that leaves `decls`
and `authorized` unchanged and preserves `Known`. -/
theorem worldAgreesC_of_builder_step {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hL₀ : WorldAgreesC (staticWorld t₀ ev₀ ctx kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell t₀.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell t₀.u.levels)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hAuthEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).authorized n = (staticWorld t₀ ev₀ ctx kn).authorized n)
    (hNatOpEq : ∀ n op, (staticWorld t₁ ev₁ ctx kn).decl n ≠ none →
      (staticWorld t₁ ev₁ ctx kn).natOp n = some op → (staticWorld t₀ ev₀ ctx kn).natOp n = some op)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hkm₁ : GenKnownMatch (staticWorld t₁ ev₁ ctx kn) g₀) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
      (arenaCell t₁.scope.nodes) (arenaCell t₁.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
    WorldAgreesC (staticWorld t₁ ev₁ ctx kn) g₀ K₀ L₁ ∧
    ∃ st : DeclStreamStep ⟨staticWorld t₀ ev₀ ctx kn, g₀, K₀, L₀⟩
        ⟨staticWorld t₁ ev₁ ctx kn, g₀, K₀, L₁⟩,
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  let W₀ := staticWorld t₀ ev₀ ctx kn
  let W₁ := staticWorld t₁ ev₁ ctx kn
  let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (arenaCell t₁.scope.nodes) (arenaCell t₁.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
  have hNodeEq : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd := by
    intro e nd hnd; rw [hL₀nd] at hnd; exact hxN e nd hnd
  have hSrcEq : ∀ l v, L₀.srcLevels l = some v → L₁.srcLevels l = some v := by
    intro l v hlv; rw [hL₀src] at hlv; exact hxL l v hlv
  have hRoleRefl : ∀ {ζ : Sigs} (rc : RoleCoord (ζ := ζ)), rc.map Sigs.Prefix.refl = rc := by
    intro ζ rc; cases rc <;> rfl
  have hTeleMapRefl : ∀ {ζ : Sigs} {ℓ m n : Nat} (Δ : Metalean.Ctx ζ ℓ m n),
      Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ = Δ := by
    intro ζ ℓ m n Δ
    induction Δ with
    | nil => rfl
    | snoc Δ' A ih =>
      change (Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ').snoc (Expr.map Sigs.Prefix.refl A) = _
      have hA : Expr.map Sigs.Prefix.refl A = A := (Expr.functor ℓ _).map_id_apply ζ A
      rw [ih, hA]
  have hDecorRefl : ∀ {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (Sig.inductive ι)}
      (d : IndBlockDecor E η), d.map Env.Prefix.refl = d := by
    intro ζ E ι η d
    cases d with
    | mk perm sf op =>
      dsimp only [IndBlockDecor.map]
      congr 1
      funext s c
      exact hTeleMapRefl _
  have hBExtRefl : BindingTableExtends L₀.B L₁.B Env.Prefix.refl :=
    { pre_sigs := rfl
      resolve_mono := fun _ _ h => h
      coord_mono := fun _ rc h => by
        change L₁.B.coord _ = some (rc.map Sigs.Prefix.refl)
        rw [hRoleRefl]; exact h
      support_mono := fun _ _ h => h
      indDecor_mono := fun _ d h => by rw [hDecorRefl]; exact h }
  have hL₁ : WorldAgreesC W₁ g₀ K₀ L₁ :=
    { declSound := fun n d occ hd hres =>
        rowReadsAsC_lift_step (L₀ := L₀) (L₁ := L₁) Env.Prefix.refl hBExtRefl hNodeEq hSrcEq
          (fun _ dec₁ h => ⟨dec₁, h, (hDecorRefl dec₁).symm⟩)
          (hL₀.declSound n d occ (by rw [← hDeclEq n]; exact hd) hres)
      resolveSafe := fun n occ hres => by
        obtain ⟨d, hd, hs⟩ := hL₀.resolveSafe n occ hres
        exact ⟨d, by rw [hDeclEq n]; exact hd, hs⟩
      resolvesSafeFoot := fun n d hfp hd hs =>
        hL₀.resolvesSafeFoot n d (cFootprint_back_of_envOK hE₀ hDeclEq hxN hfp)
          (by rw [← hDeclEq n]; exact hd) hs
      spellingsAgree := fun sp hsp => by
        have hs0 := hL₀.spellingsAgree sp hsp
        cases hgr : g₀.resolve sp with
        | none => simpa [hgr] using hs0
        | some n =>
          simp only [hgr] at hs0 ⊢
          dsimp only [W₁]
          rw [hDeclEq n]
          exact hs0
      knownMatch := hkm₁
      nodesAgree := fun _ _ h => h
      nodesAgreeInv := fun _ _ h => h
      ctorCoordKind := fun n d occ {_} η sSort c hd hres hco =>
        hL₀.ctorCoordKind n d occ η sSort c (by rw [← hDeclEq n]; exact hd) hres hco
      srcLevelsAgree := fun _ _ h => h
      levelsAgree := fun l u hl => by
        classical
        simp only [W₁, staticWorld] at hl
        split at hl
        · rename_i hex; cases Option.some.inj hl
          exact rawUnivEval_of_lvlEval hex.choose_spec
        · cases hl
      reservedBuiltins :=
        ⟨fun n d hgr hd hs => hL₀.reservedBuiltins.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.2.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         hL₀.reservedBuiltins.2.2.2.2⟩
      nativeSound := fun cname op x y r occ rc hcls hnop hauth hnr hres hco => by
        have hcls0 : W₀.ClassIs cname .Definition := by
          unfold World.ClassIs World.cls at hcls ⊢; rw [← hDeclEq cname]; exact hcls
        have hdeclNe : W₁.decl cname ≠ none := by
          intro hnone
          unfold World.ClassIs World.cls at hcls
          rw [hnone] at hcls
          simp [classOf] at hcls
        have hnop0 : W₀.natOp cname = some op := hNatOpEq cname op hdeclNe hnop
        have hauth0 : W₀.authorized cname := by rw [← hAuthEq cname]; exact hauth
        have hnr0 : NativeResult W₀ op x y r := nativeResult_congr hDeclEq rfl hnr
        exact hL₀.nativeSound cname op x y r occ rc hcls0 hnop0 hauth0 hnr0 hres hco
      propProjMotiveOK := hL₀.propProjMotiveOK }
  exact ⟨hL₁, ⟨.refl, rfl, fun _ => hL₁⟩, .refl⟩

/-! ### 3. Arena Freeze / Fork / Rewind, Snapshot Framing, and `submit_jobs` / `submit` / `flush` -/

/-- `verified_arena.Arena.freeze` preserves `InMemoryArenaWF`, `arenaLen`, and every `arenaCell`,
and leaves `tail.val = []` (delegates directly to `Leap.Refinement.Terms.arena_freeze_spec` under
the standard `Arc.get_mut` contract). -/
theorem arena_freeze_ok {α : Type} {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a)
    (hArcGetMut : ∀ (x : storage.Base α) (o : Option (storage.Base α)) (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaLen a' = arenaLen a ∧
    (∀ k, arenaCell a' k = arenaCell a k) ∧ a'.tail.val = [] := by
  obtain ⟨hwf', hlen', htail', hcell'⟩ := arena_freeze_spec hwf hArcGetMut h
  exact ⟨hwf', hlen', hcell', htail' rfl⟩

/-- `verified_arena.Arena.fork_leased` preserves `InMemoryArenaWF`, `arenaLen`, and every
`arenaCell` identically on BOTH the forked child and the updated parent, with `child.private = true`,
`child.tail.val = []`, and `child.base = a.base`. -/
theorem arena_fork_leased_ok {α : Type} {a child parent' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.fork_leased a = Result.ok ((child, lease), parent')) :
    InMemoryArenaWF child ∧ InMemoryArenaWF parent' ∧
    arenaLen child = arenaLen a ∧ arenaLen parent' = arenaLen a ∧
    (∀ k, arenaCell child k = arenaCell a k) ∧
    (∀ k, arenaCell parent' k = arenaCell a k) ∧
    child.private = true ∧ child.tail.val = [] ∧ child.base = a.base ∧
    parent'.base = a.base ∧ parent'.tail = a.tail := by
  unfold verified_arena.Arena.fork_leased at h
  obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hbEmp
  cases Result.ok_injective hbEmp
  obtain ⟨uM1, hM1, h⟩ := bind_eq_ok h
  cases uM1
  have hTailNil : a.tail.val = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using massert_ok hM1)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨le', _, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  have hlenC : arenaLen { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } = arenaLen a := by
    simp [arenaLen, hTailNil, alloc.vec.Vec.new]
  have hwfC : InMemoryArenaWF { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } :=
    ⟨hwf.unpacked, hwf.baseLen, by rw [hlenC]; exact hwf.bounded⟩
  have hwfP : InMemoryArenaWF { a with leases := le' } :=
    ⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩
  refine ⟨hwfC, hwfP, hlenC, rfl, ?_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k
    rw [arenaCell_eq_append hwfC, arenaCell_eq_append hwf]
    simp [hTailNil, alloc.vec.Vec.new]

/-- `verified_arena.Arena.retire` preserves `base`, `tail`, `InMemoryArenaWF`, `arenaLen`, and
every `arenaCell`. -/
theorem arena_retire_ok {α : Type} {a a' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (h : verified_arena.Arena.retire a lease = Result.ok a') :
    a'.base = a.base ∧ a'.tail = a.tail ∧
    arenaLen a' = arenaLen a ∧ (∀ k, arenaCell a' k = arenaCell a k) := by
  unfold verified_arena.Arena.retire at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- `term.Terms.retire` preserves `StoreOK`, `LevelArenaWF`, `InstOK`, `arenaLen`, and every
`arenaCell` of `nodes`, `meta`, and `levels` (only decrementing lease counters). -/
theorem terms_retire_ok {t t' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.retire t lease = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) := by
  unfold term.Terms.retire at h
  obtain ⟨s', hs', h⟩ := bind_eq_ok h
  obtain ⟨u', hu', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.retire at hs'
  obtain ⟨an', han', hs'⟩ := bind_eq_ok hs'
  obtain ⟨am', ham', hs'⟩ := bind_eq_ok hs'
  obtain ⟨th', _, hs'⟩ := bind_eq_ok hs'
  cases Result.ok_injective hs'
  unfold term.Universes.retire at hu'
  obtain ⟨al', hal', hu'⟩ := bind_eq_ok hu'
  obtain ⟨um', _, hu'⟩ := bind_eq_ok hu'
  cases Result.ok_injective hu'
  obtain ⟨hnb, hnt, hln, hcn⟩ := arena_retire_ok han'
  obtain ⟨hmb, hmt, hlm, hcm⟩ := arena_retire_ok ham'
  obtain ⟨hlb, hlt, hll, hcl⟩ := arena_retire_ok hal'
  have hwn' : InMemoryArenaWF an' :=
    ⟨by rw [hnb]; exact hok.terms.nodesWF.unpacked, by rw [hnb]; exact hok.terms.nodesWF.baseLen,
     by rw [hln]; exact hok.terms.nodesWF.bounded⟩
  have hwm' : InMemoryArenaWF am' :=
    ⟨by rw [hmb]; exact hok.terms.metasWF.unpacked, by rw [hmb]; exact hok.terms.metasWF.baseLen,
     by rw [hlm]; exact hok.terms.metasWF.bounded⟩
  have hwl' : InMemoryArenaWF al' :=
    ⟨by rw [hlb]; exact hlw.mem.unpacked, by rw [hlb]; exact hlw.mem.baseLen,
     by rw [hll]; exact hlw.mem.bounded⟩
  have hlw' : LevelArenaWF al' := levelArenaWF_of_cells_eq hlw hwl' hcl
  have hxN : ArenaExtends t.scope.nodes an' := fun k v hv => by rw [hcn]; exact hv
  have hxL : ArenaExtends t.u.levels al' := fun k v hv => by rw [hcl]; exact hv
  have hfnN : arenaCell an' = arenaCell t.scope.nodes := funext hcn
  have hok' : StoreOK al' { t.scope with nodes := an', «meta» := am', hints := th' } :=
    { terms := arenasOK_of_cells_eq hok.terms hwl' hwn' hwm' hll hln hlm hcl hcn hcm
      freeNames :=
        { sound := fun v idx hhas => by rw [hcn]; exact hok.freeNames.sound v idx hhas
          complete := fun e v hc => hok.freeNames.complete e v (by rw [← hcn]; exact hc) }
      abstracts := fun e k d r hhas => by
        obtain ⟨v, raw, h1, h2, h3⟩ := hok.abstracts e k d r hhas
        exact ⟨v, raw, by rw [hcn]; exact h1, by rw [hfnN]; exact h2, by rw [hfnN]; exact h3⟩
      substs := fun e v d r hhas => by
        obtain ⟨te, tv, h1, h2, h3⟩ := hok.substs e v d r hhas
        exact ⟨te, tv, by rw [hfnN]; exact h1, by rw [hfnN]; exact h2, by rw [hfnN]; exact h3⟩
      blocks := fun e d r hhas => by
        obtain ⟨te, args, h1, h2, h3⟩ := hok.blocks e d r hhas
        exact ⟨te, args, by rw [hfnN]; exact h1, by rw [hfnN]; exact h2, by rw [hfnN]; exact h3⟩
      values := fun h0 hm0 => by
        obtain ⟨r, hr⟩ := hok.values h0 hm0
        exact ⟨r, by rw [hfnN]; exact hr⟩ }
  have hinst' : InstOK { t with scope := { t.scope with nodes := an', «meta» := am', hints := th' }, u := { levels := al', map := um' } } := by
    obtain ⟨vals, hv, hc⟩ := hinst
    exact ⟨vals, hv.imp (fun _ _ h0 => h0.mono hxL), hc.mono hxN hxL⟩
  exact ⟨hok', hlw', hinst', hln, hll, hcn, hcm, hcl⟩

/-- Truncating a private arena (`a.private = true`) back to `n = base.len` resets `tail` to `[]`
while keeping `base` and `private = true` unchanged. -/
theorem arena_truncate_private_at_base {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    (hpriv : a.private = true) (hn : n.val = (alloc.sync.Arc.deref a.base).len.val)
    (h : verified_arena.Arena.truncate a n = Result.ok (true, a')) :
    a'.base = a.base ∧ a'.tail.val = [] ∧ a'.private = true := by
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold storage.Base.impl.len at hi
  cases Result.ok_injective hi
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold storage.Base.impl.len at hi1
    cases Result.ok_injective hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2Zero : i2.val = 0 := by
      have hsub := (usize_sub_eq_ok hi2).2
      simp only [alloc.sync.Arc.deref] at hn
      omega
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold alloc.vec.Vec.truncate at hv
    cases Result.ok_injective hv
    refine ⟨rfl, ?_, hpriv⟩
    simp only [alloc.vec.Vec.from_val, hi2Zero, List.take_zero]
  · rename_i hlt
    simp only [alloc.sync.Arc.deref] at hn
    exact (hlt (by simp only [GE.ge, UScalar.le_equiv]; omega)).elim

/-- Draining a private arena (`a.private = true`) from `n = base.len` resets `tail` to `[]`
while keeping `base` and `private = true` unchanged. -/
theorem arena_drain_from_private_at_base {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α}
    (hpriv : a.private = true) (hn : n.val = (alloc.sync.Arc.deref a.base).len.val)
    (h : verified_arena.Arena.drain_from a n = Result.ok (some rem, a')) :
    a'.base = a.base ∧ a'.tail.val = [] ∧ a'.private = true := by
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold storage.Base.impl.len at hi
  cases Result.ok_injective hi
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold storage.Base.impl.len at hi1
    cases Result.ok_injective hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2Zero : i2.val = 0 := by
      have hsub := (usize_sub_eq_ok hi2).2
      simp only [alloc.sync.Arc.deref] at hn
      omega
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · have hinj2 := Result.ok_injective hsp
      simp only [Prod.mk.injEq] at hinj2
      obtain ⟨_, rfl⟩ := hinj2
      refine ⟨rfl, ?_, hpriv⟩
      simp only [alloc.vec.Vec.from_val, hi2Zero, List.take_zero]
    · simp at hsp
  · rename_i hlt
    simp only [alloc.sync.Arc.deref] at hn
    exact (hlt (by simp only [GE.ge, UScalar.le_equiv]; omega)).elim

private theorem cache_fork_lookup {c c' : verified_cache.Cache}
    (h : verified_cache.Cache.fork c = Result.ok c') :
    ∀ k, c'.data.contents.lookup k = c.data.contents.lookup k := by
  unfold verified_cache.Cache.fork at h
  obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨m', hm', _, hlu⟩ := hashMap_clone_spec
    core.clone.CloneU128 core.clone.CloneU32
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone
    core.clone.CloneGlobal
    (fun _ => rfl) (fun _ => rfl) c.data
  rw [hcl] at hm'
  cases Result.ok_injective hm'
  exact hlu

private theorem cache_has_congr_lookup {c c' : verified_cache.Cache}
    (hlu : ∀ k, c'.data.contents.lookup k = c.data.contents.lookup k)
    {a b d r : U32} : CacheHas c' a b d r ↔ CacheHas c a b d r := by
  constructor
  · rintro ⟨k, hk, hl⟩; exact ⟨k, hk, by rw [← hlu k]; exact hl⟩
  · rintro ⟨k, hk, hl⟩; exact ⟨k, hk, by rw [hlu k]; exact hl⟩

/-- `term.Terms.freeze` preserves `StoreOK`, `LevelArenaWF`, `InstOK`, every node/meta/level cell,
and leaves `nodes`/`meta`/`levels` with empty `tail`. -/
theorem terms_freeze_ok {t t' : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : term.Terms.freeze t = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
    arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    t'.scope.nodes.tail.val = [] ∧ t'.scope.«meta».tail.val = [] ∧ t'.u.levels.tail.val = [] := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨b, s⟩, hsf, h⟩ := bind_eq_ok h
  obtain ⟨uMb, hmb, h⟩ := bind_eq_ok h
  cases uMb
  have hbTrue : b = true := massert_ok hmb
  rw [hbTrue] at hsf
  obtain ⟨u, huf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.freeze at hsf
  obtain ⟨⟨bn, an⟩, han, hsf⟩ := bind_eq_ok hsf
  cases bn with
  | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
  | true =>
    obtain ⟨⟨bm, am⟩, ham, hsf⟩ := bind_eq_ok hsf
    cases bm with
    | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
    | true =>
      obtain ⟨⟨bh, ih⟩, _, hsf⟩ := bind_eq_ok hsf
      cases bh with
      | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
      | true =>
        obtain ⟨⟨bp, ip⟩, _, hsf⟩ := bind_eq_ok hsf
        have hinjS := Result.ok_injective hsf
        simp only [Prod.mk.injEq] at hinjS
        obtain ⟨rfl, rfl⟩ := hinjS
        unfold term.Universes.freeze at huf
        obtain ⟨⟨bl, al⟩, hal, huf⟩ := bind_eq_ok huf
        obtain ⟨uMbl, hmbl, huf⟩ := bind_eq_ok huf
        cases uMbl
        have hblTrue : bl = true := massert_ok hmbl
        rw [hblTrue] at hal
        obtain ⟨⟨bm2, im2⟩, _, huf⟩ := bind_eq_ok huf
        obtain ⟨_, _, huf⟩ := bind_eq_ok huf
        cases Result.ok_injective huf
        obtain ⟨hwn', hln', hcn', htn'⟩ := arena_freeze_ok hok.terms.nodesWF hArcGetMut han
        obtain ⟨hwm', hlm', hcm', htm'⟩ := arena_freeze_ok hok.terms.metasWF hArcGetMut ham
        obtain ⟨hwl', hll', hcl', htl'⟩ := arena_freeze_ok hlw.mem hArcGetMut hal
        have hxN : ArenaExtends t.scope.nodes an := fun k v hv => by rw [hcn']; exact hv
        have hxL : ArenaExtends t.u.levels al := fun k v hv => by rw [hcl']; exact hv
        have hlw' : LevelArenaWF al := levelArenaWF_of_cells_eq hlw hwl' hcl'
        have hok' : StoreOK al { t.scope with nodes := an, «meta» := am, hints := { t.scope.hints with heads := ih, previous := ip } } :=
          { terms := arenasOK_of_cells_eq hok.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
            freeNames :=
              ⟨fun v idx hc => by rw [hcn']; exact hok.freeNames.sound v idx hc,
               fun e v hc => by rw [hcn'] at hc; exact hok.freeNames.complete e v hc⟩
            abstracts := fun e tg d r hc => by
              obtain ⟨v, raw, ht0, he0, hr0⟩ := hok.abstracts e tg d r hc
              exact ⟨v, raw, by rw [hcn']; exact ht0, he0.mono hxN, hr0.mono hxN⟩
            substs := hok.substs.mono hxN rfl
            blocks := hok.blocks.mono hxN rfl rfl
            values := fun h hmem => let ⟨r, hr⟩ := hok.values h hmem; ⟨r, hr.mono hxN⟩ }
        have hinst' : InstOK { t with scope := { t.scope with nodes := an, «meta» := am, hints := { t.scope.hints with heads := ih, previous := ip } }, u := { levels := al, map := im2 } } := by
          obtain ⟨vals, hv, hc⟩ := hinst
          exact ⟨vals, hv.imp (fun _ _ h => h.mono hxL), hc.mono hxN hxL⟩
        exact ⟨hok', hlw', hinst', hcn', hcm', hcl', hln', hll', htn', htm', htl'⟩

/-- `term.Terms.fork_leased` produces a private worker `Terms` with identical `nodes`/`meta`/`levels`
arenas, empty `tail`s, `StoreOK`, `LevelArenaWF`, and `InstOK`, while leaving the parent's
`StoreOK`, `LevelArenaWF`, `InstOK`, and every cell unchanged. -/
theorem terms_fork_leased_ok {t child parent' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    StoreOK child.u.levels child.scope ∧ LevelArenaWF child.u.levels ∧ InstOK child ∧
    StoreOK parent'.u.levels parent'.scope ∧ LevelArenaWF parent'.u.levels ∧ InstOK parent' ∧
    (∀ k, arenaCell child.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell child.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell child.u.levels k = arenaCell t.u.levels k) ∧
    (∀ k, arenaCell parent'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell parent'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell parent'.u.levels k = arenaCell t.u.levels k) ∧
    child.scope.nodes.private = true ∧ child.scope.«meta».private = true ∧ child.u.levels.private = true ∧
    child.scope.nodes.tail.val = [] ∧ child.scope.«meta».tail.val = [] ∧ child.u.levels.tail.val = [] ∧
    arenaLen child.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen child.u.levels = arenaLen t.u.levels ∧
    child.scope.nodes.base = t.scope.nodes.base ∧
    child.scope.«meta».base = t.scope.«meta».base ∧
    child.u.levels.base = t.u.levels.base ∧
    parent'.scope.nodes.base = t.scope.nodes.base ∧
    parent'.scope.«meta».base = t.scope.«meta».base ∧
    parent'.u.levels.base = t.u.levels.base := by
  unfold term.Terms.fork_leased at h
  obtain ⟨⟨⟨sc, sl⟩, s'⟩, hsf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨uc, ⟨ll, ml⟩⟩, u'⟩, huf, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  unfold scope_backend.Storage.fork_leased at hsf
  obtain ⟨⟨⟨nc, _⟩, np⟩, hnf, hsf⟩ := bind_eq_ok hsf
  obtain ⟨⟨⟨mc, _⟩, mp⟩, hmf, hsf⟩ := bind_eq_ok hsf
  obtain ⟨⟨⟨hc, _⟩, hp⟩, _, hsf⟩ := bind_eq_ok hsf
  obtain ⟨fnC, hfnC, hsf⟩ := bind_eq_ok hsf
  obtain ⟨c1, hc1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨blen, _, hsf⟩ := bind_eq_ok hsf
  have hinjS := Result.ok_injective hsf
  simp only [Prod.mk.injEq] at hinjS
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinjS
  unfold term.Universes.fork_leased at huf
  obtain ⟨⟨⟨lc, _⟩, lp⟩, hlf, huf⟩ := bind_eq_ok huf
  obtain ⟨⟨⟨mlc, _⟩, mlp⟩, _, huf⟩ := bind_eq_ok huf
  have hinjU := Result.ok_injective huf
  simp only [Prod.mk.injEq] at hinjU
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinjU
  obtain ⟨hwnc, hwnp, hlnc, hlnp, hcnc, hcnp, hpnc, htnc, hbnc, hbnp, _⟩ := arena_fork_leased_ok hok.terms.nodesWF hnf
  obtain ⟨hwmc, hwmp, hlmc, hlmp, hcmc, hcmp, hpmc, htmc, hbmc, hbmp, _⟩ := arena_fork_leased_ok hok.terms.metasWF hmf
  obtain ⟨hwlc, hwlp, hllc, hllp, hclc, hclp, hplc, htlc, hblc, hblp, _⟩ := arena_fork_leased_ok hlw.mem hlf
  have hfnLu := cache_fork_lookup hfnC
  have hc1E := cache_default_empty hc1
  have hhmE : hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hxNp : ArenaExtends t.scope.nodes np := fun k v hv => by rw [hcnp]; exact hv
  have hxLp : ArenaExtends t.u.levels lp := fun k v hv => by rw [hclp]; exact hv
  have hlwC : LevelArenaWF lc := levelArenaWF_of_cells_eq hlw hwlc hclc
  have hlwP : LevelArenaWF lp := levelArenaWF_of_cells_eq hlw hwlp hclp
  let scC : scope_backend.Storage :=
    { nodes := nc, «meta» := mc, hints := hc, free_names := fnC,
      subst_cache := c1, abstract_cache := c1, block_cache := c1,
      values := alloc.vec.Vec.new U32, base_len := blen }
  have hokC : StoreOK lc scC :=
    { terms := arenasOK_of_cells_eq hok.terms hwlc hwnc hwmc hllc hlnc hlmc hclc hcnc hcmc
      freeNames :=
        ⟨fun v idx hch => by rw [hcnc]; exact hok.freeNames.sound v idx ((cache_has_congr_lookup hfnLu).mp hch),
         fun e v hch => by rw [hcnc] at hch; exact (cache_has_congr_lookup hfnLu).mpr (hok.freeNames.complete e v hch)⟩
      abstracts := fun _ _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      substs := fun _ _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      blocks := fun _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      values := fun _ hmem => by cases hmem }
  have hokP : StoreOK lp { t.scope with nodes := np, «meta» := mp, hints := hp } :=
    { terms := arenasOK_of_cells_eq hok.terms hwlp hwnp hwmp hllp hlnp hlmp hclp hcnp hcmp
      freeNames :=
        ⟨fun v idx hch => by rw [hcnp]; exact hok.freeNames.sound v idx hch,
         fun e v hch => by rw [hcnp] at hch; exact hok.freeNames.complete e v hch⟩
      abstracts := fun e tg d r hch => by
        obtain ⟨v, raw, ht0, he0, hr0⟩ := hok.abstracts e tg d r hch
        exact ⟨v, raw, by rw [hcnp]; exact ht0, he0.mono hxNp, hr0.mono hxNp⟩
      substs := hok.substs.mono hxNp rfl
      blocks := hok.blocks.mono hxNp rfl rfl
      values := fun h hmem => let ⟨r, hr⟩ := hok.values h hmem; ⟨r, hr.mono hxNp⟩ }
  let tC : term.Terms :=
    { scope := scC, u := { levels := lc, map := mlc }, instantiated := hm,
      instance_params := alloc.vec.Vec.new U32, instance_levels := alloc.vec.Vec.new U32 }
  have hinstC : InstOK tC := by
    refine ⟨[], .nil, fun e r hl => ?_⟩
    simp [tC, KernelModel.FiniteMap.lookup, hhmE] at hl
  let tP : term.Terms := { t with
    scope := { t.scope with nodes := np, «meta» := mp, hints := hp },
    u := { levels := lp, map := mlp } }
  have hinstP : InstOK tP := by
    obtain ⟨vals, hv, hc⟩ := hinst
    exact ⟨vals, hv.imp (fun _ _ h => h.mono hxLp), hc.mono hxNp hxLp⟩
  exact ⟨hokC, hlwC, hinstC, hokP, hlwP, hinstP, hcnc, hcmc, hclc, hcnp, hcmp, hclp,
    hpnc, hpmc, hplc, htnc, htmc, htlc, hlnc, hllc, hbnc, hbmc, hblc, hbnp, hbmp, hblp⟩

/-- Rewinding a private worker `Terms` back to its initial checkpoint `base` restores the exact
initial `nodes`/`meta`/`levels` cells and preserves `StoreOK`, `LevelArenaWF`, `InstOK`,
`private = true`, `tail = []`, and `meta.free = 0`. -/
theorem terms_rewind_private_at_base {t0 tVal t' : term.Terms} {base : Usize × Usize}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (htail0 : t0.scope.nodes.tail.val = [] ∧ t0.scope.«meta».tail.val = [] ∧ t0.u.levels.tail.val = [])
    (hckpt : term.Terms.checkpoint t0 = Result.ok base)
    (hSameBase : tVal.scope.nodes.base = t0.scope.nodes.base ∧
      tVal.scope.«meta».base = t0.scope.«meta».base ∧
      tVal.u.levels.base = t0.u.levels.base ∧
      tVal.scope.nodes.private = true ∧ tVal.scope.«meta».private = true ∧ tVal.u.levels.private = true)
    (hokVal : StoreOK tVal.u.levels tVal.scope)
    (hrew : term.Terms.rewind tVal base = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    t'.scope.nodes.base = t0.scope.nodes.base ∧
    t'.scope.«meta».base = t0.scope.«meta».base ∧
    t'.u.levels.base = t0.u.levels.base ∧
    t'.scope.nodes.private = true ∧ t'.scope.«meta».private = true ∧ t'.u.levels.private = true ∧
    t'.scope.nodes.tail.val = [] ∧ t'.scope.«meta».tail.val = [] ∧ t'.u.levels.tail.val = [] ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t0.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t0.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t0.u.levels k) := by
  have hBaseEq : base.1.val = (alloc.sync.Arc.deref t0.scope.nodes.base).len.val ∧
      base.2.val = (alloc.sync.Arc.deref t0.u.levels.base).len.val := by
    unfold term.Terms.checkpoint term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hckpt
    simp only [bind_ok] at hckpt
    obtain ⟨i1, hi1, hckpt⟩ := bind_eq_ok hckpt
    obtain ⟨i2, hi2, hckpt⟩ := bind_eq_ok hckpt
    cases Result.ok_injective hckpt
    have h1 := arena_len_spec hi1
    have h2 := arena_len_spec hi2
    simp only [arenaLen, htail0.1, htail0.2.2, List.length_nil, Nat.add_zero] at h1 h2
    simp only [alloc.sync.Arc.deref]
    exact ⟨h1, h2⟩
  have hMetaBaseLen : (alloc.sync.Arc.deref t0.scope.«meta».base).len.val =
      (alloc.sync.Arc.deref t0.scope.nodes.base).len.val := by
    have hlen := hok0.terms.len
    simp only [arenaLen, htail0.1, htail0.2.1, List.length_nil, Nat.add_zero] at hlen
    simp only [alloc.sync.Arc.deref]
    exact hlen
  unfold term.Terms.rewind at hrew
  obtain ⟨self1, hrewN, hrew⟩ := bind_eq_ok hrew
  obtain ⟨u', hur, hrew⟩ := bind_eq_ok hrew
  cases Result.ok_injective hrew
  unfold term.Terms.rewind_nodes at hrewN
  obtain ⟨hm', hhm', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨vp', hvp', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨vl', hvl', hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨⟨bs, s'⟩, hsr, hrewN⟩ := bind_eq_ok hrewN
  obtain ⟨uMbs, hmbs, hrewN⟩ := bind_eq_ok hrewN
  cases uMbs
  have hbsTrue : bs = true := massert_ok hmbs
  rw [hbsTrue] at hsr
  cases Result.ok_injective hrewN
  have hhmE : hm'.contents.entries = [] := by
    unfold std.collections.hash.map.HashMap.clear at hhm'
    cases Result.ok_injective hhm'; rfl
  have hvpE : vp'.val = [] := by
    unfold alloc.vec.Vec.clear at hvp'; cases Result.ok_injective hvp'; rfl
  have hvlE : vl'.val = [] := by
    unfold alloc.vec.Vec.clear at hvl'; cases Result.ok_injective hvl'; rfl
  -- Extract level rewind:
  unfold term.Universes.rewind at hur
  obtain ⟨⟨bu, al', im'⟩, hvr, hur⟩ := bind_eq_ok hur
  obtain ⟨uMbu, hmbu, hur⟩ := bind_eq_ok hur
  cases uMbu
  have hbuTrue : bu = true := massert_ok hmbu
  rw [hbuTrue] at hvr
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
    obtain ⟨hLb, hLt, hLp⟩ := arena_drain_from_private_at_base hSameBase.2.2.2.2.2
      (by rw [hSameBase.2.2.1]; exact hBaseEq.2) hdrL
    -- Extract storage rewind (both branches preserve exact nodes/meta/caches):
    have hStoragePost :
        s'.nodes.base = t0.scope.nodes.base ∧ s'.nodes.tail.val = [] ∧ s'.nodes.private = true ∧
        s'.«meta».base = t0.scope.«meta».base ∧ s'.«meta».tail.val = [] ∧ s'.«meta».private = true ∧
        s'.subst_cache.data.contents.entries = [] ∧
        s'.abstract_cache.data.contents.entries = [] ∧
        s'.block_cache.data.contents.entries = [] ∧
        s'.values.val = [] ∧
        verified_cache.Cache.retain_below tVal.scope.free_names base.1 = Result.ok s'.free_names := by
      have hRewLoopFrame : ∀ (rem : alloc.vec.Vec expr_ast.Node) (st st' : scope_backend.Storage) (len : Usize),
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
            subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some nd =>
            have hlt : rem1.val.length < rem.val.length := by
              unfold alloc.vec.Vec.pop at hpop
              cases hrv : rem.val using List.reverseRecOn with
              | nil => simp [hrv] at hpop
              | append_singleton xs x =>
                simp [hrv] at hpop
                rw [← hpop.2]; simp
            obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
            obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
            simp only [lift, bind_ok] at hrl
            obtain ⟨⟨b0, th0⟩, _, hrl⟩ := bind_eq_ok hrl
            cases b0 with
            | true => exact ih rem1 hlt { st with hints := th0 } hrl
            | false => cases Result.ok_injective hrl
      unfold scope_backend.Storage.rewind at hsr
      obtain ⟨c0, hc0, hsr⟩ := bind_eq_ok hsr
      obtain ⟨c1, hc1, hsr⟩ := bind_eq_ok hsr
      obtain ⟨c2, hc2, hsr⟩ := bind_eq_ok hsr
      obtain ⟨v0, hv0, hsr⟩ := bind_eq_ok hsr
      have hv0E : v0.val = [] := by unfold alloc.vec.Vec.clear at hv0; cases Result.ok_injective hv0; rfl
      have hc0E := cache_release_empty hc0
      have hc1E := cache_release_empty hc1
      have hc2E := cache_release_empty hc2
      obtain ⟨sum0, hsum0, hsr⟩ := bind_eq_ok hsr
      cases sum0 with
      | inr p =>
        have hinjS := Result.ok_injective hsr
        cases hinjS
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
                have hinjP := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))
                obtain ⟨_, rfl⟩ := hinjP
                obtain ⟨hNb, hNt, hNp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.1
                  (by rw [hSameBase.1]; exact hBaseEq.1) htn
                obtain ⟨hMb, hMt, hMp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.2.1
                  (by rw [hSameBase.2.1, hMetaBaseLen]; exact hBaseEq.1) htm
                exact ⟨hNb.trans hSameBase.1, hNt, hNp, hMb.trans hSameBase.2.1, hMt, hMp,
                  hc0E, hc1E, hc2E, hv0E, hc3⟩
          · cases Result.ok_injective hsum0
        · cases Result.ok_injective hsum0
      | inl _ =>
        obtain ⟨⟨on, an⟩, hdn, hsr⟩ := bind_eq_ok hsr
        cases on with
        | none => cases (Prod.mk.inj (Result.ok_injective hsr)).1
        | some remN =>
          obtain ⟨⟨bm, am⟩, htm, hsr⟩ := bind_eq_ok hsr
          cases bm with
          | false => cases (Prod.mk.inj (Result.ok_injective hsr)).1
          | true =>
            obtain ⟨c3, hc3, hsr⟩ := bind_eq_ok hsr
            obtain ⟨s1, hs1, hsr⟩ := bind_eq_ok hsr
            cases s1 with
            | inr _ => cases (Prod.mk.inj (Result.ok_injective hsr)).1
            | inl s2 =>
              have hinjS := Prod.mk.inj (Result.ok_injective hsr)
              obtain ⟨_, rfl⟩ := hinjS
              obtain ⟨hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv⟩ := hRewLoopFrame remN _ s2 base.1 hs1
              obtain ⟨hNb, hNt, hNp⟩ := arena_drain_from_private_at_base hSameBase.2.2.2.1
                (by rw [hSameBase.1]; exact hBaseEq.1) hdn
              obtain ⟨hMb, hMt, hMp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.2.1
                (by rw [hSameBase.2.1, hMetaBaseLen]; exact hBaseEq.1) htm
              rw [hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv]
              exact ⟨hNb.trans hSameBase.1, hNt, hNp, hMb.trans hSameBase.2.1, hMt, hMp,
                hc0E, hc1E, hc2E, hv0E, hc3⟩
    obtain ⟨hNb, hNt, hNp, hMb, hMt, hMp, hScE, hAcE, hBcE, hValE, hRet⟩ := hStoragePost
    have hLb0 : al1.base = t0.u.levels.base := hLb.trans hSameBase.2.2.1
    have hln' : arenaLen s'.nodes = arenaLen t0.scope.nodes := by
      simp [arenaLen, hNb, hNt, htail0.1]
    have hlm' : arenaLen s'.«meta» = arenaLen t0.scope.«meta» := by
      simp [arenaLen, hMb, hMt, htail0.2.1]
    have hll' : arenaLen al1 = arenaLen t0.u.levels := by
      simp [arenaLen, hLb0, hLt, htail0.2.2]
    have hwn' : InMemoryArenaWF s'.nodes :=
      ⟨by rw [hNb]; exact hok0.terms.nodesWF.unpacked, by rw [hNb]; exact hok0.terms.nodesWF.baseLen,
       by rw [hln']; exact hok0.terms.nodesWF.bounded⟩
    have hwm' : InMemoryArenaWF s'.«meta» :=
      ⟨by rw [hMb]; exact hok0.terms.metasWF.unpacked, by rw [hMb]; exact hok0.terms.metasWF.baseLen,
       by rw [hlm']; exact hok0.terms.metasWF.bounded⟩
    have hwl' : InMemoryArenaWF al1 :=
      ⟨by rw [hLb0]; exact hlw0.mem.unpacked, by rw [hLb0]; exact hlw0.mem.baseLen,
       by rw [hll']; exact hlw0.mem.bounded⟩
    have hcn' : ∀ k, arenaCell s'.nodes k = arenaCell t0.scope.nodes k := fun k => by
      rw [arenaCell_eq_append hwn', arenaCell_eq_append hok0.terms.nodesWF]
      simp [hNb, hNt, htail0.1]
    have hcm' : ∀ k, arenaCell s'.«meta» k = arenaCell t0.scope.«meta» k := fun k => by
      rw [arenaCell_eq_append hwm', arenaCell_eq_append hok0.terms.metasWF]
      simp [hMb, hMt, htail0.2.1]
    have hcl' : ∀ k, arenaCell al1 k = arenaCell t0.u.levels k := fun k => by
      rw [arenaCell_eq_append hwl', arenaCell_eq_append hlw0.mem]
      simp [hLb0, hLt, htail0.2.2]
    have hlw' : LevelArenaWF al1 := levelArenaWF_of_cells_eq hlw0 hwl' hcl'
    have hFreeNames' : FreeNamesOK s' := by
      obtain ⟨outC, houtEq, houtLu⟩ := cache_retain_below_order_indep tVal.scope.free_names base.1
      rw [hRet] at houtEq
      cases Result.ok_injective houtEq
      have hSameBelow : ∀ k, k < base.1.val → arenaCell tVal.scope.nodes k = arenaCell t0.scope.nodes k := by
        intro k hk
        rw [arenaCell_eq_append hokVal.terms.nodesWF, arenaCell_eq_append hok0.terms.nodesWF]
        rw [hSameBase.1, htail0.1, List.append_nil]
        have hlt : k < (alloc.sync.Arc.deref t0.scope.nodes.base).values.val.length := by
          simp only [alloc.sync.Arc.deref] at hBaseEq ⊢
          rw [← hok0.terms.nodesWF.baseLen, ← hBaseEq.1]; exact hk
        exact List.getElem?_append_left hlt
      constructor
      · intro v idx ⟨k, hk, hl⟩
        rw [houtLu k] at hl
        cases h0 : tVal.scope.free_names.data.contents.lookup k with
        | none => simp only [h0] at hl; cases hl
        | some v0 =>
          simp only [h0] at hl
          split at hl
          · rename_i hlt
            cases Option.some.inj hl
            have hnd := hokVal.freeNames.sound v idx ⟨k, hk, h0⟩
            rw [hSameBelow idx.val hlt] at hnd
            rw [hcn']; exact hnd
          · cases hl
      · intro e v hce
        rw [hcn'] at hce
        have hlt : e.val < base.1.val := by
          have h1 := arenaCell_some_lt hok0.terms.nodesWF hce
          simp only [arenaLen, htail0.1, List.length_nil, Nat.add_zero] at h1
          simp only [alloc.sync.Arc.deref] at hBaseEq
          rw [← hBaseEq.1] at h1
          exact h1
        have hceVal : arenaCell tVal.scope.nodes e.val = some (.Free v) := by
          rw [hSameBelow e.val hlt]; exact hce
        obtain ⟨k, hk, hl⟩ := hokVal.freeNames.complete e v hceVal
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
    let tOut : term.Terms :=
      { scope := s', u := { levels := al1, map := im' },
        instantiated := hm', instance_params := vp', instance_levels := vl' }
    have hinst' : InstOK tOut := by
      refine ⟨[], by simp [tOut, hvlE], fun e r hl => ?_⟩
      simp [tOut, KernelModel.FiniteMap.lookup, hhmE] at hl
    exact ⟨hok', hlw', hinst', hNb, hMb, hLb0, hNp, hMp, hLp, hNt, hMt, hLt, hcn', hcm', hcl'⟩

private theorem classify_decl_meta_ok {d : env.Decl} {cls flags : U8} {hgt : U32}
    (h : env.classify_decl_meta d.kind = Result.ok (cls, flags, hgt)) :
    codeClass cls = classOf (some (declInfo d)) ∧
    (((flags &&& 1#u8) != 0#u8) = true) ∧
    ((((flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d)) := by
  unfold env.classify_decl_meta at h
  cases hk : d.kind with
  | Axiom =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Opaque =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Definition val hints =>
    rw [hk] at h; dsimp only at h
    cases hints with
    | Opaque =>
      dsimp only at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    | Abbrev =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hiEq : i = 8#u8 := (Result.ok_injective hi).symm
      subst hiEq
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    | Regular rh =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hiEq : i = 4#u8 := (Result.ok_injective hi).symm
      subst hiEq
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Constructor _ _ _ =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Recursor _ _ _ _ _ _ _ =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Inductive np ni ctors rec refl nst all res idx =>
    rw [hk] at h; dsimp only at h
    by_cases hni : ni = 0#usize
    · subst hni
      simp only [↓reduceIte] at h
      cases rec with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
        constructor
        · intro hbad; simp at hbad
        · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : alloc.vec.Vec.len ctors = 1#usize
        · simp only [hlen, ↓reduceIte, lift, bind_ok] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hclen : ctors.val.length = 1 := by
            have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
          refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
          exact ⟨fun _ => ⟨np, ctors, refl, nst, all, res, idx, hk, hclen⟩, fun _ => by decide⟩
        · simp only [hlen, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, hclen⟩
            rw [hk] at hbad; cases hbad
            exact (hlen (UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hclen))).elim
    · simp only [hni, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad; exact (hni rfl).elim
  | Quot q =>
    rw [hk] at h; dsimp only at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ (t : String), t.toByteArray.size ≤ U32.max →
        Str.Insts.CoreCmpPartialEqStr.eq s (toStr t) = Result.ok (decide (q = t)) := by
      intro t ht
      change Str.Insts.CoreCmpEq.partialEqInst.eq s (toStr t) = Result.ok (decide (q = t))
      rw [lawfulEq_str]
      congr 1; simp only [strOfString_eq_toStr hs ht]
    have h4 : ("lift").toByteArray.size ≤ U32.max := by
      have : ("lift").toByteArray.size = 4 := by decide
      rw [this]; scalar_tac
    have h3s : ("ind").toByteArray.size ≤ U32.max := by
      have : ("ind").toByteArray.size = 3 := by decide
      rw [this]; scalar_tac
    have h4c : ("ctor").toByteArray.size ≤ U32.max := by
      have : ("ctor").toByteArray.size = 4 := by decide
      rw [this]; scalar_tac
    rw [hsEq "lift" h4, bind_ok] at h
    by_cases h1 : q = "lift"
    · simp only [h1, decide_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk, h1]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [hsEq "ind" h3s, bind_ok] at h
      by_cases h2 : q = "ind"
      · simp only [h2, decide_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨by simp only [codeClass, classOf, declInfo, hk, h2]; rfl, by decide, ?_⟩
        constructor
        · intro hbad; simp at hbad
        · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        rw [hsEq "ctor" h4c, bind_ok] at h
        by_cases h3 : q = "ctor"
        · simp only [h3, decide_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk, h3]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk, h1, h2, h3, ↓reduceIte]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad

private theorem checking_tables_loop_ok (e : env.Environment) (n_names : Usize)
    (m : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    ∀ (iter : std.collections.hash.map.Iter U32 (alloc.sync.Arc env.Decl))
      (dense dense' : alloc.vec.Vec (Option (alloc.sync.Arc env.Decl)))
      («meta» meta' : alloc.vec.Vec env.DeclMeta),
      (iter.remaining.map Prod.fst).Nodup →
      dense.val.length = n_names.val →
      «meta».val.length = n_names.val →
      (∀ (n : U32), n.val < n_names.val →
        (∀ d, (n, d) ∈ iter.remaining → dense.val[n.val]? = some none)) →
      (∀ (n : U32) (d : env.Decl), dense.val[n.val]? = some (some d) →
        ∃ dm, «meta».val[n.val]? = some dm ∧
          codeClass dm.«class» = classOf (some (declInfo d)) ∧
          (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
          ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) →
      (∀ (n : U32), dense.val[n.val]? = some none →
        ∃ dm, «meta».val[n.val]? = some dm ∧
          codeClass dm.«class» = .Opaque ∧
          (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
          (((dm.flags &&& 2#u8) != 0#u8) = false)) →
      env.Environment.checking_tables_loop iter e n_names dense «meta» m =
        Result.ok (dense', meta') →
      dense'.val.length = n_names.val ∧
      meta'.val.length = n_names.val ∧
      (∀ (n : U32), n.val < n_names.val →
        (∀ d, (n, d) ∈ iter.remaining → dense'.val[n.val]? = some (some d)) ∧
        ((∀ d, (n, d) ∉ iter.remaining) → dense'.val[n.val]? = dense.val[n.val]?)) ∧
      (∀ (n : U32) (d : env.Decl), dense'.val[n.val]? = some (some d) →
        ∃ dm, meta'.val[n.val]? = some dm ∧
          codeClass dm.«class» = classOf (some (declInfo d)) ∧
          (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
          ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) ∧
      (∀ (n : U32), dense'.val[n.val]? = some none →
        ∃ dm, meta'.val[n.val]? = some dm ∧
          codeClass dm.«class» = .Opaque ∧
          (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
          (((dm.flags &&& 2#u8) != 0#u8) = false)) := by
  partial_induct env.Environment.checking_tables_loop
  intro loop ih iter dense dense' «meta» meta' hnd hdlen hmlen hfresh hsome hnone h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hEnt : iter.remaining with
  | nil =>
    rw [hEnt] at hnext
    have hinj := Prod.mk.inj (Result.ok_injective hnext)
    cases hinj.1
    have hout := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨hdlen, hmlen, fun n _ => ⟨(fun _ hmem => by cases hmem), fun _ => rfl⟩, hsome, hnone⟩
  | cons hd tl =>
    rw [hEnt] at hnext hnd hfresh
    have hinj := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := hinj
    rcases hd with ⟨nm, decl⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hNotInTl : ∀ d, (nm, d) ∉ tl := fun d hmem =>
      hnd.1 (List.mem_map.mpr ⟨(nm, d), hmem, rfl⟩)
    simp only [lift, bind_ok] at h
    obtain ⟨⟨dense1, meta1⟩, hstep, h⟩ := bind_eq_ok h
    have hStepSpec :
        dense1.val.length = n_names.val ∧ meta1.val.length = n_names.val ∧
        (∀ (n : U32), n.val < n_names.val →
          if n = nm then dense1.val[n.val]? = some (some decl)
          else dense1.val[n.val]? = dense.val[n.val]?) ∧
        (∀ (n : U32) (d : env.Decl), dense1.val[n.val]? = some (some d) →
          ∃ dm, meta1.val[n.val]? = some dm ∧
            codeClass dm.«class» = classOf (some (declInfo d)) ∧
            (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
            ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) ∧
        (∀ (n : U32), dense1.val[n.val]? = some none →
          ∃ dm, meta1.val[n.val]? = some dm ∧
            codeClass dm.«class» = .Opaque ∧
            (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
            (((dm.flags &&& 2#u8) != 0#u8) = false)) := by
      split at hstep
      · rename_i hlt
        have hltVal : nm.val < n_names.val := by
          have : (UScalar.cast .Usize nm).val < n_names.val := hlt
          simpa [cast_usize_val] using this
        simp only [alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hstep
        obtain ⟨⟨cls, flags, hgt⟩, hcls, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨_, backM⟩, hmMut, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨_, backD⟩, hdMut, hstep⟩ := bind_eq_ok hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
        have hmEq : (backM { «class» := cls, flags, height := hgt }).val =
            «meta».val.set nm.val { «class» := cls, flags, height := hgt } := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hmMut
          unfold alloc.vec.Vec.index_mut_usize at hmMut
          obtain ⟨_, _, hmMut⟩ := bind_eq_ok hmMut
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hmMut)
          simp only [alloc.vec.Vec.set_val_eq, cast_usize_val]
        have hdEq : (backD (some decl)).val = dense.val.set nm.val (some decl) := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hdMut
          unfold alloc.vec.Vec.index_mut_usize at hdMut
          obtain ⟨_, _, hdMut⟩ := bind_eq_ok hdMut
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdMut)
          simp only [alloc.vec.Vec.set_val_eq, cast_usize_val]
        obtain ⟨hcc, hpr, hnr⟩ := classify_decl_meta_ok hcls
        refine ⟨by rw [hdEq, List.length_set, hdlen], by rw [hmEq, List.length_set, hmlen], ?_, ?_, ?_⟩
        · intro n hn
          by_cases hne : n = nm
          · subst hne
            simp only [↓reduceIte, hdEq, List.getElem?_set_self (by rw [hdlen]; exact hn)]
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            simp only [hne, ↓reduceIte, hdEq, List.getElem?_set_ne hnv]
        · intro n d hdAt
          by_cases hne : n = nm
          · subst hne
            rw [hdEq, List.getElem?_set_self (by rw [hdlen]; exact hltVal)] at hdAt
            cases Option.some.inj (Option.some.inj hdAt)
            exact ⟨{ «class» := cls, flags, height := hgt },
              by rw [hmEq, List.getElem?_set_self (by rw [hmlen]; exact hltVal)], hcc, hpr, hnr⟩
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            rw [hdEq, List.getElem?_set_ne hnv] at hdAt
            obtain ⟨dm, hdm, h1, h2, h3⟩ := hsome n d hdAt
            exact ⟨dm, by rw [hmEq, List.getElem?_set_ne hnv]; exact hdm, h1, h2, h3⟩
        · intro n hdAt
          by_cases hne : n = nm
          · subst hne
            rw [hdEq, List.getElem?_set_self (by omega)] at hdAt
            cases hdAt
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            rw [hdEq, List.getElem?_set_ne hnv] at hdAt
            obtain ⟨dm, hdm, h1, h2, h3⟩ := hnone n hdAt
            exact ⟨dm, by rw [hmEq, List.getElem?_set_ne hnv]; exact hdm, h1, h2, h3⟩
      · rename_i hge
        have hgeVal : ¬ nm.val < n_names.val := by
          intro hlt; exact hge (by simpa [cast_usize_val] using hlt)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
        refine ⟨hdlen, hmlen, ?_, hsome, hnone⟩
        intro n hn
        have hne : n ≠ nm := fun h0 => hgeVal (h0 ▸ hn)
        simp [hne]
    obtain ⟨hd1len, hm1len, h1at, h1some, h1none⟩ := hStepSpec
    have hfresh1 : ∀ (n : U32), n.val < n_names.val →
        ∀ d, (n, d) ∈ tl → dense1.val[n.val]? = some none := by
      intro n hn d hmem
      have hne : n ≠ nm := fun h0 => hNotInTl d (h0 ▸ hmem)
      have h0 := h1at n hn
      simp only [hne, ↓reduceIte] at h0
      rw [h0]
      exact hfresh n hn d (List.mem_cons_of_mem _ hmem)
    obtain ⟨hd'len, hm'len, h'at, h'some, h'none⟩ :=
      ih ⟨tl⟩ dense1 dense' meta1 meta' hnd.2 hd1len hm1len hfresh1 h1some h1none h
    refine ⟨hd'len, hm'len, fun n hn => ⟨?_, ?_⟩, h'some, h'none⟩
    · intro d hmem
      rcases List.mem_cons.mp hmem with heq | hmemTl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have h2 := (h'at n hn).2 hNotInTl
        have h1 := h1at n hn
        simp only [↓reduceIte] at h1
        exact h2.trans h1
      · exact (h'at n hn).1 d hmemTl
    · intro hnot
      have hne : n ≠ nm := fun h0 => hnot decl (by subst h0; exact List.mem_cons_self)
      have hnotTl : ∀ d, (n, d) ∉ tl := fun d hmem => hnot d (List.mem_cons_of_mem _ hmem)
      have h2 := (h'at n hn).2 hnotTl
      have h1 := h1at n hn
      simp only [hne, ↓reduceIte] at h1
      exact h2.trans h1

/-- `env.Environment.checking_tables` produces a `CheckingCache` satisfying all `EnvRows` table
invariants (`dense`, `metaAbsent`, `metaClass`, `metaNonrec`, `metaPresent`). -/
private theorem checking_tables_envRows {ev : env.Environment} {rows : U32 → Option env.Decl}
    {cc : alloc.sync.Arc env.CheckingCache}
    (hE : EnvRows ev rows) (hNamed : ∀ n d, rows n = some d → n.val < arenaLen ev.names)
    (_hNWF : InMemoryArenaWF ev.names)
    (h : env.Environment.checking_tables ev = Result.ok cc) :
    (∀ ds, (alloc.sync.Arc.deref cc).dense_decls = some ds →
      ∀ n : U32, (ds.val[n.val]?).join = rows n) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ n : U32, ms.val[n.val]? = none → rows n = none) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → codeClass m.«class» = classOf ((rows n).map declInfo)) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 2#u8) != 0#u8) = true ↔ NonrecRow (rows n))) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 1#u8) != 0#u8) = true ↔ (rows n).isSome)) := by
  unfold env.Environment.checking_tables at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold storage.Map.is_local_only at hb
  have hbEq : b = core.option.Option.is_none (alloc.sync.Arc.deref ev.decls).flat :=
    (Result.ok_injective hb).symm
  obtain ⟨⟨dd, dm⟩, hpair, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
    exact ⟨(fun _ h0 => by cases h0), (fun _ h0 => by cases h0), (fun _ h0 => by cases h0),
      (fun _ h0 => by cases h0), (fun _ h0 => by cases h0)⟩
  | true =>
    simp only [↓reduceIte] at hpair
    have hFlatNone : (alloc.sync.Arc.deref ev.decls).flat = none := by
      cases hf : (alloc.sync.Arc.deref ev.decls).flat with
      | none => rfl
      | some _ => rw [hf] at hbEq; cases hbEq
    obtain ⟨n_names, hn_names, hpair⟩ := bind_eq_ok hpair
    have hnLen : n_names.val = arenaLen ev.names := arena_len_spec hn_names
    obtain ⟨dense0, hdense0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨dm0, hdm0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨meta0, hmeta0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨iter, hiter, hpair⟩ := bind_eq_ok hpair
    obtain ⟨⟨dense1, meta1⟩, hloop, hpair⟩ := bind_eq_ok hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
    have hd0Val : dense0.val = List.replicate n_names.val none := by
      have hsp := alloc.vec.from_elem_spec
        (core.option.Option.Insts.CoreCloneClone (core.clone.CloneArc env.Decl)) none n_names rfl
      rw [hdense0, WP.spec_ok] at hsp; exact hsp.1
    have hm0Val : meta0.val = List.replicate n_names.val dm0 := by
      have hsp := alloc.vec.from_elem_spec env.DeclMeta.Insts.CoreCloneClone dm0 n_names rfl
      rw [hmeta0, WP.spec_ok] at hsp; exact hsp.1
    have hdm0Eq : dm0 = { «class» := 0#u8, flags := 0#u8, height := 0#u32 } := by
      unfold env.DeclMeta.Insts.CoreDefaultDefault.default at hdm0
      exact (Result.ok_injective hdm0).symm
    have hIterSpec : iter.remaining.Perm (alloc.sync.Arc.deref ev.decls).«local».contents.entries ∧
        (iter.remaining.map Prod.fst).Nodup := by
      unfold storage.Map.local_entries at hiter
      simp only [alloc.sync.Arc.deref] at hFlatNone ⊢
      rw [hFlatNone] at hiter
      simp only [core.option.Option.is_none, Option.isNone, massert, ↓reduceIte, bind_ok] at hiter
      unfold std.collections.hash.map.HashMap.iter at hiter
      cases Result.ok_injective hiter
      have hp := KernelModel.mapOrder_perm (alloc.sync.Arc.deref ev.decls).«local»
      exact ⟨hp, (hp.map Prod.fst).nodup_iff.mpr (alloc.sync.Arc.deref ev.decls).«local».contents.unique⟩
    have hRowsMem : ∀ (n : U32) (d : env.Decl), (n, d) ∈ iter.remaining ↔ rows n = some d := by
      intro n d
      have hmap := hE.map n
      unfold Leap.EndStatement.lookupDeclInMap storage.Map.get at hmap
      simp only [alloc.sync.Arc.deref] at hFlatNone hmap
      rw [hFlatNone] at hmap
      unfold std.collections.hash.map.HashMap.get at hmap
      rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩] at hmap
      have hlu : Option.map Prod.snd (List.find? (fun x => decide (x.1 = n)) ev.decls.«local».contents.entries) = rows n := by
        simp only [id, bind_ok] at hmap
        split at hmap
        · rename_i heq
          simp only [core.option.Option.is_none] at hmap
          convert heq.trans (Result.ok_injective hmap) using 3
          exact congrArg (@decide _) (Subsingleton.elim _ _)
        · convert Result.ok_injective hmap using 3
          exact congrArg (@decide _) (Subsingleton.elim _ _)
      rw [← hlu, hIterSpec.1.mem_iff]
      have huniq := (alloc.sync.Arc.deref ev.decls).«local».contents.unique
      simp only [alloc.sync.Arc.deref] at huniq ⊢
      constructor
      · intro hmem
        have hfind : ∃ p, ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) = some p := by
          cases hf : ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) with
          | none =>
            have hfa := List.find?_eq_none.mp hf (n, d) hmem
            simp at hfa
          | some p => exact ⟨p, rfl⟩
        obtain ⟨p, hp⟩ := hfind
        have hpMem : p ∈ ev.decls.«local».contents.entries := List.mem_of_find?_eq_some hp
        have hpFst : p.1 = n := of_decide_eq_true (by simpa using List.find?_some hp)
        have hpeq : p = (n, d) := by
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpMem
          obtain ⟨j, hj, hdj⟩ := List.getElem_of_mem hmem
          have hij : i = j := by
            have hInj := (List.Nodup.getElem_inj_iff huniq (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp
            apply hInj
            simp only [List.getElem_map, hpi, hdj, hpFst]
          subst hij; rw [← hpi, hdj]
        rw [hp, hpeq]; rfl
      · intro hl
        cases hf : ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) with
        | none => rw [hf] at hl; cases hl
        | some p =>
          rw [hf] at hl
          have hps : p.2 = d := Option.some.inj hl
          have hpf : p.1 = n := of_decide_eq_true (by simpa using List.find?_some hf)
          have hpeq : p = (n, d) := Prod.ext hpf hps
          rw [← hpeq]; exact List.mem_of_find?_eq_some hf
    obtain ⟨hd1len, hm1len, hd1at, h1some, h1none⟩ :=
      checking_tables_loop_ok ev n_names (alloc.sync.Arc.deref ev.decls) iter dense0 dense1 meta0 meta1
        hIterSpec.2 (by rw [hd0Val, List.length_replicate]) (by rw [hm0Val, List.length_replicate])
        (fun n hn _ _ => by rw [hd0Val, List.getElem?_replicate]; simp [hn])
        (fun n d h0 => by rw [hd0Val, List.getElem?_replicate] at h0; split at h0 <;> cases h0)
        (fun n h0 => by
          have hn : n.val < n_names.val := by
            rw [hd0Val, List.getElem?_replicate] at h0
            split at h0
            · assumption
            · cases h0
          refine ⟨dm0, by rw [hm0Val, List.getElem?_replicate]; simp [hn], ?_, ?_, ?_⟩
          · rw [hdm0Eq]; rfl
          · rw [hdm0Eq]; decide
          · rw [hdm0Eq]; decide)
        hloop
    have hdJoin : ∀ n : U32, (dense1.val[n.val]?).join = rows n := by
      intro n
      cases hr : rows n with
      | none =>
        by_cases hn : n.val < n_names.val
        · have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hm => by
            rw [hRowsMem n d, hr] at hm; cases hm
          rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]
          simp [hn]
        · rw [List.getElem?_eq_none (by omega)]; rfl
      | some d =>
        have hn : n.val < n_names.val := by rw [hnLen]; exact hNamed n d hr
        rw [(hd1at n hn).1 d ((hRowsMem n d).mpr hr)]; rfl
    refine ⟨fun ds hds n => by cases Option.some.inj hds; exact hdJoin n,
      fun ms hms n hnone => by
        cases Option.some.inj hms
        have hge : n_names.val ≤ n.val := by
          by_contra hlt; rw [List.getElem?_eq_getElem (by omega)] at hnone; cases hnone
        cases hr : rows n with
        | none => rfl
        | some d =>
          have := hNamed n d hr; omega,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', hcc, _, _⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hcc
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', hcc, _, _⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hcc,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', _, _, hnr⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hnr, NonrecRow]
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', _, _, hnr⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hnr,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', _, hpr, _⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hpr]
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', _, hpr, _⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hpr]⟩

/-- **Rust-faithful `snapshot_for_checking` framing (reconciles `O1` directly from `Kernel.Funs`):**
`env.Environment.snapshot_for_checking` preserves `decls`, `name_map`, `arenaLen`, `names` cells,
and `name_keys` cells on BOTH the snapshot `env1` and the updated parent `ev'`, leaves
`ev'.checking_cache = ev.checking_cache` and `ev'.name_intern = ev.name_intern`, and proves
`EnvOK` on `env1` (including its `some checking_tables` cache!) for every `EnvOK` on `ev`. -/
theorem snapshot_for_checking_framing {ev ev' : env.Environment}
    {env1 : alloc.sync.Arc env.Environment} {snap : env.SnapshotLease}
    (hNWF : InMemoryArenaWF ev.names) (hKWF : InMemoryArenaWF ev.name_keys)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : env.Environment.snapshot_for_checking ev = Result.ok ((env1, snap), ev')) :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧
    arenaLen ev'.names = arenaLen ev.names ∧
    arenaLen ev'.name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) ∧
    (alloc.sync.Arc.deref env1).decls = ev.decls ∧
    (alloc.sync.Arc.deref env1).name_map = ev.name_map ∧
    InMemoryArenaWF (alloc.sync.Arc.deref env1).names ∧
    InMemoryArenaWF (alloc.sync.Arc.deref env1).name_keys ∧
    arenaLen (alloc.sync.Arc.deref env1).names = arenaLen ev.names ∧
    arenaLen (alloc.sync.Arc.deref env1).name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell (alloc.sync.Arc.deref env1).names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell (alloc.sync.Arc.deref env1).name_keys k = arenaCell ev.name_keys k) ∧
    (∀ (t : term.Terms) (ctx : synthetic.Context) (rows : U32 → Option env.Decl),
      EnvOK t ev ctx rows → EnvOK t (alloc.sync.Arc.deref env1) ctx rows) := by
  unfold env.Environment.snapshot_for_checking at h
  obtain ⟨⟨b0, a0⟩, ha0, h⟩ := bind_eq_ok h
  obtain ⟨uMb0, hmb0, h⟩ := bind_eq_ok h
  cases uMb0
  have hb0 : b0 = true := massert_ok hmb0
  rw [hb0] at ha0
  obtain ⟨⟨b1, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨uMb1, hmb1, h⟩ := bind_eq_ok h
  cases uMb1
  have hb1 : b1 = true := massert_ok hmb1
  rw [hb1] at ha1
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨⟨nc, _⟩, np⟩, hnf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨kc, _⟩, kp⟩, hkf, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.new] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  obtain ⟨hwn0, hln0, hcn0, _⟩ := arena_freeze_ok hNWF hArcGetMut ha0
  obtain ⟨hwk0, hlk0, hck0, _⟩ := arena_freeze_ok hKWF hArcGetMut ha1
  obtain ⟨hwnc, hwnp, hlnc, hlnp, hcnc, hcnp, _, _, _, _, _⟩ := arena_fork_leased_ok hwn0 hnf
  obtain ⟨hwkc, hwkp, hlkc, hlkp, hckc, hckp, _, _, _, _, _⟩ := arena_fork_leased_ok hwk0 hkf
  refine ⟨rfl, rfl, rfl, rfl, hwnp, hwkp, hlnp.trans hln0, hlkp.trans hlk0,
    fun k => (hcnp k).trans (hcn0 k), fun k => (hckp k).trans (hck0 k),
    rfl, rfl, hwnc, hwkc, hlnc.trans hln0, hlkc.trans hlk0,
    fun k => (hcnc k).trans (hcn0 k), fun k => (hckc k).trans (hck0 k), ?_⟩
  intro t ctx rows hE
  have hE0 : EnvRows { ev with names := a0, name_keys := a1 } rows :=
    { map := hE.table.map, names := hE.table.names, dense := hE.table.dense,
      metaAbsent := hE.table.metaAbsent, metaClass := hE.table.metaClass,
      metaNonrec := hE.table.metaNonrec, metaPresent := hE.table.metaPresent }
  obtain ⟨hdense, hma, hmc, hmn, hmp⟩ := checking_tables_envRows hE0
    (fun n d hd => by rw [hln0]; exact hE.rowsNamed n d hd) hwn0 ha2
  exact
    { table :=
        { map := hE.table.map
          names := hE.table.names
          dense := fun c ds hc hds => by cases Option.some.inj hc; exact hdense ds hds
          metaAbsent := fun c ms hc hms => by cases Option.some.inj hc; exact hma ms hms
          metaClass := fun c ms hc hms => by cases Option.some.inj hc; exact hmc ms hms
          metaNonrec := fun c ms hc hms => by cases Option.some.inj hc; exact hmn ms hms
          metaPresent := fun c ms hc hms => by cases Option.some.inj hc; exact hmp ms hms }
      tyClosed := hE.tyClosed
      valueClosed := hE.valueClosed
      rhsClosed := hE.rhsClosed
      resLevel := hE.resLevel
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht =>
        hE.reservedSafe n d text hd (by rw [← (hcnc n.val).trans (hcn0 n.val)]; exact hc) ht
      reservedNamed := fun text n ht hr => by
        simp only [alloc.sync.Arc.deref] at hr ⊢
        rw [hcnc n.val, hcn0 n.val]
        exact hE.reservedNamed text n ht hr
      rowsNamed := fun n d hd => by
        simp only [alloc.sync.Arc.deref]
        rw [hlnc, hln0]
        exact hE.rowsNamed n d hd
      namesWF := hwnc
      quotKind := hE.quotKind }

/-- `env.Environment.retire_snapshot` preserves `decls`, `name_map`, `name_intern`,
`checking_cache`, `InMemoryArenaWF`, `arenaLen`, `arenaCell names`, `arenaCell name_keys`,
and `FlushNameTablesOK`. -/
theorem retire_snapshot_framing {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    ev'.names.base = ev.names.base ∧
    ev'.name_keys.base = ev.name_keys.base ∧
    arenaLen ev'.names = arenaLen ev.names ∧
    arenaLen ev'.name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) := by
  unfold env.Environment.retire_snapshot at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hnb, _, hln, hcn⟩ := arena_retire_ok ha
  obtain ⟨hkb, _, hlk, hck⟩ := arena_retire_ok ha1
  exact ⟨rfl, rfl, rfl, rfl, hnb, hkb, hln, hlk, hcn, hck⟩

private theorem settle_batch_loop_terms_stores (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms)
      (b : Bool) (v : alloc.vec.Vec nbe.Store)
      (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store)
      (seen' : alloc.vec.Vec Bool),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 =
        Result.ok (t', b', v', seen', none, none) →
      earliest = none ∧ panic1 = none ∧
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
      arenaLen t'.u.levels = arenaLen t.u.levels ∧
      (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
      (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
      (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
      (∀ s ∈ v'.val, s ∈ v.val ∨
        ∃ d ∈ iter.val, ∃ lr pan cov,
          parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), s, lr, pan, cov))) := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' hok hlw hinst h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next_cases hnext with ⟨rfl, hemp⟩ | ⟨d, rfl, hcons⟩
  · simp only at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, -, rfl, -, rfl, rfl⟩ := hinj
    exact ⟨rfl, rfl, hok, hlw, hinst, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ hs => .inl hs⟩
  · simp only at h
    obtain ⟨rwait, hwait, h⟩ := bind_eq_ok h
    obtain ⟨received, hrec, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybe_store, lr, lost, covered⟩, hsettle, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨⟨earliest1, panic2⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    obtain ⟨pb, _, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref_mut,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    obtain ⟨⟨b1, s3⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases b1 with
    | false => simp [massert] at h
    | true =>
      simp only [massert, ↓reduceIte, bind_ok] at h
      obtain ⟨hok1, hlw1, hinst1, hln1, hll1, hcn1, hcm1, hcl1⟩ := terms_retire_ok hok hlw hinst ht1
      obtain ⟨he1, hp2, hok', hlw', hinst', hln', hll', hcn', hcm', hcl', hst'⟩ :=
        ih iter1 t1 _ v1 { slice := s3 } earliest1 panic2 t' b' v' seen' hok1 hlw1 hinst1 h
      have hfailNone : failure = none ∧ earliest = none ∧ panic1 = none := by
        cases failure with
        | none =>
          have hinj := Prod.mk.inj (Result.ok_injective hfail)
          exact ⟨rfl, hinj.1.trans he1, hinj.2.trans hp2⟩
        | some f1 =>
          obtain ⟨⟨p3, back⟩, hif, hfail1⟩ := bind_eq_ok hfail
          simp only [Aeneas.Std.uncurry_apply_pair] at hfail1
          obtain ⟨p4, hke, hfail2⟩ := bind_eq_ok hfail1
          obtain ⟨best, rfl, -, -⟩ := keep_earliest_spec hke
          cases lost with
          | true =>
            simp only [↓reduceIte] at hif; cases Result.ok_injective hif
            cases Result.ok_injective hfail2; cases hp2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hif; cases Result.ok_injective hif
            cases Result.ok_injective hfail2; cases he1
      obtain ⟨rfl, rfl, rfl⟩ := hfailNone
      obtain ⟨store, hrec_eq, hms⟩ := settle_worker_outcome_ok hsettle
      have hwaitOk : parse.checkers.Handle.wait d.handle =
          Result.ok (.Ok (.Ok (), store, lr, lost, covered)) := by
        unfold core.result.Result.ok at hrec
        cases rwait with
        | Ok res => cases Result.ok_injective hrec; cases hrec_eq; exact hwait
        | Err _ => cases Result.ok_injective hrec; cases hrec_eq
      refine ⟨rfl, rfl, hok', hlw', hinst', hln'.trans hln1, hll'.trans hll1,
        fun k => (hcn' k).trans (hcn1 k), fun k => (hcm' k).trans (hcm1 k),
        fun k => (hcl' k).trans (hcl1 k), fun s hs => ?_⟩
      rcases hst' s hs with hsv1 | ⟨d', hd', lr', pan', cov', hw'⟩
      · rw [hms] at hv1
        have hpushMem : s ∈ v.val ∨ s = store := by
          unfold alloc.vec.Vec.push at hv1
          dsimp only at hv1
          split at hv1
          · cases Result.ok_injective hv1; simpa using hsv1
          · simp at hv1
        rcases hpushMem with hsv | rfl
        · exact .inl hsv
        · exact .inr ⟨d, by rw [hcons]; exact .head _, lr, lost, covered, hwaitOk⟩
      · exact .inr ⟨d', by rw [hcons]; exact .tail _ hd', lr', pan', cov', hw'⟩

/-- **Full physical framing of `parse.Input.finish` (both `pending_batch = none` and `some pb`):**
frames `t` (`StoreOK`, `LevelArenaWF`, `InstOK`, `arenaLen`, all `arenaCell`s via `terms_retire_ok`),
`env` (`decls`, `name_map`, `name_intern`, `checking_cache`, `FlushNameTablesOK`, `EnvOK` via
`retire_snapshot_framing`), `context`, `checks`, `views`, `transaction`, `transaction_failed`, and
tracks every store returned to `inp'.stores`. -/
theorem finish_framing
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : FlushNameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.checks = inp.checks ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    arenaLen inp'.t.scope.nodes = arenaLen inp.t.scope.nodes ∧
    arenaLen inp'.t.u.levels = arenaLen inp.t.u.levels ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    FlushNameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    (∀ s ∈ inp'.stores.val, s ∈ inp.stores.val ∨
      ∃ d ∈ inp.pending.val, ∃ lr pan cov,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), s, lr, pan, cov))) := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hv1_iter : v1.val = [] ∧ iter.val = inp.pending.val := by
    unfold core.mem.take at htake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
    unfold alloc.vec.IntoIteratorVec.into_iter at hiter
    cases Result.ok_injective hiter
    exact ⟨rfl, rfl⟩
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some batch2 =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases inp.pending_batch with
        | none =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    obtain ⟨-, -, hok1, hlw1, hinst1, hln1, hll1, hcn1, hcm1, hcl1, hst1⟩ :=
      settle_batch_loop_terms_stores inp.pending_batch iter inp.t inp.large_checking_release
        inp.stores seen0 none none t1 b1 v2 seen1 hok hlw hinst hloop
    rw [hv1_iter.2] at hst1
    cases hpb : inp.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      have h0 := Prod.mk.inj (Result.ok_injective hset)
      obtain ⟨rfl, rfl⟩ := h0
      have hc0 : c0 = t1 := (hMapErrOk _ _ _ hme).2
      subst hc0
      have hE' := envOK_of_cells_eq hE rfl rfl rfl hE.namesWF rfl (fun _ => rfl) hcn1 hll1
      exact ⟨hv1_iter.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok1, hlw1, hinst1, hln1, hll1,
        hcn1, hcm1, hcl1, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hnt, hE', hst1⟩
    | some pb =>
      rw [hpb] at hset
      obtain ⟨self3, hrel, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      have h0 := Prod.mk.inj (Result.ok_injective hset)
      obtain ⟨rfl, rfl⟩ := h0
      have hc0 : c0 = self3.t := (hMapErrOk _ _ _ hme).2
      subst hc0
      unfold parse.Input.release_batch at hrel
      simp only [core.mem.drop, bind_ok] at hrel
      obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
      cases Result.ok_injective hrel
      obtain ⟨hdecls, hnm, hni, hcc, hnb, hkb, hlnE, hlkE, hcnE, hckE⟩ := retire_snapshot_framing hret
      have hwn' : InMemoryArenaWF eRet.names :=
        ⟨by rw [hnb]; exact hnt.1.unpacked, by rw [hnb]; exact hnt.1.baseLen, by rw [hlnE]; exact hnt.1.bounded⟩
      have hwk' : InMemoryArenaWF eRet.name_keys :=
        ⟨by rw [hkb]; exact hnt.2.1.unpacked, by rw [hkb]; exact hnt.2.1.baseLen, by rw [hlkE]; exact hnt.2.1.bounded⟩
      have hnt' := flushNameTablesOK_of_cells_eq hnt hnm hwn' hwk' hlnE hlkE hcnE hckE
      have hE' := envOK_of_cells_eq hE hdecls hnm hcc hwn' hlnE hcnE hcn1 hll1
      exact ⟨hv1_iter.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok1, hlw1, hinst1, hln1, hll1,
        hcn1, hcm1, hcl1, hdecls, hnm, hni, hcc, hcnE, hckE, hnt', hE', hst1⟩

/-- Direct induction on `parse.Input.dispatch_loop` (using no extra per-call contracts beyond
`Kernel.Funs`, its generated `FunsExternal` model, and Lean's standard axioms):
every dispatched handle `d ∈ dispatchedOut.val` is either already in `dispatched.val` or was
spawned by `parse.checkers.run` on `work.call_mut (wid, terms, st)` where `terms` came from
`term.Terms.fork_leased` and `st` came from `self.stores.pop().unwrap_or_default()`. -/
theorem dispatch_loop_workers_ok {W T1 : Type}
    (instOnce : core.ops.function.FnOnce W Unit
      (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (instMut : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W)
    (Pwork : T1 → Prop) (hWorkKeep : ∀ w args w' cl, Pwork w → instMut.call_mut w args = Result.ok (cl, w') → Pwork w')
    (Pstore : nbe.Store → Prop) (hDefStore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s)
    (tBase : term.Terms) :
    ∀ (iter : core.ops.range.Range Usize) (inp inp' : parse.Input) (work : T1)
      (disp disp' : alloc.vec.Vec parse.Dispatched),
      Pwork work →
      (∀ s ∈ inp.stores.val, Pstore s) →
      StoreOK inp.t.u.levels inp.t.scope →
      LevelArenaWF inp.t.u.levels →
      InstOK inp.t →
      inp.t.scope.nodes.base = tBase.scope.nodes.base →
      inp.t.scope.«meta».base = tBase.scope.«meta».base →
      inp.t.u.levels.base = tBase.u.levels.base →
      (∀ k, arenaCell inp.t.scope.nodes k = arenaCell tBase.scope.nodes k) →
      (∀ k, arenaCell inp.t.scope.«meta» k = arenaCell tBase.scope.«meta» k) →
      (∀ k, arenaCell inp.t.u.levels k = arenaCell tBase.u.levels k) →
      parse.Input.dispatch_loop instOnce instMut iter inp work disp = Result.ok (.Ok disp', inp') →
      inp'.env = inp.env ∧ inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.context = inp.context ∧ inp'.generations = inp.generations ∧ inp'.checks = inp.checks ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
      (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
      (∀ k, arenaCell inp'.t.u.levels k = arenaCell tBase.u.levels k) ∧
      (∀ s ∈ inp'.stores.val, Pstore s) ∧
      (∀ d ∈ disp'.val, d ∈ disp.val ∨
        ∃ (w0 : T1) (wid : Usize) (terms : term.Terms) (st : nbe.Store) (cl : W) (w1 : T1),
          Pwork w0 ∧ Pstore st ∧
          StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
          terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
          terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
          terms.scope.nodes.base = tBase.scope.nodes.base ∧
          terms.scope.«meta».base = tBase.scope.«meta».base ∧
          terms.u.levels.base = tBase.u.levels.base ∧
          (∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
          (∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
          (∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k) ∧
          instMut.call_mut w0 (wid, terms, st) = Result.ok (cl, w1) ∧
          parse.checkers.run instOnce cl = Result.ok (.Ok d.handle)) := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp inp' work disp disp' hPw hPs hok hlw hinst hbn hbm hbl hcn hcm hcl h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨hOk, rfl⟩ := hinj
    cases core.result.Result.Ok.inj hOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok, hlw, hinst, hcn, hcm, hcl, hPs, fun d hd => Or.inl hd⟩
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t'⟩, hfk, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, v⟩, hpop, h⟩ := bind_eq_ok h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨⟨cl, work1⟩, hcmut, h⟩ := bind_eq_ok h
    obtain ⟨rRun, hrRun, h⟩ := bind_eq_ok h
    cases rRun with
    | Err _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok hdl =>
      obtain ⟨disp1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨hokC, hlwC, hinstC, hokP, hlwP, hinstP, hcnC, hcmC, hclC, hcnP, hcmP, hclP,
        hpnc, hpmc, hplc, htnc, htmc, htlc, _, _, hbnc, hbmc, hblc, hbnp, hbmp, hblp⟩ :=
        terms_fork_leased_ok hok hlw hinst hfk
      have hPopSpec : (∀ s ∈ v.val, Pstore s) ∧ Pstore st := by
        unfold alloc.vec.Vec.pop at hpop
        cases hrv : inp.stores.val using List.reverseRecOn with
        | nil =>
          simp [hrv] at hpop
          obtain ⟨ho1, hveq⟩ := hpop
          rw [← ho1] at hst
          unfold core.option.Option.unwrap_or_default at hst
          refine ⟨fun s hs => ?_, hDefStore st hst⟩
          have hvv : v.val = [] := by
            have := congrArg alloc.vec.Vec.val hveq.symm
            simpa [alloc.vec.Vec.from_val] using this
          rw [hvv] at hs; cases hs
        | append_singleton xs x =>
          simp [hrv] at hpop
          obtain ⟨ho1, hveq⟩ := hpop
          rw [← ho1] at hst
          unfold core.option.Option.unwrap_or_default at hst
          have hxst : x = st := Result.ok_injective hst
          subst hxst
          have hvv : v.val = xs := by
            have := congrArg alloc.vec.Vec.val hveq.symm
            simpa [alloc.vec.Vec.from_val] using this
          refine ⟨fun s hs => hPs s ?_, hPs x (by rw [hrv]; simp)⟩
          rw [hrv, List.mem_append]; exact Or.inl (hvv ▸ hs)
      have hPw1 := hWorkKeep work (wid, terms, st) work1 cl hPw hcmut
      obtain ⟨hev, hjb, hpd, hpb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', hDisp'⟩ :=
        ih iter1 { inp with t := t', stores := v } inp' work1 disp1 disp'
          hPw1 hPopSpec.1 hokP hlwP hinstP (hbnp.trans hbn) (hbmp.trans hbm) (hblp.trans hbl)
          (fun k => (hcnP k).trans (hcn k)) (fun k => (hcmP k).trans (hcm k)) (fun k => (hclP k).trans (hcl k)) h
      refine ⟨hev, hjb, hpd, hpb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd => ?_⟩
      rcases hDisp' d hd with hd1 | hnew
      · have hpushMem : d ∈ disp.val ∨ d = { handle := hdl, lease } := by
          unfold alloc.vec.Vec.push at hpush
          dsimp only at hpush
          split at hpush
          · cases Result.ok_injective hpush
            simpa using hd1
          · simp at hpush
        rcases hpushMem with hd0 | rfl
        · exact Or.inl hd0
        · exact Or.inr ⟨work, wid, terms, st, cl, work1, hPw, hPopSpec.2, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc.trans hbn, hbmc.trans hbm, hblc.trans hbl,
            fun k => (hcnC k).trans (hcn k), fun k => (hcmC k).trans (hcm k), fun k => (hclC k).trans (hcl k),
            hcmut, hrRun⟩
      · exact Or.inr hnew

/-- **Direct `parse.Input.submit_jobs` soundness (zero `submitBatchLaws` — uses ONLY `poolRunAndWaitLaw`):**
when `submit_jobs` returns `.Ok ()`, it clears `jobs`, installs `pending_batch = some pb` with
`pb.jobs.val = inp.jobs.val`, exports the frozen `tBase` (`tail = []`), preserves `decls`/`name_map`/
`checking_cache`/`FlushNameTablesOK`/`EnvOK`/`arenaCell` on BOTH `pb.env` and `inp'`, and attributes
EVERY dispatched worker handle `d ∈ inp'.pending.val` directly to `parse.worker_entry` on a
private-forked `terms` sharing `tBase`'s `.base` arenas and a valid `st` from the store pool. -/
theorem submit_jobs_ok
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize}
    (Pstore : nbe.Store → Prop) (hDefStore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s)
    (hPs : ∀ s ∈ inp.stores.val, Pstore s)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : FlushNameTablesOK inp.env)
    (h : parse.Input.submit_jobs inp store_budget = Result.ok (.Ok (), inp')) :
    ∃ (pb : parse.PendingBatch) (tBase : term.Terms),
      inp'.pending_batch = some pb ∧
      inp'.jobs.val = [] ∧
      pb.jobs.val = inp.jobs.val ∧
      pb.env.decls = inp.env.decls ∧
      pb.env.name_map = inp.env.name_map ∧
      (∀ k, arenaCell pb.env.names k = arenaCell inp.env.names k) ∧
      (∀ k, arenaCell pb.env.name_keys k = arenaCell inp.env.name_keys k) ∧
      (∀ (t : term.Terms) (ctx : synthetic.Context) (rows : U32 → Option env.Decl),
        EnvOK t inp.env ctx rows → EnvOK t pb.env ctx rows) ∧
      inp'.env.decls = inp.env.decls ∧
      inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_intern = inp.env.name_intern ∧
      inp'.env.checking_cache = inp.env.checking_cache ∧
      (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
      (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
      FlushNameTablesOK inp'.env ∧
      (∀ (ctx : synthetic.Context) (rows : U32 → Option env.Decl),
        EnvOK inp.t inp.env ctx rows → EnvOK inp'.t inp'.env ctx rows) ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = inp.transaction_failed ∧
      inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp'.checks = inp.checks ∧
      StoreOK tBase.u.levels tBase.scope ∧ LevelArenaWF tBase.u.levels ∧ InstOK tBase ∧
      tBase.scope.nodes.tail.val = [] ∧ tBase.scope.«meta».tail.val = [] ∧ tBase.u.levels.tail.val = [] ∧
      (∀ k, arenaCell tBase.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
      (∀ k, arenaCell tBase.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
      (∀ k, arenaCell tBase.u.levels k = arenaCell inp.t.u.levels k) ∧
      arenaLen tBase.u.levels = arenaLen inp.t.u.levels ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
      (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
      (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
      (∀ s ∈ inp'.stores.val, Pstore s) ∧
      (∀ d ∈ inp'.pending.val, ∀ res,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
        ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
          (ranges : T0) (okFlag : Bool),
          Pstore st ∧
          StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
          terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
          terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
          terms.scope.nodes.base = tBase.scope.nodes.base ∧
          terms.scope.«meta».base = tBase.scope.«meta».base ∧
          terms.u.levels.base = tBase.u.levels.base ∧
          (∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
          (∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
          (∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k) ∧
          parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
            pb.store_budget = Result.ok (res, okFlag)) := by
  unfold parse.Input.submit_jobs at h
  obtain ⟨tFrz, htFrz, h⟩ := bind_eq_ok h
  obtain ⟨⟨vJobs, vEmpty⟩, htakeJ, h⟩ := bind_eq_ok h
  have hvJobsEq : vJobs = inp.jobs ∧ vEmpty.val = [] := by
    unfold core.mem.take at htakeJ
    dsimp only [alloc.vec.Vec.Insts.CoreDefaultDefault] at htakeJ
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at htakeJ
    obtain ⟨v0, hv0, htakeJ⟩ := bind_eq_ok htakeJ
    cases Result.ok_injective hv0
    have hinj := Result.ok_injective htakeJ
    simp only [Prod.mk.injEq] at hinj
    exact ⟨hinj.1.symm, by rw [← hinj.2]; rfl⟩
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v3, dg1, order⟩, hOrd, h⟩ := bind_eq_ok h
  have hv3Eq : v3 = vEmpty := by
    split at hOrd
    · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
    · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
  obtain ⟨⟨⟨env1, snap⟩, eSnap⟩, hSnap, h⟩ := bind_eq_ok h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨workers, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, dispRes⟩, hDisp, h⟩ := bind_eq_ok h
  cases dispRes with
  | Err e1 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok disp1 =>
    have hinjOut := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinjOut
    obtain ⟨_, rfl⟩ := hinjOut
    obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, hlnF, hllF, htnF, htmF, htlF⟩ :=
      terms_freeze_ok hok hlw hinst hArcGetMut htFrz
    obtain ⟨heD, heNM, heNI, heCC, heNWF, heKWF, heLenN, heLenK, heNames, heKeys,
      h1D, h1NM, _, _, _, _, h1Names, h1Keys, h1EnvOK⟩ :=
      snapshot_for_checking_framing hnt.1 hnt.2.1 hArcGetMut hSnap
    have hntSnap : FlushNameTablesOK eSnap :=
      flushNameTablesOK_of_cells_eq hnt heNM heNWF heKWF heLenN heLenK heNames heKeys
    let pb : parse.PendingBatch :=
      { snapshot := snap, jobs := vJobs, env := env1, order := order,
        reordered := decide (alloc.vec.Vec.len vJobs ≥ parse.REORDER_MIN_JOBS),
        store_budget }
    -- Split on `workers = 1#usize` vs `workers ≠ 1#usize` in `hDisp`:
    have hBranch :
        self1.env = eSnap ∧ self1.jobs = v3 ∧ self1.views = inp.views ∧
        self1.transaction = inp.transaction ∧ self1.transaction_failed = inp.transaction_failed ∧
        self1.context = inp.context ∧ self1.generations = inp.generations ∧ self1.checks = inp.checks ∧
        StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
        (∀ k, arenaCell self1.t.scope.nodes k = arenaCell tFrz.scope.nodes k) ∧
        (∀ k, arenaCell self1.t.scope.«meta» k = arenaCell tFrz.scope.«meta» k) ∧
        (∀ k, arenaCell self1.t.u.levels k = arenaCell tFrz.u.levels k) ∧
        (∀ s ∈ self1.stores.val, Pstore s) ∧
        (∀ d ∈ disp1.val, ∀ res,
          parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
          ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
            (ranges : T0) (okFlag : Bool),
            Pstore st ∧
            StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
            terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
            terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
            terms.scope.nodes.base = tFrz.scope.nodes.base ∧
            terms.scope.«meta».base = tFrz.scope.«meta».base ∧
            terms.u.levels.base = tFrz.u.levels.base ∧
            (∀ k, arenaCell terms.scope.nodes k = arenaCell tFrz.scope.nodes k) ∧
            (∀ k, arenaCell terms.scope.«meta» k = arenaCell tFrz.scope.«meta» k) ∧
            (∀ k, arenaCell terms.u.levels k = arenaCell tFrz.u.levels k) ∧
            parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
              pb.store_budget = Result.ok (res, okFlag)) := by
      split at hDisp
      · obtain ⟨⟨disp1', self2⟩, hD1, hD2⟩ := bind_eq_ok hDisp
        have hinjD := Result.ok_injective hD2
        simp only [Prod.mk.injEq] at hinjD
        obtain ⟨rfl, rfl⟩ := hinjD
        unfold parse.Input.dispatch at hD1
        obtain ⟨hev, hjb, _, _, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', hWrk⟩ :=
          dispatch_loop_workers_ok
            parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool
            parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure
            (fun w => w.1 = env1 ∧ w.2.1 = vJobs ∧ w.2.2.1 = order ∧ w.2.2.2.2 = store_budget)
            (fun w args w' cl hPw hcm => by
              dsimp only [parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure] at hcm
              unfold parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure.call_mut at hcm
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcm
              have hweq : w = w' := (Prod.mk.inj (Result.ok_injective hcm)).2
              rw [← hweq]; exact hPw)
            Pstore hDefStore tFrz _ { inp with t := tFrz, env := eSnap, jobs := v3, dep_graph := dg1 } _ _ _ _
            ⟨rfl, rfl, rfl, rfl⟩ hPs hokF hlwF hinstF rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hD1
        refine ⟨hev, hjb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd res hwait => ?_⟩
        rcases hWrk d hd with hd0 | ⟨w0, wid, terms, st, cl, w1, hPw0, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hcmut, hrun⟩
        · cases hd0
        · obtain ⟨okFlag, hcall⟩ := hPool _ cl d.handle res hrun hwait
          dsimp only [parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure] at hcmut
          unfold parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure.call_mut at hcmut
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcmut
          have hclEq := (Prod.mk.inj (Result.ok_injective hcmut)).1
          rw [← hclEq] at hcall
          dsimp only [parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool] at hcall
          unfold parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once at hcall
          simp only [lift, alloc.sync.Arc.deref, bind_ok, hPw0.1, hPw0.2.1, hPw0.2.2.1, hPw0.2.2.2] at hcall
          exact ⟨parse.Cursor, parse.Cursor.Insts.Leap_kernelParseRanges, terms, st,
            { next := 0#usize, «end» := w0.2.2.2.1 }, okFlag, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC,
            by
              have hS : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
                fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
              simpa [pb, hS] using hcall⟩
      · obtain ⟨m0, _, hDisp⟩ := bind_eq_ok hDisp
        obtain ⟨v6, _, hDisp⟩ := bind_eq_ok hDisp
        obtain ⟨⟨disp1', self2⟩, hD1, hD2⟩ := bind_eq_ok hDisp
        have hinjD := Result.ok_injective hD2
        simp only [Prod.mk.injEq] at hinjD
        obtain ⟨rfl, rfl⟩ := hinjD
        unfold parse.Input.dispatch at hD1
        obtain ⟨hev, hjb, _, _, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', hWrk⟩ :=
          dispatch_loop_workers_ok
            parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool
            parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure
            (fun w => w.1 = env1 ∧ w.2.1 = vJobs ∧ w.2.2.1 = order ∧ w.2.2.2.2 = store_budget)
            (fun w args w' cl hPw hcm => by
              dsimp only [parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure] at hcm
              unfold parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure.call_mut at hcm
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcm
              have hweq : w = w' := (Prod.mk.inj (Result.ok_injective hcm)).2
              rw [← hweq]; exact hPw)
            Pstore hDefStore tFrz _ { inp with t := tFrz, env := eSnap, jobs := v3, dep_graph := dg1 } _ _ _ _
            ⟨rfl, rfl, rfl, rfl⟩ hPs hokF hlwF hinstF rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hD1
        refine ⟨hev, hjb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd res hwait => ?_⟩
        rcases hWrk d hd with hd0 | ⟨w0, wid, terms, st, cl, w1, hPw0, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hcmut, hrun⟩
        · cases hd0
        · obtain ⟨okFlag, hcall⟩ := hPool _ cl d.handle res hrun hwait
          dsimp only [parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure] at hcmut
          unfold parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure.call_mut at hcmut
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcmut
          have hclEq := (Prod.mk.inj (Result.ok_injective hcmut)).1
          rw [← hclEq] at hcall
          dsimp only [parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool] at hcall
          unfold parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once at hcall
          simp only [lift, alloc.sync.Arc.deref, bind_ok, hPw0.1, hPw0.2.1, hPw0.2.2.1, hPw0.2.2.2] at hcall
          exact ⟨parse.Shared, parse.Shared.Insts.Leap_kernelParseRanges, terms, st,
            { queues := alloc.vec.Vec.deref w0.2.2.2.1, worker_id := wid }, okFlag, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC,
            by
              have hS : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
                fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
              simpa [pb, hS] using hcall⟩
    obtain ⟨hevS, hjbS, hvwS, htrS, htfS, hctxS, hgenS, hchkS, hokS, hlwS, hinstS, hcnS, hcmS, hclS, hPsS, hWrkS⟩ := hBranch
    have hllS : arenaLen self1.t.u.levels = arenaLen inp.t.u.levels := by
      have h1 : arenaLen self1.t.u.levels = arenaLen tFrz.u.levels := by
        have hce : ∀ k, arenaCell self1.t.u.levels k = arenaCell tFrz.u.levels k := hclS
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨x, hx⟩ := arenaCell_of_lt hlwF.mem hlt
          rw [← hce] at hx
          have := arenaCell_some_lt hlwS.mem hx; omega
        · obtain ⟨x, hx⟩ := arenaCell_of_lt hlwS.mem hgt
          rw [hce] at hx
          have := arenaCell_some_lt hlwF.mem hx; omega
      exact h1.trans hllF
    refine ⟨pb, tFrz, rfl, by rw [hjbS, hv3Eq]; exact hvJobsEq.2, by dsimp [pb]; rw [hvJobsEq.1],
      h1D, h1NM, h1Names, h1Keys, h1EnvOK,
      by rw [hevS]; exact heD, by rw [hevS]; exact heNM, by rw [hevS]; exact heNI, by rw [hevS]; exact heCC,
      fun k => by rw [hevS]; exact heNames k, fun k => by rw [hevS]; exact heKeys k, by rw [hevS]; exact hntSnap,
      fun ctx rows hE => envOK_of_cells_eq hE (by rw [hevS]; exact heD) (by rw [hevS]; exact heNM)
        (by rw [hevS]; exact heCC) (by rw [hevS]; exact heNWF) (by rw [hevS]; exact heLenN)
        (fun k => by rw [hevS]; exact heNames k) (fun k => (hcnS k).trans (hcnF k)) hllS,
      hvwS, htrS, htfS, hctxS, hgenS, hchkS, hokF, hlwF, hinstF, htnF, htmF, htlF, hcnF, hcmF, hclF, hllF,
      hokS, hlwS, hinstS, fun k => (hcnS k).trans (hcnF k), fun k => (hcmS k).trans (hcmF k),
      fun k => (hclS k).trans (hclF k), hPsS, hWrkS⟩

/-- Worker batch invariant over a snapshot `pb` and frozen base `tBase`: tracks `StoreOK`,
`LevelArenaWF`, `InstOK`, `meta.free = 0`, private-arena flags and `.base` identities, cell
agreement with `tBase`, and cross-generation `StoreInv`. -/
def BatchWorkerInv (pb : parse.PendingBatch) (tBase : term.Terms)
    (knOf : synthetic.Context → nbe.Known)
    (t : term.Terms) (st : nbe.Store) : Prop :=
  StoreOK t.u.levels t.scope ∧
  LevelArenaWF t.u.levels ∧
  InstOK t ∧
  t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true ∧
  t.scope.nodes.base = tBase.scope.nodes.base ∧
  t.scope.«meta».base = tBase.scope.«meta».base ∧
  t.u.levels.base = tBase.u.levels.base ∧
  (∀ k, arenaCell t.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
  (∀ k, arenaCell t.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
  (∀ k, arenaCell t.u.levels k = arenaCell tBase.u.levels k) ∧
  (st.generation = none → ∀ W', StoreInv W' Ghost.init st pb.env ∧ ∀ lid, Ghost.init.locals st.context.val lid = none) ∧
  (∀ gen, st.generation = some gen →
    ∀ job ∈ pb.jobs.val, job.context.generation = gen →
      ∃ G, StoreInv (staticWorld t pb.env job.context (knOf job.context)) G st pb.env ∧
        ∀ lid, G.locals st.context.val lid = none)

private theorem arena_tail_nil_of_same_base_cells {α : Type} {a b : verified_arena.Arena α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b)
    (hbase : a.base = b.base) (hbt : b.tail.val = [])
    (hcells : ∀ k, arenaCell a k = arenaCell b k) :
    a.tail.val = [] := by
  cases ht : a.tail.val with
  | nil => rfl
  | cons x xs =>
    exfalso
    let k := (alloc.sync.Arc.deref b.base).values.val.length
    have ha : arenaCell a k = some x := by
      rw [arenaCell_eq_append hwa, hbase, ht]
      simp only [k, alloc.sync.Arc.deref, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    have hb : arenaCell b k = none := by
      rw [arenaCell_eq_append hwb, hbt, List.append_nil]
      exact List.getElem?_eq_none (Nat.le_refl _)
    rw [hcells k, hb] at ha
    cases ha

private theorem staticWorld_congr_cells
    {t₀ t₁ : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok₀ : StoreOK t₀.u.levels t₀.scope) (hlw₀ : LevelArenaWF t₀.u.levels)
    (hE₀ : EnvOK t₀ ev ctx rows)
    (hcn : ∀ k, arenaCell t₁.scope.nodes k = arenaCell t₀.scope.nodes k)
    (hcl : ∀ k, arenaCell t₁.u.levels k = arenaCell t₀.u.levels k) :
    staticWorld t₁ ev ctx kn = staticWorld t₀ ev ctx kn := by
  have hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes := fun k v hv => by rw [hcn]; exact hv
  have hxL : ArenaExtends t₀.u.levels t₁.u.levels := fun k v hv => by rw [hcl]; exact hv
  have hfnL : arenaCell t₁.u.levels = arenaCell t₀.u.levels := funext hcl
  unfold staticWorld
  congr 1
  · funext e; exact hcn e.val
  · funext l; exact hcl l.val
  · funext l; rw [hfnL]
  · funext n
    simp only [nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok₀ hlw₀ hE₀ hxN hxL]

/-- Bridges any freshly forked worker `(terms, st)` from `submit_jobs_ok` directly into
`BatchWorkerInv pb tBase knOf terms st`. -/
theorem batchWorkerInv_of_fork {pb : parse.PendingBatch} {tBase terms : term.Terms} {st : nbe.Store}
    {knOf : synthetic.Context → nbe.Known}
    (hokC : StoreOK terms.u.levels terms.scope) (hlwC : LevelArenaWF terms.u.levels) (hinstC : InstOK terms)
    (hpnc : terms.scope.nodes.private = true) (hpmc : terms.scope.«meta».private = true)
    (hplc : terms.u.levels.private = true)
    (hbnc : terms.scope.nodes.base = tBase.scope.nodes.base)
    (hbmc : terms.scope.«meta».base = tBase.scope.«meta».base)
    (hblc : terms.u.levels.base = tBase.u.levels.base)
    (hcnC : ∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k)
    (hcmC : ∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k)
    (hclC : ∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k)
    (hStNone : st.generation = none → ∀ W', StoreInv W' Ghost.init st pb.env ∧
      ∀ lid, Ghost.init.locals st.context.val lid = none)
    (hStSome : ∀ gen, st.generation = some gen →
      ∀ job ∈ pb.jobs.val, job.context.generation = gen →
        ∃ G, StoreInv (staticWorld terms pb.env job.context (knOf job.context)) G st pb.env ∧
          ∀ lid, G.locals st.context.val lid = none) :
    BatchWorkerInv pb tBase knOf terms st :=
  ⟨hokC, hlwC, hinstC,
    hpnc, hpmc, hplc, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hStNone, hStSome⟩

/-- **Proved `BatchWorkerInv` step preservation (`hStepOK`):**
eliminates the external `hStepOK` hypothesis of `finish_batch_metalean_sound` by composing
`check_one_metalean_sound` (with `U1` + `R1` + `R2`) and `terms_rewind_private_at_base` across
both the in-budget (`t1 = tVal`) and over-budget (`term.Terms.rewind`) branches. -/
theorem batchWorkerInv_step
    {pb : parse.PendingBatch} {tBase : term.Terms}
    {rowsOf : synthetic.Context → U32 → Option env.Decl}
    {knOf : synthetic.Context → nbe.Known}
    {gOf : synthetic.Context → GenContextC}
    (htailBase : tBase.scope.nodes.tail.val = [] ∧ tBase.scope.«meta».tail.val = [] ∧ tBase.u.levels.tail.val = [])
    (hkn : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context))
    (hdead : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known)
    (hSafe : ∀ job ∈ pb.jobs.val, job.decl.unsafe_ = false)
    (hGenUniq : ∀ j1 ∈ pb.jobs.val, ∀ j2 ∈ pb.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hValEq : ∀ (t0 : term.Terms) (job : parse.Job) (t1 : term.Terms),
      job ∈ pb.jobs.val → builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) → t1 = t0)
    (hBaseOK : ∀ job ∈ pb.jobs.val,
      EnvOK tBase pb.env job.context (rowsOf job.context) ∧
      (∀ n, (staticWorld tBase pb.env job.context (knOf job.context)).authorized n →
        (∀ z, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero = some z →
          (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
            (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero z) ∧
        (∀ s, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ = some s →
          (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
            (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld tBase pb.env job.context (knOf job.context)) (gOf job.context))
    (hokBase : StoreOK tBase.u.levels tBase.scope) (hlwBase : LevelArenaWF tBase.u.levels) :
    ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      BatchWorkerInv pb tBase knOf terms st →
      term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        BatchWorkerInv pb tBase knOf t1 st1 := by
  intro terms st base hIinit hckpt t0 t1 st0 st1 job bud0 bud1 hI0 hmem hchk
  obtain ⟨hokInit, hlwInit, _, _, _, _, hbnInit, hbmInit, hblInit, hcnInit, hcmInit, hclInit, _, _⟩ := hIinit
  obtain ⟨hok0, hlw0, hinst0, hpn0, hpm0, hpl0, hbn0, hbm0, hbl0, hcn0, hcm0, hcl0, hst0None, hst0Some⟩ := hI0
  obtain ⟨hEBase, hAuthBase, hGkmBase⟩ := hBaseOK job hmem
  have hll0 : arenaLen t0.u.levels = arenaLen tBase.u.levels := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hlwBase.mem hlt
      rw [← hcl0] at hx; have := arenaCell_some_lt hlw0.mem hx; omega
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hlw0.mem hgt
      rw [hcl0] at hx; have := arenaCell_some_lt hlwBase.mem hx; omega
  have hE0 : EnvOK t0 pb.env job.context (rowsOf job.context) :=
    envOK_of_cells_eq hEBase rfl rfl rfl hEBase.namesWF rfl (fun _ => rfl) hcn0 hll0
  have hW0Eq : staticWorld t0 pb.env job.context (knOf job.context) =
      staticWorld tBase pb.env job.context (knOf job.context) :=
    staticWorld_congr_cells hokBase hlwBase hEBase hcn0 hcl0
  have hCheckOne := fun (G : Ghost)
      (hSt : (st0.generation = none ∨ st0.generation = some job.context.generation) →
        StoreInv (staticWorld t0 pb.env job.context (knOf job.context)) G st0 pb.env ∧
        ∀ lid, G.locals st0.context.val lid = none) =>
    check_one_metalean_sound (g := gOf job.context) (G := G) (rows := rowsOf job.context)
      (hkn job hmem)
      (fun tVal hv => by
        have htEq : tVal = t0 := hValEq t0 job tVal hmem hv
        subst htEq
        exact ⟨hok0, hlw0, hE0, by rw [hW0Eq]; exact hAuthBase,
          by rw [hW0Eq]; exact hGkmBase, hSt⟩)
      (hdead job hmem) (hSafe job hmem) hchk
  have hPost : ∃ (tVal : term.Terms) (G' : Ghost),
      tVal = t0 ∧
      StoreInv (staticWorld tVal pb.env job.context (knOf job.context)) G' st1 pb.env ∧
      (∀ lid, G'.locals st1.context.val lid = none) ∧
      st1.generation = some job.context.generation ∧
      (t1 = tVal ∨ term.Terms.rewind tVal base = Result.ok t1) := by
    by_cases hgen : st0.generation = none ∨ st0.generation = some job.context.generation
    · obtain ⟨G, hG⟩ : ∃ G, StoreInv (staticWorld t0 pb.env job.context (knOf job.context)) G st0 pb.env ∧
          ∀ lid, G.locals st0.context.val lid = none := by
        rcases hgen with hnone | hsome
        · exact ⟨Ghost.init, hst0None hnone _⟩
        · exact hst0Some _ hsome job hmem rfl
      obtain ⟨store1, tVal, hfc, hgen1', hv, _, G', hinv', hloc', hgen', hbr, _⟩ := hCheckOne G (fun _ => hG)
      have htEq : tVal = t0 := hValEq t0 job tVal hmem hv
      refine ⟨tVal, G', htEq, hinv', hloc', hgen', ?_⟩
      rcases hbr with ⟨ht1, _⟩ | ⟨hrew, _⟩
      · exact .inl ht1
      · exact .inr hrew
    · obtain ⟨store1, tVal, hfc, hgen1', hv, _, G', hinv', hloc', hgen', hbr, _⟩ :=
        hCheckOne Ghost.init (fun hbad => (hgen hbad).elim)
      have htEq : tVal = t0 := hValEq t0 job tVal hmem hv
      refine ⟨tVal, G', htEq, hinv', hloc', hgen', ?_⟩
      rcases hbr with ⟨ht1, _⟩ | ⟨hrew, _⟩
      · exact .inl ht1
      · exact .inr hrew
  obtain ⟨tVal, G', rfl, hinv1, hloc1, hgen1, hbr⟩ := hPost
  rcases hbr with rfl | hrew
  · refine ⟨hok0, hlw0, hinst0, hpn0, hpm0, hpl0, hbn0, hbm0, hbl0, hcn0, hcm0, hcl0,
      (fun hnone => by rw [hgen1] at hnone; cases hnone), ?_⟩
    intro gen hgs job' hmem' hgen'
    rw [hgen1] at hgs
    cases Option.some.inj hgs
    have hctxEq : job'.context = job.context := hGenUniq job' hmem' job hmem hgen'
    rw [hctxEq]
    exact ⟨G', hinv1, hloc1⟩
  · have hInitTail : terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧
        terms.u.levels.tail.val = [] :=
      ⟨arena_tail_nil_of_same_base_cells hokInit.terms.nodesWF hokBase.terms.nodesWF hbnInit htailBase.1 hcnInit,
       arena_tail_nil_of_same_base_cells hokInit.terms.metasWF hokBase.terms.metasWF hbmInit htailBase.2.1 hcmInit,
       arena_tail_nil_of_same_base_cells hlwInit.mem hlwBase.mem hblInit htailBase.2.2 hclInit⟩
    obtain ⟨hok1, hlw1, hinst1, hbn1, hbm1, hbl1, hpn1, hpm1, hpl1, _, _, _, hcn1, hcm1, hcl1⟩ :=
      terms_rewind_private_at_base hokInit hlwInit hInitTail hckpt
        ⟨hbn0.trans hbnInit.symm, hbm0.trans hbmInit.symm, hbl0.trans hblInit.symm, hpn0, hpm0, hpl0⟩
        hok0 hrew
    have hcn1B : ∀ k, arenaCell t1.scope.nodes k = arenaCell tBase.scope.nodes k :=
      fun k => (hcn1 k).trans (hcnInit k)
    have hcm1B : ∀ k, arenaCell t1.scope.«meta» k = arenaCell tBase.scope.«meta» k :=
      fun k => (hcm1 k).trans (hcmInit k)
    have hcl1B : ∀ k, arenaCell t1.u.levels k = arenaCell tBase.u.levels k :=
      fun k => (hcl1 k).trans (hclInit k)
    have hW1Eq : staticWorld t1 pb.env job.context (knOf job.context) =
        staticWorld tVal pb.env job.context (knOf job.context) := by
      rw [staticWorld_congr_cells hokBase hlwBase hEBase hcn1B hcl1B, hW0Eq]
    refine ⟨hok1, hlw1, hinst1, hpn1, hpm1, hpl1, hbn1.trans hbnInit, hbm1.trans hbmInit, hbl1.trans hblInit,
      hcn1B, hcm1B, hcl1B,
      (fun hnone => by rw [hgen1] at hnone; cases hnone), ?_⟩
    intro gen hgs job' hmem' hgen'
    rw [hgen1] at hgs
    cases Option.some.inj hgs
    have hctxEq : job'.context = job.context := hGenUniq job' hmem' job hmem hgen'
    rw [hctxEq, hW1Eq]
    exact ⟨G', hinv1, hloc1⟩

/-- **Cross-Generation Worker Batch Metalean Soundness (`finish_workers_all_jobs_checked` +
`check_one_metalean_sound` + `U1` + `R1` + `R2`):**
when `parse.Input.finish` accepts a pending batch `pb` whose workers were launched from private
forks of `tBase` with `BatchWorkerInv`, EVERY safe job `job ∈ pb.jobs.val` passes `parse.check_one`
with `.Ok ()` and satisfies either `DeclMetaleanSound` or the `DiagnosticFallback` branch of
`check_one_metalean_sound` (with zero unconstrained `(t0, st0)`). -/
theorem finish_batch_metalean_sound
    {inp inp' : parse.Input} {pb : parse.PendingBatch} {tBase : term.Terms}
    {rowsOf : synthetic.Context → U32 → Option env.Decl}
    {knOf : synthetic.Context → nbe.Known}
    {gOf : synthetic.Context → GenContextC}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hkn : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context))
    (hdead : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known)
    (hStepOK : ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      BatchWorkerInv pb tBase knOf terms st →
      term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        BatchWorkerInv pb tBase knOf t1 st1)
    (hValInv : ∀ (t0 : term.Terms) (st0 : nbe.Store) (job : parse.Job),
      BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
      ∀ t1, builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) →
        StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
        EnvOK t1 pb.env job.context (rowsOf job.context) ∧
        (∀ n, (staticWorld t1 pb.env job.context (knOf job.context)).authorized n →
          (∀ z, (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_zero = some z →
            (staticWorld t1 pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_zero z) ∧
          (∀ s, (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_succ = some s →
            (staticWorld t1 pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_succ s)) ∧
        GenKnownMatch (staticWorld t1 pb.env job.context (knOf job.context)) (gOf job.context) ∧
        ((st0.generation = none ∨ st0.generation = some job.context.generation) →
          ∃ G, StoreInv (staticWorld t1 pb.env job.context (knOf job.context)) G st0 pb.env ∧
            ∀ lid, G.locals st0.context.val lid = none))
    (hWorkers : ∀ d ∈ inp.pending.val, ∀ res,
      parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
      ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
        (ranges : T0) (okFlag : Bool),
        BatchWorkerInv pb tBase knOf terms st ∧
        parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
          pb.store_budget = Result.ok (res, okFlag))
    (hpb : inp.pending_batch = some pb)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    ∀ idx : Nat, (hidx : idx < pb.jobs.val.length) →
      let job := pb.jobs.val[idx]'hidx
      job.decl.unsafe_ = false →
      ∃ (t0 tVal : term.Terms) (st0 store1 : nbe.Store),
        BatchWorkerInv pb tBase knOf t0 st0 ∧
        nbe.Store.for_context st0 job.context.generation = Result.ok store1 ∧
        builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), tVal) ∧
        DeclMetaleanSound (staticWorld tVal pb.env job.context (knOf job.context))
          (gOf job.context) job.decl job.value job.«theorem» := by
  obtain ⟨_, _, hpend', hpb', hjb', _, _, _, _, hdecls, hnm, hcc⟩ := finish_ok hMapErrOk hpb h
  have hAll := finish_workers_all_jobs_checked (BatchWorkerInv pb tBase knOf)
    hMapErrOk hCatch hStepOK hWorkers hpb h
  refine ⟨hpend', hpb', hjb', hdecls, hnm, hcc, fun idx hidx huns => ?_⟩
  let job := pb.jobs.val[idx]'hidx
  have hmem : job ∈ pb.jobs.val := List.getElem_mem hidx
  obtain ⟨job0, _, _, t0, t1, st0, st1, base, bud0, bud1, _, tVal0, _, _,
    _, _, hI0, _, hjobAt, hchk, _, hv0, _⟩ := hAll idx hidx
  have hjobEq : job0 = job :=
    Option.some.inj (by rw [← hjobAt, List.getElem?_eq_getElem hidx])
  subst hjobEq
  have hVal0 := hValInv t0 st0 job hI0 hmem
  -- Dispatch on `st0.generation` to extract the uniform `G` for `check_one_metalean_sound`:
  have hCheckOne := fun (G : Ghost)
      (hSt : ∀ t1', builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1') →
        (st0.generation = none ∨ st0.generation = some job.context.generation) →
        StoreInv (staticWorld t1' pb.env job.context (knOf job.context)) G st0 pb.env ∧
        ∀ lid, G.locals st0.context.val lid = none) =>
    check_one_metalean_sound (g := gOf job.context) (G := G) (rows := rowsOf job.context)
      (hkn job hmem)
      (fun t1' hv1 =>
        let ⟨a, b, c, d, e, _⟩ := hVal0 t1' hv1
        ⟨a, b, c, d, e, hSt t1' hv1⟩)
      (hdead job hmem) huns hchk
  by_cases hgen : st0.generation = none ∨ st0.generation = some job.context.generation
  · obtain ⟨G, hG⟩ := (hVal0 tVal0 hv0).2.2.2.2.2 hgen
    obtain ⟨store1, tVal, hfc, _, hv1, _, _, _, _, _, _, hSound⟩ := hCheckOne G (fun t1' hv1' _ => by
      rw [hv0] at hv1'
      have := (Prod.mk.inj (Result.ok_injective hv1')).2
      subst this; exact hG)
    exact ⟨t0, tVal, st0, store1, hI0, hfc, hv1, hSound⟩
  · obtain ⟨store1, tVal, hfc, _, hv1, _, _, _, _, _, _, hSound⟩ :=
      hCheckOne Ghost.init (fun _ _ hbad => (hgen hbad).elim)
    exact ⟨t0, tVal, st0, store1, hI0, hfc, hv1, hSound⟩

/-- **Direct `parse.Input.submit` soundness (zero `submitBatchLaws`):**
first drains any prior pending batch via `finish`, then if `jobs` is non-empty calls `submit_jobs`. -/
theorem submit_ok
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {store_budget : Usize}
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    ∃ inp1 : parse.Input,
      parse.Input.finish inp = Result.ok (.Ok (), inp1) ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = inp.transaction_failed ∧
      ((inp1.jobs.val = [] ∧ inp' = inp1) ∨
       (inp1.jobs.val ≠ [] ∧
        parse.Input.submit_jobs { inp1 with transaction_failed := true } store_budget =
          Result.ok (.Ok (), { inp' with transaction_failed := true }) ∧
        inp'.jobs.val = [] ∧
        inp'.env.decls = inp1.env.decls ∧
        inp'.env.name_map = inp1.env.name_map ∧
        inp'.env.checking_cache = inp1.env.checking_cache)) := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, inp1⟩, hfin, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.is_empty at hbEmp
    cases Result.ok_injective hbEmp
    have hFinBasic : inp1.views = inp.views ∧ inp1.transaction = inp.transaction ∧
        inp1.transaction_failed = inp.transaction_failed := by
      cases hpb : inp.pending_batch with
      | none =>
        obtain ⟨_, _, _, htf, _, hvw, htr⟩ := finish_none_ok hMapErrOk hpb hfin
        exact ⟨hvw, htr, htf⟩
      | some pb =>
        obtain ⟨_, _, _, _, _, htf, hvw, htr, _⟩ := finish_ok hMapErrOk hpb hfin
        exact ⟨hvw, htr, htf⟩
    split at h
    · rename_i hemp
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨_, rfl⟩ := hinj
      exact ⟨inp1, hfin, hFinBasic.1, hFinBasic.2.1, hFinBasic.2.2,
        Or.inl ⟨List.eq_nil_of_length_eq_zero (by simpa using hemp), rfl⟩⟩
    · rename_i hne
      simp only [core.mem.replace] at h
      obtain ⟨⟨r1, inp2⟩, hsub, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      have hneList : inp1.jobs.val ≠ [] := fun hnil => hne (by simp [hnil])
      -- Extract `jobs = []`, `views`, `transaction`, and `env` framing directly from `submit_jobs`:
      have hSubFrame : inp2.jobs.val = [] ∧ inp2.env.decls = inp1.env.decls ∧
          inp2.env.name_map = inp1.env.name_map ∧ inp2.env.checking_cache = inp1.env.checking_cache ∧
          inp2.transaction_failed = true ∧ inp2.views = inp1.views ∧ inp2.transaction = inp1.transaction := by
        unfold parse.Input.submit_jobs at hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨_, vE⟩, htk, hsub⟩ := bind_eq_ok hsub
        have hvE : vE.val = [] := by
          unfold core.mem.take at htk
          dsimp only [alloc.vec.Vec.Insts.CoreDefaultDefault] at htk
          unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at htk
          obtain ⟨v0, hv0, htk⟩ := bind_eq_ok htk
          cases Result.ok_injective hv0
          rw [← (Prod.mk.inj (Result.ok_injective htk)).2]; rfl
        simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hsub
        obtain ⟨⟨_, _⟩, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨v3, _, _⟩, hOrd, hsub⟩ := bind_eq_ok hsub
        have hv3 : v3 = vE := by
          split at hOrd
          · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
          · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
        obtain ⟨⟨⟨_, _⟩, eSnap⟩, hSnap, hsub⟩ := bind_eq_ok hsub
        have heSnapEq : eSnap.decls = inp1.env.decls ∧ eSnap.name_map = inp1.env.name_map ∧
            eSnap.checking_cache = inp1.env.checking_cache := by
          unfold env.Environment.snapshot_for_checking at hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.new, bind_ok] at hSnap
          obtain ⟨⟨⟨_, _⟩, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨⟨_, _⟩, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          cases (Prod.mk.inj (Result.ok_injective hSnap)).2
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨self1, dispRes⟩, hD, hsub⟩ := bind_eq_ok hsub
        cases dispRes with
        | Err _ =>
          obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
          obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
          cases (Prod.mk.inj (Result.ok_injective hsub)).1
        | Ok _ =>
          have hinj2 := Result.ok_injective hsub
          simp only [Prod.mk.injEq] at hinj2
          obtain ⟨_, rfl⟩ := hinj2
          have hDispFrame : ∀ {W T1 : Type} (iO : core.ops.function.FnOnce W Unit _)
              (iM : core.ops.function.FnMut T1 _ W) (it : core.ops.range.Range Usize)
              (s s' : parse.Input) (wk : T1) (d d' : alloc.vec.Vec parse.Dispatched),
              parse.Input.dispatch_loop iO iM it s wk d = Result.ok (.Ok d', s') →
              s'.env = s.env ∧ s'.jobs = s.jobs ∧ s'.transaction_failed = s.transaction_failed ∧
              s'.views = s.views ∧ s'.transaction = s.transaction := by
            intro W T1 iO iM
            partial_induct parse.Input.dispatch_loop
            intro loop ih it s s' wk d d' hd
            beta_reduce at hd
            obtain ⟨⟨o, it1⟩, _, hd⟩ := bind_eq_ok hd
            cases o with
            | none =>
              have := (Prod.mk.inj (Result.ok_injective hd)).2; subst this
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            | some _ =>
              obtain ⟨⟨⟨_, _⟩, t'⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨⟨_, v⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨_, _, hd⟩ := bind_eq_ok hd
              obtain ⟨⟨_, wk1⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨rR, _, hd⟩ := bind_eq_ok hd
              cases rR with
              | Err _ =>
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                cases (Prod.mk.inj (Result.ok_injective hd)).1
              | Ok _ =>
                obtain ⟨d1, _, hd⟩ := bind_eq_ok hd
                exact ih it1 { s with t := t', stores := v } s' wk1 d1 d' hd
          have hS1 : self1.env = eSnap ∧ self1.jobs = v3 ∧ self1.transaction_failed = true ∧
              self1.views = inp1.views ∧ self1.transaction = inp1.transaction := by
            split at hD
            · obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
              have hinjD := Prod.mk.inj (Result.ok_injective hD2)
              obtain ⟨rfl, rfl⟩ := hinjD
              unfold parse.Input.dispatch at hD1
              exact hDispFrame _ _ _ _ _ _ _ _ hD1
            · obtain ⟨_, _, hD⟩ := bind_eq_ok hD
              obtain ⟨_, _, hD⟩ := bind_eq_ok hD
              obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
              have hinjD := Prod.mk.inj (Result.ok_injective hD2)
              obtain ⟨rfl, rfl⟩ := hinjD
              unfold parse.Input.dispatch at hD1
              exact hDispFrame _ _ _ _ _ _ _ _ hD1
          exact ⟨by rw [hS1.2.1, hv3]; exact hvE, by rw [hS1.1]; exact heSnapEq.1,
            by rw [hS1.1]; exact heSnapEq.2.1, by rw [hS1.1]; exact heSnapEq.2.2,
            hS1.2.2.1, hS1.2.2.2.1, hS1.2.2.2.2⟩
      refine ⟨inp1, hfin, hSubFrame.2.2.2.2.2.1.trans hFinBasic.1, hSubFrame.2.2.2.2.2.2.trans hFinBasic.2.1,
        hFinBasic.2.2, Or.inr ⟨hneList, ?_, hSubFrame.1, hSubFrame.2.1, hSubFrame.2.2.1, hSubFrame.2.2.2.1⟩⟩
      have hEq2 : { ({ inp2 with transaction_failed := inp1.transaction_failed }) with transaction_failed := true } = inp2 := by
        cases inp2; dsimp only; congr 1; exact hSubFrame.2.2.2.2.1.symm
      rw [hEq2]; exact hsub

/-- On the `.Ok d` path, `env.Environment.get` reads only `checking_cache` and `decls`. -/
theorem env_get_ok_of_decls_cache {ev ev' : env.Environment}
    (hc : ev'.checking_cache = ev.checking_cache) (hd : ev'.decls = ev.decls)
    {n : U32} {d : env.Decl} (h : env.Environment.get ev n = Result.ok (.Ok d)) :
    env.Environment.get ev' n = Result.ok (.Ok d) := by
  unfold env.Environment.get env.Environment.impl.checking_cache at h ⊢
  rw [hc, hd]
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [ho, bind_ok]
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  rw [ho1, bind_ok]
  cases o1 with
  | none =>
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h ⊢
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
    rw [ho2, bind_ok]
    obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
    rw [ho3, bind_ok]
    cases o3 with
    | none =>
      unfold core.option.Option.ok_or_else at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some _ => exact h
  | some dense =>
    dsimp only at h ⊢
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    rw [hi, bind_ok]
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
    rw [ho2, bind_ok]
    obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
    rw [ho3, bind_ok]
    cases o3 with
    | none =>
      unfold core.option.Option.ok_or_else at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some _ => exact h

/-- On the `.Ok d` path, `parse.views.Input.get_dependency` depends only on `views`, `env.decls`,
and `env.checking_cache`. -/
theorem get_dependency_ok_of_views_decls_cache {inp inp' : parse.Input}
    (hv : inp'.views = inp.views) (hc : inp'.env.checking_cache = inp.env.checking_cache)
    (hd : inp'.env.decls = inp.env.decls) {n : U32} {d : env.Decl}
    (h : parse.views.Input.get_dependency inp n = Result.ok (.Ok d)) :
    parse.views.Input.get_dependency inp' n = Result.ok (.Ok d) := by
  unfold parse.views.Input.get_dependency at h ⊢
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    unfold parse.views.Input.check_dependency_visibility at hr ⊢
    obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
    cases b with
    | false =>
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
    | true =>
      rw [hv, hb, bind_ok]; simp only [↓reduceIte, bind_ok]
      exact env_get_ok_of_decls_cache hc hd h

/-- The ingest index maps and the open mutual block of two inputs agree. -/
def MapFields (a b : parse.Input) : Prop :=
  a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs ∧ a.clique = b.clique

/-- **Ok-path frame for `parse.Input.finish`:** settling the pending batch keeps the dependency tables, the
ingest index maps and the open mutual block, every node/level/name/name-key arena cell, `StoreOK`/`LevelArenaWF`/
`InstOK`/`FlushNameTablesOK`, and `env.decls`/`name_map`/`name_intern`/`checking_cache`. -/
theorem finish_dep_frame
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input}
    (hokA : StoreOK a.t.u.levels a.t.scope) (hlwA : LevelArenaWF a.t.u.levels) (hinstA : InstOK a.t)
    (hntA : FlushNameTablesOK a.env) (hfin : parse.Input.finish a = Result.ok (.Ok (), b)) :
    DepFields b a ∧ MapFields b a ∧
      StoreOK b.t.u.levels b.t.scope ∧ LevelArenaWF b.t.u.levels ∧ InstOK b.t ∧
      (∀ k, arenaCell b.t.scope.nodes k = arenaCell a.t.scope.nodes k) ∧
      (∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k) ∧
      b.env.decls = a.env.decls ∧ b.env.name_map = a.env.name_map ∧
      b.env.name_intern = a.env.name_intern ∧ b.env.checking_cache = a.env.checking_cache ∧
      (∀ k, arenaCell b.env.names k = arenaCell a.env.names k) ∧
      (∀ k, arenaCell b.env.name_keys k = arenaCell a.env.name_keys k) ∧
      FlushNameTablesOK b.env := by
  unfold parse.Input.finish at hfin
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfin
  obtain ⟨⟨r, self1⟩, hset, hfin⟩ := bind_eq_ok hfin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some _ =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases a.pending_batch with
        | none => obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch; cases Result.ok_injective hmatch
        | some _ => obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch; cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, _, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
    obtain ⟨-, -, hok1, hlw1, hinst1, _, _, hcn1, _, hcl1, _⟩ :=
      settle_batch_loop_terms_stores a.pending_batch iter a.t a.large_checking_release
        a.stores seen0 none none t1 b1 v2 seen1 hokA hlwA hinstA hloop
    cases hpb : a.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
      have hc0 : c0 = t1 := (hMapErrOk _ _ _ hme).2
      subst hc0
      exact ⟨DepFields.refl _, ⟨rfl, rfl, rfl, rfl⟩, hok1, hlw1, hinst1, hcn1, hcl1,
        rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hntA⟩
    | some pb =>
      rw [hpb] at hset
      obtain ⟨self3, hrel, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
      have hc0 : c0 = self3.t := (hMapErrOk _ _ _ hme).2
      subst hc0
      unfold parse.Input.release_batch at hrel
      simp only [core.mem.drop, bind_ok] at hrel
      obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
      cases Result.ok_injective hrel
      obtain ⟨hdecls, hnm, hni, hcc, hnb, hkb, hlnE, hlkE, hcnE, hckE⟩ := retire_snapshot_framing hret
      have hwn' : InMemoryArenaWF eRet.names :=
        ⟨by rw [hnb]; exact hntA.1.unpacked, by rw [hnb]; exact hntA.1.baseLen, by rw [hlnE]; exact hntA.1.bounded⟩
      have hwk' : InMemoryArenaWF eRet.name_keys :=
        ⟨by rw [hkb]; exact hntA.2.1.unpacked, by rw [hkb]; exact hntA.2.1.baseLen, by rw [hlkE]; exact hntA.2.1.bounded⟩
      have hnt' := flushNameTablesOK_of_cells_eq hntA hnm hwn' hwk' hlnE hlkE hcnE hckE
      exact ⟨DepFields.refl _, ⟨rfl, rfl, rfl, rfl⟩, hok1, hlw1, hinst1, hcn1, hcl1,
        hdecls, hnm, hni, hcc, hcnE, hckE, hnt'⟩

#print axioms finish_dep_frame

/-- **Ok-path dependency-table & arena frame for `parse.Input.submit`:**
on `.Ok ()`, `parse.Input.submit` preserves `views`, `recording_deps`, `dependencies`, keeps
`dep_graph.owner` either unchanged (when `jobs` was empty) or reset to `[]` (when `submit_jobs`
took `dep_graph`), preserves every node/level/name/name-key arena cell, `StoreOK`/`LevelArenaWF`/
`InstOK`/`FlushNameTablesOK`, `env.decls`/`name_map`/`name_intern`/`checking_cache`, and every declared
dependency visible via `parse.views.Input.get_dependency`. -/
theorem submit_dep_frame
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : FlushNameTablesOK inp.env)
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    MapFields inp' inp ∧ inp'.views = inp.views ∧ inp'.recording_deps = inp.recording_deps ∧
    inp'.dependencies = inp.dependencies ∧
    (inp'.dep_graph.owner = inp.dep_graph.owner ∨ inp'.dep_graph.owner.val = []) ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧ inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧ inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    FlushNameTablesOK inp'.env ∧
    (∀ n d, parse.views.Input.get_dependency inp n = Result.ok (.Ok d) →
      parse.views.Input.get_dependency inp' n = Result.ok (.Ok d)) := by
  obtain ⟨inp1, hfin, _, _, _, hbr⟩ := submit_ok (fun r t t' hm => (hMapErrOk r t t' hm).1) h
  obtain ⟨hDF1, hMF1, hok1, hlw1, hinst1, hcn1, hcl1, hd1, hnm1, hni1, hcc1, hcnE1, hckE1, hnt1⟩ :=
    finish_dep_frame hMapErrOk hok hlw hinst hnt hfin
  rcases hbr with ⟨_, rfl⟩ | ⟨_, hsub, _, _, _, _⟩
  · exact ⟨hMF1, hDF1.1, hDF1.2.1, hDF1.2.2.1, .inl hDF1.2.2.2,
      hok1, hlw1, hinst1, hcn1, hcl1, hd1, hnm1, hni1, hcc1, hcnE1, hckE1, hnt1,
      fun n d hg => get_dependency_ok_of_views_decls_cache hDF1.1 hcc1 hd1 hg⟩
  · unfold parse.Input.submit_jobs at hsub
    obtain ⟨tFrz, htFrz, hsub⟩ := bind_eq_ok hsub
    obtain ⟨hokF, hlwF, hinstF, hcnF, _, hclF, _, _, _, _, _⟩ :=
      terms_freeze_ok hok1 hlw1 hinst1 hArcGetMut htFrz
    obtain ⟨⟨_, _⟩, _, hsub⟩ := bind_eq_ok hsub
    simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hsub
    obtain ⟨⟨_, dg⟩, hTakeDg, hsub⟩ := bind_eq_ok hsub
    have hdgOwner : dg.owner.val = [] := by
      unfold core.mem.take at hTakeDg
      obtain ⟨rep, hrep, hTakeDg⟩ := bind_eq_ok hTakeDg
      cases (Prod.mk.inj (Result.ok_injective hTakeDg)).2
      change parse.DepGraph.Insts.CoreDefaultDefault.default = Result.ok dg at hrep
      unfold parse.DepGraph.Insts.CoreDefaultDefault.default at hrep
      simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hrep
      cases Result.ok_injective hrep
      rfl
    obtain ⟨⟨_, dg1, _⟩, hOrd, hsub⟩ := bind_eq_ok hsub
    have hdg1Eq : dg1 = dg := by
      split at hOrd
      · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
        obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
        cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hOrd)).2).1; rfl
      · simp only [core.mem.drop, bind_ok] at hOrd
        obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
        cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hOrd)).2).1; rfl
    obtain ⟨⟨⟨_, _⟩, eSnap⟩, hSnap, hsub⟩ := bind_eq_ok hsub
    obtain ⟨hdS, hnmS, hniS, hccS, hwnS, hwkS, hlnS, hlkS, hcnES, hckES, _⟩ :=
      snapshot_for_checking_framing hnt1.1 hnt1.2.1 hArcGetMut hSnap
    have hntS := flushNameTablesOK_of_cells_eq hnt1 hnmS hwnS hwkS hlnS hlkS hcnES hckES
    obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    obtain ⟨⟨self1, dispRes⟩, hD, hsub⟩ := bind_eq_ok hsub
    cases dispRes with
    | Err _ =>
      obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
      obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
      cases (Prod.mk.inj (Result.ok_injective hsub)).1
    | Ok _ =>
      have hEqFin := (Prod.mk.inj (Result.ok_injective hsub)).2
      have hDisp : ∀ {W T1 : Type} (iO : core.ops.function.FnOnce W Unit _)
          (iM : core.ops.function.FnMut T1 _ W) (it : core.ops.range.Range Usize)
          (s s' : parse.Input) (wk : T1) (d d' : alloc.vec.Vec parse.Dispatched),
          StoreOK s.t.u.levels s.t.scope → LevelArenaWF s.t.u.levels → InstOK s.t →
          parse.Input.dispatch_loop iO iM it s wk d = Result.ok (.Ok d', s') →
          DepFields s' s ∧ MapFields s' s ∧ s'.env = s.env ∧
          StoreOK s'.t.u.levels s'.t.scope ∧ LevelArenaWF s'.t.u.levels ∧ InstOK s'.t ∧
          (∀ k, arenaCell s'.t.scope.nodes k = arenaCell s.t.scope.nodes k) ∧
          (∀ k, arenaCell s'.t.u.levels k = arenaCell s.t.u.levels k) := by
        intro W T1 iO iM
        partial_induct parse.Input.dispatch_loop
        intro loop ih it s s' wk d d' hokS hlwS hinstS hd
        beta_reduce at hd
        obtain ⟨⟨o, it1⟩, _, hd⟩ := bind_eq_ok hd
        cases o with
        | none =>
          cases (Prod.mk.inj (Result.ok_injective hd)).2
          exact ⟨DepFields.refl _, ⟨rfl, rfl, rfl, rfl⟩, rfl, hokS, hlwS, hinstS, fun _ => rfl, fun _ => rfl⟩
        | some _ =>
          obtain ⟨⟨⟨_, _⟩, t'⟩, hfork, hd⟩ := bind_eq_ok hd
          obtain ⟨_, _, _, hokP, hlwP, hinstP, _, _, _, hcnP, _, hclP, _⟩ :=
            terms_fork_leased_ok hokS hlwS hinstS hfork
          obtain ⟨⟨_, v⟩, _, hd⟩ := bind_eq_ok hd
          obtain ⟨_, _, hd⟩ := bind_eq_ok hd
          obtain ⟨⟨_, wk1⟩, _, hd⟩ := bind_eq_ok hd
          obtain ⟨rR, _, hd⟩ := bind_eq_ok hd
          cases rR with
          | Err _ =>
            obtain ⟨_, _, hd⟩ := bind_eq_ok hd
            obtain ⟨_, _, hd⟩ := bind_eq_ok hd
            obtain ⟨_, _, hd⟩ := bind_eq_ok hd
            cases (Prod.mk.inj (Result.ok_injective hd)).1
          | Ok _ =>
            obtain ⟨d1, _, hd⟩ := bind_eq_ok hd
            obtain ⟨hDF', hMF', hev', hok', hlw', hinst', hcn', hcl'⟩ :=
              ih it1 { s with t := t', stores := v } s' wk1 d1 d' hokP hlwP hinstP hd
            exact ⟨hDF', hMF', hev', hok', hlw', hinst',
              fun k => (hcn' k).trans (hcnP k), fun k => (hcl' k).trans (hclP k)⟩
      have hS1 : MapFields self1 inp1 ∧ self1.views = inp1.views ∧ self1.recording_deps = inp1.recording_deps ∧
          self1.dependencies = inp1.dependencies ∧ self1.dep_graph.owner = dg1.owner ∧
          self1.env = eSnap ∧
          StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
          (∀ k, arenaCell self1.t.scope.nodes k = arenaCell tFrz.scope.nodes k) ∧
          (∀ k, arenaCell self1.t.u.levels k = arenaCell tFrz.u.levels k) := by
        split at hD
        · obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hD2)
          unfold parse.Input.dispatch at hD1
          obtain ⟨⟨h1, h2, h3, h4⟩, hMF, hev, hok', hlw', hinst', hcn', hcl'⟩ :=
            hDisp _ _ _ _ _ _ _ _ hokF hlwF hinstF hD1
          exact ⟨hMF, h1, h2, h3, h4, hev, hok', hlw', hinst', hcn', hcl'⟩
        · obtain ⟨_, _, hD⟩ := bind_eq_ok hD
          obtain ⟨_, _, hD⟩ := bind_eq_ok hD
          obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hD2)
          unfold parse.Input.dispatch at hD1
          obtain ⟨⟨h1, h2, h3, h4⟩, hMF, hev, hok', hlw', hinst', hcn', hcl'⟩ :=
            hDisp _ _ _ _ _ _ _ _ hokF hlwF hinstF hD1
          exact ⟨hMF, h1, h2, h3, h4, hev, hok', hlw', hinst', hcn', hcl'⟩
      obtain ⟨hMF2, hv2, hrd2, hdep2, hown2, hev2, hok2, hlw2, hinst2, hcn2, hcl2⟩ := hS1
      have htEq : inp'.t = self1.t := (congrArg parse.Input.t hEqFin).symm
      have heEq : inp'.env = self1.env := (congrArg parse.Input.env hEqFin).symm
      have hvF : inp'.views = inp.views := ((congrArg parse.Input.views hEqFin).symm.trans hv2).trans hDF1.1
      have hrdF : inp'.recording_deps = inp.recording_deps :=
        ((congrArg parse.Input.recording_deps hEqFin).symm.trans hrd2).trans hDF1.2.1
      have hdepF : inp'.dependencies = inp.dependencies :=
        ((congrArg parse.Input.dependencies hEqFin).symm.trans hdep2).trans hDF1.2.2.1
      have hownF : inp'.dep_graph.owner.val = [] := by
        have h1 : inp'.dep_graph.owner = self1.dep_graph.owner :=
          congrArg parse.DepGraph.owner (congrArg parse.Input.dep_graph hEqFin).symm
        rw [h1, hown2, hdg1Eq, hdgOwner]
      have hdF : inp'.env.decls = inp.env.decls := by rw [heEq, hev2, hdS, hd1]
      have hnmF : inp'.env.name_map = inp.env.name_map := by rw [heEq, hev2, hnmS, hnm1]
      have hniF : inp'.env.name_intern = inp.env.name_intern := by rw [heEq, hev2, hniS, hni1]
      have hccF : inp'.env.checking_cache = inp.env.checking_cache := by rw [heEq, hev2, hccS, hcc1]
      have hMFF : MapFields inp' inp :=
        ⟨((congrArg parse.Input.names hEqFin).symm.trans hMF2.1).trans hMF1.1,
          ((congrArg parse.Input.levels hEqFin).symm.trans hMF2.2.1).trans hMF1.2.1,
          ((congrArg parse.Input.exprs hEqFin).symm.trans hMF2.2.2.1).trans hMF1.2.2.1,
          ((congrArg parse.Input.clique hEqFin).symm.trans hMF2.2.2.2).trans hMF1.2.2.2⟩
      exact ⟨hMFF, hvF, hrdF, hdepF, .inr hownF, by rw [htEq]; exact hok2, by rw [htEq]; exact hlw2, by rw [htEq]; exact hinst2,
        fun k => by rw [htEq, hcn2, hcnF, hcn1],
        fun k => by rw [htEq, hcl2, hclF, hcl1],
        hdF, hnmF, hniF, hccF,
        fun k => by rw [heEq, hev2, hcnES, hcnE1],
        fun k => by rw [heEq, hev2, hckES, hckE1],
        by rw [heEq, hev2]; exact hntS,
        fun n d hg => get_dependency_ok_of_views_decls_cache hvF hccF hdF hg⟩

/-- **Direct `parse.Input.flush` soundness (zero `finishBatchLaws`/`submitBatchLaws`):**
when `parse.Input.flush inp = Result.ok (.Ok (), inp')`, it checks `transaction_failed = false`,
runs `submit` (draining any prior pending batch and dispatching `inp.jobs`), runs `finish`
(draining the newly dispatched batch), checks `clique_complete`, and leaves `inp'` completely
drained (`jobs = []`, `pending = []`, `pending_batch = none`, `transaction_failed = false`) with
`decls`, `name_map`, and `checking_cache` preserved. -/
theorem flush_ok
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input}
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.jobs.val = [] ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    ∃ (inp1 inp2 : parse.Input),
      parse.Input.finish inp = Result.ok (.Ok (), inp1) ∧
      ((inp1.jobs.val = [] ∧ inp2 = inp1) ∨
       (inp1.jobs.val ≠ [] ∧
        ∃ sb : Usize, parse.STORE_BYTES = Result.ok sb ∧
          parse.Input.submit_jobs { inp1 with transaction_failed := true } sb =
            Result.ok (.Ok (), { inp2 with transaction_failed := true }))) ∧
      parse.Input.finish inp2 = Result.ok (.Ok (), inp') := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with | false => rfl | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, self2⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, hand2, h⟩ := bind_eq_ok h
    have hResOk : res = .Ok () ∧ self2 = inp' := by
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      cases hrc : res with
      | Err e =>
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [↓reduceIte] at h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        rw [hrc] at hinj
        cases hinj.1
      | Ok u =>
        cases u
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨rfl, (Prod.mk.inj (Result.ok_injective h)).2⟩
    obtain ⟨rfl, rfl⟩ := hResOk
    have hr2Ok : r2 = .Ok () := by
      unfold core.result.Result.and_then at hand2
      cases r2 with
      | Ok u => cases u; rfl
      | Err _ => simp [bind_ok] at hand2
    subst hr2Ok
    have hr1Fin : r1 = .Ok () ∧ parse.Input.finish self1 = Result.ok (.Ok (), self2) := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
      cases r1 with
      | Err _ =>
        simp [bind_ok] at hand1
      | Ok u =>
        cases u
        obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
        obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
        have hinjC := Result.ok_injective hcall
        simp only [Prod.mk.injEq] at hinjC
        obtain ⟨rfl, rfl, rfl⟩ := hinjC
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcal2
        obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
        have hinj5 := Prod.mk.inj (Result.ok_injective hcal2)
        obtain ⟨rfl, rfl⟩ := hinj5
        simp at hand1
        rw [hand1.1, hand1.2] at hfin5
        exact ⟨rfl, hfin5⟩
    obtain ⟨rfl, hfin2⟩ := hr1Fin
    obtain ⟨inp1, hfin1, _, _, htf1, hSubDisj⟩ := submit_ok hMapErrOk hsub
    have hFin1Env : inp1.env.decls = inp.env.decls ∧ inp1.env.name_map = inp.env.name_map ∧
        inp1.env.checking_cache = inp.env.checking_cache := by
      cases hpb : inp.pending_batch with
      | none =>
        have hEq := (finish_none_ok hMapErrOk hpb hfin1).2.2.2.2.1
        rw [hEq]; exact ⟨rfl, rfl, rfl⟩
      | some pb =>
        obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3⟩ := finish_ok hMapErrOk hpb hfin1
        exact ⟨h1, h2, h3⟩
    have hFin2Post : self2.pending.val = [] ∧ self2.pending_batch = none ∧
        self2.jobs = self1.jobs ∧ self2.transaction_failed = self1.transaction_failed ∧
        self2.env.decls = self1.env.decls ∧ self2.env.name_map = self1.env.name_map ∧
        self2.env.checking_cache = self1.env.checking_cache := by
      cases hpb : self1.pending_batch with
      | none =>
        obtain ⟨a, b, c, d, e, _, _⟩ := finish_none_ok hMapErrOk hpb hfin2
        exact ⟨a, b, c, d, by rw [e], by rw [e], by rw [e]⟩
      | some pb =>
        obtain ⟨_, _, a, b, c, d, _, _, _, h1, h2, h3⟩ := finish_ok hMapErrOk hpb hfin2
        exact ⟨a, b, c, d, h1, h2, h3⟩
    have hSelf1Jobs : self1.jobs.val = [] ∧ self1.env.decls = inp1.env.decls ∧
        self1.env.name_map = inp1.env.name_map ∧ self1.env.checking_cache = inp1.env.checking_cache := by
      rcases hSubDisj with ⟨hJ, rfl⟩ | ⟨_, _, hJ, h1, h2, h3⟩
      · exact ⟨hJ, rfl, rfl, rfl⟩
      · exact ⟨hJ, h1, h2, h3⟩
    refine ⟨htfFalse, hFin2Post.2.2.2.1.trans (htf1.trans htfFalse),
      by rw [hFin2Post.2.2.1]; exact hSelf1Jobs.1,
      hFin2Post.1, hFin2Post.2.1,
      hFin2Post.2.2.2.2.1.trans (hSelf1Jobs.2.1.trans hFin1Env.1),
      hFin2Post.2.2.2.2.2.1.trans (hSelf1Jobs.2.2.1.trans hFin1Env.2.1),
      hFin2Post.2.2.2.2.2.2.trans (hSelf1Jobs.2.2.2.trans hFin1Env.2.2),
      inp1, self1, hfin1, ?_, hfin2⟩
    rcases hSubDisj with ⟨hJ, rfl⟩ | ⟨hne, hsubJ, _, _, _, _⟩
    · exact Or.inl ⟨hJ, rfl⟩
    · exact Or.inr ⟨hne, sb, hsb, hsubJ⟩

/-- Cell-level environment framing for `native.authorized`: two well-formed `(t, ev)` pairs with
the same `rows`, `nodes`, `levels`, `names`, and `name_keys` cells (e.g. a frozen checking snapshot
`pb.env` with a dense `checking_cache` versus the live `inp.env`) agree on `native.authorized` for
any dead context `ctx`. -/
def NativeAuthorizedEnvFrame : Prop :=
  ∀ (t0 t1 : term.Terms) (ev0 ev1 : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (n : U32),
    ctx.live = false → EnvOK t0 ev0 ctx rows → EnvOK t1 ev1 ctx rows →
    (∀ k, arenaCell t1.scope.nodes k = arenaCell t0.scope.nodes k) →
    (∀ k, arenaCell t1.u.levels k = arenaCell t0.u.levels k) →
    (∀ k, arenaCell ev1.names k = arenaCell ev0.names k) →
    (∀ k, arenaCell ev1.name_keys k = arenaCell ev0.name_keys k) →
    (NativeMatch t1 ev1 ctx n ↔ NativeMatch t0 ev0 ctx n)

theorem nativeAuthorizedEnvFrame : NativeAuthorizedEnvFrame := by
  intro t0 t1 ev0 ev1 ctx rows n hlive hE0 hE1 hcn hcl hcnE hckE
  have hdecl : ∀ m, Leap.EndStatement.lookupDeclInMap ev1.decls m = Leap.EndStatement.lookupDeclInMap ev0.decls m := fun m =>
    (hE1.table.map m).trans (hE0.table.map m).symm
  constructor
  · exact NativeMatch.mono (arenaExtends_of_cells fun k => (hcn k).symm)
      (arenaExtends_of_cells fun k => (hcl k).symm)
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => (hckE k).symm))
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => (hcnE k).symm))
      (fun text m h => (resolve_dead ev1 ev0 ctx text hlive).trans h) (fun m d h => (hdecl m).symm.trans h)
  · exact NativeMatch.mono (arenaExtends_of_cells hcn) (arenaExtends_of_cells hcl)
      (IndexExtends.of_extends (arenaExtends_of_cells hckE)) (IndexExtends.of_extends (arenaExtends_of_cells hcnE))
      (fun text m h => (resolve_dead ev0 ev1 ctx text hlive).trans h) (fun m d h => (hdecl m).trans h)

#print axioms nativeAuthorizedEnvFrame

theorem staticWorld_congr_env_cells
    {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows) (hE1 : EnvOK t1 ev1 ctx rows)
    (hcn : ∀ k, arenaCell t1.scope.nodes k = arenaCell t0.scope.nodes k)
    (hcl : ∀ k, arenaCell t1.u.levels k = arenaCell t0.u.levels k)
    (hcnE : ∀ k, arenaCell ev1.names k = arenaCell ev0.names k)
    (hckE : ∀ k, arenaCell ev1.name_keys k = arenaCell ev0.name_keys k) :
    staticWorld t1 ev1 ctx kn = staticWorld t0 ev0 ctx kn := by
  have hfnL : arenaCell t1.u.levels = arenaCell t0.u.levels := funext hcl
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names i = Result.ok (arenaCell ev1.names i.val) := by
      rw [arena_try_get_eq_append i hE1.namesWF, arenaCell_eq_append hE1.namesWF]
    have h2 : verified_arena.Arena.try_get ev0.names i = Result.ok (arenaCell ev0.names i.val) := by
      rw [arena_try_get_eq_append i hE0.namesWF, arenaCell_eq_append hE0.namesWF]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcnE]
  have hGetEq : ∀ n d,
      (do
        let r ← env.Environment.get ev1 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
      (do
        let r ← env.Environment.get ev0 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) := by
    intro n d
    have hSide : ∀ (ev : env.Environment), EnvRows ev rows →
        ((do
          let r ← env.Environment.get ev n
          match r with
          | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
          | core.result.Result.Err e => do
            let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
            Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
         rows n = some d) := by
      intro ev hr
      constructor
      · intro h
        obtain ⟨r, hget, h⟩ := bind_eq_ok h
        cases r with
        | Ok v =>
          have hv := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hv
          exact (env_get_rows hr n v).mp hget
        | Err e =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
      · intro hrn
        have hget := (env_get_rows hr n d).mpr hrn
        rw [hget, bind_ok]
    exact (hSide ev1 hE1.table).trans (hSide ev0 hE0.table).symm
  unfold staticWorld
  congr 1
  · funext e; exact hcn e.val
  · funext l; exact hcl l.val
  · funext l; rw [hfnL]
  · funext n
    split
    · rename_i h1
      split
      · rename_i h0
        have heq0 := (hGetEq n h1.choose).mp h1.choose_spec
        have hch : h1.choose = h0.choose := by
          have h1r := (env_get_rows hE0.table n h1.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok heq0
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          have h0r := (env_get_rows hE0.table n h0.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok h0.choose_spec
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          rw [h1r] at h0r; exact Option.some.inj h0r
        rw [hch]
      · rename_i h0
        exact (h0 ⟨h1.choose, (hGetEq n h1.choose).mp h1.choose_spec⟩).elim
    · rename_i h1
      split
      · rename_i h0
        exact (h1 ⟨h0.choose, (hGetEq n h0.choose).mpr h0.choose_spec⟩).elim
      · rfl
  · funext n
    have hCond :
        (∃ op s, (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) ↔
        (∃ op s, (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) := by
      constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
        (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
         obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
         obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
      · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
      · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    split
    · rename_i h1
      split
      · rename_i h0
        obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
        obtain ⟨s0, hs0, hnat0⟩ := h0.choose_spec
        obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
        obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
        obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨a', ha', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha'
        obtain ⟨i', hi', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi'
        obtain ⟨a1', ha1', hs0⟩ := bind_eq_ok hs0
        rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
        rw [hs1] at hs0; cases Result.ok_injective hs0
        rw [hnat1] at hnat0; rw [Option.some.inj (Result.ok_injective hnat0)]
      · rename_i h0
        exact (h0 (hCond.mp h1)).elim
    · rename_i h1
      split
      · rename_i h0
        exact (h1 (hCond.mpr h0)).elim
      · rfl
  · funext n
    rw [nativeAuthorizedEnvFrame t0 t1 ev0 ev1 ctx rows n hlive hE0 hE1 hcn hcl hcnE hckE]
    apply propext
    constructor <;> rintro ⟨⟨op, s, hs, hnat⟩, hauth⟩ <;> refine ⟨⟨op, s, ?_, hnat⟩, hauth⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs

private theorem storeInv_of_rows_extend {W : World} {G : Ghost} {s : nbe.Store}
    {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {rows rows' : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hSub : ∀ n d, rows n = some d → rows' n = some d) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  have ⟨d, hd⟩ : ∃ d, rows n = some d := by
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    cases hr : rows n with
    | none => simp [hr] at h1
    | some d => exact ⟨d, rfl⟩
  have hd' : rows' n = some d := hSub n d hd
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [hd] at hcl1
    rw [hd'] at hc'Eq
    rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h2 := (contains_decl_rows hE'.table hb).mpr (by simp [hd'])
    rwa [h2] at hb

/-- Invariant on every cached worker `nbe.Store` in `inp.stores.val`: either freshly cleared
(`generation = none`, holding `StoreInv W' Ghost.init` for every world and environment) or tagged
with a valid dead context `ctx` (`generation ≤ inp.generations`, agreeing with `inp.context` and
every queued job of the same generation) satisfying `StoreInv` on `(inp.t, inp.env, ctx)`. -/
def StorePoolEntryOK (inp : parse.Input) (rows : U32 → Option env.Decl) (s : nbe.Store) : Prop :=
  (s.generation = none ∧
    ∀ W' ev', StoreInv W' Ghost.init s ev' ∧ ∀ lid, Ghost.init.locals s.context.val lid = none) ∨
  (∃ (ctx : synthetic.Context) (G : Ghost),
    s.generation = some ctx.generation ∧
    ctx.live = false ∧
    ctx.generation.val ≤ inp.generations.val ∧
    (ctx.generation = inp.context.generation → ctx = inp.context) ∧
    (∀ j ∈ inp.jobs.val, j.context.generation = ctx.generation → j.context = ctx) ∧
    KnownOK inp.env ctx ctx.known ∧
    EnvOK inp.t inp.env ctx rows ∧
    StoreInv (staticWorld inp.t inp.env ctx ctx.known) G s inp.env ∧
    ∀ lid, G.locals s.context.val lid = none)

private theorem worker_entry_store_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    {terms : term.Terms} {env1 : env.Environment} {store store' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges : T0} {store_budget : Usize}
    {lr pan okFlag : Bool} {covered : alloc.vec.Vec (Usize × Usize)}
    (I : term.Terms → nbe.Store → Prop)
    (hI : I terms store)
    (hStep : ∀ (base : Usize × Usize), term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 → job ∈ jobs.val →
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        I t1 st1)
    (h : parse.worker_entry RangesInst terms env1 store jobs order ranges store_budget =
      Result.ok ((.Ok (), store', lr, pan, covered), okFlag)) :
    ∃ terms', I terms' store' := by
  unfold parse.worker_entry at h
  obtain ⟨base, hbase, h⟩ := bind_eq_ok h
  obtain ⟨⟨rc, prog⟩, hcw, h⟩ := bind_eq_ok h
  cases rc with
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1.1
  | Ok tup =>
    rcases tup with ⟨r1, st1, cov1⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hinj
    have hrun := hCatch
      (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
        RangesInst)
      { terms, store, ranges, env := env1, jobs, order, base }
      { «at» := 0#usize, budget := { bytes := store_budget, large_release := false } }
      prog () (.Ok (), st1, cov1) hcw
    unfold
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once
      at hrun
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun
    exact (worker_run_ok RangesInst I (hStep base hbase) hI hrun).1 rfl

/-- **End-to-end `parse.Input.flush` Metalean Soundness (full §4 wiring — zero dead leaves):**
composes `flush_ok`, `finish_framing`, `submit_jobs_ok`, `batchWorkerInv_of_fork`,
`batchWorkerInv_step` (with `terms_rewind_private_at_base` + `check_one_metalean_sound`),
`finish_batch_metalean_sound`, `worker_entry_store_ok`, and `retire_snapshot_framing` inside a
single `parse.Input.flush` call. When `inp.pending_batch = none`, `flush` drains `inp'` with full
physical invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `FlushNameTablesOK`, `EnvOK`, `jobs = []`,
`pending = []`, `pending_batch = none`, `StorePoolEntryOK` on `inp'.stores`, `views`, `transaction`,
`transaction_failed = false`, `context`, `generations`, `checks`, all `arenaCell`s) AND yields
`DeclMetaleanSound` on `inp'` for EVERY job in `inp.jobs.val`. -/
theorem flush_metalean_sound
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {gOf : synthetic.Context → GenContextC}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (hnt : FlushNameTablesOK inp.env) (hE : EnvOK inp.t inp.env inp.context rows)
    (hNoPb : inp.pending_batch = none)
    (hStores : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s)
    (hJobsSafe : ∀ job ∈ inp.jobs.val, job.decl.unsafe_ = false)
    (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsDeadCtx : ∀ job ∈ inp.jobs.val,
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context))
    (hJobsDead : ∀ job ∈ inp.jobs.val, KnownOK inp.env job.context job.context.known)
    (hJobsEnv : ∀ job ∈ inp.jobs.val, EnvOK inp.t inp.env job.context rows)
    (hJobsGenUniq : ∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
            (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.jobs.val = [] ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.checks = inp.checks ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    FlushNameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env inp'.context rows ∧
    (∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s) ∧
    ∀ idx : Nat, (hidx : idx < inp.jobs.val.length) →
      let job := inp.jobs.val[idx]'hidx
      DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
        (gOf job.context) job.decl job.value job.«theorem» := by
  let knOf : synthetic.Context → nbe.Known := fun c => c.known
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨htf0, htf', hjb', hpd', hpb', _, _, _, inp1, inp2, hfin1, hMid, hfin2⟩ :=
    flush_ok hMapErr1 h
  obtain ⟨hpd1, hpb1, hjb1, hvw1, htr1, _, hctx1, hgen1, hchk1, hok1, hlw1, hinst1, hln1, hll1,
    hcn1, hcm1, hcl1, hdecls1, hnm1, hni1, hcc1, hcnE1, hckE1, hnt1, hE1, hst1⟩ :=
    finish_framing hMapErrOk hok hlw hinst hnt hE hfin1
  have hStores1Mem : ∀ s ∈ inp1.stores.val, s ∈ inp.stores.val := by
    intro s hs
    rcases hst1 s hs with hs0 | ⟨d, hd, lr, pan, cov, hw⟩
    · exact hs0
    · exfalso
      unfold parse.Input.finish at hfin1
      simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfin1
      obtain ⟨⟨r0, self1⟩, hset, hfin1⟩ := bind_eq_ok hfin1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin1)
      unfold parse.Input.settle_batch at hset
      simp only [core.option.Option.take, hNoPb, Aeneas.Std.uncurry_apply_pair,
        core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hset
      obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨v, v1⟩, htk, hset⟩ := bind_eq_ok hset
      obtain ⟨iter, hit, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨t1, b1, v2, seen1, e1, p1⟩, hloop, hset⟩ := bind_eq_ok hset
      have hiterEq : iter.val = inp.pending.val := by
        unfold core.mem.take at htk
        simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htk)
        unfold alloc.vec.IntoIteratorVec.into_iter at hit
        cases Result.ok_injective hit; rfl
      cases hpend : inp.pending.val with
      | nil => rw [hpend] at hd; cases hd
      | cons d0 ds0 =>
        rw [← hiterEq] at hpend
        unfold parse.Input.settle_batch_loop at hloop
        obtain ⟨⟨o, iter1⟩, hnext, hloop⟩ := bind_eq_ok hloop
        rcases intoIter_next_cases hnext with ⟨_, hemp⟩ | ⟨d', rfl, _⟩
        · rw [hpend] at hemp; cases hemp
        · obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨⟨_, _, _, _, _⟩, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨_, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨⟨_, _⟩, _, hloop⟩ := bind_eq_ok hloop
          obtain ⟨o1, ho1, hloop⟩ := bind_eq_ok hloop
          unfold core.option.Option.as_ref at ho1
          cases Result.ok_injective ho1
          obtain ⟨_, hbad, _⟩ := bind_eq_ok hloop
          simp [core.option.Option.expect] at hbad
  have hStorePoolTransport : ∀ (inpA inpB : parse.Input),
      inpB.context = inpA.context → inpB.generations = inpA.generations →
      (∀ j ∈ inpB.jobs.val, j ∈ inpA.jobs.val) →
      inpB.env.decls = inpA.env.decls → inpB.env.name_map = inpA.env.name_map →
      inpB.env.checking_cache = inpA.env.checking_cache →
      InMemoryArenaWF inpB.env.names → arenaLen inpB.env.names = arenaLen inpA.env.names →
      (∀ k, arenaCell inpB.env.names k = arenaCell inpA.env.names k) →
      (∀ k, arenaCell inpB.env.name_keys k = arenaCell inpA.env.name_keys k) →
      (∀ k, arenaCell inpB.t.scope.nodes k = arenaCell inpA.t.scope.nodes k) →
      (∀ k, arenaCell inpB.t.u.levels k = arenaCell inpA.t.u.levels k) →
      arenaLen inpB.t.u.levels = arenaLen inpA.t.u.levels →
      ∀ s, StorePoolEntryOK inpA rows s → StorePoolEntryOK inpB rows s := by
    intro inpA inpB hctxAB hgenAB hjbAB hD hNM hCC hNWF hLenN hcnE hckE hcn hcl hll s hs
    rcases hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
    · exact Or.inl hNone
    · have hcE' : EnvOK inpB.t inpB.env ctx rows :=
        envOK_of_cells_eq hcE hD hNM hCC hNWF hLenN hcnE hcn hll
      have hckn' : KnownOK inpB.env ctx ctx.known := by
        intro slot text hsm
        have h0 := hckn slot text hsm
        unfold synthetic.resolve at h0 ⊢
        simp only [hclive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        exact h0
      have hWEq := staticWorld_congr_env_cells (kn := ctx.known) hclive hcE hcE' hcn hcl hcnE hckE
      have hcinv' : StoreInv (staticWorld inpB.t inpB.env ctx ctx.known) G s inpB.env := by
        rw [hWEq]
        exact storeInv_of_rows_extend hcinv hcE hcE' (fun _ _ h0 => h0)
      exact Or.inr ⟨ctx, G, hsgen, hclive, by rw [hgenAB]; exact hcgen,
        by rw [hctxAB]; exact hcctx, fun j hj => hcjb j (hjbAB j hj), hckn', hcE', hcinv', hcloc⟩
  have hLenFromCells : ∀ {α : Type} {a b : verified_arena.Arena α},
      InMemoryArenaWF a → InMemoryArenaWF b → (∀ k, arenaCell b k = arenaCell a k) →
      arenaLen b = arenaLen a := by
    intro α a b hwa hwb hce
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hwa hlt
      rw [← hce] at hx; have := arenaCell_some_lt hwb hx; omega
    · obtain ⟨x, hx⟩ := arenaCell_of_lt hwb hgt
      rw [hce] at hx; have := arenaCell_some_lt hwa hx; omega
  rcases hMid with ⟨hJ1Nil, rfl⟩ | ⟨hJ1Ne, sb, _, hsubJ⟩
  · -- Empty `jobs`: `inp2 = inp1`, `finish inp1 = inp'`!
    obtain ⟨hpd2, hpb2, hjb2, hvw2, htr2, _, hctx2, hgen2, hchk2, hok2, hlw2, hinst2, _, hll2,
      hcn2, hcm2, hcl2, hdecls2, hnm2, hni2, hcc2, hcnE2, hckE2, hnt2, hE2, hst2⟩ :=
      finish_framing hMapErrOk hok1 hlw1 hinst1 hnt1 (ctx := inp2.context) (rows := rows)
        (by rw [hctx1]; exact hE1) hfin2
    have hStores2Mem : ∀ s ∈ inp'.stores.val, s ∈ inp.stores.val := by
      intro s hs
      rcases hst2 s hs with hs1 | ⟨d, hd, _, _, _, _⟩
      · exact hStores1Mem s hs1
      · rw [hpd1] at hd; cases hd
    have hNodesFinal : ∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k :=
      fun k => (hcn2 k).trans (hcn1 k)
    have hMetaFinal : ∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k :=
      fun k => (hcm2 k).trans (hcm1 k)
    have hLevelsFinal : ∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k :=
      fun k => (hcl2 k).trans (hcl1 k)
    have hNamesFinal : ∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k :=
      fun k => (hcnE2 k).trans (hcnE1 k)
    have hDeclsFinal : inp'.env.decls = inp.env.decls := hdecls2.trans hdecls1
    have hNMFinal : inp'.env.name_map = inp.env.name_map := hnm2.trans hnm1
    have hCCFinal : inp'.env.checking_cache = inp.env.checking_cache := hcc2.trans hcc1
    have hStoresOut : ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s := fun s hs =>
      hStorePoolTransport inp inp' (hctx2.trans hctx1) (hgen2.trans hgen1)
        (fun j hj => by rw [hjb'] at hj; cases hj)
        hDeclsFinal hNMFinal hCCFinal hE2.namesWF
        (hLenFromCells hE.namesWF hE2.namesWF hNamesFinal)
        hNamesFinal (fun k => (hckE2 k).trans (hckE1 k)) hNodesFinal hLevelsFinal (hll2.trans hll1) s (hStores s (hStores2Mem s hs))
    refine ⟨htf0, htf', hjb', hpd', hpb', hvw2.trans hvw1, htr2.trans htr1, hctx2.trans hctx1,
      hgen2.trans hgen1, hchk2.trans hchk1, hok2, hlw2, hinst2,
      hNodesFinal, hMetaFinal, hLevelsFinal,
      hDeclsFinal, hNMFinal, hni2.trans hni1, hCCFinal,
      hNamesFinal, fun k => (hckE2 k).trans (hckE1 k),
      hnt2, by rw [hctx2]; exact hE2, hStoresOut, fun idx hidx => ?_⟩
    have hNil : inp.jobs.val = [] := by rw [← hjb1]; exact hJ1Nil
    rw [hNil] at hidx; cases hidx
  · -- Non-empty `jobs`: wire `submit_jobs_ok` + `batchWorkerInv_of_fork` + `batchWorkerInv_step` + `finish_batch_metalean_sound` + `worker_entry_store_ok` + `finish_framing`!
    let Pstore : nbe.Store → Prop := StorePoolEntryOK inp rows
    have hDefPstore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s := by
      intro s hs
      obtain ⟨_, hctx, _, _⟩ := store_default_inv (W := staticWorld inp.t inp.env inp.context inp.context.known) (env := inp.env) hs
      have hgen : s.generation = none := (store_default_spec hs).2.2.2
      exact Or.inl ⟨hgen, fun W' ev' => ⟨(store_default_inv (W := W') (env := ev') hs).1,
        fun lid => by rw [hctx]; rfl⟩⟩
    have hStores1 : ∀ s ∈ inp1.stores.val, Pstore s := fun s hs => hStores s (hStores1Mem s hs)
    obtain ⟨pb, tBase, hpb2, _, hpbJobs, hpbD, hpbNM, hpbNames, hpbKeys, hpbEnvOK,
      he2D, he2NM, he2NI, he2CC, he2Names, he2Keys, hnt2, hE2Of,
      hvw2, htr2, _, hctx2, hgen2, hchk2,
      hokB, hlwB, hinstB, htnB, htmB, htlB, hcnB, hcmB, hclB, hllB,
      hok2, hlw2, hinst2, hcn2, hcm2, hcl2, hPs2, hWrk2⟩ :=
      submit_jobs_ok (inp := { inp1 with transaction_failed := true })
        (inp' := { inp2 with transaction_failed := true })
        hPool hArcGetMut Pstore hDefPstore hStores1 hok1 hlw1 hinst1 hnt1 hsubJ
    have hpb2' : inp2.pending_batch = some pb := hpb2
    have hE1' : EnvOK inp1.t inp1.env inp1.context rows := by rw [hctx1]; exact hE1
    have hE2 : EnvOK inp2.t inp2.env inp2.context rows := by
      have := hE2Of inp1.context rows hE1'
      rw [hctx2]; exact this
    obtain ⟨_, _, _, hvw3, htr3, _, hctx3, hgen3, hchk3, hok3, hlw3, hinst3, _, hll3,
      hcn3, hcm3, hcl3, hdecls3, hnm3, hni3, hcc3, hcnE3, hckE3, hnt3, hE3, hst3⟩ :=
      finish_framing (inp := inp2) hMapErrOk hok2 hlw2 hinst2 hnt2 hE2 hfin2
    have hpbJobsInp : pb.jobs.val = inp.jobs.val := by rw [hpbJobs, hjb1]
    have hpbDInp : pb.env.decls = inp.env.decls := hpbD.trans hdecls1
    have hpbNMInp : pb.env.name_map = inp.env.name_map := hpbNM.trans hnm1
    have hpbNamesInp : ∀ k, arenaCell pb.env.names k = arenaCell inp.env.names k :=
      fun k => (hpbNames k).trans (hcnE1 k)
    have hpbKeysInp : ∀ k, arenaCell pb.env.name_keys k = arenaCell inp.env.name_keys k :=
      fun k => (hpbKeys k).trans (hckE1 k)
    have hcnBInp : ∀ k, arenaCell tBase.scope.nodes k = arenaCell inp.t.scope.nodes k :=
      fun k => (hcnB k).trans (hcn1 k)
    have hcmBInp : ∀ k, arenaCell tBase.scope.«meta» k = arenaCell inp.t.scope.«meta» k :=
      fun k => (hcmB k).trans (hcm1 k)
    have hclBInp : ∀ k, arenaCell tBase.u.levels k = arenaCell inp.t.u.levels k :=
      fun k => (hclB k).trans (hcl1 k)
    have hLenE1 : arenaLen inp1.env.names = arenaLen inp.env.names :=
      hLenFromCells hE.namesWF hE1.namesWF hcnE1
    have hknPb : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context) := by
      intro job hmem
      rw [hpbJobsInp] at hmem
      unfold nbe.Known.new synthetic.known
      simp only [(hJobsDeadCtx job hmem).1, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hdeadPb : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known := by
      intro job hmem hcl
      rw [hpbJobsInp] at hmem
      intro slot text hsm
      have h0 := hJobsDead job hmem slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      exact h0
    have hSafePb : ∀ job ∈ pb.jobs.val, job.decl.unsafe_ = false := by
      intro job hmem; rw [hpbJobsInp] at hmem; exact hJobsSafe job hmem
    have hGenUniqPb : ∀ j1 ∈ pb.jobs.val, ∀ j2 ∈ pb.jobs.val,
        j1.context.generation = j2.context.generation → j1.context = j2.context := by
      intro j1 h1 j2 h2; rw [hpbJobsInp] at h1 h2; exact hJobsGenUniq j1 h1 j2 h2
    have hEnvOKPbOfDead : ∀ (ctx : synthetic.Context), EnvOK inp.t inp.env ctx rows →
        EnvOK tBase pb.env ctx rows := fun ctx hEc => by
      have hE1c : EnvOK inp1.t inp1.env ctx rows :=
        envOK_of_cells_eq hEc hdecls1 hnm1 hcc1 hE1.namesWF hLenE1 hcnE1 hcn1 hll1
      have hEBc : EnvOK tBase inp1.env ctx rows :=
        envOK_of_cells_eq hE1c rfl rfl rfl hE1.namesWF rfl (fun _ => rfl) hcnB hllB
      exact hpbEnvOK tBase ctx rows hEBc
    have hBaseOKPb : ∀ job ∈ pb.jobs.val,
        EnvOK tBase pb.env job.context rows ∧
        (∀ n, (staticWorld tBase pb.env job.context (knOf job.context)).authorized n →
          (∀ z, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero = some z →
            (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_zero z) ∧
          (∀ s, (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ = some s →
            (staticWorld tBase pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld tBase pb.env job.context (knOf job.context)).known.nat_succ s)) ∧
        GenKnownMatch (staticWorld tBase pb.env job.context (knOf job.context)) (gOf job.context) := by
      intro job hmem
      rw [hpbJobsInp] at hmem
      have hEjob := hEnvOKPbOfDead job.context (hJobsEnv job hmem)
      have hWjobEq := staticWorld_congr_env_cells (kn := knOf job.context) (hJobsDeadCtx job hmem).1
        (hJobsEnv job hmem) hEjob hcnBInp hclBInp hpbNamesInp hpbKeysInp
      obtain ⟨hA, hG⟩ := hJobsWorld job hmem
      rw [hWjobEq]
      exact ⟨hEjob, hA, hG⟩
    have hValEqPb : ∀ (t0 : term.Terms) (job : parse.Job) (t1 : term.Terms),
        job ∈ pb.jobs.val → builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) →
        t1 = t0 := by
      intro t0 job t1 hmem hv
      rw [hpbJobsInp] at hmem
      have hNwf : InMemoryArenaWF pb.env.names := (hBaseOKPb job (by rw [hpbJobsInp]; exact hmem)).1.namesWF
      refine builtins_validate_nonreserved_eq ?_ hNwf hv
      rcases hJobsKindOrName job hmem with ⟨v, h0, hk⟩ | hk | ⟨hk, hnm⟩
      · exact .inl ⟨v, h0, hk⟩
      · exact .inr (.inl hk)
      · exact .inr (.inr ⟨hk, fun s hs => hnm s (by rw [← hpbNamesInp]; exact hs)⟩)
    have hStepOK := batchWorkerInv_step (pb := pb) (tBase := tBase)
      (rowsOf := fun _ => rows) (knOf := knOf) (gOf := gOf)
      ⟨htnB, htmB, htlB⟩ hknPb hdeadPb hSafePb hGenUniqPb hValEqPb hBaseOKPb
      hokB hlwB
    have hValInvPb : ∀ (t0 : term.Terms) (st0 : nbe.Store) (job : parse.Job),
        BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
        ∀ t1, builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) →
          StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
          EnvOK t1 pb.env job.context rows ∧
          (∀ n, (staticWorld t1 pb.env job.context (knOf job.context)).authorized n →
            (∀ z, (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_zero = some z →
              (staticWorld t1 pb.env job.context (knOf job.context)).ReservedSafe
                (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_zero z) ∧
            (∀ s, (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_succ = some s →
              (staticWorld t1 pb.env job.context (knOf job.context)).ReservedSafe
                (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_succ s)) ∧
          GenKnownMatch (staticWorld t1 pb.env job.context (knOf job.context)) (gOf job.context) ∧
          ((st0.generation = none ∨ st0.generation = some job.context.generation) →
            ∃ G, StoreInv (staticWorld t1 pb.env job.context (knOf job.context)) G st0 pb.env ∧
              ∀ lid, G.locals st0.context.val lid = none) := by
      intro t0 st0 job hI0 hmem t1 hv
      have htEq : t1 = t0 := hValEqPb t0 job t1 hmem hv
      subst htEq
      obtain ⟨hok0, hlw0, _, _, _, _, _, _, _, hcn0, _, hcl0, hst0None, hst0Some⟩ := hI0
      obtain ⟨hEBase, hAuthBase, hGkmBase⟩ := hBaseOKPb job hmem
      have hll0 : arenaLen t1.u.levels = arenaLen tBase.u.levels :=
        hLenFromCells hlwB.mem hlw0.mem hcl0
      have hE0 : EnvOK t1 pb.env job.context rows :=
        envOK_of_cells_eq hEBase rfl rfl rfl hEBase.namesWF rfl (fun _ => rfl) hcn0 hll0
      have hW0Eq : staticWorld t1 pb.env job.context (knOf job.context) =
          staticWorld tBase pb.env job.context (knOf job.context) :=
        staticWorld_congr_cells hokB hlwB hEBase hcn0 hcl0
      refine ⟨hok0, hlw0, hE0, by rw [hW0Eq]; exact hAuthBase,
        by rw [hW0Eq]; exact hGkmBase, fun hgen => ?_⟩
      rcases hgen with hnone | hsome
      · exact ⟨Ghost.init, hst0None hnone _⟩
      · exact hst0Some _ hsome job hmem rfl
    have hPstoreToBWI : ∀ (terms : term.Terms) (st : nbe.Store),
        Pstore st →
        StoreOK terms.u.levels terms.scope → LevelArenaWF terms.u.levels → InstOK terms →
        terms.scope.nodes.private = true → terms.scope.«meta».private = true → terms.u.levels.private = true →
        terms.scope.nodes.base = tBase.scope.nodes.base →
        terms.scope.«meta».base = tBase.scope.«meta».base →
        terms.u.levels.base = tBase.u.levels.base →
        (∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k) →
        (∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k) →
        (∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k) →
        BatchWorkerInv pb tBase knOf terms st := by
      intro terms st hPst hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC
      refine batchWorkerInv_of_fork
        hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC ?_ ?_
      · intro hnone W'
        rcases hPst with ⟨_, hNone⟩ | ⟨_, _, hsome, _⟩
        · exact hNone W' pb.env
        · rw [hnone] at hsome; cases hsome
      · intro gen hgs job hmem hgen
        rcases hPst with ⟨hnone, _⟩ | ⟨ctx, G, hsome, hclive, _, _, hcjb, _, hcE, hcinv, hcloc⟩
        · rw [hnone] at hgs; cases hgs
        · rw [hsome] at hgs
          cases Option.some.inj hgs
          have hctxEq : job.context = ctx := hcjb job (by rw [← hpbJobsInp]; exact hmem) hgen
          rw [hctxEq]
          have hEctxB : EnvOK tBase pb.env ctx rows := hEnvOKPbOfDead ctx hcE
          have hllC : arenaLen terms.u.levels = arenaLen tBase.u.levels :=
            hLenFromCells hlwB.mem hlwC.mem hclC
          have hEctxT : EnvOK terms pb.env ctx rows :=
            envOK_of_cells_eq hEctxB rfl rfl rfl hEctxB.namesWF rfl (fun _ => rfl) hcnC hllC
          have hWT := staticWorld_congr_env_cells (kn := ctx.known) hclive hcE hEctxT
            (fun k => (hcnC k).trans (hcnBInp k)) (fun k => (hclC k).trans (hclBInp k)) hpbNamesInp hpbKeysInp
          exact ⟨G, by rw [hWT]; exact storeInv_of_rows_extend hcinv hcE hEctxT (fun _ _ h0 => h0), hcloc⟩
    have hWorkersPb : ∀ d ∈ inp2.pending.val, ∀ res,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
        ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
          (ranges : T0) (okFlag : Bool),
          BatchWorkerInv pb tBase knOf terms st ∧
          parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
            pb.store_budget = Result.ok (res, okFlag) := by
      intro d hd res hwait
      obtain ⟨T0, RangesInst, terms, st, ranges, okFlag, hPst, hokC, hlwC, hinstC,
        hpnc, hpmc, hplc, _, _, _, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hentry⟩ := hWrk2 d hd res hwait
      exact ⟨T0, RangesInst, terms, st, ranges, okFlag,
        hPstoreToBWI terms st hPst hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC, hentry⟩
    obtain ⟨_, _, _, _, _, _, hJobsSound⟩ :=
      finish_batch_metalean_sound (tBase := tBase) (rowsOf := fun _ => rows) (knOf := knOf) (gOf := gOf)
        hMapErr1 hCatch hknPb hdeadPb hStepOK hValInvPb hWorkersPb hpb2' hfin2
    have hDeclsFinal : inp'.env.decls = inp.env.decls := hdecls3.trans (he2D.trans hdecls1)
    have hNMFinal : inp'.env.name_map = inp.env.name_map := hnm3.trans (he2NM.trans hnm1)
    have hNamesFinal : ∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k :=
      fun k => (hcnE3 k).trans ((he2Names k).trans (hcnE1 k))
    have hNodesFinal : ∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k :=
      fun k => (hcn3 k).trans ((hcn2 k).trans (hcn1 k))
    have hMetaFinal : ∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k :=
      fun k => (hcm3 k).trans ((hcm2 k).trans (hcm1 k))
    have hLevelsFinal : ∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k :=
      fun k => (hcl3 k).trans ((hcl2 k).trans (hcl1 k))
    have hNIFinal : inp'.env.name_intern = inp.env.name_intern := hni3.trans (he2NI.trans hni1)
    have hKeysFinal : ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k :=
      fun k => (hckE3 k).trans ((he2Keys k).trans (hckE1 k))
    have hCCFinal : inp'.env.checking_cache = inp.env.checking_cache := hcc3.trans (he2CC.trans hcc1)
    have hCtxFinal : inp'.context = inp.context := hctx3.trans (hctx2.trans hctx1)
    have hGenFinal : inp'.generations = inp.generations := hgen3.trans (hgen2.trans hgen1)
    have hLenLevelsFinal : arenaLen inp'.t.u.levels = arenaLen inp.t.u.levels :=
      hLenFromCells hlw.mem hlw3.mem hLevelsFinal
    have hLenNamesFinal : arenaLen inp'.env.names = arenaLen inp.env.names :=
      hLenFromCells hE.namesWF hE3.namesWF hNamesFinal
    have hStoresOut : ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s := by
      intro s hs
      rcases hst3 s hs with hs2 | ⟨d, hd, lr, pan, cov, hwait⟩
      · exact hStorePoolTransport inp inp' hCtxFinal hGenFinal
          (fun j hj => by rw [hjb'] at hj; cases hj)
          hDeclsFinal hNMFinal hCCFinal hE3.namesWF hLenNamesFinal
          hNamesFinal hKeysFinal hNodesFinal hLevelsFinal hLenLevelsFinal s (hPs2 s hs2)
      · obtain ⟨T0, RangesInst, terms, st, ranges, okFlag, hPst, hokC, hlwC, hinstC,
          hpnc, hpmc, hplc, _, _, _, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hentry⟩ :=
          hWrk2 d hd (.Ok (), s, lr, pan, cov) hwait
        let Ipool : term.Terms → nbe.Store → Prop := fun t st1 =>
          BatchWorkerInv pb tBase knOf t st1 ∧ StorePoolEntryOK inp' rows st1
        have hIpoolInit : Ipool terms st :=
          ⟨hPstoreToBWI terms st hPst hokC hlwC hinstC hpnc hpmc hplc hbnc hbmc hblc hcnC hcmC hclC,
           hStorePoolTransport inp inp' hCtxFinal hGenFinal
             (fun j hj => by rw [hjb'] at hj; cases hj)
             hDeclsFinal hNMFinal hCCFinal hE3.namesWF hLenNamesFinal
             hNamesFinal hKeysFinal hNodesFinal hLevelsFinal hLenLevelsFinal st hPst⟩
        have hIpoolStep : ∀ (base : Usize × Usize), term.Terms.checkpoint terms = Result.ok base →
            ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
              (bud0 bud1 : parse.CheckingBudget),
              Ipool t0 st0 → job ∈ pb.jobs.slice.val →
              parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
              Ipool t1 st1 := by
          intro base hckpt t0 t1 st0 st1 job bud0 bud1 ⟨hI0, _⟩ hmemSlice hchk
          have hmemPb : job ∈ pb.jobs.val := hmemSlice
          have hmemInp : job ∈ inp.jobs.val := by rw [← hpbJobsInp]; exact hmemPb
          have hI1 : BatchWorkerInv pb tBase knOf t1 st1 :=
            hStepOK terms st base hIpoolInit.1 hckpt t0 t1 st0 st1 job bud0 bud1 hI0 hmemPb hchk
          refine ⟨hI1, ?_⟩
          cases hsg : st1.generation with
          | none =>
            exfalso
            have ⟨hok0, hlw0, hinst0, _, _, _, _, _, _, hcn0, hcm0, hcl0, hst0None, hst0Some⟩ := hI0
            obtain ⟨hEBase, _, _, _⟩ := hBaseOKPb job hmemPb
            have hVal0 := hValInvPb t0 st0 job hI0 hmemPb
            by_cases hgen : st0.generation = none ∨ st0.generation = some job.context.generation
            · have ⟨G0, hG0⟩ : ∃ G, StoreInv (staticWorld t0 pb.env job.context (knOf job.context)) G st0 pb.env ∧
                  ∀ lid, G.locals st0.context.val lid = none := by
                rcases hgen with hn0 | hs0
                · exact ⟨Ghost.init, hst0None hn0 _⟩
                · exact hst0Some _ hs0 job hmemPb rfl
              obtain ⟨_, _, _, _, _, _, _, _, _, hgen1, _, _⟩ := check_one_metalean_sound (g := gOf job.context)
                (G := G0) (rows := rows) (hknPb job hmemPb)
                (fun t1' hv1 => by
                  have := hValEqPb t0 job t1' hmemPb hv1; subst this
                  obtain ⟨a, b, c, d0, e0, _⟩ := hVal0 t1' hv1
                  exact ⟨a, b, c, d0, e0, fun _ => hG0⟩)
                (hdeadPb job hmemPb) (hSafePb job hmemPb) hchk
              rw [hgen1] at hsg; cases hsg
            · obtain ⟨_, _, _, _, _, _, _, _, _, hgen1, _, _⟩ := check_one_metalean_sound (g := gOf job.context)
                (G := Ghost.init) (rows := rows) (hknPb job hmemPb)
                (fun t1' hv1 => by
                  obtain ⟨a, b, c, d0, e0, _⟩ := hVal0 t1' hv1
                  exact ⟨a, b, c, d0, e0, fun hbad => (hgen hbad).elim⟩)
                (hdeadPb job hmemPb) (hSafePb job hmemPb) hchk
              rw [hgen1] at hsg; cases hsg
          | some gen =>
            have hgenEq : gen = job.context.generation := by
              have ⟨hok0, hlw0, hinst0, _, _, _, _, _, _, hcn0, hcm0, hcl0, hst0None, hst0Some⟩ := hI0
              have hVal0 := hValInvPb t0 st0 job hI0 hmemPb
              by_cases hgen : st0.generation = none ∨ st0.generation = some job.context.generation
              · have ⟨G0, hG0⟩ : ∃ G, StoreInv (staticWorld t0 pb.env job.context (knOf job.context)) G st0 pb.env ∧
                    ∀ lid, G.locals st0.context.val lid = none := by
                  rcases hgen with hn0 | hs0
                  · exact ⟨Ghost.init, hst0None hn0 _⟩
                  · exact hst0Some _ hs0 job hmemPb rfl
                obtain ⟨_, _, _, _, _, _, _, _, _, hgen1, _, _⟩ := check_one_metalean_sound (g := gOf job.context)
                  (G := G0) (rows := rows) (hknPb job hmemPb)
                  (fun t1' hv1 => by
                    have := hValEqPb t0 job t1' hmemPb hv1; subst this
                    obtain ⟨a, b, c, d0, e0, _⟩ := hVal0 t1' hv1
                    exact ⟨a, b, c, d0, e0, fun _ => hG0⟩)
                  (hdeadPb job hmemPb) (hSafePb job hmemPb) hchk
                rw [hgen1] at hsg; exact (Option.some.inj hsg).symm
              · obtain ⟨_, _, _, _, _, _, _, _, _, hgen1, _, _⟩ := check_one_metalean_sound (g := gOf job.context)
                  (G := Ghost.init) (rows := rows) (hknPb job hmemPb)
                  (fun t1' hv1 => by
                    obtain ⟨a, b, c, d0, e0, _⟩ := hVal0 t1' hv1
                    exact ⟨a, b, c, d0, e0, fun hbad => (hgen hbad).elim⟩)
                  (hdeadPb job hmemPb) (hSafePb job hmemPb) hchk
                rw [hgen1] at hsg; exact (Option.some.inj hsg).symm
            subst hgenEq
            obtain ⟨G1, hinv1, hloc1⟩ := hI1.2.2.2.2.2.2.2.2.2.2.2.2.2 job.context.generation hsg job hmemPb rfl
            have hEjob1 : EnvOK t1 pb.env job.context rows :=
              envOK_of_cells_eq (hBaseOKPb job hmemPb).1 rfl rfl rfl (hBaseOKPb job hmemPb).1.namesWF
                rfl (fun _ => rfl) hI1.2.2.2.2.2.2.2.2.2.1
                (hLenFromCells hlwB.mem hI1.2.1.mem hI1.2.2.2.2.2.2.2.2.2.2.2.1)
            have hEjobOut : EnvOK inp'.t inp'.env job.context rows :=
              envOK_of_cells_eq (hJobsEnv job hmemInp) hDeclsFinal hNMFinal hCCFinal hE3.namesWF
                hLenNamesFinal hNamesFinal hNodesFinal hLenLevelsFinal
            have hWOutEq := staticWorld_congr_env_cells (kn := job.context.known) (hJobsDeadCtx job hmemInp).1
              hEjob1 hEjobOut
              (fun k => (hNodesFinal k).trans ((hcnBInp k).symm.trans (hI1.2.2.2.2.2.2.2.2.2.1 k).symm))
              (fun k => (hLevelsFinal k).trans ((hclBInp k).symm.trans (hI1.2.2.2.2.2.2.2.2.2.2.2.1 k).symm))
              (fun k => (hNamesFinal k).trans (hpbNamesInp k).symm)
              (fun k => (hKeysFinal k).trans (hpbKeysInp k).symm)
            have hknOut : KnownOK inp'.env job.context job.context.known := by
              intro slot text hsm
              have h0 := hJobsDead job hmemInp slot text hsm
              unfold synthetic.resolve at h0 ⊢
              simp only [(hJobsDeadCtx job hmemInp).1, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
              exact h0
            refine Or.inr ⟨job.context, G1, hsg, (hJobsDeadCtx job hmemInp).1,
              by rw [hGenFinal]; exact (hJobsDeadCtx job hmemInp).2.1,
              by rw [hCtxFinal]; exact (hJobsDeadCtx job hmemInp).2.2,
              (fun j hj => by rw [hjb'] at hj; cases hj), hknOut, hEjobOut, ?_, hloc1⟩
            rw [hWOutEq]
            exact storeInv_of_rows_extend hinv1 hEjob1 hEjobOut (fun _ _ h0 => h0)
        obtain ⟨_, _, hPoolOut⟩ := worker_entry_store_ok RangesInst hCatch Ipool hIpoolInit hIpoolStep hentry
        exact hPoolOut
    refine ⟨htf0, htf', hjb', hpd', hpb', hvw3.trans (hvw2.trans hvw1), htr3.trans (htr2.trans htr1),
      hCtxFinal, hGenFinal, hchk3.trans (hchk2.trans hchk1),
      hok3, hlw3, hinst3,
      hNodesFinal, hMetaFinal, hLevelsFinal,
      hDeclsFinal, hNMFinal, hNIFinal, hCCFinal,
      hNamesFinal, hKeysFinal, hnt3, by rw [hctx3]; exact hE3, hStoresOut, ?_⟩
    intro idx hidx
    have hidxPb : idx < pb.jobs.val.length := by rw [hpbJobsInp]; exact hidx
    have hJobEq : pb.jobs.val[idx]'hidxPb = inp.jobs.val[idx]'hidx := by
      simp [hpbJobsInp]
    have hSafeIdx : (pb.jobs.val[idx]'hidxPb).decl.unsafe_ = false := by
      rw [hJobEq]; exact hJobsSafe _ (List.getElem_mem hidx)
    obtain ⟨t0, tVal, st0, store1, hI0, hfc, hv, hSound⟩ := hJobsSound idx hidxPb hSafeIdx
    have hmemPb : pb.jobs.val[idx]'hidxPb ∈ pb.jobs.val := List.getElem_mem hidxPb
    have hmemInp : inp.jobs.val[idx]'hidx ∈ inp.jobs.val := List.getElem_mem hidx
    have htEq : tVal = t0 := hValEqPb t0 _ tVal hmemPb hv
    subst htEq
    have hW0Eq : staticWorld tVal pb.env (pb.jobs.val[idx]'hidxPb).context (knOf (pb.jobs.val[idx]'hidxPb).context) =
        staticWorld tBase pb.env (pb.jobs.val[idx]'hidxPb).context (knOf (pb.jobs.val[idx]'hidxPb).context) :=
      staticWorld_congr_cells hokB hlwB (hBaseOKPb _ hmemPb).1 hI0.2.2.2.2.2.2.2.2.2.1
        hI0.2.2.2.2.2.2.2.2.2.2.2.1
    have hEjobOut : EnvOK inp'.t inp'.env (inp.jobs.val[idx]'hidx).context rows :=
      envOK_of_cells_eq (hJobsEnv _ hmemInp) hDeclsFinal hNMFinal hCCFinal hE3.namesWF
        hLenNamesFinal hNamesFinal hNodesFinal hLenLevelsFinal
    have hWBaseOut := staticWorld_congr_env_cells (kn := (inp.jobs.val[idx]'hidx).context.known)
      (hJobsDeadCtx _ hmemInp).1
      (by rw [← hJobEq]; exact (hBaseOKPb _ hmemPb).1) hEjobOut
      (fun k => (hNodesFinal k).trans (hcnBInp k).symm)
      (fun k => (hLevelsFinal k).trans (hclBInp k).symm)
      (fun k => (hNamesFinal k).trans (hpbNamesInp k).symm)
      (fun k => (hKeysFinal k).trans (hpbKeysInp k).symm)
    rw [hW0Eq, hJobEq, ← hWBaseOut] at hSound; exact hSound

/-! ### 4. Declaration Submission (`parse.Input.install`, `finish_package`, `declare_ok_dispatch`, Quotients & Inductives) -/

private theorem env_name_loop_tables (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (out : U32 × env.Environment),
      NameTablesOK ev →
      env.Environment.name_loop s ev bytes n start i = Result.ok out →
      NameTablesOK out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out hnt h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact hnt)
    | exact ih _ _ _ _ _ hnt h
    | exact ih _ _ _ _ _ (str_name_tables hnt ‹_›).1 h

private theorem env_name_tables {ev ev' : env.Environment} {s : Str} {n : U32}
    (hnt : NameTablesOK ev) (h : env.Environment.name ev s = Result.ok (n, ev')) :
    NameTablesOK ev' := by
  unfold env.Environment.name at h
  unwind h
  · exact env_name_loop_tables s _ ev 0#u32 0#usize 0#usize (n, ev') hnt h
  · cases Result.ok_injective h; exact hnt

private theorem env_decls_mut_tables {ev : env.Environment}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = Result.ok (m, back))
    (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    (back m').names = ev.names ∧ (back m').name_map = ev.name_map ∧
    (back m').name_keys = ev.name_keys ∧ (back m').name_intern = ev.name_intern := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem env_insert_arc_tables {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.insert_arc ev d = Result.ok (.Ok (), ev')) :
    ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
    ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
  unfold env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · obtain ⟨b1, _, h⟩ := bind_eq_ok h
      have hput : ∀ {ev0 : env.Environment},
          env.Environment.put ev0 d = Result.ok ev' →
          ev0.names = ev.names → ev0.name_map = ev.name_map →
          ev0.name_keys = ev.name_keys → ev0.name_intern = ev.name_intern →
          ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
          ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
        intro ev0 hpu hn hm hk hi
        unfold env.Environment.put at hpu
        cases hw : ev0.written with
        | none =>
          rw [hw] at hpu; dsimp only at hpu
          obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
          simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
          obtain ⟨m2, _, hpu⟩ := bind_eq_ok hpu
          cases Result.ok_injective hpu
          obtain ⟨h1, h2, h3, h4⟩ := env_decls_mut_tables hdm m2
          exact ⟨h1.trans hn, h2.trans hm, h3.trans hk, h4.trans hi⟩
        | some w =>
          rw [hw] at hpu; dsimp only at hpu
          simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
          obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
          obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
          obtain ⟨m2, _, hpu⟩ := bind_eq_ok hpu
          cases Result.ok_injective hpu
          obtain ⟨h1, h2, h3, h4⟩ := env_decls_mut_tables hdm m2
          exact ⟨h1.trans hn, h2.trans hm, h3.trans hk, h4.trans hi⟩
      split at h
      · obtain ⟨i, _, h⟩ := bind_eq_ok h
        obtain ⟨ev1, hpu, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hput hpu rfl rfl rfl rfl
      · obtain ⟨ev1, hpu, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hput hpu rfl rfl rfl rfl

private theorem cmpByteList_eq : ∀ xs ys : List U8, StdModel.cmpByteList xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [StdModel.cmpByteList] at h
  | _ :: _, [], h => by simp [StdModel.cmpByteList] at h
  | a :: xs, b :: ys, h => by
    unfold StdModel.cmpByteList at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hab : a = b := UScalar.eq_of_val_eq (by omega)
        rw [hab, cmpByteList_eq xs ys h]

private theorem binarySearchAux_ok_eq {T : Type _} {cmp : T → T → Result Ordering}
    (hEq : ∀ a b, cmp a b = Result.ok .eq → a = b) (xs : List T) (target : T) :
    ∀ fuel lo hi idx, StdModel.binarySearchAux cmp xs target fuel lo hi = Result.ok (.Ok idx) →
      xs[idx]? = some target
  | 0, _, _, _, h => by simp [StdModel.binarySearchAux] at h
  | fuel + 1, lo, hi, idx, h => by
    unfold StdModel.binarySearchAux at h
    split at h
    · cases Result.ok_injective h
    · dsimp only at h
      cases hget : xs[lo + (hi - lo) / 2]? with
      | none => rw [hget] at h; cases Result.ok_injective h
      | some v =>
        rw [hget] at h
        obtain ⟨ord, hord, h⟩ := bind_eq_ok h
        cases ord with
        | eq =>
          cases core.result.Result.Ok.inj (Result.ok_injective h)
          rw [hget, hEq v target hord]
        | lt => exact binarySearchAux_ok_eq hEq xs target fuel _ hi idx h
        | gt => exact binarySearchAux_ok_eq hEq xs target fuel lo _ idx h

private theorem synthetic_position_some {text : Str} {idx : Usize}
    (h : synthetic.position text = Result.ok (some idx)) :
    synthetic.SPELLINGS.val[idx.val]? = some text := by
  unfold synthetic.position at h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold core.result.Result.ok at h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok idx0 =>
    cases Option.some.inj (Result.ok_injective h)
    unfold core.slice.Slice.binary_search at hr
    obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      dsimp only at hr
      split at hr
      · cases Result.ok_injective hr
      · simp at hr
    | Ok k =>
      dsimp only at hr
      split at hr
      · rename_i hklt
        cases core.result.Result.Ok.inj (Result.ok_injective hr)
        have hStrCmp : ∀ a b : Str,
            (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok .eq → a = b := by
          intro a b hab
          unfold Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd.cmp at hab
          exact (Slice.eq_iff a b).mpr (cmpByteList_eq a.val b.val (Result.ok_injective hab))
        have h0 := binarySearchAux_ok_eq hStrCmp _ text _ _ _ k hr0
        simpa [Array.to_slice, UScalar.ofNatCore] using h0
      · simp at hr

private theorem views_spelling_some_nameGet {self : parse.Input} {text : Str} {n : U32}
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize)
    (h : parse.views.Input.spelling self text = Result.ok (some n)) :
    nameGet self.env text = Result.ok (some n) := by
  unfold parse.views.Input.spelling at h
  simp only [env.Environment.impl.name_map, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some val =>
    obtain ⟨vis, hvis, h⟩ := bind_eq_ok h
    have hvisEq : vis = val := by
      unfold parse.views.Input.visible_constant at hvis
      rw [hNoLoc, bind_ok] at hvis
      simp only [↓reduceIte] at hvis
      exact (Result.ok_injective hvis).symm
    subst hvisEq
    simp only [↓reduceIte, env.Environment.impl.decls, bind_ok] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    have hvalEq : vis = n := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at h
        cases Result.ok_injective h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b1, _, h⟩ := bind_eq_ok h
        unfold core.bool.Bool.then_some at h
        cases b1 with
        | false => simp at h
        | true =>
          simp only [↓reduceIte] at h
          exact Option.some.inj (Result.ok_injective h)
    subst hvalEq
    unfold nameGet; exact ho

private theorem views_context_loop_ok (self : parse.Input)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names' : Array (Option U32) 120#usize),
      (∀ (i : Nat) (n : U32), names.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n)) →
      (∀ (k : Nat) (t : Str), (sliceRest iter.iter)[k]? = some t →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some t) →
      parse.views.Input.context_loop iter self names = Result.ok names' →
      ∀ (i : Nat) (n : U32), names'.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n) := by
  partial_induct parse.views.Input.context_loop
  intro loop ih iter names names' hinv halign h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, s1⟩, hsnext, hnext⟩ := bind_eq_ok hnext
  obtain ⟨ho0, hrest⟩ := slice_next_rest hsnext
  cases o0 with
  | none =>
    cases Prod.mk.inj (Result.ok_injective hnext) |>.1
    cases Result.ok_injective h
    exact hinv
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    have hc1Val : c1.val = iter.count.val + 1 := by
      have hadd := UScalar.add_equiv iter.count 1#usize
      rw [hc1] at hadd
      simp only [Result.match.ok] at hadd
      have h1 : (1#usize).val = 1 := rfl
      omega
    have htextAt : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
      have h0 := halign 0 text (by
        cases hr : sliceRest iter.iter with
        | nil => rw [hr] at ho0; simp at ho0
        | cons x xs => rw [hr] at ho0; simp at ho0; rw [ho0]; rfl)
      simpa using h0
    have hinv1 : ∀ (i : Nat) (n : U32), a1.val[i]? = some (some n) →
        ∃ t, synthetic.SPELLINGS.val[i]? = some t ∧ nameGet self.env t = Result.ok (some n) := by
      have ha1Val : a1.val = names.val.set iter.count.val o1 := by
        unfold Array.update at ha1
        split at ha1
        · simp at ha1
        · cases Result.ok_injective ha1; simp
      intro i n hi
      rw [ha1Val] at hi
      by_cases heq : iter.count.val = i
      · subst heq
        have hlt : iter.count.val < names.val.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by rw [List.length_set]; omega)] at hi; cases hi
        rw [List.getElem?_set_self hlt] at hi
        cases Option.some.inj hi
        exact ⟨text, htextAt, views_spelling_some_nameGet hNoLoc ho1⟩
      · rw [List.getElem?_set_ne heq] at hi
        exact hinv i n hi
    have halign1 : ∀ (k : Nat) (t : Str), (sliceRest s1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hkt
      have hcons : sliceRest iter.iter = text :: sliceRest s1 := by
        cases hr : sliceRest iter.iter with
        | nil => rw [hr] at ho0; simp at ho0
        | cons x xs => rw [hr] at ho0 hrest; simp at ho0; rw [ho0, hrest]; rfl
      have h0 := halign (k + 1) t (by rw [hcons]; exact hkt)
      rw [hc1Val, show iter.count.val + 1 + k = iter.count.val + (k + 1) by omega]
      exact h0
    exact ih _ a1 names' hinv1 halign1 h

/-- Framing and invariant preservation of `parse.views.Input.context`: leaves `t`, `env`, `checks`,
`jobs`, `pending`, `pending_batch`, `stores`, `views`, `transaction`, `transaction_failed`
unchanged, returns `ctx = self'.context` with `ctx.live = false`, `KnownOK`, `nbe.Known.new`,
and `EnvOK self.t self.env ctx rows`. -/
theorem views_context_ok {self self' : parse.Input} {ctx : alloc.sync.Arc synthetic.Context}
    {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK self.env)
    (hE : EnvOK self.t self.env self.context rows)
    (hlive : self.context.live = false)
    (hknOK : KnownOK self.env self.context self.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash self.views.«local» = Result.ok 0#usize)
    (h : parse.views.Input.context self = Result.ok (ctx, self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.checks = self.checks ∧
    self'.jobs = self.jobs ∧ self'.pending = self.pending ∧ self'.pending_batch = self.pending_batch ∧
    self'.stores = self.stores ∧ self'.views = self.views ∧ self'.transaction = self.transaction ∧
    self'.transaction_failed = self.transaction_failed ∧
    ctx = self'.context ∧
    self'.context.live = false ∧
    ((self'.context = self.context ∧ self'.generations = self.generations) ∨
     (self.generations.val < self'.generations.val ∧ self'.context.generation = self'.generations ∧
      (∀ text n, synthetic.resolve self'.env self'.context text = Result.ok (some n) →
        nameGet self'.env text = Result.ok (some n)) ∧
      synthetic.resolve self'.env self'.context nbe.EAGER_REDUCE_NAME = Result.ok self'.context.known.eager_reduce ∧
      synthetic.resolve self'.env self'.context (toStr "And") = Result.ok self'.context.known.and)) ∧
    KnownOK self'.env self'.context self'.context.known ∧
    nbe.Known.new self'.env self'.context = Result.ok self'.context.known ∧
    EnvOK self'.t self'.env self'.context rows := by
  have hKnownNew : ∀ (ev : env.Environment) (c : synthetic.Context),
      c.live = false → nbe.Known.new ev c = Result.ok c.known := by
    intro ev c hcl
    unfold nbe.Known.new synthetic.known
    simp only [hcl, Bool.false_eq_true, ↓reduceIte]
  unfold parse.views.Input.context at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases Result.ok_injective h
    have hp : (ctx, self') = (self.context, self) := by
      split at hs
      · cases Result.ok_injective hs
      · split at hs
        · cases Result.ok_injective hs
        · simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
          exact (Sum.inr.inj (Result.ok_injective hs)).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlive, Or.inl ⟨rfl, rfl⟩, hknOK,
      hKnownNew self'.env self'.context hlive, hE⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨names1, hloop, h⟩ := bind_eq_ok h
    have hNames1 : ∀ (i : Nat) (n : U32), names1.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n) := by
      refine views_context_loop_ok self hNoLoc iter (Array.repeat 120#usize none) names1 ?_ ?_ hloop
      · intro i n hi
        rw [Array.repeat_val, List.getElem?_replicate] at hi
        split at hi <;> cases hi
      · intro k t hkt
        unfold core.slice.Slice.iter at hit0
        cases Result.ok_injective hit0
        unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
        cases Result.ok_injective hiter
        simpa [sliceRest, Array.to_slice] using hkt
    have hCtxNewEnv : ∀ (gen : U64) (c : synthetic.Context),
        synthetic.Context.new gen names1 = Result.ok c →
        c.live = false ∧ c.generation = gen ∧ KnownOK self.env c c.known ∧ EnvOK self.t self.env c rows ∧
        (∀ text n, synthetic.resolve self.env c text = Result.ok (some n) → nameGet self.env text = Result.ok (some n)) ∧
        synthetic.resolve self.env c nbe.EAGER_REDUCE_NAME = Result.ok c.known.eager_reduce ∧
        synthetic.resolve self.env c (toStr "And") = Result.ok c.known.and := by
      intro gen c hc
      obtain ⟨hcl, hcgen, hcn, hck, hEag, hAnd⟩ := knownOK_of_context_new (ev := self.env) hc
      have hResGet : ∀ text n, synthetic.resolve self.env c text = Result.ok (some n) →
          nameGet self.env text = Result.ok (some n) := by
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
          have hpos := synthetic_position_some ho
          rw [hpos] at ht'
          cases Option.some.inj ht'
          exact hng
      exact ⟨hcl, hcgen, hck, envOK_change_ctx hE (fun text n _ hres => hnt.2.2.2.2.2.1 text n (hResGet text n hres)),
        hResGet, hEag, hAnd⟩
    split at h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hcl, hcgen, hck, hEc, hResCell, hEag, hAnd⟩ := hCtxNewEnv i1 c hc
      have hlt : self.generations.val < i1.val := by
        have ha := UScalar.add_equiv self.generations 1#u64
        have h1 : (1#u64).val = 1 := rfl
        rw [hi1] at ha; simp only [Result.match.ok] at ha; omega
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl,
        Or.inr ⟨hlt, hcgen, hResCell, hEag, hAnd⟩, hck, hKnownNew _ _ hcl, hEc⟩
    · simp only [alloc.sync.Arc.deref] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      split at h
      · simp only [alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlive,
          Or.inl ⟨rfl, rfl⟩, hknOK, hKnownNew _ _ hlive, hE⟩
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
        simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hcl, hcgen, hck, hEc, hResCell, hEag, hAnd⟩ := hCtxNewEnv i1 c1 hc1
        have hlt : self.generations.val < i1.val := by
          have ha := UScalar.add_equiv self.generations 1#u64
          have h1 : (1#u64).val = 1 := rfl
          rw [hi1] at ha; simp only [Result.match.ok] at ha; omega
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl,
          Or.inr ⟨hlt, hcgen, hResCell, hEag, hAnd⟩, hck, hKnownNew _ _ hcl, hEc⟩

private theorem views_context_views_frame {s s' : parse.Input} {c : alloc.sync.Arc synthetic.Context}
    (hc : parse.views.Input.context s = Result.ok (c, s')) :
    s'.views = s.views ∧ s'.transaction = s.transaction ∧ s'.transaction_failed = s.transaction_failed := by
  unfold parse.views.Input.context at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact ⟨rfl, rfl, rfl⟩)

/-- Framing of `parse.Input.install`: for every declaration (safe or unsafe/partial, deferred or
auto-submitted), `parse.Input.install` preserves `views`, `transaction`, and `transaction_failed`. -/
theorem input_install_views_frame
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨b0, _, h⟩ := bind_eq_ok h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
            have hErr : ∃ e, p.1 = .Err e := by
              cases value with
              | none => cases Result.ok_injective hsVal
              | some v =>
                obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Ok _ => cases Result.ok_injective hsVal
                | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
            obtain ⟨_, he⟩ := hErr; rw [he] at hp1; cases hp1
          | inl value1 =>
            obtain ⟨unint, _, h⟩ := bind_eq_ok h
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            cases s1 with
            | inr p =>
              exfalso
              have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
              cases unint <;> (
                simp only [↓reduceIte, Bool.false_eq_true] at hs1
                unwind hs1
                all_goals first
                  | (simp at hs1; done)
                  | (cases Result.ok_injective hs1; done)
                  | (have h0 := Sum.inr.inj (Result.ok_injective hs1); rw [← h0] at hp1; cases hp1))
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              have hCore1 : InputInstallCoreEq self1 inp := by
                cases unint <;> (
                  simp only [↓reduceIte, Bool.false_eq_true] at hs1
                  unwind hs1 using [check_uninterpreted_expr_install_core, check_dependencies_for_install_core,
                    check_dependencies_install_core, check_universe_scope_install_core]
                  all_goals first
                    | (simp at hs1; done)
                    | (cases Result.ok_injective hs1; done)
                    | (have h0 := Sum.inl.inj (Result.ok_injective hs1)
                       obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h0
                       clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true]))
              obtain ⟨b2, _, h⟩ := bind_eq_ok h
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
              cases s2 with
              | inr p =>
                exfalso
                have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
                unwind hs2
                all_goals first
                  | (simp at hs2; done)
                  | (cases Result.ok_injective hs2; cases hp1)
              | inl tup2 =>
                rcases tup2 with ⟨self2, idOpt⟩
                have hCore2 : InputInstallCoreEq self2 self1 := by
                  unwind hs2 using [fingerprint_of_install_core]
                  all_goals first
                    | (simp at hs2; done)
                    | (cases Result.ok_injective hs2; exact InputInstallCoreEq.refl _)
                    | (have h0 := Sum.inl.inj (Result.ok_injective hs2)
                       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                       clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
                have hCore20 : InputInstallCoreEq self2 inp := hCore2.trans hCore1
                cases unint with
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨⟨r2, e4⟩, _, h⟩ := bind_eq_ok h
                  cases r2 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨⟨r3, _⟩, _, h⟩ := bind_eq_ok h
                    cases r3 with
                    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                    | Ok _ =>
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                      rw [← hinp']
                      exact ⟨hCore20.2.2.2.2.2.2.2.2.1, hCore20.2.2.2.2.2.2.2.2.2.1, hCore20.2.2.2.2.2.2.2.2.2.2.1⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
                  obtain ⟨dg, _, h⟩ := bind_eq_ok h
                  simp only [alloc.sync.Arc.new] at h
                  obtain ⟨⟨ctx3, self3⟩, hctx3, h⟩ := bind_eq_ok h
                  have hF3 := views_context_views_frame hctx3
                  simp only [alloc.sync.Arc.clone] at h
                  obtain ⟨⟨r2, e4⟩, _, h⟩ := bind_eq_ok h
                  cases r2 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases hds : self3.defer_submit with
                    | true =>
                      rw [hds] at h; simp only [↓reduceIte] at h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                      rw [← hinp']
                      exact ⟨hF3.1.trans hCore20.2.2.2.2.2.2.2.2.1,
                        hF3.2.1.trans hCore20.2.2.2.2.2.2.2.2.2.1,
                        hF3.2.2.trans hCore20.2.2.2.2.2.2.2.2.2.2.1⟩
                    | false =>
                      rw [hds] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                      split at h
                      · obtain ⟨sb, _, h⟩ := bind_eq_ok h
                        obtain ⟨⟨r3, self4⟩, hsub, h⟩ := bind_eq_ok h
                        cases r3 with
                        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                        | Ok _ =>
                          obtain ⟨_, _, h⟩ := bind_eq_ok h
                          have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                          rw [← hinp']
                          obtain ⟨_, _, hv4, ht4, htf4, _⟩ := submit_ok hMapErr1 hsub
                          exact ⟨hv4.trans (hF3.1.trans hCore20.2.2.2.2.2.2.2.2.1),
                            ht4.trans (hF3.2.1.trans hCore20.2.2.2.2.2.2.2.2.2.1),
                            htf4.trans (hF3.2.2.trans hCore20.2.2.2.2.2.2.2.2.2.2.1)⟩
                      · obtain ⟨_, _, h⟩ := bind_eq_ok h
                        have hinp' := (Prod.mk.inj (Result.ok_injective h)).2
                        rw [← hinp']
                        exact ⟨hF3.1.trans hCore20.2.2.2.2.2.2.2.2.1,
                          hF3.2.1.trans hCore20.2.2.2.2.2.2.2.2.2.1,
                          hF3.2.2.trans hCore20.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Full specification of `parse.Input.install` for safe constant declarations**
(`Axiom`, `Definition`, `Theorem`/`Opaque` with `d.unsafe_ = false ∧ d.partial = false`):
checks closedness (`TermClosed`) of `d.ty` and `value`, computes `context` (`live = false`, `KnownOK`,
`EnvOK`), inserts `d1` into `env` (proving `rows d.name = none`, `NameTablesOK`, and `EnvOK` on
`Function.update rows d.name (some d1)`), pushes the job onto `jobs`, and splits cleanly between
deferred/below-batch queueing and auto-submit (`parse.Input.submit`). -/
theorem input_install_safe_ok
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    rows d.name = none ∧
    TermClosed inp.t d.ty ∧
    (∀ v, value = some v → TermClosed inp.t v) ∧
    ∃ (d1 : env.Decl) (inpMid : parse.Input) (lim : limits.Limits),
      d1.name = d.name ∧ d1.params = d.params ∧ d1.ty = d.ty ∧ d1.kind = d.kind ∧
      d1.unsafe_ = false ∧ d1.«partial» = false ∧
      inpMid.t = inp.t ∧ inpMid.checks = inp.checks ∧
      inpMid.pending = inp.pending ∧ inpMid.pending_batch = inp.pending_batch ∧
      inpMid.stores = inp.stores ∧ inpMid.views = inp.views ∧
      inpMid.transaction = inp.transaction ∧ inpMid.transaction_failed = inp.transaction_failed ∧
      inpMid.defer_submit = inp.defer_submit ∧
      inpMid.env.names = inp.env.names ∧ inpMid.env.name_map = inp.env.name_map ∧
      inpMid.env.name_keys = inp.env.name_keys ∧ inpMid.env.name_intern = inp.env.name_intern ∧
      NameTablesOK inpMid.env ∧
      inpMid.context.live = false ∧
      ((inpMid.context = inp.context ∧ inpMid.generations = inp.generations) ∨
       (inp.generations.val < inpMid.generations.val ∧ inpMid.context.generation = inpMid.generations ∧
        (∀ text n, synthetic.resolve inpMid.env inpMid.context text = Result.ok (some n) →
          nameGet inpMid.env text = Result.ok (some n)) ∧
        synthetic.resolve inpMid.env inpMid.context nbe.EAGER_REDUCE_NAME = Result.ok inpMid.context.known.eager_reduce ∧
        synthetic.resolve inpMid.env inpMid.context (toStr "And") = Result.ok inpMid.context.known.and)) ∧
      KnownOK inpMid.env inpMid.context inpMid.context.known ∧
      nbe.Known.new inpMid.env inpMid.context = Result.ok inpMid.context.known ∧
      EnvOK inpMid.t inpMid.env inpMid.context (Function.update rows d.name (some d1)) ∧
      inpMid.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inpMid.context }] ∧
      ((inp' = { inpMid with count := inp'.count }) ∨
       (inpMid.defer_submit = false ∧ parse.BATCH.val ≤ inpMid.jobs.val.length ∧
        ∃ (sb : Usize) (self4 : parse.Input),
          parse.Input.submit inpMid sb = Result.ok (.Ok (), self4) ∧
          inp' = { self4 with count := inp'.count })) := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u0 =>
    cases u0
    obtain ⟨b0, _, h⟩ := bind_eq_ok h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u1 =>
          cases u1
          have hTyClosed : TermClosed inp.t d.ty := check_closed_ok hok hr1
          obtain ⟨sVal, hsVal, hM⟩ := bind_eq_ok h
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
            have hp1 := (Prod.mk.inj (Result.ok_injective hM)).1
            rw [hpe] at hp1; cases hp1
          | inl value1 =>
            have hValSpec : value = value1 ∧ ∀ v, value = some v → TermClosed inp.t v := by
              cases value with
              | none =>
                cases Sum.inl.inj (Result.ok_injective hsVal)
                exact ⟨rfl, fun _ h0 => by cases h0⟩
              | some v =>
                obtain ⟨r2, hr2, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Err _ => cases Result.ok_injective hsVal
                | Ok u2 =>
                  cases u2
                  cases Sum.inl.inj (Result.ok_injective hsVal)
                  exact ⟨rfl, fun v' hv' => by cases Option.some.inj hv'; exact check_closed_ok hok hr2⟩
            have hValClosed := hValSpec.2
            have hveq1 : value1 = value := hValSpec.1.symm
            subst value1
            obtain ⟨unint, hunint, hM⟩ := bind_eq_ok hM
            have hunintFalse : unint = false := by
              rw [hSafe.1, hSafe.2] at hunint
              simp only [Bool.false_eq_true, ↓reduceIte] at hunint
              exact (Result.ok_injective hunint).symm
            subst hunintFalse
            obtain ⟨s1, hs1, hAfter1⟩ := bind_eq_ok hM
            have hS1All : match s1 with
                | Sum.inr p => ∃ e, p.1 = core.result.Result.Err e
                | Sum.inl (self1, k1, value2) => InputInstallCoreEq self1 inp ∧ k1 = d.kind ∧ value2 = value := by
              have hs := hs1
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              obtain ⟨s2, hs2, hEq⟩ := bind_eq_ok hs
              have hsEq : s2 = s1 := by
                cases s2 <;> exact Result.ok_injective hEq
              subst hsEq
              split at hs2
              · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨_, _, _⟩, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r2, self1'⟩, hd2, hs2⟩ := bind_eq_ok hs2
                change (match r2 with | core.result.Result.Ok _ => _ | core.result.Result.Err _ => _) = _ at hs2
                have hC1' : InputInstallCoreEq self1' inp :=
                  (check_dependencies_for_install_core hd2).trans ⟨rfl, rfl, rfl, rfl, InputOuterEq.refl _⟩
                cases r2 with
                | Err e => dsimp only at hs2; cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                | Ok _ =>
                  dsimp only at hs2
                  obtain ⟨⟨r3, self2'⟩, hu3, hs2⟩ := bind_eq_ok hs2
                  have hC2' : InputInstallCoreEq self2' inp := (check_universe_scope_install_core hu3).trans hC1'
                  cases r3 with
                  | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                  | Ok _ =>
                    obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                    have hs4Eq : s4 = s2 := by cases s4 <;> exact Result.ok_injective hs2
                    subst hs4Eq
                    cases value with
                    | none => cases Result.ok_injective hs4; exact ⟨hC2', rfl, rfl⟩
                    | some v2 =>
                      obtain ⟨⟨r4, self3'⟩, hd4, hs4⟩ := bind_eq_ok hs4
                      have hC3' : InputInstallCoreEq self3' inp := (check_dependencies_for_install_core hd4).trans hC2'
                      cases r4 with
                      | Err e => cases Result.ok_injective hs4; exact ⟨e, rfl⟩
                      | Ok _ =>
                        obtain ⟨⟨k, b2⟩, hkb, hs4⟩ := bind_eq_ok hs4
                        have hkEq : k = d.kind := by
                          rcases hKind with hk | ⟨_, _, hk, _⟩ | hk <;>
                          · rw [hk] at hkb ⊢
                            exact (Prod.mk.inj (Result.ok_injective hkb)).1.symm
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs4; exact ⟨hC3', hkEq, rfl⟩
                        | true =>
                          obtain ⟨⟨r5, self4'⟩, hu5, hs4⟩ := bind_eq_ok hs4
                          have hC4' : InputInstallCoreEq self4' inp := (check_universe_scope_install_core hu5).trans hC3'
                          cases r5 with
                          | Err e => cases Result.ok_injective hs4; exact ⟨e, rfl⟩
                          | Ok _ => cases Result.ok_injective hs4; exact ⟨hC4', hkEq, rfl⟩
              · obtain ⟨⟨r2, self1'⟩, hd2, hs2⟩ := bind_eq_ok hs2
                change (match r2 with | core.result.Result.Ok _ => _ | core.result.Result.Err _ => _) = _ at hs2
                have hC1' : InputInstallCoreEq self1' inp := check_dependencies_install_core hd2
                cases r2 with
                | Err e => dsimp only at hs2; cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                | Ok _ =>
                  dsimp only at hs2
                  obtain ⟨⟨r3, self2'⟩, hu3, hs2⟩ := bind_eq_ok hs2
                  have hC2' : InputInstallCoreEq self2' inp := (check_universe_scope_install_core hu3).trans hC1'
                  cases r3 with
                  | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                  | Ok _ =>
                    cases value with
                    | none => cases Result.ok_injective hs2; exact ⟨hC2', rfl, rfl⟩
                    | some v2 =>
                      obtain ⟨⟨r4, self3'⟩, hd4, hs2⟩ := bind_eq_ok hs2
                      have hC3' : InputInstallCoreEq self3' inp := (check_dependencies_install_core hd4).trans hC2'
                      cases r4 with
                      | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                      | Ok _ =>
                        obtain ⟨⟨k, b2⟩, hkb, hs2⟩ := bind_eq_ok hs2
                        have hkEq : k = d.kind := by
                          rcases hKind with hk | ⟨_, _, hk, _⟩ | hk <;>
                          · rw [hk] at hkb ⊢
                            exact (Prod.mk.inj (Result.ok_injective hkb)).1.symm
                        cases b2 with
                        | false =>
                          cases Result.ok_injective hs2; exact ⟨hC3', hkEq, rfl⟩
                        | true =>
                          obtain ⟨⟨r5, self4'⟩, hu5, hs2⟩ := bind_eq_ok hs2
                          have hC4' : InputInstallCoreEq self4' inp := (check_universe_scope_install_core hu5).trans hC3'
                          cases r5 with
                          | Err e => cases Result.ok_injective hs2; exact ⟨e, rfl⟩
                          | Ok _ => cases Result.ok_injective hs2; exact ⟨hC4', hkEq, rfl⟩
            have hS1Res := hS1All
            cases s1 with
            | inr p =>
              obtain ⟨_, hpe⟩ := hS1Res
              have hp1 := (Prod.mk.inj (Result.ok_injective hAfter1)).1
              rw [hpe] at hp1; cases hp1
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              obtain ⟨hCore1, rfl, rfl⟩ := hS1Res
              obtain ⟨b2, _, hAfter1⟩ := bind_eq_ok hAfter1
              obtain ⟨s2, hs2, hAfter1⟩ := bind_eq_ok hAfter1
              cases s2 with
              | inr p =>
                exfalso
                have hp1 := (Prod.mk.inj (Result.ok_injective hAfter1)).1
                unwind hs2
                all_goals first
                  | (simp at hs2; done)
                  | (cases Result.ok_injective hs2; cases hp1)
              | inl tup2 =>
                rcases tup2 with ⟨self2, idOpt⟩
                have hCore2 : InputInstallCoreEq self2 self1 := by
                  unwind hs2 using [fingerprint_of_install_core]
                  all_goals first
                    | (simp at hs2; done)
                    | (cases Result.ok_injective hs2; exact InputInstallCoreEq.refl _)
                    | (have h0 := Sum.inl.inj (Result.ok_injective hs2)
                       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                       clear_steps; simp_all only [InputInstallCoreEq, InputOuterEq, and_true])
                have hCore20 : InputInstallCoreEq self2 inp := hCore2.trans hCore1
                simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hAfter1
                obtain ⟨dg, _, hAfter1⟩ := bind_eq_ok hAfter1
                simp only [alloc.sync.Arc.new] at hAfter1
                obtain ⟨⟨ctx3, self3⟩, hctx3, hAfter1⟩ := bind_eq_ok hAfter1
                simp only [alloc.sync.Arc.clone] at hAfter1
                obtain ⟨⟨r2, e4⟩, hins, hAfter1⟩ := bind_eq_ok hAfter1
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective hAfter1)).1
                | Ok u2 =>
                  cases u2
                  obtain ⟨lim, _, hAfter1⟩ := bind_eq_ok hAfter1
                  obtain ⟨vJobs, hvJobs, hAfter1⟩ := bind_eq_ok hAfter1
                  let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
                  have hE2 : EnvOK self2.t self2.env self2.context rows := by
                    rw [hCore20.1, hCore20.2.1, hCore20.2.2.2.2.2.2.2.2.2.2.2.1]; exact hE
                  have hnt2 : NameTablesOK self2.env := by rw [hCore20.2.1]; exact hnt
                  have hlive2 : self2.context.live = false := by rw [hCore20.2.2.2.2.2.2.2.2.2.2.2.1]; exact hlive
                  have hknOK2 : KnownOK self2.env self2.context self2.context.known := by
                    rw [hCore20.2.1, hCore20.2.2.2.2.2.2.2.2.2.2.2.1]; exact hknOK
                  have hNoLoc2 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
                      U32.Insts.Leap_kernelStorageStableHash self2.views.«local» = Result.ok 0#usize := by
                    rw [hCore20.2.2.2.2.2.2.2.2.1]; exact hNoLoc
                  obtain ⟨ht3, he3, hchk3, hjb3, hpd3, hpb3, hst3, hvw3, htr3, htf3,
                    hctxEq3, hlive3, hgenStep3, hknOK3, hknNew3, hE3⟩ :=
                    views_context_ok (self := { self2 with dep_graph := dg }) hnt2 hE2 hlive2 hknOK2 hNoLoc2 hctx3
                  have hDef3 : self3.defer_submit = self2.defer_submit := by
                    unfold parse.views.Input.context at hctx3
                    unwind hctx3
                    all_goals (cases Result.ok_injective hctx3; rfl)
                  have hins' : env.Environment.insert self3.env d1 = Result.ok (.Ok (), e4) := by
                    unfold env.Environment.insert
                    simp only [lift, alloc.sync.Arc.new, bind_ok]
                    exact hins
                  have hNone3 : rows d.name = none := (env_insert_rows hE3.table hins').1
                  obtain ⟨he4N, he4NM, he4NK, he4NI⟩ := env_insert_arc_tables hins
                  have hnt4 : NameTablesOK e4 :=
                    (he3 ▸ hnt2).congr he4N he4NM he4NK he4NI
                  have hRowD1 : RowOK self3.t self3.env d1 := by
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [ht3, hCore20.1]; exact hTyClosed
                    · intro val hints hk
                      rcases hKind with hA | ⟨v, hi, hD, hveq⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk; rw [ht3, hCore20.1]; exact hValClosed val hveq
                      · rw [hO] at hk; cases hk
                    · intro _ _ _ _ _ _ _ _ hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk
                      · rw [hO] at hk; cases hk
                    · intro _ _ _ _ _ _ _ _ _ hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk
                      · rw [hO] at hk; cases hk
                    · intro _ _ _ hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk
                      · rw [hO] at hk; cases hk
                    · intro _ _ _; exact ⟨hSafe.1, hSafe.2⟩
                    · rw [he3, hCore20.2.1]; exact hNamed
                    · intro q hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk
                      · rw [hO] at hk; cases hk
                  have hE4 : EnvOK self3.t e4 self3.context (Function.update rows d.name (some d1)) :=
                    hE3.insert hins' hRowD1
                  have hknOK4 : KnownOK e4 self3.context self3.context.known := by
                    intro slot text hs
                    have h0 := hknOK3 slot text hs
                    unfold synthetic.resolve env.Environment.impl.name_map at h0 ⊢
                    rw [he4NM]; exact h0
                  have hknNew4 : nbe.Known.new e4 self3.context = Result.ok self3.context.known := by
                    unfold nbe.Known.new synthetic.known
                    simp only [hlive3, Bool.false_eq_true, ↓reduceIte]
                  let inpMid : parse.Input := { self3 with env := e4, jobs := vJobs }
                  have hvJobsVal : vJobs.val = inp.jobs.val ++
                      [{ decl := d1, value := value2, «theorem» := thm, limits := lim, context := inpMid.context }] := by
                    dsimp only [inpMid]
                    rw [Layered.Nbe.vec_push hvJobs, hjb3, hCore20.2.2.2.2.1, hctxEq3]
                  refine ⟨hNone3, hTyClosed, hValClosed, d1, inpMid, lim,
                    rfl, rfl, rfl, rfl, hSafe.1, hSafe.2,
                    ht3.trans hCore20.1, hchk3.trans hCore20.2.2.1,
                    hpd3.trans hCore20.2.2.2.2.2.1, hpb3.trans hCore20.2.2.2.2.2.2.1,
                    hst3.trans hCore20.2.2.2.2.2.2.2.1, hvw3.trans hCore20.2.2.2.2.2.2.2.2.1,
                    htr3.trans hCore20.2.2.2.2.2.2.2.2.2.1, htf3.trans hCore20.2.2.2.2.2.2.2.2.2.2.1,
                    hDef3.trans hCore20.2.2.2.1,
                    he4N.trans (congrArg env.Environment.names (he3.trans hCore20.2.1)),
                    he4NM.trans (congrArg env.Environment.name_map (he3.trans hCore20.2.1)),
                    he4NK.trans (congrArg env.Environment.name_keys (he3.trans hCore20.2.1)),
                    he4NI.trans (congrArg env.Environment.name_intern (he3.trans hCore20.2.1)),
                    hnt4, hlive3,
                    by
                      dsimp only [inpMid]
                      rcases hgenStep3 with ⟨hc3, hg3⟩ | ⟨hlt3, hcg3, hres3, heag3, hand3⟩
                      · exact Or.inl ⟨hc3.trans hCore20.2.2.2.2.2.2.2.2.2.2.2.1, hg3.trans hCore20.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                      · refine Or.inr ⟨by rw [← hCore20.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hlt3, hcg3, fun text n hres => ?_, ?_, ?_⟩
                        · unfold nameGet
                          rw [he4NM]
                          apply hres3 text n
                          unfold synthetic.resolve env.Environment.impl.name_map at hres ⊢
                          rw [he4NM] at hres; exact hres
                        · unfold synthetic.resolve env.Environment.impl.name_map at heag3 ⊢
                          rw [he4NM]; exact heag3
                        · unfold synthetic.resolve env.Environment.impl.name_map at hand3 ⊢
                          rw [he4NM]; exact hand3,
                    hknOK4, hknNew4, hE4, hvJobsVal, ?_⟩
                  cases hds : self3.defer_submit with
                  | true =>
                    rw [hds] at hAfter1; simp only [↓reduceIte] at hAfter1
                    obtain ⟨i1, _, hAfter1⟩ := bind_eq_ok hAfter1
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                    exact Or.inl rfl
                  | false =>
                    rw [hds] at hAfter1; simp only [Bool.false_eq_true, ↓reduceIte] at hAfter1
                    split at hAfter1
                    · rename_i hge
                      obtain ⟨sb, _, hAfter1⟩ := bind_eq_ok hAfter1
                      obtain ⟨⟨r3, self4⟩, hsub, hAfter1⟩ := bind_eq_ok hAfter1
                      cases r3 with
                      | Err _ => cases (Prod.mk.inj (Result.ok_injective hAfter1)).1
                      | Ok u3 =>
                        cases u3
                        obtain ⟨i3, _, hAfter1⟩ := bind_eq_ok hAfter1
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                        have hlenGe : parse.BATCH.val ≤ inpMid.jobs.val.length := by
                          simpa [inpMid, alloc.vec.Vec.len] using hge
                        have hsub' : parse.Input.submit inpMid sb = Result.ok (.Ok (), self4) := by
                          simpa [inpMid, hds] using hsub
                        exact Or.inr ⟨rfl, hlenGe, sb, self4, hsub', rfl⟩
                    · obtain ⟨i2, _, hAfter1⟩ := bind_eq_ok hAfter1
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hAfter1)
                      exact Or.inl rfl

/-- The dependency tables of two inputs agree. -/
def DepKeep (a b : parse.Input) : Prop :=
  a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧ a.dep_graph.owner = b.dep_graph.owner

theorem DepKeep.refl (a : parse.Input) : DepKeep a a := ⟨rfl, rfl, rfl⟩

theorem DepKeep.trans {a b c : parse.Input} (h1 : DepKeep a b) (h2 : DepKeep b c) : DepKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem display_outer_tables (inp : parse.Input) :
    ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      InputOuterEq res.2 inp ∧ DepKeep res.2 inp ∧ (NameTablesOK inp.env → NameTablesOK res.2.env) := by
  partial_induct parse.views.Input.display
  intro loop ih n res h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  cases o1 with
  | some _ =>
    cases Result.ok_injective h
    exact ⟨InputOuterEq.refl _, DepKeep.refl _, id⟩
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nk1, _, h⟩ := bind_eq_ok h
    cases nk1 with
    | Root =>
      cases Result.ok_injective h
      exact ⟨InputOuterEq.refl _, DepKeep.refl _, id⟩
    | Str pre s =>
      obtain ⟨⟨p, self1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨hO1, hD1, hnt1⟩ := ih pre (p, self1) hrec
      change (if p = pre then _ else _) = _ at h
      by_cases hpeq : p = pre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        cases Result.ok_injective h
        exact ⟨hO1, hD1, hnt1⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨s1, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨n1, e⟩, hsn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨hO1, hD1, fun hnt => (str_name_tables (hnt1 hnt) hsn).1⟩
    | Num pre i =>
      obtain ⟨⟨p, self1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨hO1, hD1, hnt1⟩ := ih pre (p, self1) hrec
      change (if p = pre then _ else _) = _ at h
      by_cases hpeq : p = pre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        cases Result.ok_injective h
        exact ⟨hO1, hD1, hnt1⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨⟨n1, e⟩, hnn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold env.Environment.num_name at hnn
        exact ⟨hO1, hD1, fun hnt => (intern_name_tables (hnt1 hnt) hnn).1⟩

private theorem display_name_outer_tables {inp inp' : parse.Input} {n d : U32}
    (h : parse.views.Input.display_name inp n = Result.ok (d, inp')) :
    InputOuterEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  unfold parse.views.Input.display_name at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  by_cases hi : i = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    by_cases hi1 : i1 = 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨InputOuterEq.refl _, DepKeep.refl _, id⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi1)] at h
      exact display_outer_tables inp n (d, inp') h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at h
    exact display_outer_tables inp n (d, inp') h

private theorem quotient_prerequisite_outer_tables {inp inp' : parse.Input} {text : Str} {n : U32}
    (h : quotient.prerequisite inp text = Result.ok (n, inp')) :
    InputOuterEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  unfold quotient.prerequisite at h
  obtain ⟨⟨n0, e⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    obtain ⟨n1, _, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨InputOuterEq.refl _, DepKeep.refl _, fun hnt => env_name_tables hnt he⟩
  | false =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨InputOuterEq.refl _, DepKeep.refl _, fun hnt => env_name_tables hnt he⟩

theorem quotient_declare_outer_tables {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    InputOuterEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  have hInsNT : ∀ {e1 e2 : env.Environment} {d0 : env.Decl},
      env.Environment.insert e1 d0 = Result.ok (.Ok (), e2) →
      NameTablesOK e1 → NameTablesOK e2 := by
    intro e1 e2 d0 hi hnt
    unfold env.Environment.insert at hi
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hi
    obtain ⟨h1, h2, h3, h4⟩ := env_insert_arc_tables hi
    exact hnt.congr h1 h2 h3 h4
  unfold quotient.declare at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      have hp := (Prod.mk.inj (Result.ok_injective h)).1
      have hErr : ∃ e, p.1 = .Err e := by
        split at hs
        · cases Result.ok_injective hs
        · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          split at hs
          · cases Result.ok_injective hs
          · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            split at hs
            · cases Result.ok_injective hs
            · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
              split at hs
              · cases Result.ok_injective hs
              · obtain ⟨e, _, hs⟩ := bind_eq_ok hs
                cases Sum.inr.inj (Result.ok_injective hs); exact ⟨e, rfl⟩
      obtain ⟨_, he⟩ := hErr; rw [he] at hp; cases hp
    | inl expected =>
      obtain ⟨bRoot, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨input1, display⟩, hdisp, h⟩ := bind_eq_ok h
      have hDispOT : InputOuterEq input1 inp ∧ DepKeep input1 inp ∧ (NameTablesOK inp.env → NameTablesOK input1.env) := by
        cases bRoot with
        | false =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hdisp
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
          exact ⟨InputOuterEq.refl _, DepKeep.refl _, id⟩
        | true =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hdisp
          obtain ⟨⟨d1, inp2⟩, hdn, hdisp⟩ := bind_eq_ok hdisp
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
          exact display_name_outer_tables hdn
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨b2, _, h⟩ := bind_eq_ok h
      cases b2 with
      | true =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
        obtain ⟨b3, _, h⟩ := bind_eq_ok h
        obtain ⟨count, _, h⟩ := bind_eq_ok h
        by_cases hlenc : (alloc.vec.Vec.len d.params != count) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlenc)] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlenc)] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, input2⟩, hpr1, h⟩ := bind_eq_ok h
          obtain ⟨hPr1O, hPr1D, hPr1NT⟩ := quotient_prerequisite_outer_tables hpr1
          obtain ⟨⟨_, input3⟩, hpr2, h⟩ := bind_eq_ok h
          obtain ⟨hPr2O, hPr2D, hPr2NT⟩ := quotient_prerequisite_outer_tables hpr2
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨s2, hs2, h2⟩ := bind_eq_ok h
          clear h
          cases s2 with
          | inr p =>
            have hp := (Prod.mk.inj (Result.ok_injective h2)).1
            have hErr : ∃ e0, p.1 = .Err e0 := by
              split at hs2
              · obtain ⟨r1, _, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err e0 => cases Sum.inr.inj (Result.ok_injective hs2); exact ⟨e0, rfl⟩
                | Ok val =>
                  obtain ⟨⟨d1, b5⟩, _, hs2⟩ := bind_eq_ok hs2
                  change (if b5 = true then _ else _) = _ at hs2
                  split at hs2
                  · split at hs2
                    · obtain ⟨e0, _, hs2⟩ := bind_eq_ok hs2
                      cases Sum.inr.inj (Result.ok_injective hs2); exact ⟨e0, rfl⟩
                    · split at hs2
                      · obtain ⟨e0, _, hs2⟩ := bind_eq_ok hs2
                        cases Sum.inr.inj (Result.ok_injective hs2); exact ⟨e0, rfl⟩
                      · cases Result.ok_injective hs2
                  · obtain ⟨e0, _, hs2⟩ := bind_eq_ok hs2
                    cases Sum.inr.inj (Result.ok_injective hs2); exact ⟨e0, rfl⟩
              · cases Result.ok_injective hs2
            obtain ⟨_, he0⟩ := hErr; rw [he0] at hp; cases hp
          | inl input4 =>
            have h4Eq : input4 = input3 := by
              split at hs2
              · obtain ⟨r1, _, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ => cases Result.ok_injective hs2
                | Ok val =>
                  obtain ⟨⟨d1, b5⟩, _, hs2⟩ := bind_eq_ok hs2
                  change (if b5 = true then _ else _) = _ at hs2
                  split at hs2
                  · split at hs2
                    · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hs2
                    · split at hs2
                      · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hs2
                      · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
                  · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hs2
              · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
            subst input4
            obtain ⟨_, _, h⟩ := bind_eq_ok h2
            obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
            cases s3 with
            | inr p =>
              have hp := (Prod.mk.inj (Result.ok_injective h)).1
              have hErr : ∃ e0, p.1 = .Err e0 := by
                split at hs3
                · obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
                  cases r1 with
                  | Err e0 => cases Sum.inr.inj (Result.ok_injective hs3); exact ⟨e0, rfl⟩
                  | Ok val =>
                    obtain ⟨⟨d1, b6⟩, _, hs3⟩ := bind_eq_ok hs3
                    change (if b6 = true then _ else _) = _ at hs3
                    split at hs3
                    · split at hs3
                      · obtain ⟨e0, _, hs3⟩ := bind_eq_ok hs3
                        cases Sum.inr.inj (Result.ok_injective hs3); exact ⟨e0, rfl⟩
                      · split at hs3
                        · obtain ⟨e0, _, hs3⟩ := bind_eq_ok hs3
                          cases Sum.inr.inj (Result.ok_injective hs3); exact ⟨e0, rfl⟩
                        · cases Result.ok_injective hs3
                    · obtain ⟨e0, _, hs3⟩ := bind_eq_ok hs3
                      cases Sum.inr.inj (Result.ok_injective hs3); exact ⟨e0, rfl⟩
                · cases Result.ok_injective hs3
              obtain ⟨_, he0⟩ := hErr; rw [he0] at hp; cases hp
            | inl _ =>
              obtain ⟨⟨_, input5⟩, hpr3, h⟩ := bind_eq_ok h
              obtain ⟨hPr3O, hPr3D, hPr3NT⟩ := quotient_prerequisite_outer_tables hpr3
              obtain ⟨r1, _, h⟩ := bind_eq_ok h
              cases r1 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
              | Ok _ =>
                obtain ⟨r2, _, h⟩ := bind_eq_ok h
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok val =>
                  simp only [] at h
                  cases hvk : val.kind with
                  | Inductive i3 i4 ctors _ _ nst all _ _ =>
                    rw [hvk] at h; dsimp only at h
                    cases hi3 : i3.val with
                    | zero =>
                      rw [hi3] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h
                      cases (Prod.mk.inj (Result.ok_injective h)).1
                    | succ k1 =>
                      cases k1 with
                      | zero =>
                        rw [hi3] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h
                        cases (Prod.mk.inj (Result.ok_injective h)).1
                      | succ k2 =>
                        cases k2 with
                        | succ _ =>
                          rw [hi3] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h
                          cases (Prod.mk.inj (Result.ok_injective h)).1
                        | zero =>
                          rw [hi3] at h
                          cases hi4 : i4.val with
                          | zero =>
                            rw [hi4] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h
                            cases (Prod.mk.inj (Result.ok_injective h)).1
                          | succ m1 =>
                            cases m1 with
                            | succ _ =>
                              rw [hi4] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h
                              cases (Prod.mk.inj (Result.ok_injective h)).1
                            | zero =>
                              rw [hi4] at h
                              obtain ⟨_, _, h⟩ := bind_eq_ok h
                              obtain ⟨b6All, _, h⟩ := bind_eq_ok h
                              cases b6All with
                              | true =>
                                rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
                                obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                              | false =>
                                rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
                                by_cases hnst0 : (nst != 0#usize) = true
                                · rw [ite_eq_left_of_eq_true _ _ (eq_true hnst0)] at h
                                  obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                · rw [ite_eq_right_of_eq_false _ _ (eq_false hnst0)] at h
                                  by_cases hplen : (alloc.vec.Vec.len val.params != 1#usize) = true
                                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hplen)] at h
                                    obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hplen)] at h
                                    by_cases hclen : (alloc.vec.Vec.len ctors != 1#usize) = true
                                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hclen)] at h
                                      obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hclen)] at h
                                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                                      obtain ⟨r3, _, h⟩ := bind_eq_ok h
                                      cases r3 with
                                      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                                      | Ok _ =>
                                        obtain ⟨r4, _, h⟩ := bind_eq_ok h
                                        cases r4 with
                                        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                                        | Ok _ =>
                                          obtain ⟨⟨d1Eq, b7Eq⟩, _, h⟩ := bind_eq_ok h
                                          change (if b7Eq = true then _ else _) = _ at h
                                          cases b7Eq with
                                          | false =>
                                            rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
                                            obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                          | true =>
                                            rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
                                            by_cases hvu : val.unsafe_ = true
                                            · rw [ite_eq_left_of_eq_true _ _ (eq_true hvu)] at h
                                              obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                            · rw [ite_eq_right_of_eq_false _ _ (eq_false hvu)] at h
                                              by_cases hvp : val.partial = true
                                              · rw [ite_eq_left_of_eq_true _ _ (eq_true hvp)] at h
                                                obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                              · rw [ite_eq_right_of_eq_false _ _ (eq_false hvp)] at h
                                                by_cases hdu : d1Eq.unsafe_ = true
                                                · rw [ite_eq_left_of_eq_true _ _ (eq_true hdu)] at h
                                                  obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                                · rw [ite_eq_right_of_eq_false _ _ (eq_false hdu)] at h
                                                  by_cases hdp : d1Eq.partial = true
                                                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)] at h
                                                    obtain ⟨_, _, h⟩ := bind_eq_ok h; cases (Prod.mk.inj (Result.ok_injective h)).1
                                                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)] at h
                                                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨⟨r5, _⟩, _, h⟩ := bind_eq_ok h
                                                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                    cases r5 with
                                                    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                                                    | Ok _ =>
                                                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                                                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                                                      obtain ⟨⟨r6, _⟩, _, h⟩ := bind_eq_ok h
                                                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
                                                      cases r6 with
                                                      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                                                      | Ok _ =>
                                                        obtain ⟨⟨r7, _⟩, _, h⟩ := bind_eq_ok h
                                                        cases r7 with
                                                        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                                                        | Ok _ =>
                                                          obtain ⟨⟨r8, e4⟩, hins, h⟩ := bind_eq_ok h
                                                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                                          have hOut : InputOuterEq input5 inp :=
                                                            hPr3O.trans (hPr2O.trans (hPr1O.trans hDispOT.1))
                                                          refine ⟨hOut, hPr3D.trans (hPr2D.trans (hPr1D.trans hDispOT.2.1)), fun hnt => ?_⟩
                                                          exact hInsNT hins (hPr3NT (hPr2NT (hPr1NT (hDispOT.2.2 hnt))))
                  | _ =>
                    rw [hvk] at h; dsimp only at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- `quotient::declare` leaves the dependency tables as they were. -/
theorem quotient_declare_depKeep {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) : DepKeep inp' inp :=
  (quotient_declare_outer_tables h).2.1

private theorem check_string_literals_loop_outer_eq (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → InputOuterEq (litOut s) i := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputOuterEq.refl _ | exact (string_literal_support_install_core ‹_›).2.2.2.2)
    | exact ih _ _ _ h

private theorem check_string_literals_outer_eq {inp inp' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals inp e = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputOuterEq.refl _
  · obtain ⟨_, _, h1⟩ := bind_eq_ok h
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_outer_eq inp _ _ s hs
    cases s with
    | inl _ => cases Result.ok_injective h3; exact hf
    | inr _ => cases Result.ok_injective h3; exact hf

private theorem check_block_literals_loop0_outer_eq :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, _, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_outer_eq hcs
    cases r with
    | Ok _ => exact (ih iter1 input1 s h2).trans hf
    | Err _ => cases Result.ok_injective h2; exact hf

private theorem check_block_literals_rules_outer_eq (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | exact (ih _ _ _ h).trans (check_string_literals_outer_eq ‹_›)
    | (cases Result.ok_injective h; exact check_string_literals_outer_eq ‹_›)

private theorem check_block_literals_loop1_outer_eq :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, _, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_outer_eq hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_outer_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact ((ih _ _ _ s h3).trans hf2).trans hf
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf2.trans hf
      · cases Result.ok_injective hs1
        exact (ih _ _ _ s h3).trans hf

theorem check_block_literals_outer_eq {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals inp inds ctors recs = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_outer_eq _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recs with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs1 =>
      simp only at h1
      obtain ⟨_, _, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_outer_eq _ _ _ s1 hs1
      cases s1 with
      | inl _ => cases Result.ok_injective h3; exact hf1.trans hf
      | inr _ => cases Result.ok_injective h3; exact hf1.trans hf

private theorem validate_all_rules_outer_eq (n0 : U32)
    (iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
    (name1 : U32) (decl : alloc.sync.Arc env.Decl) (i i1 i2 i3 : Usize)
    (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 i5 : U32) (v : alloc.vec.Vec U32) (i6 : U32)
    (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) :
    ∀ iter (input : parse.Input) s,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s → InputOuterEq (litOut s) input := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input s h
  unwind h using [check_dependencies_install_core]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, InputInstallCoreEq, InputOuterEq, and_self])
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [litOut, InputInstallCoreEq, InputOuterEq, and_self])

private theorem validate_all_rules_outer_eq' {n0 : U32}
    {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {name1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize}
    {rules : alloc.vec.Vec env.Rule} {b : Bool} {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32}
    {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {iter : core.slice.iter.Iter env.Rule} {input : parse.Input}
    {s : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)}
    (h : inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s) :
    InputOuterEq (litOut s) input :=
  validate_all_rules_outer_eq n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o iter input s h

theorem validate_all_outer_eq {inp inp' : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.validate_all inp used = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  have hLoop : ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
      (s : parse.Input) (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.validate_all_loop0 iter s = Result.ok res → InputOuterEq res.2 s := by
    partial_induct inductive.validate_all_loop0
    intro loop ih iter s res hl
    unwind hl using [check_dependencies_install_core, validate_all_rules_outer_eq']
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [litOut, InputInstallCoreEq, InputOuterEq, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [litOut, InputInstallCoreEq, InputOuterEq, and_self])
  unfold inductive.validate_all at h
  unwind h
  exact hLoop _ inp (r, inp') h

/-- The outer fields and the dependency tables of two inputs agree: what the inductive generators keep. -/
def GenFrame (a b : parse.Input) : Prop := InputOuterEq a b ∧ DepFields a b

theorem GenFrame.refl (a : parse.Input) : GenFrame a a := ⟨InputOuterEq.refl a, DepFields.refl a⟩

theorem GenFrame.trans {a b c : parse.Input} (h1 : GenFrame a b) (h2 : GenFrame b c) : GenFrame a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem nested_auxiliary_name_loop_outer_eq (j : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (out : U32 × inductive.Nested × parse.Input),
      inductive.Nested.auxiliary_name_loop self input j = Result.ok out →
      GenFrame out.2.2 input := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self input out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact GenFrame.refl _)
    | exact (ih _ _ _ h).trans (GenFrame.refl _)

private theorem nested_auxiliary_name_loop_outer_eq' {self : inductive.Nested} {input : parse.Input}
    {j : U32} {out : U32 × inductive.Nested × parse.Input}
    (h : inductive.Nested.auxiliary_name_loop self input j = Result.ok out) :
    GenFrame out.2.2 input :=
  nested_auxiliary_name_loop_outer_eq j self input out h

private theorem nested_instantiate_params_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {ps : Slice U32} {r0}
    (hi : inductive.Nested.instantiate_params ns s e ps = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter U32) (s0 : parse.Input) (e0 : U32) (out),
      inductive.Nested.instantiate_params_loop it s0 e0 = Result.ok out → GenFrame out.2 s0 := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it s0 e0 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.Nested.instantiate_params at hi
  unwind hi
  exact hLoop _ s e (r0, s') hi

private theorem nested_bind_outer_eq {ns : inductive.Nested} {s s' : parse.Input} {e : U32}
    {b : Bool} {r0}
    (hb : inductive.Nested.bind ns s e b = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.Nested.bind at hb
  unwind hb
  all_goals (cases Result.ok_injective hb; exact GenFrame.refl _)

private theorem nested_add_auxiliary_ctor_outer_eq {self : inductive.Nested} {input : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (hc : inductive.Nested.add_auxiliary_ctor self input j aux idx cn us params = Result.ok out) :
    GenFrame out.2.2 input := by
  unfold inductive.Nested.add_auxiliary_ctor at hc
  unwind hc using [nested_instantiate_params_outer_eq, nested_bind_outer_eq]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private abbrev addAuxOut
    (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) : parse.Input :=
  match out with | .inl p => p.2.1 | .inr p => p.2.2

private theorem nested_add_auxiliary_loop_outer_eq (us params : Slice U32) (j aux : U32) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (input : parse.Input) (auxctors : alloc.vec.Vec U32)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
        (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)),
      inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out →
      GenFrame (addAuxOut out) input := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih iter self input auxctors out hl
  unwind hl using [nested_add_auxiliary_ctor_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; clear_steps; simp_all only [addAuxOut, GenFrame, InputOuterEq, DepFields, and_self])
    | (have h1 := ih _ _ _ _ _ hl; clear_steps; simp_all only [addAuxOut, GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_add_auxiliary_loop_outer_eq' {us params : Slice U32} {j aux : U32}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {self : inductive.Nested} {input : parse.Input} {auxctors : alloc.vec.Vec U32}
    {out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)}
    (hl : inductive.Nested.add_auxiliary_loop us params iter self input j aux auxctors = Result.ok out) :
    GenFrame (addAuxOut out) input :=
  nested_add_auxiliary_loop_outer_eq us params j aux iter self input auxctors out hl

private theorem nested_add_auxiliary_outer_eq {ns0 ns1 : inductive.Nested} {s0 s1 : parse.Input}
    {j : U32} {us params : Slice U32} {r0 : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ha : inductive.Nested.add_auxiliary ns0 s0 j us params = Result.ok (r0, ns1, s1)) :
    GenFrame s1 s0 := by
  unfold inductive.Nested.add_auxiliary inductive.Nested.auxiliary_name at ha
  unwind ha using [nested_auxiliary_name_loop_outer_eq', nested_add_auxiliary_loop_outer_eq',
    nested_instantiate_params_outer_eq, nested_bind_outer_eq]
  all_goals (cases Result.ok_injective ha; clear_steps; simp_all only [addAuxOut, GenFrame, InputOuterEq, DepFields, and_self])

private theorem replace_uncached_loop_outer_eq (e f : U32) (args : small_args.Arguments)
    (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs) (d : alloc.sync.Arc env.Decl)
    (params i : Usize) (v : alloc.vec.Vec U32) (b b1 : Bool) (i1 : Usize)
    (all : alloc.vec.Vec U32) (i2 i3 i4 : U32) (v1 : alloc.vec.Vec U32) (i5 : U32)
    (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity)) (np : Usize)
    (names : alloc.vec.Vec U32) (nested : U32) (c : synthetic.Context) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1
        all i2 i3 i4 v1 i5 b2 b3 o np names nested result «at» c = Result.ok out →
      GenFrame out.2.2 input := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self input result «at» out h
  unwind h using [nested_add_auxiliary_outer_eq]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem replace_uncached_loop_outer_eq' {self : inductive.Nested} {input : parse.Input}
    {e f : U32} {args : small_args.Arguments} {n n1 : U32} {us : expr_ast.universe_args.UniverseArgs}
    {d : alloc.sync.Arc env.Decl} {params i : Usize} {v : alloc.vec.Vec U32} {b b1 : Bool}
    {i1 : Usize} {all : alloc.vec.Vec U32} {i2 i3 i4 : U32} {v1 : alloc.vec.Vec U32} {i5 : U32}
    {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)} {np : Usize}
    {names : alloc.vec.Vec U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {c : synthetic.Context}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f args n n1 us d params i v b b1 i1
        all i2 i3 i4 v1 i5 b2 b3 o np names nested result «at» c = Result.ok out) :
    GenFrame out.2.2 input :=
  replace_uncached_loop_outer_eq e f args n n1 us d params i v b b1 i1 all i2 i3 i4 v1 i5
    b2 b3 o np names nested c self input result «at» out h

private theorem nested_new_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {r0}
    (hn : inductive.Nested.new s is0 cs0 = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.Nested.new at hn
  unwind hn
  all_goals (cases Result.ok_injective hn; exact GenFrame.refl _)

private theorem nested_replace_outer_eq {ns ns' : inductive.Nested} {s s' : parse.Input}
    {e : U32} {r0}
    (hr : inductive.Nested.replace ns s e = Result.ok (r0, ns', s')) :
    GenFrame s' s := by
  let P1 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) → Prop :=
    fun f => ∀ ns s e r0 ns' s', f ns s e = Result.ok (r0, ns', s') → GenFrame s' s
  let P2 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) → Prop :=
    fun f => ∀ ns s e r0 ns' s', f ns s e = Result.ok (r0, ns', s') → GenFrame s' s
  have hMain : P1 inductive.Nested.replace := by
    refine inductive.Nested.replace.fixpoint_induct P1 P2
      (by unfold P1; admissible_call_eq_ok) (by unfold P2; admissible_call_eq_ok) ?_ ?_
    · intro repU ih2 ns s e r0 ns' s' h0
      dsimp only at h0
      unwind h0
      all_goals first
        | (cases Result.ok_injective h0; exact GenFrame.refl _)
        | (cases Result.ok_injective h0; exact ih2 _ _ _ _ _ _ ‹_›)
    · intro rep ih1 ns s e r0 ns' s' h0
      dsimp only at h0
      obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨_, _, h0⟩ := bind_eq_ok h0
      obtain ⟨s1, hs1, h0⟩ := bind_eq_ok h0
      obtain ⟨s2, hs2, h0⟩ := bind_eq_ok h0
      have hs1O : match s1 with
          | Sum.inr (Sum.inl p) => GenFrame p.2.2 s
          | _ => True := by
        unwind hs1 using [replace_uncached_loop_outer_eq']
        all_goals (cases Result.ok_injective hs1; trivial)
      cases s2 with
      | inr t =>
        cases Result.ok_injective h0
        cases s1 with
        | inl _ => cases Result.ok_injective hs2
        | inr s3 =>
          cases s3 with
          | inr _ => cases Result.ok_injective hs2
          | inl p => cases Sum.inr.inj (Result.ok_injective hs2); exact hs1O
      | inl self1 =>
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨n3, _, h0⟩ := bind_eq_ok h0
        cases n3 with
        | App a b | Lam a b | Pi a b =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨r2, self3, input2⟩, h2, h0⟩ := bind_eq_ok h0
            have hO2 := (ih1 _ _ _ _ _ _ h2).trans hO1
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO2
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
              cases Result.ok_injective h0; exact hO2
        | Let a b c =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨r2, self3, input2⟩, h2, h0⟩ := bind_eq_ok h0
            have hO2 := (ih1 _ _ _ _ _ _ h2).trans hO1
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO2
            | Ok _ =>
              obtain ⟨⟨r3, self4, input3⟩, h3, h0⟩ := bind_eq_ok h0
              have hO3 := (ih1 _ _ _ _ _ _ h3).trans hO2
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO3
              | Ok _ =>
                obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                cases Result.ok_injective h0; exact hO3
        | Proj _ _ a =>
          obtain ⟨⟨r1, self2, input1⟩, h1, h0⟩ := bind_eq_ok h0
          have hO1 := ih1 _ _ _ _ _ _ h1
          cases r1 with
          | Err _ => cases Result.ok_injective h0; exact hO1
          | Ok _ =>
            obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
            cases Result.ok_injective h0; exact hO1
        | _ =>
          obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
          cases Result.ok_injective h0; exact GenFrame.refl _
  exact hMain ns s e r0 ns' s' hr

private theorem nested_replace_ctors_outer_eq {ns ns' : inductive.Nested} {s s' : parse.Input} {r0}
    (hr : inductive.Nested.replace_ctors ns s = Result.ok (r0, ns', s')) :
    GenFrame s' s := by
  have hLoop : ∀ (ns : inductive.Nested) (s : parse.Input) (idx : Usize) (out),
      inductive.Nested.replace_ctors_loop ns s idx = Result.ok out → GenFrame out.2.2 s := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih ns s idx out hl
    unwind hl using [nested_instantiate_params_outer_eq, nested_replace_outer_eq, nested_bind_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  exact hLoop ns s 0#usize (r0, ns', s') hr

private theorem nested_recursor_names_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {rn : Slice U32} {r0}
    (hr : inductive.Nested.recursor_names ns s is0 rn = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (v1 : alloc.vec.Vec U32) (v2 : alloc.vec.Vec (U32 × U32)) (out),
      inductive.Nested.recursor_names_loop is0 it ns s v1 v2 = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it s v1 v2 out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.Nested.recursor_names at hr
  unwind hr
  exact hLoop _ s _ _ (r0, s') hr

private theorem declare_inductives_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_inductives s is0 rec res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (names : alloc.vec.Vec U32)
      (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s : parse.Input) (out),
      inductive.declare_inductives_loop is0 it s rec res0 names = Result.ok out → GenFrame out.2 s := by
    intro names
    partial_induct inductive.declare_inductives_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare_inductives at hd
  unwind hd
  exact hLoop _ _ s (r0, s') hd

private theorem declare_checked_inductives_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {names : Slice U32} {rec : Bool} {res0 : U32} {ils : Slice U32} {r0}
    (hd : inductive.declare_checked_inductives s is0 cs0 names rec res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s : parse.Input) (out),
      inductive.declare_checked_inductives_loop is0 cs0 names it s rec res0 = Result.ok out →
      GenFrame (litOut out) s := by
    partial_induct inductive.declare_checked_inductives_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare_checked_inductives at hd
  obtain ⟨_, _, hd⟩ := bind_eq_ok hd
  obtain ⟨o, _, hd⟩ := bind_eq_ok hd
  dsimp only at hd
  split at hd
  · obtain ⟨_, _, hd⟩ := bind_eq_ok hd
    cases Result.ok_injective hd
    exact GenFrame.refl _
  · obtain ⟨_, _, hd⟩ := bind_eq_ok hd
    obtain ⟨_, _, hd⟩ := bind_eq_ok hd
    obtain ⟨out, hout, hd⟩ := bind_eq_ok hd
    have h0 := hLoop _ s out hout
    cases out with
    | inl _ => cases Result.ok_injective hd; exact h0
    | inr _ => cases Result.ok_injective hd; exact h0

private theorem declare_constructors_outer_eq {s s' : parse.Input} {cs0 : Slice inductive.Ctor}
    {np : Usize} {r0}
    (hd : inductive.declare_constructors s cs0 np = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter inductive.Ctor) (s : parse.Input) (out),
      inductive.declare_constructors_loop it s np = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.declare_constructors_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare_constructors at hd
  unwind hd
  exact hLoop _ s (r0, s') hd

private theorem inductive_declare_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hd : inductive.declare s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (out),
      inductive.declare_loop it s = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.declare_loop
    intro loop ih it s out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact (ih _ _ _ hl).trans (GenFrame.refl _)
  unfold inductive.declare at hd
  unwind hd
  exact hLoop _ s (r0, s') hd

private theorem check_restored_outer_eq {s s' : parse.Input} {d : env.Decl} {r0}
    (hc : inductive.check_restored s d = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.check_restored at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact GenFrame.refl _)

private theorem check_all_restored_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hc : inductive.check_all_restored s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (out),
      inductive.check_all_restored_loop it s = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.check_all_restored_loop
    intro loop ih it s out hl
    unwind hl using [check_restored_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.check_all_restored at hc
  unwind hc
  exact hLoop _ s (r0, s') hc

private theorem check_recursor_rules_outer_eq {s s' : parse.Input} {d : env.Decl} {r0}
    (hc : inductive.check_recursor_rules s d = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.check_recursor_rules at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact GenFrame.refl _)

private theorem check_computation_rules_outer_eq {s s' : parse.Input} {ds : Slice env.Decl} {r0}
    (hc : inductive.check_computation_rules s ds = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (out),
      inductive.check_computation_rules_loop it s = Result.ok out → GenFrame out.2 s := by
    partial_induct inductive.check_computation_rules_loop
    intro loop ih it s out hl
    unwind hl using [check_recursor_rules_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.check_computation_rules at hc
  unwind hc
  exact hLoop _ s (r0, s') hc

private theorem inductive_replace_outer_eq {s s' : parse.Input} {d : env.Decl}
    (hr : inductive.replace s d = Result.ok s') :
    GenFrame s' s := by
  unfold inductive.replace at hr
  unwind hr
  all_goals (cases Result.ok_injective hr; exact GenFrame.refl _)

private theorem install_rules_loop_outer_eq :
    ∀ (it : core.slice.iter.Iter env.Decl) (s s' : parse.Input),
      inductive.install_rules_loop it s = Result.ok s' → GenFrame s' s := by
  partial_induct inductive.install_rules_loop
  intro loop ih it s s' hl
  unwind hl using [inductive_replace_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; exact GenFrame.refl _)
    | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem install_rules_outer_eq {s s' : parse.Input} {ds : Slice env.Decl}
    (hi : inductive.install_rules s ds = Result.ok s') :
    GenFrame s' s := by
  unfold inductive.install_rules at hi
  obtain ⟨it, _, hi⟩ := bind_eq_ok hi
  obtain ⟨s1, hs1, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  exact install_rules_loop_outer_eq it s s1 hs1

private theorem generate_inner_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0}
    (hg : inductive.generate_inner s is0 cs0 rn = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.generate_inner at hg
  iterate 10 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨res0, _, _⟩, _, hg⟩ := bind_eq_ok hg
  iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
  simp only [] at hg
  cases res0 with
  | Err _ => cases Result.ok_injective hg; exact GenFrame.refl _
  | Ok val =>
    rcases val with ⟨_, _⟩
    obtain ⟨_, _, hg⟩ := bind_eq_ok hg
    obtain ⟨⟨r1, input1⟩, h1, hg⟩ := bind_eq_ok hg
    have hO1 : GenFrame input1 s := (declare_checked_inductives_outer_eq h1).trans (GenFrame.refl _)
    cases r1 with
    | Err _ => cases Result.ok_injective hg; exact hO1
    | Ok _ =>
      iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
      obtain ⟨⟨checked, _⟩, _, hg⟩ := bind_eq_ok hg
      iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
      obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
      cases checked with
      | Err _ => cases Result.ok_injective hg; exact hO1
      | Ok val1 =>
        rcases val1 with ⟨_, _⟩
        obtain ⟨⟨r2, input2⟩, h2, hg⟩ := bind_eq_ok hg
        have hO2 : GenFrame input2 s := ((declare_constructors_outer_eq h2).trans (GenFrame.refl _)).trans hO1
        cases r2 with
        | Err _ => cases Result.ok_injective hg; exact hO2
        | Ok _ =>
          iterate 3 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
          obtain ⟨⟨only_prop, _⟩, _, hg⟩ := bind_eq_ok hg
          obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
          obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
          cases only_prop with
          | Err _ => cases Result.ok_injective hg; exact hO2
          | Ok _ =>
            obtain ⟨⟨_, _, _, _⟩, _, hg⟩ := bind_eq_ok hg
            iterate 4 obtain ⟨_, _, hg⟩ := bind_eq_ok hg
            obtain ⟨⟨gen, _⟩, _, hg⟩ := bind_eq_ok hg
            obtain ⟨⟨_, _⟩, _, hg⟩ := bind_eq_ok hg
            cases gen with
            | Err _ => cases Result.ok_injective hg; exact hO2
            | Ok _ =>
              obtain ⟨r3, _, hg⟩ := bind_eq_ok hg
              cases r3 with
              | Err _ => cases Result.ok_injective hg; exact hO2
              | Ok _ =>
                obtain ⟨_, _, hg⟩ := bind_eq_ok hg
                obtain ⟨⟨r4, input3⟩, h4, hg⟩ := bind_eq_ok hg
                have hO3 : GenFrame input3 s := ((inductive_declare_outer_eq h4).trans (GenFrame.refl _)).trans hO2
                cases r4 with
                | Err _ => cases Result.ok_injective hg; exact hO3
                | Ok _ =>
                  obtain ⟨⟨r5, input4⟩, h5, hg⟩ := bind_eq_ok hg
                  have hO4 : GenFrame input4 s := (check_computation_rules_outer_eq h5).trans hO3
                  cases r5 with
                  | Err _ => cases Result.ok_injective hg; exact hO4
                  | Ok _ =>
                    obtain ⟨input5, h6, hg⟩ := bind_eq_ok hg
                    cases Result.ok_injective hg
                    exact (install_rules_outer_eq h6).trans hO4

private theorem nested_check_original_ctors_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {is0 : Slice inductive.Ind} {cs0 : Slice inductive.Ctor} {res0 : U32} {r0}
    (hc : inductive.Nested.check_original_ctors ns s is0 cs0 res0 = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.Nested.check_original_ctors at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact GenFrame.refl _)

private theorem nested_check_occurrences_outer_eq {ns : inductive.Nested} {s s' : parse.Input} {r0}
    (hc : inductive.Nested.check_occurrences ns s = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hLoop : ∀ (c : synthetic.Context) (s0 : Slice expr_ast.Node) (s1 : Slice scope_backend.Meta)
      (e : env.Environment) (c1 : synthetic.Context) (s2 : Slice expr_ast.Node)
      (s3 : Slice scope_backend.Meta) (e1 : env.Environment) (c2 : synthetic.Context)
      (i : parse.Input) (ck : check.Checker) (it : core.slice.iter.Iter (U32 × U32)) (out),
      inductive.Nested.check_occurrences_loop ns i ck it c s0 s1 e c1 s2 s3 e1 c2 = Result.ok out →
      GenFrame out.1 i := by
    intro c s0 s1 e c1 s2 s3 e1 c2
    partial_induct inductive.Nested.check_occurrences_loop
    intro loop ih i ck it out hl
    unwind hl
    all_goals first
      | (cases Result.ok_injective hl; exact GenFrame.refl _)
      | exact ih _ _ _ _ hl
  unfold inductive.Nested.check_occurrences at hc
  unwind hc
  all_goals (have h1 := hLoop _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›; cases Result.ok_injective hc; exact h1)

private theorem nested_check_container_levels_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {res0 : U32} {ils : Slice U32} {r0}
    (hc : inductive.Nested.check_container_levels ns s res0 ils = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hEq := (check_container_levels_ok hc).1
  rw [hEq]; exact GenFrame.refl _

private theorem nested_restore_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {e : U32} {rm : Slice (U32 × U32)} {r0}
    (hr : inductive.Nested.restore ns s e rm = Result.ok (r0, s')) :
    GenFrame s' s := by
  let Q1 : (core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
      Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ it n0 s0 out r1 s1, f it n0 s0 out = Result.ok (r1, s1) → GenFrame s1 s0
  let Q2 : (inductive.Nested → parse.Input → U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ n0 s0 e0 r1 s1, f n0 s0 e0 = Result.ok (r1, s1) → GenFrame s1 s0
  let Q3 : (inductive.Nested → parse.Input → Slice U32 →
      Result (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ n0 s0 es r1 s1, f n0 s0 es = Result.ok (r1, s1) → GenFrame s1 s0
  let Q4 : (inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments → U32 → U32 →
      expr_ast.universe_args.UniverseArgs → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 →
      core.slice.iter.Iter U32 →
      Result (core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input)) → Prop :=
    fun f => ∀ n0 s0 e0 f0 args n1 n2 us aux nf t0 t1 sl0 sl1 it r1 s1,
      f n0 s0 e0 f0 args n1 n2 us aux nf t0 t1 sl0 sl1 it = Result.ok (r1, s1) → GenFrame s1 s0
  have hRest : Q2 (fun n0 s0 e0 => inductive.Nested.restore n0 s0 e0 rm) :=
    inductive.Nested.restore.fixpoint_induct rm Q1 Q2 Q3 Q4
      (by unfold Q1; admissible_call_eq_ok) (by unfold Q2; admissible_call_eq_ok)
      (by unfold Q3; admissible_call_eq_ok) (by unfold Q4; admissible_call_eq_ok)
      (fun _ _ ih1 ih2 it n0 s0 out r1 s1 h0 => by
        dsimp only at h0
        unwind h0
        all_goals first
          | (cases Result.ok_injective h0; exact GenFrame.refl _)
          | (have hA := ih2 _ _ _ _ _ ‹_›; cases Result.ok_injective h0; exact hA)
          | (have hA := ih2 _ _ _ _ _ ‹_›; have hB := ih1 _ _ _ _ _ _ h0; exact hB.trans hA))
      (fun _ _ _ ih2 ih3 ih4 n0 s0 e0 r1 s1 h0 => by
        dsimp only at h0
        obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨_, _, h0⟩ := bind_eq_ok h0
        obtain ⟨s1', hs1', h0⟩ := bind_eq_ok h0
        cases s1' with
        | inr p =>
          cases Result.ok_injective h0
          unwind hs1' using [nested_bind_outer_eq]
          all_goals first
            | (simp at hs1'; done)
            | (exfalso; exact absurd (by assumption : (0#u32 != 0#u32) = true) (by decide))
            | (exfalso; have hf : fail Error.panic = Result.ok (Sum.inr ‹_›) := ‹_›; simp at hf)
            | (cases Result.ok_injective hs1'; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self]; done)
            | (have hA := ih3 _ _ _ _ _ ‹_›; cases Result.ok_injective hs1'; exact hA)
            | (have hA := ih4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›;
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1'));
               clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
        | inl p =>
          rcases p with ⟨n2, t⟩
          iterate 3 obtain ⟨_, _, h0⟩ := bind_eq_ok h0
          obtain ⟨n4, _, h0⟩ := bind_eq_ok h0
          cases n4 with
          | App a b | Lam a b | Pi a b =>
            obtain ⟨⟨r2, input1⟩, h1, h0⟩ := bind_eq_ok h0
            have hO1 : GenFrame input1 s0 := (ih2 _ _ _ _ _ h1).trans (GenFrame.refl _)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO1
            | Ok _ =>
              obtain ⟨⟨r3, input2⟩, h2, h0⟩ := bind_eq_ok h0
              have hO2 : GenFrame input2 s0 := (ih2 _ _ _ _ _ h2).trans hO1
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO2
              | Ok _ =>
                obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                cases Result.ok_injective h0; exact hO2
          | Let a b c =>
            obtain ⟨⟨r2, input1⟩, h1, h0⟩ := bind_eq_ok h0
            have hO1 : GenFrame input1 s0 := (ih2 _ _ _ _ _ h1).trans (GenFrame.refl _)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO1
            | Ok _ =>
              obtain ⟨⟨r3, input2⟩, h2, h0⟩ := bind_eq_ok h0
              have hO2 : GenFrame input2 s0 := (ih2 _ _ _ _ _ h2).trans hO1
              cases r3 with
              | Err _ => cases Result.ok_injective h0; exact hO2
              | Ok _ =>
                obtain ⟨⟨r4, input3⟩, h3, h0⟩ := bind_eq_ok h0
                have hO3 : GenFrame input3 s0 := (ih2 _ _ _ _ _ h3).trans hO2
                cases r4 with
                | Err _ => cases Result.ok_injective h0; exact hO3
                | Ok _ =>
                  obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
                  cases Result.ok_injective h0; exact hO3
          | Proj _ _ a =>
            obtain ⟨⟨r2, input1⟩, h1, h0⟩ := bind_eq_ok h0
            have hO1 : GenFrame input1 s0 := (ih2 _ _ _ _ _ h1).trans (GenFrame.refl _)
            cases r2 with
            | Err _ => cases Result.ok_injective h0; exact hO1
            | Ok _ =>
              obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
              cases Result.ok_injective h0; exact hO1
          | _ =>
            obtain ⟨⟨_, _⟩, _, h0⟩ := bind_eq_ok h0
            cases Result.ok_injective h0; exact GenFrame.refl _)
      (fun _ ih1 n0 s0 es r1 s1 h0 => by
        dsimp only at h0
        unwind h0
        exact ih1 _ _ _ _ _ _ h0)
      (fun _ _ _ ih2 ih3 ih4 n0 s0 e0 f0 args n1 n2 us aux nf t0 t1 sl0 sl1 it r1 s1 h0 => by
        dsimp only at h0
        unwind h0
        all_goals first
          | (cases Result.ok_injective h0; exact GenFrame.refl _)
          | (have h1 := ih3 _ _ _ _ _ ‹_›; cases Result.ok_injective h0; exact h1)
          | (have h1 := ih2 _ _ _ _ _ ‹_›
             first
               | (cases Result.ok_injective h0; exact h1)
               | (have h2 := ih4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0; exact (h2.trans (GenFrame.refl _)).trans h1)))
  exact hRest ns s e r0 s' hr

private theorem nested_restore_binders_outer_eq {n0 : inductive.Nested} {s0 s1 : parse.Input}
    {e0 : U32} {rm : Slice (U32 × U32)} {r1}
    (hb : inductive.Nested.restore_binders n0 s0 e0 rm = Result.ok (r1, s1)) :
    GenFrame s1 s0 := by
  have hBindLoop : ∀ (lam : Bool) (it : core.slice.iter.Iter U32) (s : parse.Input) (e : U32) (out),
      inductive.Nested.restore_binders_loop rm it n0 s e lam = Result.ok out → GenFrame out.2 s := by
    intro lam
    partial_induct inductive.Nested.restore_binders_loop
    intro loop ih it s e out hl
    unwind hl using [nested_restore_outer_eq, nested_bind_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.Nested.restore_binders at hb
  unwind hb
  all_goals exact hBindLoop _ _ s0 e0 (r1, s1) hb

private abbrev rrOut
    (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
      (core.result.Result env.Decl (error_ast.Error error.Diagnostic) × parse.Input)) : parse.Input :=
  match out with | .inl (_, s1, _) => s1 | .inr (_, s1) => s1

private theorem nested_restore_recursor_loop_outer_eq {rm : Slice (U32 × U32)}
    {it : alloc.vec.into_iter.IntoIter env.Rule} {n0 : inductive.Nested} {s0 : parse.Input}
    {rs : alloc.vec.Vec env.Rule}
    {out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
      (core.result.Result env.Decl (error_ast.Error error.Diagnostic) × parse.Input)}
    (hl : inductive.Nested.restore_recursor_loop rm it n0 s0 rs = Result.ok out) :
    GenFrame (rrOut out) s0 := by
  have hL : ∀ (it : alloc.vec.into_iter.IntoIter env.Rule)
      (s : parse.Input) (rs : alloc.vec.Vec env.Rule) (out),
      inductive.Nested.restore_recursor_loop rm it n0 s rs = Result.ok out →
      GenFrame (rrOut out) s := by
    partial_induct inductive.Nested.restore_recursor_loop
    intro loop ih it s rs out h0
    unwind h0 using [nested_restore_binders_outer_eq]
    all_goals first
      | (cases Result.ok_injective h0; clear_steps; simp_all only [rrOut, GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ h0; clear_steps; simp_all only [rrOut, GenFrame, InputOuterEq, DepFields, and_self])
  exact hL it s0 rs out hl

private theorem nested_restore_recursor_outer_eq {n0 : inductive.Nested} {s0 s1 : parse.Input}
    {d : env.Decl} {rm : Slice (U32 × U32)} {r1}
    (h1 : inductive.Nested.restore_recursor n0 s0 d rm = Result.ok (r1, s1)) :
    GenFrame s1 s0 := by
  unfold inductive.Nested.restore_recursor at h1
  unwind h1 using [nested_restore_binders_outer_eq, nested_restore_recursor_loop_outer_eq]
  all_goals first
    | (simp at h1; done)
    | (cases Result.ok_injective h1; clear_steps; simp_all only [rrOut, GenFrame, InputOuterEq, DepFields, and_self])

private theorem nested_restore_recursors_outer_eq {ns : inductive.Nested} {s s' : parse.Input}
    {gen : alloc.vec.Vec env.Decl} {rm : Slice (U32 × U32)} {r0}
    (hrr : inductive.Nested.restore_recursors ns s gen rm = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hRestAll : ∀ (it : alloc.vec.into_iter.IntoIter env.Decl)
      (s0 : parse.Input) (rs : alloc.vec.Vec env.Decl) (out),
      inductive.Nested.restore_recursors_loop rm it ns s0 rs = Result.ok out → GenFrame out.2 s0 := by
    partial_induct inductive.Nested.restore_recursors_loop
    intro loop ih it s0 rs out hl
    unwind hl using [nested_restore_recursor_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
      | (have h1 := ih _ _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.Nested.restore_recursors at hrr
  unwind hrr
  exact hRestAll _ s _ (r0, s') hrr

private theorem with_saved_decls_outer_eq {T T1 : Type}
    (inst : core.ops.function.FnOnce T1 parse.Input (core.result.Result T (error_ast.Error error.Diagnostic) × parse.Input))
    {s s' : parse.Input} {f : T1} {r0}
    (hcall : ∀ s0 s1 r1, inst.call_once f s0 = Result.ok (r1, s1) →
      s1.jobs = s0.jobs ∧ s1.pending = s0.pending ∧ s1.pending_batch = s0.pending_batch ∧
      s1.stores = s0.stores ∧ s1.views = s0.views ∧ s1.transaction = s0.transaction ∧
      s1.context = s0.context ∧ s1.generations = s0.generations ∧ s1.names = s0.names ∧ s1.levels = s0.levels ∧
      s1.exprs = s0.exprs ∧ s1.clique = s0.clique ∧ s1.defer_submit = s0.defer_submit ∧ DepFields s1 s0)
    (hs : parse.Input.with_saved_decls inst s f = Result.ok (r0, s')) :
    GenFrame s' s := by
  have hGuarded : ∀ (s0 s1 : parse.Input) (r1),
      parse.Input.guarded inst s0 f = Result.ok (r1, s1) → GenFrame s1 s0 := by
    intro s0 s1 r1 hg
    unfold parse.Input.guarded at hg
    simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hg
    obtain ⟨⟨_, s2⟩, hc, hg⟩ := bind_eq_ok hg
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hD⟩ := hcall _ _ _ hc
    exact ⟨⟨h1, h2, h3, h4, h5, h6, rfl, h7, h8, h9, h10, h11, h12, h13⟩, hD⟩
  unfold parse.Input.with_saved_decls at hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨r1, s1⟩, hg, hs⟩ := bind_eq_ok hs
  have hO := hGuarded _ s1 r1 hg
  cases r1 with
  | Ok _ =>
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
    exact hO
  | Err _ =>
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
    exact hO

private theorem generate_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0}
    (hg : inductive.generate s is0 cs0 rn = Result.ok (r0, s')) :
    GenFrame s' s := by
  unfold inductive.generate at hg
  obtain ⟨⟨r1, s1⟩, h1, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
  exact generate_inner_outer_eq h1

private theorem generate_nested_aux_outer_eq {s0 s1 : parse.Input} {ns : inductive.Nested}
    {is0 : Slice inductive.Ind} {cs0 : Slice inductive.Ctor}
    {rn : alloc.vec.Vec U32} {rm : alloc.vec.Vec (U32 × U32)} {r0}
    (hw : parse.Input.with_saved_decls
      inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic
      s0 (ns, is0, cs0, rn, rm) = Result.ok (r0, s1)) :
    GenFrame s1 s0 := by
  refine with_saved_decls_outer_eq _ (fun a b r1 hc => ?_) hw
  change inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once
      (ns, is0, cs0, rn, rm) a = Result.ok (r1, b) at hc
  unfold inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once
    inductive.generate_auxiliary at hc
  unwind hc using [generate_outer_eq, nested_check_container_levels_outer_eq, nested_restore_recursors_outer_eq]
  all_goals (cases Result.ok_injective hc; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

theorem generate_nested_outer_eq {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {recs : inductive.BlockRecords}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (h : inductive.generate_nested inp inds ctors recnames recs = Result.ok (r, inp')) :
    GenFrame inp' inp := by
  unfold inductive.generate_nested at h
  unwind h using [nested_new_outer_eq, nested_replace_ctors_outer_eq, generate_outer_eq, generate_inner_outer_eq,
    nested_recursor_names_outer_eq, generate_nested_aux_outer_eq,
    declare_inductives_outer_eq, nested_check_original_ctors_outer_eq, nested_check_occurrences_outer_eq,
    declare_constructors_outer_eq, inductive_declare_outer_eq, check_all_restored_outer_eq,
    check_computation_rules_outer_eq, install_rules_outer_eq]
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

theorem reserved_recursor_names_outer_eq {s s' : parse.Input} {ns : Slice U32}
    {rn : alloc.vec.Vec U32}
    (hr : inductive.reserved_recursor_names s ns = Result.ok (rn, s')) :
    InputOuterEq s' s := by
  unfold inductive.reserved_recursor_names at hr
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok hr
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hEq := (reserved_recursor_names_loop_ok _ s _ (rn, s') h1).2.1
  dsimp only at hEq; rw [hEq]; exact InputOuterEq.refl _

theorem install_inductive_metadata_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec refl : Bool} {nst : Usize} {res0 : U32} {ils : Slice U32}
    (hm : inductive.install_inductive_metadata s is0 rec refl nst res0 ils = Result.ok s') :
    InputOuterEq s' s := by
  have hLoop : ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s s' : parse.Input),
      inductive.install_inductive_metadata_loop it s rec refl nst res0 = Result.ok s' →
      InputOuterEq s' s := by
    partial_induct inductive.install_inductive_metadata_loop
    intro loop ih it s s' hl
    unwind hl using [inductive_replace_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; exact InputOuterEq.refl _)
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.install_inductive_metadata at hm
  unwind hm
  exact hLoop _ s s' hm

/-- Unconditional outer framing of `inductive.add_typed`: leaves `jobs`, `pending`, `pending_batch`,
`stores`, `views`, `transaction`, `transaction_failed`, and `context` unchanged. -/
theorem inductive_add_typed_outer_eq {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    (h : inductive.add_typed inp block = Result.ok (.Ok (), inp')) :
    InputOuterEq inp' inp := by
  have hChkBlock : ∀ {s s' : parse.Input} {is0 : alloc.vec.Vec inductive.Ind}
      {cs0 : alloc.vec.Vec inductive.Ctor} {hd : inductive.BlockHeader},
      inductive.check_block s is0 cs0 hd .Generated = Result.ok (.Ok (), s') →
      InputOuterEq s' s := by
    intro s s' is0 cs0 hd hc
    unfold inductive.check_block at hc
    obtain ⟨r0, _, hc⟩ := bind_eq_ok hc
    cases r0 with
    | Err _ => cases Result.ok_injective hc
    | Ok _ =>
      obtain ⟨⟨r1, input1⟩, hlit, hc⟩ := bind_eq_ok hc
      have hO1 : InputOuterEq input1 s := check_block_literals_outer_eq hlit
      cases r1 with
      | Err _ => cases Result.ok_injective hc
      | Ok _ =>
        obtain ⟨s4, hs4, hc⟩ := bind_eq_ok hc
        cases s4 with
        | inr p =>
          cases Result.ok_injective hc
          obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
          obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
          cases r2 with
          | Ok _ => cases Result.ok_injective hs4
          | Err _ => cases Result.ok_injective hs4
        | inl tup =>
          rcases tup with ⟨input2, recs1, used⟩
          obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
          obtain ⟨r2, _, hs4⟩ := bind_eq_ok hs4
          cases r2 with
          | Err _ => cases Result.ok_injective hs4
          | Ok _ =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs4))
            obtain ⟨_, _, hc⟩ := bind_eq_ok hc
            obtain ⟨r3, _, hc⟩ := bind_eq_ok hc
            cases r3 with
            | Err _ => cases Result.ok_injective hc
            | Ok _ =>
              obtain ⟨r4, _, hc⟩ := bind_eq_ok hc
              cases r4 with
              | Err _ => cases Result.ok_injective hc
              | Ok _ =>
                obtain ⟨r5, _, hc⟩ := bind_eq_ok hc
                cases r5 with
                | Err _ => cases Result.ok_injective hc
                | Ok _ =>
                  obtain ⟨⟨_, input3⟩, hrn, hc⟩ := bind_eq_ok hc
                  have hO2 : InputOuterEq input3 s := (reserved_recursor_names_outer_eq hrn).trans hO1
                  obtain ⟨r6, _, hc⟩ := bind_eq_ok hc
                  cases r6 with
                  | Err _ => cases Result.ok_injective hc
                  | Ok _ =>
                    obtain ⟨⟨r7, input4⟩, hgn, hc⟩ := bind_eq_ok hc
                    have hO3 : InputOuterEq input4 s := (generate_nested_outer_eq hgn).1.trans hO2
                    cases r7 with
                    | Err _ => cases Result.ok_injective hc
                    | Ok val =>
                      rcases val with ⟨_, _, _, _, _, _⟩
                      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
                      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
                      obtain ⟨input5, him, hc⟩ := bind_eq_ok hc
                      have hO4 : InputOuterEq input5 s := (install_inductive_metadata_outer_eq him).trans hO3
                      obtain ⟨⟨_, input6⟩, hva, hc⟩ := bind_eq_ok hc
                      have hO5 : InputOuterEq input6 s := (validate_all_outer_eq hva).trans hO4
                      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
                      exact hO5
  obtain ⟨inds, ctors0, ctorsO, header, input1, _, _, hbh, _, hcb⟩ := add_typed_ok h
  obtain ⟨_, _, _, _, _, _, hinp1⟩ := block_header_ok hbh
  have hO1 : InputOuterEq inp' input1 := hChkBlock hcb
  rw [hinp1] at hO1
  exact hO1

/-- `parse.Input.finish_package` on `.Ok ()` frames every state field except `count` and `checks`,
and resets `checks` to a fresh `nbe.Store.default` satisfying `StoreInv` for every world `W'`
and every environment `ev'`. -/
theorem finish_package_ok {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) :
    r = .Ok () ∧
    inp'.t = inp.t ∧
    inp'.env = inp.env ∧
    inp'.jobs = inp.jobs ∧
    inp'.pending = inp.pending ∧
    inp'.pending_batch = inp.pending_batch ∧
    inp'.stores = inp.stores ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun W' ev' => (store_default_inv hs).1⟩

private theorem declare_closure1_loop_inl_err (v : alloc.vec.Vec U32) (inp : parse.Input) :
    ∀ (i : Usize) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v inp i = Result.ok (Sum.inl r) →
      ∃ e, r = .Err e := by
  partial_induct
    declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
  intro loop ih i r h
  beta_reduce at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok u =>
      cases u
      obtain ⟨i4, _, h⟩ := bind_eq_ok h
      exact ih i4 r h
    | Err e =>
      have hinj := Result.ok_injective h
      cases Sum.inl.inj hinj
      exact ⟨e, rfl⟩
  · cases Result.ok_injective h

private def safetyIsUnsafe : declaration.Safety → Bool
  | .Unsafe => true
  | _ => false

private def safetyIsPartial : declaration.Safety → Bool
  | .Partial => true
  | _ => false

private abbrev DeclareArm (inp inp' : parse.Input) (d : declaration.Declaration) : Prop :=
  match d with
  | .Axiom sig uns =>
    ∃ decl, declaration.Signature.into_decl sig inp .Axiom uns false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl none false false = Result.ok (.Ok (), inp')
  | .Definition sig val hints safety =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp (.Definition val hints)
        (safetyIsUnsafe safety) (safetyIsPartial safety) = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
  | .Theorem sig val =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp .Opaque false false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) true true = Result.ok (.Ok (), inp')
  | .Opaque sig val uns =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp .Opaque uns false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
  | .Inductive block =>
    ∃ inp1, inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
  | .Quotient sig kind =>
    ∃ kindStr s decl inp1,
      declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok s ∧
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
      quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
  | .MutualDefinitions defs safety =>
    declaration.Input.mutual_definition_block inp defs safety = Result.ok (.Ok (), inp')

/-- Internal dispatcher parameterized by `hInnerFrame` so arms that never invoke `submit`/`finish`
(`Quotient`, `Inductive`, identical redeclaration) do not even require `hMapErr1`. -/
private theorem declare_ok_dispatch_with {inp inp' : parse.Input} {d : declaration.Declaration}
    (hInnerFrame : ∀ inp1, declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') ∧
    ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ inp' = inp) ∨
     (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
      DeclareArm inp inp' d)) := by
  have hOuter : inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') := by
    unfold declaration.Input.declare at h
    obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_ready at hrdy
    split at hrdy
    · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
      cases Result.ok_injective hrdy
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      cases hinj.1
    · rename_i htf
      have htfFalse : inp.transaction_failed = false := by
        cases h0 : inp.transaction_failed with
        | false => rfl
        | true => exact (htf h0).elim
      cases Result.ok_injective hrdy
      obtain ⟨⟨names, types⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨it, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨b, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨bRoot, _, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      cases s1 with
      | inr p =>
        have hp := (Prod.mk.inj (Result.ok_injective h)).1
        have hErr : ∃ e, p.1 = .Err e := by
          cases bRoot with
          | false =>
            rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs1
            cases Result.ok_injective hs1
          | true =>
            rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs1
            obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
            cases r0 with
            | Ok _ => cases Result.ok_injective hs1
            | Err e => cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨e, rfl⟩
        obtain ⟨_, he⟩ := hErr; rw [he] at hp; cases hp
      | inl _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, c⟩, hand, h⟩ := bind_eq_ok h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases hres : res with
      | Err e =>
        unfold core.result.Result.is_ok at hb1
        rw [hres] at hb1
        cases Result.ok_injective hb1
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        unfold parse.transaction.Input.transaction_result at h
        obtain ⟨be, hbe, h⟩ := bind_eq_ok h
        unfold core.result.Result.is_err at hbe
        rw [hres] at hbe
        cases Result.ok_injective hbe
        simp only [↓reduceIte] at h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        rw [hres] at hinj
        cases hinj.1
      | Ok u =>
        cases u
        unfold core.result.Result.is_ok at hb1
        rw [hres] at hb1
        cases Result.ok_injective hb1
        simp only [↓reduceIte] at h
        rcases c with ⟨cb, cnames, cself1, cd⟩
        have hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), cself1) := by
          unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
          cases hr1c : r1 with
          | Err e =>
            simp only [hr1c, bind_ok] at hand
            simp at hand
            have h1 : core.result.Result.Err e = res := congrArg Prod.fst hand
            rw [← h1] at hres
            cases hres
          | Ok u1 =>
            cases u1
            simp only [hr1c] at hand
            obtain ⟨⟨r2, b2, back⟩, hcall, hand⟩ := bind_eq_ok hand
            obtain ⟨⟨r1', c1⟩, hco, hcall⟩ := bind_eq_ok hcall
            rcases c1 with ⟨_, _, i1, _⟩
            have hinjC := Result.ok_injective hcall
            simp only [Prod.mk.injEq] at hinjC
            obtain ⟨rfl, rfl, rfl⟩ := hinjC
            simp at hand
            have hEqR : r1' = res ∧ i1 = cself1 :=
              ⟨congrArg Prod.fst hand, congrArg (fun x => x.2.2.2.1) hand⟩
            unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hco
            cases b with
            | false =>
              simp only [Bool.false_eq_true, not_false_eq_true, decide_true] at hco
              obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
              rw [hinj.1, hi2Eq] at hdi3
              rw [hEqR.1, hres, hEqR.2] at hdi3
              exact hdi3
            | true =>
              simp only [not_true_eq_false, decide_false] at hco
              obtain ⟨sloop, hsloop, hco⟩ := bind_eq_ok hco
              cases sloop with
              | inl rl =>
                obtain ⟨e, rfl⟩ := declare_closure1_loop_inl_err names inp 0#usize rl hsloop
                have hinj := Prod.mk.inj (Result.ok_injective hco)
                rw [← hEqR.1, ← hinj.1] at hres
                cases hres
              | inr _ =>
                obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
                have hinj := Prod.mk.inj (Result.ok_injective hco)
                have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
                rw [hinj.1, hi2Eq] at hdi3
                rw [hEqR.1, hres, hEqR.2] at hdi3
                exact hdi3
        have hNoMod1 : cself1.views.current = none := (hInnerFrame cself1 hdi).1
        have hSelfEq : cself1 = inp' := by
          split at h
          · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
            unfold parse.views.Input.in_module at hb2
            rw [hNoMod1] at hb2
            simp only [core.option.Option.is_some] at hb2
            have hb2False : b2 = false := (Result.ok_injective hb2).symm
            subst hb2False
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unfold parse.transaction.Input.transaction_result at h
            obtain ⟨be, hbe, h⟩ := bind_eq_ok h
            unfold core.result.Result.is_err at hbe
            rw [hres] at hbe
            cases Result.ok_injective hbe
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact (Prod.mk.inj (Result.ok_injective h)).2
          · unfold parse.transaction.Input.transaction_result at h
            obtain ⟨be, hbe, h⟩ := bind_eq_ok h
            unfold core.result.Result.is_err at hbe
            rw [hres] at hbe
            cases Result.ok_injective hbe
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact (Prod.mk.inj (Result.ok_injective h)).2
        subst hSelfEq
        exact ⟨htfFalse, hdi⟩
  obtain ⟨htfFalse, hdi⟩ := hOuter
  have htfOut : inp'.transaction_failed = false := (hInnerFrame inp' hdi).2.trans htfFalse
  refine ⟨htfFalse, htfOut, hdi, ?_⟩
  unfold declaration.Input.declare_inner at hdi
  obtain ⟨rid, hrid, hdi⟩ := bind_eq_ok hdi
  cases rid with
  | Err e =>
    have hinj := Result.ok_injective hdi
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at hdi
      have hinj := Result.ok_injective hdi
      simp only [Prod.mk.injEq] at hinj
      exact Or.inl ⟨hrid, hinj.2.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdi
      right
      refine ⟨hrid, ?_⟩
      cases d with
      | Axiom sig uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl => exact ⟨decl, hr1, hdi⟩
      | Definition sig val hints safety =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          cases safety <;>
          · simp only [bind_ok] at hdi
            obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
            cases r2 with
            | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
            | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Theorem sig val =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Opaque sig val uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Inductive block =>
        obtain ⟨⟨res1, inp1⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, _⟩ := finish_package_ok hfp
        exact ⟨inp1, hadd, hfp⟩
      | Quotient sig kind =>
        obtain ⟨kindStr, hks, hdi⟩ := bind_eq_ok hdi
        obtain ⟨s, hs, hdi⟩ := bind_eq_ok hdi
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl =>
          obtain ⟨⟨res1, inp1⟩, hqd, hfp⟩ := bind_eq_ok hdi
          obtain ⟨rfl, _⟩ := finish_package_ok hfp
          exact ⟨kindStr, s, decl, inp1, hks, hs, hr1, hqd, hfp⟩
      | MutualDefinitions defs safety => exact hdi

/-- Proved `declare_inner` framing across ALL 7 arms (`Axiom`, `Definition`, `Theorem`, `Opaque`,
`Inductive`, `Quotient`, `MutualDefinitions`) and identical redeclaration: preserves `views`,
`transaction`, and `transaction_failed` with ZERO external `hNoMod'` assumption. -/
theorem declare_inner_views_frame
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp1 : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1)) :
    inp1.views = inp.views ∧ inp1.transaction = inp.transaction ∧
    inp1.transaction_failed = inp.transaction_failed := by
  unfold declaration.Input.declare_inner at h
  obtain ⟨rid, _, h⟩ := bind_eq_ok h
  cases rid with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases d with
      | Axiom sig uns =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ => exact input_install_views_frame hMapErr1 h
      | Definition sig val hints safety =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u =>
          cases u
          cases safety <;>
          · simp only [bind_ok] at h
            obtain ⟨r2, _, h⟩ := bind_eq_ok h
            cases r2 with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
            | Ok _ => exact input_install_views_frame hMapErr1 h
      | Theorem sig val =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u =>
          cases u
          obtain ⟨r2, _, h⟩ := bind_eq_ok h
          cases r2 with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok _ => exact input_install_views_frame hMapErr1 h
      | Opaque sig val uns =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok u =>
          cases u
          obtain ⟨r2, _, h⟩ := bind_eq_ok h
          cases r2 with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok _ => exact input_install_views_frame hMapErr1 h
      | Inductive block =>
        obtain ⟨⟨res1, inp0⟩, hadd, hfp⟩ := bind_eq_ok h
        obtain ⟨rfl, _, _, _, _, _, _, hvw, htr, htf, _, _, _⟩ := finish_package_ok hfp
        have hO := inductive_add_typed_outer_eq hadd
        exact ⟨hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htf.trans hO.2.2.2.2.2.2.1⟩
      | Quotient sig kind =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨⟨res1, inp0⟩, hqd, hfp⟩ := bind_eq_ok h
          obtain ⟨rfl, _, _, _, _, _, _, hvw, htr, htf, _, _, _⟩ := finish_package_ok hfp
          have hO := (quotient_declare_outer_tables hqd).1
          exact ⟨hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htf.trans hO.2.2.2.2.2.2.1⟩
      | MutualDefinitions defs safety =>
        have hO := mutual_definition_block_outer_eq h
        exact ⟨hO.2.2.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2.1⟩

/-- **Exact Rust-faithful case analysis of `declaration.Input.declare` (`R1` fixed — ZERO `hNoMod'`):**
takes ONLY `(hNoMod : inp.views.current = none)` (plus `hMapErr1` for the auto-submit path in
`install`) and proves `inp'.views.current = none`, `transaction_failed = false`, `declare_inner`,
and the exact Rust declaration arm. -/
theorem declare_ok_dispatch
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : declaration.Declaration}
    (hNoMod : inp.views.current = none)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.views = inp.views ∧
    declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') ∧
    ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ inp' = inp) ∨
     (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
      DeclareArm inp inp' d)) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    obtain ⟨hvw, _, htf⟩ := declare_inner_views_frame hMapErr1 hdi
    exact ⟨by rw [hvw]; exact hNoMod, htf⟩
  obtain ⟨htf0, htf', hdi, hcases⟩ := declare_ok_dispatch_with hIF h
  exact ⟨htf0, htf', (declare_inner_views_frame hMapErr1 hdi).1, hdi, hcases⟩

/-- `quotient::declare` of a quotient row followed by `finish_package` (`quotient.rs:17-63`,
`parse.rs:1146-1151`), shared by the typed `declare` and the NDJSON `quot` record. -/
theorem quotient_package_entry_sound {inp inp1 inp' : parse.Input} {decl : env.Decl} {s : String} {kindStr : Str}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hroot : inp.root = false) (htf : inp.transaction_failed = false)
    (hdk : decl.kind = .Quot s) (hStrEq : StdModel.strOfString s = Result.ok kindStr)
    (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kindStr = toStr "type" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot")) ∨
       (kindStr = toStr "ctor" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.mk")) ∨
       (kindStr = toStr "lift" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.lift")) ∨
       (kindStr = toStr "ind" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.ind"))) ∧
      decl.params.val.length = (if kindStr = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = decl.params.val[0]?.map level_ast.Univ.Param ∧
      (kindStr = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = decl.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw kindStr quot mk eq u v) ∧
      (kindStr ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kindStr = toStr "lift" ∨ kindStr = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      decl.unsafe_ = false ∧ decl.«partial» = false ∧
      rows decl.name = none ∧
      NameTablesOK inp'.env ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
      EnvOK inp.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
      inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
      DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
      EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
      nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
      ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
      NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
      ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
      inp'.t = inp1.t ∧ inp'.env = inp1.env ∧
      inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = false ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') ∧
      ∀ (g : GenContextC) (G : Ghost),
        let W := engineWorld ck6.en
        StoreInv W G inp.checks e3 →
        GenKnownMatch W g →
        (∀ (n : U32), W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
          EnvOK inp'.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node decl.ty) L →
          L.ps = decl.params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty' ∧
            ExprProjTeleOK L.E L.B L.nodes decl.ty ty' ∧
            (L.E[.nil] ⊢ ty' : .sort lv) ∧
            ∀ (ty₂ : Expr L.ζ L.ps.length 0),
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty₂ →
              (L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) := by
  obtain ⟨_, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, htf1, hctx, hgenEq, hstOut⟩ := finish_package_ok hfp
  obtain ⟨hO, -, hnt1Of⟩ := quotient_declare_outer_tables hqd
  have hnt' : NameTablesOK inp'.env := by rw [hevEq]; exact hnt1Of hnt
  have hStrOk : ∃ x, StdModel.strOfString s = Result.ok x := ⟨kindStr, hStrEq⟩
  have hELive : EnvOK inp.t inp.env synthetic.Context.LIVE rows := envOK_live_of_nameTablesOK hE hnt
  obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
    hQ, hMk, hEq, hName, hPLen, hU, hV, hTy, hDq, hDm, hEqInd,
    huns, hpart, hE1, hnone, hN3, hNM3, hDK3, hNG3, hNK3, hE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
    hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL, hPost⟩ :=
    quotient_declare_metalean_sound hok hlw hinst hELive hdk hStrOk hroot hqd
  have hCtxEq : inp'.context = inp.context := hctx.trans hO.2.2.2.2.2.2.2.1
  have hExtNames : ArenaExtends inp.env.names inp'.env.names := by
    rw [hevEq, hN3]; exact (hNK3 hE.namesWF).2
  have hDeadRes : ∀ (t0 : term.Terms) (hEL : EnvOK t0 inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl))),
      EnvOK t0 inp'.env inp'.context (Function.update rows decl.name (some decl)) := fun t0 hEL =>
    envOK_change_ctx hEL (fun text n hrt hres => by
      rw [hCtxEq] at hres
      have hres0 : synthetic.resolve inp.env inp.context text = Result.ok (some n) := by
        unfold synthetic.resolve at hres ⊢
        simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hres ⊢
        exact hres
      exact hExtNames n.val text (hE.reservedNamed text n hrt hres0))
  refine ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
    hQ, hMk, hEq, hName, hPLen, hU, hV, hTy, hDq, hDm, hEqInd,
    huns, hpart, hnone, hnt', by rw [hevEq]; exact hE1, hDeadRes inp.t (by rw [hevEq]; exact hE1),
    by rw [hevEq]; exact hN3, by rw [hevEq]; exact hNM3,
    hDK3, hNG3, hNK3, hE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
    hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL, htEq, hevEq,
    hjb.trans hO.1, hpd.trans hO.2.1, hpb.trans hO.2.2.1, hst.trans hO.2.2.2.1,
    hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htf1.trans (hO.2.2.2.2.2.2.1.trans htf), hCtxEq,
    hgenEq.trans hO.2.2.2.2.2.2.2.2.1, hstOut, ?_⟩
  intro g G W hstW hgkmW hauthW
  obtain ⟨⟨hE1', hok1', hlw1', hinst1', hxN', hxL', hxLc'⟩, hMeta⟩ :=
    hPost g G hstW hgkmW hauthW
  have hE' : EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) := by
    rw [htEq, hevEq]; exact hE1'
  exact ⟨⟨hE', hDeadRes inp'.t hE', by rw [htEq]; exact hok1', by rw [htEq]; exact hlw1',
    by rw [htEq]; exact hinst1', by rw [htEq]; exact hxN', by rw [htEq]; exact hxL',
    by rw [htEq]; exact hxLc'⟩, hMeta⟩

/-- **Entry-Point Quotient Declaration Metalean Soundness (`R1` + `B2` fixed):**
eliminates `hNoMod'`, `hStrOk`, and `hDeclKind` completely, composes `declare_ok_dispatch_with` +
`quotient_declare_metalean_sound` + `finish_package_ok`, exports `decl.params.val.Nodup`,
`NameTablesOK inp'.env`, `EnvOK` at both `LIVE` and `inp'.context`, ALL chaining fields (`jobs`,
`pending`, `pending_batch`, `stores`, `views`, `transaction`, `transaction_failed = false`,
`context`, `StoreInv` on `checks`), and `quotient_declare_metalean_sound`'s closed Metalean typing
derivation (directly feeding `quot_decl_step_type_sound` / `quot_decl_step_member_sound`). -/
theorem quotient_declare_entry_sound {inp inp' : parse.Input}
    {sig : declaration.Signature} {kind : declaration.QuotientKind}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hNoMod : inp.views.current = none)
    (hroot : inp.root = false)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig kind) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Quotient sig kind) = Result.ok (.Ok (), inp')) :
    ∃ (kindStr : Str) (s : String) (decl : env.Decl) (inp1 : parse.Input)
      (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
      StdModel.strOfString s = Result.ok kindStr ∧
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
      decl.kind = .Quot s ∧ decl.params.val.Nodup ∧
      quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kindStr = toStr "type" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot")) ∨
       (kindStr = toStr "ctor" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.mk")) ∨
       (kindStr = toStr "lift" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.lift")) ∨
       (kindStr = toStr "ind" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.ind"))) ∧
      decl.params.val.length = (if kindStr = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = decl.params.val[0]?.map level_ast.Univ.Param ∧
      (kindStr = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = decl.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw kindStr quot mk eq u v) ∧
      (kindStr ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kindStr = toStr "lift" ∨ kindStr = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      decl.unsafe_ = false ∧ decl.«partial» = false ∧
      rows decl.name = none ∧
      NameTablesOK inp'.env ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
      EnvOK inp.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
      inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
      DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
      EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
      nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
      ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
      NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
      ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
      inp'.t = inp1.t ∧ inp'.env = inp1.env ∧
      inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = false ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') ∧
      ∀ (g : GenContextC) (G : Ghost),
        let W := engineWorld ck6.en
        StoreInv W G inp.checks e3 →
        GenKnownMatch W g →
        (∀ (n : U32), W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
          EnvOK inp'.t inp'.env inp'.context (Function.update rows decl.name (some decl)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node decl.ty) L →
          L.ps = decl.params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty' ∧
            ExprProjTeleOK L.E L.B L.nodes decl.ty ty' ∧
            (L.E[.nil] ⊢ ty' : .sort lv) ∧
            ∀ (ty₂ : Expr L.ζ L.ps.length 0),
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) decl.ty ty₂ →
              (L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp (.Quotient sig kind) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    unfold declaration.Input.declare_inner at hdi
    obtain ⟨rid, _, hdi⟩ := bind_eq_ok hdi
    cases rid with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
    | Ok same =>
      cases same with
      | true =>
        simp only [↓reduceIte] at hdi
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdi)
        exact ⟨hNoMod, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdi
        obtain ⟨_, _, hdi⟩ := bind_eq_ok hdi
        obtain ⟨_, _, hdi⟩ := bind_eq_ok hdi
        obtain ⟨r1, _, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok _ =>
          obtain ⟨⟨_, inp0⟩, hqd, hfp⟩ := bind_eq_ok hdi
          obtain ⟨rfl, _, _, _, _, _, _, hvw, _, htf, _, _, _⟩ := finish_package_ok hfp
          have hO := (quotient_declare_outer_tables hqd).1
          exact ⟨by rw [hvw, hO.2.2.2.2.1]; exact hNoMod, htf.trans hO.2.2.2.2.2.2.1⟩
  obtain ⟨_, htfOut, _, hCases⟩ := declare_ok_dispatch_with hIF h
  rcases hCases with ⟨hid, _⟩ | ⟨_, kindStr, s, decl, inp1, hks, hs, hsig, hqd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨_, _, _, hdk, _, _, _, _, hnd, _⟩ := signature_into_decl_ok hsig
    have hStrEq : StdModel.strOfString s = Result.ok kindStr := by
      unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
        alloc.string.String.Insts.CoreConvertFromShared0Str.from at hs
      exact strOfString_stringOfStr hs
    have htf0 : inp.transaction_failed = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, htf1, _⟩ := finish_package_ok hfp
      rw [← (quotient_declare_outer_tables hqd).1.2.2.2.2.2.2.1, ← htf1]; exact htfOut
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6, hrest⟩ :=
      quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf0 hdk hStrEq hqd hfp
    exact ⟨kindStr, s, decl, inp1, quot, mk, eq, u, v, eA, eB, e3, ck6, hks, hStrEq, hsig, hdk, hnd, hqd, hfp, hrest⟩

/-- **Entry-Point Inductive Declaration Metalean Soundness (`R1` + `B2` fixed):**
eliminates `hNoMod'` completely and genuinely composes `declare_ok_dispatch_with` +
`inductive_add_typed_metalean_sound` + `inductive_add_typed_outer_eq` + `finish_package_ok`,
exporting ALL chaining fields (`jobs`, `pending`, `pending_batch`, `stores`, `views`, `transaction`,
`transaction_failed = false`, `context`, `StoreInv` on `inp'.checks`) together with the full
`inductive_add_typed_metalean_sound` theorem over `inp1` (`inp'.t = inp1.t ∧ inp'.env = inp1.env`). -/
theorem inductive_declare_entry_sound
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    {kn knOut : nbe.Known}
    (hokI : StoreOK inp.t.u.levels inp.t.scope)
    (hlwI : LevelArenaWF inp.t.u.levels)
    (hinstI : InstOK inp.t)
    (hntI : NameTablesOK inp.env)
    (hEI : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok kn)
    (hstI : StoreInvAt inp.t inp.env kn inp.checks)
    (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
    (hNoMod : inp.views.current = none)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp'))
    (hKOut : nbe.Known.new inp'.env synthetic.Context.LIVE = Result.ok knOut)
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell inp.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell inp.t.u.levels) :
    ∃ inp1 : parse.Input,
      inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      inp'.t = inp1.t ∧
      inp'.env = inp1.env ∧
      inp'.jobs = inp.jobs ∧
      inp'.pending = inp.pending ∧
      inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = false ∧
      inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') ∧
      (∀ (rowsFinal : U32 → Option env.Decl),
        ArenaExtends inp.env.names inp'.env.names →
        EnvOK inp'.t inp'.env synthetic.Context.LIVE rowsFinal →
        EnvOK inp'.t inp'.env inp'.context rowsFinal) ∧
      (nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut ∧
       ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
         (header : inductive.BlockHeader) (input1 input3 : parse.Input)
         (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (i0 : inductive.Ind),
         inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), inp1) ∧
         (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock inp block.params tyb ind) ∧
         (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
           CtorFromBlock inp block.params tyb.signature.name cb c) ∧
         header.names.val = inds.val.map (·.d.name) ∧
         header.np.val < 2 ^ 32 ∧
         input1 = { inp with t := input1.t } ∧
         ArenaExtends inp.t.scope.nodes input1.t.scope.nodes ∧
         ArenaExtends inp.t.u.levels input1.t.u.levels ∧
         inds.val[0]? = some i0 ∧
         (∀ i ∈ inds.val, TermClosed input1.t i.d.ty) ∧
         (∀ c ∈ ctors.val, TermClosed input1.t c.d.ty) ∧
         (blockNames inds.val ctors.val ([])).Nodup ∧
         (∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input1.env n = Result.ok false) ∧
         (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
           i.all.val = header.names.val) ∧
         (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np) ∧
         recnames.val.length = header.names.val.length ∧
         (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧
           rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
         input3.t = input1.t ∧ input3.checks = input1.checks ∧
         ArenaExtends input1.env.names input3.env.names ∧
         EnvOK input1.t input3.env synthetic.Context.LIVE rows ∧
         nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
         (∃ input1' : parse.Input, input1'.t = input1.t ∧ input1'.env = input1.env ∧ input1'.checks = input1.checks ∧
           inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
         (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
           inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
             Result.ok (.Ok nst, inp1') ∧
           inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) ∧
         (nst1.mapping.val = [] →
           ∃ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
             (recursive reflexive : Bool) (nested : Usize) (res : U32) (ils : alloc.vec.Vec U32),
           nested = 0#usize ∧
           inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
             (alloc.vec.Vec.deref recnames) .Generated =
             Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
           (∃ (nst : inductive.Nested) (inp1' : parse.Input),
             inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
               Result.ok (.Ok nst, inp1') ∧
             inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) ∧
           inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
             (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
           inp2.env = input3.env ∧
           ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧
           ArenaExtends inp.t.u.levels inp2.t.u.levels ∧
           ArenaExtends inp.env.names inp2.env.names ∧
           StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
           EnvOK inp2.t inp2.env synthetic.Context.LIVE rows ∧
           nbe.Known.new inp2.env synthetic.Context.LIVE = Result.ok kn ∧
           StoreInvAt inp2.t inp2.env kn inp2.checks ∧
           NameTablesOK inp2.env ∧
           (∀ rn ∈ recnames.val, rn.val < arenaLen inp2.env.names ∧
             ∀ text, arenaCell inp2.env.names rn.val = some text → text ∉ reservedTexts) ∧
           (∃ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
               (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
               (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
               (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
               (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms),
               Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧
               WorldExtends (staticWorld inp2.t inp2.env synthetic.Context.LIVE kn) (engineWorld ck1.en) ∧
               EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
               (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
               Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
               LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
               List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
               (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
                 i0.params.val ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
               (∀ S, NamesFresh (engineWorld ck1.en) S →
                 (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
                 ∀ (s : Fin inds.val.length),
                 ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
                   FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
                     (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
                   (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                     ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
                   ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
                     (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
               (∀ (s : Fin inds.val.length),
                 ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
               GadgetsInv ck1.en.t rows ck1.gadgets ∧
               OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧
               params.val.length = i0.params.val ∧
               (∀ i ∈ inds.val.take ils.val.length,
                 i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
               List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
               ils.val.length = inds.val.length ∧
               (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
               WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) ∧
               LevelArenaWF ck3.en.t.u.levels ∧
               ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
               ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
               Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
               List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
                 ck0.en.context = synthetic.Context.LIVE ∧
                 CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                   (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
                   (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val ∧
               Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
               WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧
               LevelArenaWF ck5.en.t.u.levels ∧
               ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
               ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
               Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
               (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
                 (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
                   RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
                   FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
               t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
               ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
               names.val = inds.val.map (·.d.name) ∧
               (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1' : parse.Input) (ck2 : check.Checker)
                   (input2' : parse.Input) (ck4 : check.Checker),
                 term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t0) ∧
                 check.Checker.with_safety t0 inp2.env synthetic.Context.LIVE inp2.checks i0.d.params i0.d.unsafe_ =
                   Result.ok ck0 ∧
                 inductive.check_formers_and_domains ck0 inds.slice ctors.slice i0.params (alloc.vec.Vec.new U32) =
                   Result.ok (.Ok (res, ils), ck1, params) ∧
                 inductive.has_recursive_ctor ck1.en.t inp2.env synthetic.Context.LIVE ctors.slice
                   (alloc.vec.Vec.deref names) = Result.ok recursive ∧
                 inductive.declare_checked_inductives { inp2 with t := ck1.en.t, checks := ck1.en.s } inds.slice
                   ctors.slice (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) =
                   Result.ok (.Ok (), input1') ∧
                 check.Checker.continuing input1'.t input1'.env synthetic.Context.LIVE input1'.checks i0.d.params
                   i0.d.unsafe_ ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
                 inductive.check_ctors ck2 ctors.slice inds.slice (alloc.vec.Vec.deref params)
                   (alloc.vec.Vec.deref levels) res (alloc.vec.Vec.deref names) .Positive =
                   Result.ok (.Ok (reflexive, shapes), ck3) ∧
                 inductive.declare_constructors { input1' with t := ck3.en.t, checks := ck3.en.s } ctors.slice
                   i0.params = Result.ok (.Ok (), input2') ∧
                 check.Checker.continuing input2'.t input2'.env synthetic.Context.LIVE input2'.checks i0.d.params
                   i0.d.unsafe_ ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
                 inductive.eliminates_only_into_prop ck4 inds.slice ctors.slice (alloc.vec.Vec.deref params) res =
                   Result.ok (.Ok b, ck5)) ∧
               (∃ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                   (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                   (Pv Mv Miv : List (U32 × RawTerm))
                   (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                   (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
                   Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
                   WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
                   ck7.en.t = t7 ∧
                   (∃ e7, ck7.en.env = e7 ∧
                     check.Checker.with_safety t7 e7 synthetic.Context.LIVE ck5.en.s recps i0.d.unsafe_ = Result.ok ck7 ∧
                     (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                     (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                       Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) ∧
                   inductive.recursor_declarations ck7 inds.slice ctors.slice
                     (alloc.vec.Vec.deref shapes) recnames.slice
                     (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) ∧
                   selfRec.names = recnames.slice ∧
                   selfRec.universes = recps.slice ∧
                   selfRec.k = kLike ∧
                   RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                     (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
                   List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                     (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                     (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                     decls.val (inds.val.zipIdx 0) ∧
                   (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                     ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
                   (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
                   (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                     recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
                   (∃ dsMeta,
                       let rows4 := decls.val.foldl
                         (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                         (ctors.val.foldl
                           (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                             Function.update r c.d.name (some (ctorRow i0.params c)))
                           (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
                       let rowsFinal := dsMeta.foldl
                         (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
                       (DepClosed inp → DepClosed inp1 ∧ inp1.recording_deps = inp.recording_deps ∧
                         (inp.recording_deps = false → inp1.dep_graph.owner = inp.dep_graph.owner)) ∧
                       List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                       StoreOK inp1.t.u.levels inp1.t.scope ∧ LevelArenaWF inp1.t.u.levels ∧ InstOK inp1.t ∧
                       NameTablesOK inp1.env ∧
                       ArenaExtends inp.t.scope.nodes inp1.t.scope.nodes ∧
                       ArenaExtends inp.t.u.levels inp1.t.u.levels ∧
                       ArenaExtends inp.env.names inp1.env.names ∧
                       ArenaExtends out4.t.scope.nodes inp1.t.scope.nodes ∧
                       ArenaExtends out4.t.u.levels inp1.t.u.levels ∧
                       inp1.checks = out4.checks ∧
                       (∀ W', StoreInv W' Ghost.init inp1.checks inp1.env) ∧
                       EnvOK inp1.t inp1.env synthetic.Context.LIVE rowsFinal ∧
                       (∀ n, n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name) →
                         ∃ d, rowsFinal n = some d ∧
                           ∀ text, arenaCell inp1.env.names n.val = some text → text ∈ reservedTexts →
                             d.unsafe_ = false ∧ d.«partial» = false) ∧
                       nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut ∧
                       ∀ {g₁ g_ck1 : GenContextC} {K₁ : U32 → Prop}
                         (hnd0 : i0.d.params.val.Nodup),
                         GenKnownMatch (engineWorld ck1.en) g_ck1 →
                         WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
                           (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                             (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) →
                         (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                           CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) →
                         ∀ {ι : IndSig} (I : Inductive L₀.ζ ι)
                           (h0 : ι.nnested = 0)
                           (hnsorts : ι.nsorts = inds.val.length)
                           (hnparams : ι.nparams = i0.params.val)
                           (hnlevels : ι.nlevels = i0.d.params.val.length)
                           (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                         Fin.sum ι.nctors = ctors.val.length →
                         (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) →
                         (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                           inds.val.length = 1 → ctors.val = [c] →
                           ι.nctors ⟨0, h0'⟩ = 1 ∧
                             ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) →
                         (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                           RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                           FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                           (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                           (∀ s c (f : Fin (ι.ctors s c).nfields),
                             ((I.ctors s c).ordinary f).level = .zero ∨
                               ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                           (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) →
                         (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                             (lv₀ : Level i0.d.params.val.length),
                             TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                             LvlDenotes i0.d.params.val ul lv₀ →
                             (∀ (s : Fin inds.val.length),
                               ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                   (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                                 (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                                 TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                                 ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                   i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                                 ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                                 (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                             (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                             CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                             (∀ (s : Fin ι.nsorts),
                               let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                               ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                   (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                                 (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                                 TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                                 ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                   i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                                 (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                                 CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                                   (hnlevels ▸ (by rw [hnparams, hnindices s] :
                                     ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                                     (I.params ++ I.indices s)) ∧
                                 TeleWF L₀.E (fun _ => True) I.params (I.indices s))) →
                         BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val →
                         KnownSlotPath (engineWorld ck1.en) L₀.E I h0 inds.val →
                         (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                           (engineWorld ck1.en).authorized m) →
                         (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                           CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                             c ∈ inds.val.map (·.d.name)) →
                         (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                           rc.maxBound = 0 ∧ rc.freeBound = 0) →
                         ((∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m) → ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
                           inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.NAT_LITERAL_NAMES)
                               (alloc.vec.Vec.deref nm) ≠ Result.ok true ∧
                             inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.STRING_LITERAL_NAMES)
                               (alloc.vec.Vec.deref nm) ≠ Result.ok true) →
                         CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice →
                         ∀ (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
                           (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
                           (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                         B₁.indDecor .here = some dec →
                         dec.onlyProp = b →
                         BindingTableExtends L₀.B B₁ (.step .refl) →
                         (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                           (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                           B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                           ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) →
                         IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val →
                         (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                           CtorRowBind B₁ dec
                             (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                             ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                             (arenaCell inp1.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) →
                         RecrRowsOblig B₁ dec ck1.en.t.scope.nodes inp1.t.scope.nodes inp1.t.u.levels recps.val Pv Mv Miv i0.params
                           (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val →
                         (∀ n dRaw occ, rows n = some dRaw →
                           B₁.resolve n = some occ → L₀.B.resolve n = some occ) →
                         (∀ n occ, B₁.resolve n = some occ →
                           ∃ d, (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d ∧ d.Safe) →
                         (∀ n d, CFootprint (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) g₁ K₁ n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           ∃ occ, B₁.resolve n = some occ) →
                         (∀ sp ∈ fixedSpellings,
                           match g₁.resolve sp with
                           | none => B₁.support sp = none
                           | some n =>
                             match (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n with
                             | some d =>
                               if d.unsafe_ = false ∧ d.partial_ = false then
                                 ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                               else B₁.support sp = none
                             | none => B₁.support sp = none) →
                         GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) g₁ →
                         (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                           (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d →
                           B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                           ¬ ((staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                           ∃ ind np nf, d.kind = .Constructor ind np nf) →
                         (∀ n d, g₁.resolve `Nat = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                             (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                               litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) →
                         (∀ n d, g₁.resolve `Nat.zero = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) →
                         (∀ n d, g₁.resolve `Nat.succ = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) →
                         (∀ n d, g₁.resolve `Bool = some n →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                           (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                           ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                             litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                             litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                             ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) →
                         (∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                           litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
                           (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
                             ofL = ofL₀.map (.step .refl)) ∨
                           ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                             litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
                             ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)) →
                         (∀ cname op x y r occ rc,
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).ClassIs cname .Definition →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).natOp cname = some op →
                           (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).authorized cname →
                           NativeResult (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) op x y r →
                           B₁.resolve cname = some occ → B₁.coord occ = some rc →
                           (∃ rc₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).ClassIs cname .Definition ∧
                             (staticWorld inp.t inp.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                             (staticWorld inp.t inp.env synthetic.Context.LIVE kn).authorized cname ∧
                             NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE kn) op x y r ∧
                             L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                           ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                             denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                             litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                             litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                             (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                             (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                               ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                                 denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                             ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) →
                         (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                           (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                           {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                           GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                             sSort c hi ls
                             (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                           GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                             ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
                         NewIndPropProjOblig (pre₀ := L₀.pre) I →
                         let W₀ := staticWorld inp.t inp.env synthetic.Context.LIVE kn
                         let W₁ := staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut
                         let L_ck1 : LogicalWorld :=
                           LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                             (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
                         (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
                         InductiveBlockWF L₀.E I ∧
                         Entry.SetSupported L₀.E (.inductive I) ∧
                         ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
                           let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
                             (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
                             (arenaCell inp1.t.scope.nodes) (arenaCell inp1.t.u.levels) ps₁ hnodup₁ u₁ p₁
                           WorldAgreesC W₁ g₁ K₁ L₁ ∧
                           ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
                             Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre))))) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp (.Inductive block) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    unfold declaration.Input.declare_inner at hdi
    obtain ⟨rid, _, hdi⟩ := bind_eq_ok hdi
    cases rid with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
    | Ok same =>
      cases same with
      | true =>
        simp only [↓reduceIte] at hdi
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdi)
        exact ⟨hNoMod, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdi
        obtain ⟨⟨_, inp0⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, _, _, _, _, _, _, hvw, _, htf, _, _, _⟩ := finish_package_ok hfp
        have hO := inductive_add_typed_outer_eq hadd
        exact ⟨by rw [hvw, hO.2.2.2.2.1]; exact hNoMod, htf.trans hO.2.2.2.2.2.2.1⟩
  obtain ⟨_, htfOut, _, hCases⟩ := declare_ok_dispatch_with hIF h
  rcases hCases with ⟨hid, _⟩ | ⟨_, inp1, hadd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨_, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, _, hctx, hgenEq, hstOut⟩ := finish_package_ok hfp
    have hO := inductive_add_typed_outer_eq hadd
    have hCtxEq : inp'.context = inp.context := hctx.trans hO.2.2.2.2.2.2.2.1
    have hKOut1 : nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut := by
      rw [← hevEq]; exact hKOut
    have hELive : EnvOK inp.t inp.env synthetic.Context.LIVE rows := envOK_live_of_nameTablesOK hEI hntI
    have hDeadCtx : ∀ (rowsFinal : U32 → Option env.Decl),
        ArenaExtends inp.env.names inp'.env.names →
        EnvOK inp'.t inp'.env synthetic.Context.LIVE rowsFinal →
        EnvOK inp'.t inp'.env inp'.context rowsFinal := fun rowsFinal hxNm hEL =>
      envOK_change_ctx hEL (fun text n hrt hres => by
        rw [hCtxEq] at hres
        have hres0 : synthetic.resolve inp.env inp.context text = Result.ok (some n) := by
          unfold synthetic.resolve at hres ⊢
          simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          exact hres
        exact hxNm n.val text (hEI.reservedNamed text n hrt hres0))
    exact ⟨inp1, hadd, hfp, htEq, hevEq,
      hjb.trans hO.1, hpd.trans hO.2.1, hpb.trans hO.2.2.1, hst.trans hO.2.2.2.1,
      hvw.trans hO.2.2.2.2.1, htr.trans hO.2.2.2.2.2.1, htfOut, hCtxEq,
      hgenEq.trans hO.2.2.2.2.2.2.2.2.1,
      hstOut, hDeadCtx, hKOut1,
      inductive_add_typed_metalean_sound nativeAuthorizedFrame hNP hRA hbv authorizedMono hccr hNR
        hokI hlwI hinstI hELive hKI hstI hntI hSafeBlock hadd hKOut1
        hL₀ hL₀nd hL₀src⟩

/-! ### 5. End-to-End M1 Entry-Point Stream Soundness, Classical Model & Consistency -/

/-- Logical target data paired with a Rust `parse.Input` across an M1 entry-point trace.
Carries ONLY the logical data (`g`, `K`, `ζ`, `E`, `pre`, `B`, `ps`, `hnodup`, `unsafe_`,
`partial_`) — NO `EnvWF`, NO `WorldAgreesC`, NO `DeclStreamStep`, and NO `M1InputCoupled`.
Every `EnvWF`, `WorldAgreesC`, `DeclStreamStep`, and `M1InputCoupled` witness is constructed
genuinely from `parse.Input.new` and §2–§4 by `M1EntryStep.toDeclStep` and
`M1EntryTrace.toDeclStream`. -/
structure M1Target where
  g : GenContextC
  K : U32 → Prop
  ζ : Sigs
  E : Env ζ
  pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as
  B : BindingTable E pre
  ps : List U32
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

/-- Materialize the `LogicalWorld` of `T` against `inp`'s live node/level arenas and a derived
`EnvWF T.E`. -/
noncomputable abbrev M1Target.toLogicalWorld (T : M1Target) (inp : parse.Input) (hE : EnvWF T.E) : LogicalWorld :=
  LogicalWorld.mk T.ζ T.E hE T.pre T.B
    (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels) T.ps T.hnodup T.unsafe_ T.partial_

/-- Materialize the `CheckedWorld` of `T` pinned directly to `inp.context` (`inp.context.known`)
and a derived `EnvWF T.E`. -/
noncomputable abbrev M1Target.toCheckedWorld (T : M1Target) (inp : parse.Input) (hE : EnvWF T.E) :
    CheckedWorld :=
  ⟨staticWorld inp.t inp.env inp.context inp.context.known, T.g, T.K, T.toLogicalWorld inp hE⟩

/-- Initial logical target matching `parse.Input.new` above `punitEnv`. -/
def M1Target.init (K₀ : U32 → Prop) : M1Target where
  g := emptyGen
  K := K₀
  ζ := Metalean.Checker.Value.punitSigs
  E := Metalean.Checker.Value.punitEnv
  pre := Env.Prefix.refl
  B := emptyBinding
  ps := []
  hnodup := .nil
  unsafe_ := false
  partial_ := false

/-- **Genuine M1 Input-to-Metalean Coupling (`B4` + settled coverage closed):**
pins `inp` directly to its OWN dead context `inp.context` (no existential `ctx`), carries all
physical kernel invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`,
`EnvOK inp.t inp.env inp.context rows`, `KnownOK`, `views.current = none`, empty `views.local`,
`transaction_failed = false`, `pending_batch = none`, `StorePoolEntryOK` on `inp.stores`, fresh
`StoreInv` on `inp.checks`, queued-job invariants with generation uniqueness), AND guarantees
**settled safe declaration coverage**: every safe declaration in `rows` is either already resolved
in `T.B.resolve` or still queued in `inp.jobs.val` awaiting `flush`. -/
def M1InputCoupled (inp : parse.Input) (T : M1Target) : Prop :=
  ∃ rows : U32 → Option env.Decl,
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    NameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧
    inp.context.live = false ∧
    inp.context.generation.val ≤ inp.generations.val ∧
    KnownOK inp.env inp.context inp.context.known ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.transaction_failed = false ∧
    inp.pending_batch = none ∧
    (∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) ∧
    (∀ W' ev', StoreInv W' Ghost.init inp.checks ev') ∧
    (∀ job ∈ inp.jobs.val,
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      rows job.decl.name = some job.decl ∧
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context) ∧
      KnownOK inp.env job.context job.context.known ∧
      EnvOK inp.t inp.env job.context rows) ∧
    (∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
    (∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      (∃ occ, T.B.resolve n = some occ) ∨ (∃ job ∈ inp.jobs.val, job.decl.name = n))

/-- `M1InputCoupled` with the name tables a flush keeps once the ingest tables are released. -/
def M1InputCoupledF (inp : parse.Input) (T : M1Target) : Prop :=
  ∃ rows : U32 → Option env.Decl,
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    FlushNameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧
    inp.context.live = false ∧
    inp.context.generation.val ≤ inp.generations.val ∧
    KnownOK inp.env inp.context inp.context.known ∧
    inp.views.current = none ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize ∧
    inp.transaction_failed = false ∧
    inp.pending_batch = none ∧
    (∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) ∧
    (∀ W' ev', StoreInv W' Ghost.init inp.checks ev') ∧
    (∀ job ∈ inp.jobs.val,
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      rows job.decl.name = some job.decl ∧
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context) ∧
      KnownOK inp.env job.context job.context.known ∧
      EnvOK inp.t inp.env job.context rows) ∧
    (∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
    (∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      (∃ occ, T.B.resolve n = some occ) ∨ (∃ job ∈ inp.jobs.val, job.decl.name = n))

theorem M1InputCoupled.toF {inp : parse.Input} {T : M1Target} (h : M1InputCoupled inp T) : M1InputCoupledF inp T := by
  obtain ⟨rows, h1, h2, h3, hnt, h5⟩ := h
  exact ⟨rows, h1, h2, h3, hnt.flush, h5⟩

theorem M1InputCoupledF.toFull {inp inp' : parse.Input} {T : M1Target} (h : M1InputCoupledF inp' T)
    (hnt : NameTablesOK inp.env) (hi : inp'.env.name_intern = inp.env.name_intern)
    (hk : ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) : M1InputCoupled inp' T := by
  obtain ⟨rows, h1, h2, h3, hntF, h5⟩ := h
  exact ⟨rows, h1, h2, h3, NameTablesOK.of_flush hntF hnt hi hk, h5⟩

/-- **Settled safe declaration coverage:** whenever `M1InputCoupled inp T` holds and `inp.jobs.val = []`
(e.g. immediately after `flush`), EVERY safe declaration stored in `inp.env` resolves in `T.B.resolve`. -/
theorem M1InputCoupled.settled_coverage {inp : parse.Input} {T : M1Target}
    (hC : M1InputCoupled inp T) (hEmpty : inp.jobs.val = [])
    {n : U32} {d : env.Decl}
    (hGet : env.Environment.get inp.env n = Result.ok (.Ok d))
    (hUns : d.unsafe_ = false) (hPart : d.«partial» = false) :
    ∃ occ, T.B.resolve n = some occ := by
  obtain ⟨rows, _, _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, hCov⟩ := hC
  have hrow : rows n = some d := (env_get_rows hE.table n d).mp hGet
  rcases hCov n d hrow hUns hPart with hRes | ⟨job, hmem, _⟩
  · exact hRes
  · rw [hEmpty] at hmem; cases hmem

private def declStreamStep_comp {S₀ S₁ S₂ : CheckedWorld}
    (s₁ : DeclStreamStep S₀ S₁) (s₂ : DeclStreamStep S₁ S₂) :
    DeclStreamStep S₀ S₂ where
  stepPre := s₁.stepPre ≫ s₂.stepPre
  preEq := by rw [← Category.assoc, s₁.preEq, s₂.preEq]
  preserves := fun h0 => s₂.preserves (s₁.preserves h0)

private theorem forallEnv_comp_local {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {p₁ : E₀.as ⟶ E₁.as} {p₂ : E₁.as ⟶ E₂.as}
    (h₁ : Env.Prefix.ForallEnv p p₁) (h₂ : Env.Prefix.ForallEnv p p₂) :
    Env.Prefix.ForallEnv p (p₁ ≫ p₂) := by
  induction h₂ with
  | refl => exact h₁
  | step _ hp ih => exact .step (ih h₁) hp

private theorem exprDenotes_congr_u32 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) (hS : ∀ l : U32, src₁ l.val = src₀ l.val)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes₀ src₀ ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes₁ src₁ ps hnodup Ξ φ e t := by
  induction h with
  | bound hlt hc => exact .bound hlt ((hN _).trans hc)
  | free hc hφ => exact .free ((hN _).trans hc) hφ
  | sort hc hu =>
    obtain ⟨r, hr, hreq⟩ := hu
    exact .sort ((hN _).trans hc) ⟨r, rawUnivDenotes_congr_u32 hS hr, hreq⟩
  | const hc hres hco hus hden =>
    exact .const ((hN _).trans hc) hres hco
      (hus.imp fun _ _ h => by obtain ⟨r, hr, hu⟩ := h; exact ⟨r, rawUnivDenotes_congr_u32 hS hr, hu⟩) hden
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | natLit hc hlit => exact .natLit ((hN _).trans hc) hlit
  | strLit hc hlit => exact .strLit ((hN _).trans hc) hlit
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    exact .proj ((hN _).trans hc) hres hco hdec hcu hlt hf ih hty hst hgp

private theorem exprProjTeleOK_congr_u32 {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n}
    (h : ExprProjTeleOK E B nodes₀ e t) : ExprProjTeleOK E B nodes₁ e t := by
  induction h with
  | bound hc => exact .bound ((hN _).trans hc)
  | free hc => exact .free ((hN _).trans hc)
  | sort hc => exact .sort ((hN _).trans hc)
  | const hc => exact .const ((hN _).trans hc)
  | natLit hc => exact .natLit ((hN _).trans hc)
  | strLit hc => exact .strLit ((hN _).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | proj hc hres hco hdec hcu hlt hf _ hpt ih =>
    exact .proj ((hN _).trans hc) hres hco hdec hcu hlt hf ih hpt

private theorem piBodyAt_congr_u32 {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) {e b : U32} {k : Nat}
    (h : PiBodyAt nodes₀ e k b) : PiBodyAt nodes₁ e k b := by
  induction h with
  | zero hc => exact .zero ((hN _).trans hc)
  | succ hc _ ih => exact .succ ((hN _).trans hc) ih

private theorem nodesAvoids_congr_u32 {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hN : ∀ e : U32, nodes₁ e.val = nodes₀ e.val) {e : U32} {i : Nat}
    (h : NodesAvoids nodes₀ e i) : NodesAvoids nodes₁ e i := by
  induction h with
  | bound hc hne => exact .bound ((hN _).trans hc) hne
  | free hc => exact .free ((hN _).trans hc)
  | sort hc => exact .sort ((hN _).trans hc)
  | const hc => exact .const ((hN _).trans hc)
  | nat hc => exact .nat ((hN _).trans hc)
  | str hc => exact .str ((hN _).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj ((hN _).trans hc) ih

theorem worldAgreesC_congr_u32 {W : World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {nodes₁ : Nat → Option expr_ast.Node} {src₁ : Nat → Option level_ast.Univ}
    (hW : WorldAgreesC W g K L)
    (hN : ∀ e : U32, nodes₁ e.val = L.nodes e.val)
    (hS : ∀ l : U32, src₁ l.val = L.srcLevels l.val) :
    WorldAgreesC W g K
      (LogicalWorld.mk L.ζ L.E L.hE L.pre L.B nodes₁ src₁ L.ps L.hnodup L.unsafe_ L.partial_) :=
  { declSound := fun n d occ hd hres => by
      obtain ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyT, hInst, hDef, hInd, hCtor, hRec, hQuot⟩ :=
        hW.declSound n d occ hd hres
      refine ⟨rc, hnd, ty₀, u, hco, exprDenotes_congr_u32 hN hS htyD, exprProjTeleOK_congr_u32 hN htyP,
        htyT, hInst, ?_, ?_, ?_, ?_, hQuot⟩
      · intro val hints hk hs
        obtain ⟨v₀, hvD, hvP, hvT, hvEq⟩ := hDef val hints hk hs
        exact ⟨v₀, exprDenotes_congr_u32 hN hS hvD, exprProjTeleOK_congr_u32 hN hvP, hvT, hvEq⟩
      · intro np ni ctors rec refl nst all res idx hk
        obtain ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, h6, h7, h8, h9, u_res, hEq, hru, hld⟩ :=
          hInd np ni ctors rec refl nst all res idx hk
        exact ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, h6, h7, h8, h9, u_res, hEq,
          rawUnivEval_congr_u32 hS hru, hld⟩
      · intro ind np nf hk
        obtain ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, hProp⟩ := hCtor ind np nf hk
        refine ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, fun hlv hcu hi dec hdec => ?_⟩
        obtain ⟨hEq, htyEq, hNoAv⟩ := hProp hlv hcu hi dec hdec
        exact ⟨hEq, htyEq, fun f hf b hpb hused hav =>
          hNoAv f hf b (piBodyAt_congr_u32 (fun e => (hN e).symm) hpb) hused
            (nodesAvoids_congr_u32 (fun e => (hN e).symm) hav)⟩
      · intro np ni nm nmin rules k ind hk
        obtain ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRules⟩ :=
          hRec np ni nm nmin rules k ind hk
        refine ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun r hr => ?_⟩
        obtain ⟨c, occC, rhs₀, hr1, hr2, hr3, hrD, hrP, hrT, hrEq⟩ := hRules r hr
        exact ⟨c, occC, rhs₀, hr1, hr2, hr3, exprDenotes_congr_u32 hN hS hrD,
          exprProjTeleOK_congr_u32 hN hrP, hrT, hrEq⟩
    resolveSafe := hW.resolveSafe
    resolvesSafeFoot := hW.resolvesSafeFoot
    spellingsAgree := hW.spellingsAgree
    knownMatch := hW.knownMatch
    nodesAgree := fun e nd h => (hN e).trans (hW.nodesAgree e nd h)
    nodesAgreeInv := fun e nd h => hW.nodesAgreeInv e nd ((hN e).symm.trans h)
    ctorCoordKind := hW.ctorCoordKind
    srcLevelsAgree := fun l u h => (hS l).trans (hW.srcLevelsAgree l u h)
    levelsAgree := fun l u h => rawUnivEval_congr_u32 hS (hW.levelsAgree l u h)
    reservedBuiltins := hW.reservedBuiltins
    nativeSound := hW.nativeSound
    propProjMotiveOK := hW.propProjMotiveOK }

private theorem lvlEval_det {src : Nat → Option level_ast.Univ} {l : U32} {u₁ u₂ : Lvl}
    (h₁ : LvlEval src l u₁) (h₂ : LvlEval src l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hc => cases h₂ with
    | zero _ => rfl
    | param hc2 | succ hc2 _ | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | param hc => cases h₂ with
    | param hc2 => rw [hc] at hc2; cases hc2; rfl
    | zero hc2 | succ hc2 _ | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | succ hc _ ih => cases h₂ with
    | succ hc2 h2' => rw [hc] at hc2; cases hc2; rw [ih h2']
    | zero hc2 | param hc2 | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | max hc _ _ iha ihb => cases h₂ with
    | max hc2 ha2 hb2 => rw [hc] at hc2; cases hc2; rw [iha ha2, ihb hb2]
    | zero hc2 | param hc2 | succ hc2 _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | imax hc _ _ iha ihb => cases h₂ with
    | imax hc2 ha2 hb2 => rw [hc] at hc2; cases hc2; rw [iha ha2, ihb hb2]
    | zero hc2 | param hc2 | succ hc2 _ | max hc2 _ _ => rw [hc] at hc2; cases hc2

private theorem worldExtends_staticWorld_dead
    {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment} {ctx : synthetic.Context}
    {rows₀ rows₁ : U32 → Option env.Decl}
    (hE₀ : EnvOK t₀ ev₀ ctx rows₀) (hE₁ : EnvOK t₁ ev₁ ctx rows₁)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hxNm : ArenaExtends ev₀.names ev₁.names)
    (hSub : ∀ n d, rows₀ n = some d → rows₁ n = some d)
    (hAuthMono : ∀ n, NativeMatch t₀ ev₀ ctx n →
      NativeMatch t₁ ev₁ ctx n) :
    WorldExtends (staticWorld t₀ ev₀ ctx ctx.known) (staticWorld t₁ ev₁ ctx ctx.known) := by
  have hLvlEvalMono : ∀ l u, LvlEval (arenaCell t₀.u.levels) l u → LvlEval (arenaCell t₁.u.levels) l u := by
    intro l u hl
    induction hl with
    | zero hc => exact .zero (hxL _ _ hc)
    | param hc => exact .param (hxL _ _ hc)
    | succ hc _ ih => exact .succ (hxL _ _ hc) ih
    | max hc _ _ iha ihb => exact .max (hxL _ _ hc) iha ihb
    | imax hc _ _ iha ihb => exact .imax (hxL _ _ hc) iha ihb
  have hIdxMono : ∀ (n : U32) (s : Str),
      (do
        let a ← env.Environment.impl.names ev₀
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s →
      (do
        let a ← env.Environment.impl.names ev₁
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s := by
    intro n s h0
    simp only [env.Environment.impl.names, lift, bind_ok] at h0 ⊢
    obtain ⟨a1, ha1, h0⟩ := bind_eq_ok h0
    cases Result.ok_injective h0
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at ha1 ⊢
    have hg0 : verified_arena.Arena.try_get ev₀.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev₀.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hE₀.namesWF, arenaCell_eq_append hE₀.namesWF]
    have hg1 : verified_arena.Arena.try_get ev₁.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev₁.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hE₁.namesWF, arenaCell_eq_append hE₁.namesWF]
    unfold verified_arena.Arena.try_get at hg0 hg1
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ha1 ⊢
    rw [hg0] at ha1
    rw [hg1]
    simp only [bind_ok, core.option.Option.expect, ofOption] at ha1 ⊢
    cases hc : arenaCell ev₀.names (UScalar.cast .Usize n).val with
    | none => rw [hc] at ha1; simp at ha1
    | some v =>
      rw [hc] at ha1
      have hveq : v = a1 := Result.ok_injective ha1
      subst hveq
      rw [hxNm _ _ hc]
      simp only [bind_ok]
  have hDeclSide : ∀ (ev : env.Environment) (rs : U32 → Option env.Decl), EnvRows ev rs →
      ∀ n d,
        (do
          let r ← env.Environment.get ev n
          match r with
          | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
          | core.result.Result.Err e => do
            let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
            Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
        rs n = some d := by
    intro ev rs hr n d
    constructor
    · intro h
      obtain ⟨r, hget, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective h)
        subst hv; exact (env_get_rows hr n v).mp hget
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    · intro hrn; rw [(env_get_rows hr n d).mpr hrn, bind_ok]
  refine ⟨fun e nd hnd => hxN e.val nd hnd, fun l v hv => hxL l.val v hv, ?_, ?_, rfl, ?_, ?_⟩
  · intro l u hl
    dsimp only [staticWorld] at hl ⊢
    split at hl
    · rename_i hex0
      split
      · rename_i hex1
        cases Option.some.inj hl
        exact congrArg some (lvlEval_det hex1.choose_spec (hLvlEvalMono l _ hex0.choose_spec))
      · rename_i hneg
        exact (hneg ⟨hex0.choose, hLvlEvalMono l _ hex0.choose_spec⟩).elim
    · cases hl
  · intro n d hd
    dsimp only [staticWorld] at hd ⊢
    split at hd
    · rename_i hex0
      have hr0 : rows₀ n = some hex0.choose := (hDeclSide ev₀ rows₀ hE₀.table n _).mp hex0.choose_spec
      have hr1 : rows₁ n = some hex0.choose := hSub n _ hr0
      split
      · rename_i hex1
        have hchEq : hex1.choose = hex0.choose := by
          have h1 := (hDeclSide ev₁ rows₁ hE₁.table n _).mp hex1.choose_spec
          rw [hr1] at h1; exact (Option.some.inj h1).symm
        rw [hchEq]; exact hd
      · rename_i hneg
        exact (hneg ⟨hex0.choose, (hDeclSide ev₁ rows₁ hE₁.table n _).mpr hr1⟩).elim
    · cases hd
  · intro n op hop
    dsimp only [staticWorld] at hop ⊢
    split at hop
    · rename_i hex0
      obtain ⟨s, hs, hno⟩ := hex0.choose_spec
      split
      · rename_i hex1
        obtain ⟨s1, hs1, hno1⟩ := hex1.choose_spec
        have hsEq : s1 = s := Result.ok_injective (hs1.symm.trans (hIdxMono n s hs))
        subst hsEq
        have hopEq : hex1.choose = hex0.choose := Option.some.inj (Result.ok_injective (hno1.symm.trans hno))
        rw [hopEq]; exact hop
      · rename_i hneg
        exact (hneg ⟨hex0.choose, s, hIdxMono n s hs, hno⟩).elim
    · cases hop
  · intro n ⟨⟨op, s, hs, hno⟩, hauth⟩
    exact ⟨⟨op, s, hIdxMono n s hs, hno⟩, hAuthMono n hauth⟩

theorem storePool_extend_rows
    {inp inp' : parse.Input} {rows rows' : U32 → Option env.Decl}
    (hE' : EnvOK inp'.t inp'.env inp'.context rows')
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxNm : ArenaExtends inp.env.names inp'.env.names)
    (hSub : ∀ n d, rows n = some d → rows' n = some d)
    (hStoresEq : inp'.stores = inp.stores)
    (hGenLe : inp.generations.val ≤ inp'.generations.val)
    (hCtxStep : inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val)
    (hJobsStep : ∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨ j.context = inp'.context)
    (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      EnvOK inp.t inp.env ctx rows → ∀ n, NativeMatch inp.t inp.env ctx n →
        NativeMatch inp'.t inp'.env ctx n)
    (hPool : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) :
    ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows' s := by
  intro s hs
  rw [hStoresEq] at hs
  rcases hPool s hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
  · exact Or.inl hNone
  · have hckn' : KnownOK inp'.env ctx ctx.known := by
      intro slot text hsm
      have h0 := hckn slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hclive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      exact h0
    have hcE' : EnvOK inp'.t inp'.env ctx rows' :=
      envOK_change_ctx hE' (fun text n hrt hres => by
        have hres0 : synthetic.resolve inp.env ctx text = Result.ok (some n) := by
          unfold synthetic.resolve at hres ⊢
          simp only [hclive, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          exact hres
        exact hxNm n.val text (hcE.reservedNamed text n hrt hres0))
    have hWE := worldExtends_staticWorld_dead hcE hcE' hxN hxL hxNm hSub
      (hStoreAuth s hs (by rw [hsgen]; simp) ctx hclive hsgen hcE)
    have hcinv' : StoreInv (staticWorld inp'.t inp'.env ctx ctx.known) G s inp'.env :=
      storeInv_of_rows_extend (hcinv.mono_world hWE) hcE hcE' hSub
    have hcctx' : ctx.generation = inp'.context.generation → ctx = inp'.context := by
      intro heq
      rcases hCtxStep with hce | hlt
      · rw [hce] at heq ⊢; exact hcctx heq
      · have hval : ctx.generation.val = inp'.context.generation.val := congrArg UScalar.val heq; omega
    have hcjb' : ∀ j ∈ inp'.jobs.val, j.context.generation = ctx.generation → j.context = ctx := by
      intro j hj hjeq
      rcases hJobsStep j hj with hj0 | hjctx
      · exact hcjb j hj0 hjeq
      · rw [hjctx] at hjeq ⊢; exact (hcctx' hjeq.symm).symm
    exact Or.inr ⟨ctx, G, hsgen, hclive, Nat.le_trans hcgen hGenLe, hcctx', hcjb',
      hckn', hcE', hcinv', hcloc⟩

theorem staticWorld_decl_eq_rows {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  have hSide : ∀ d,
      (do
        let r ← env.Environment.get ev n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
      rows n = some d := by
    intro d
    constructor
    · intro h
      obtain ⟨r, hget, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective h)
        subst hv; exact (env_get_rows hE.table n v).mp hget
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    · intro hrn; rw [(env_get_rows hE.table n d).mpr hrn, bind_ok]
  dsimp only [staticWorld]
  cases hr : rows n with
  | none =>
    split
    · rename_i hex
      have := (hSide hex.choose).mp hex.choose_spec
      rw [hr] at this; cases this
    · rfl
  | some d =>
    split
    · rename_i hex
      have hch := (hSide hex.choose).mp hex.choose_spec
      rw [hr] at hch
      rw [Option.some.inj hch]
      rfl
    · rename_i hneg
      exact (hneg ⟨d, (hSide d).mpr hr⟩).elim

theorem staticWorld_levels_eval {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} (l : U32) (v : Lvl)
    (h : (staticWorld t ev ctx kn).level l = some v) :
    RawUnivEval (arenaCell t.u.levels) l v := by
  dsimp only [staticWorld] at h
  split at h
  · rename_i hex
    cases Option.some.inj h
    exact rawUnivEval_of_lvlEval hex.choose_spec
  · cases h

/-- **Genuine batch-admission derivation (`FlushBatchAdmit`)** folding a flushed batch of safe
declarations (`Axiom`, `Opaque`/`Theorem`, `Definition`) into a Metalean `M1Target` with ZERO
caller-supplied `EnvWF`, ZERO `HasType`, ZERO `DeclStreamStep`, ZERO `WorldAgreesC`, and ZERO
`M1InputCoupled`. Every `EnvWF.snoc` proof is derived by `FlushBatchAdmit.run` directly from
`flush_metalean_sound`'s `DeclMetaleanSound` certificates. -/
inductive FlushBatchAdmit (inp' : parse.Input) (gOf : synthetic.Context → GenContextC) :
    List parse.Job → M1Target → M1Target → Type 1 where
  | nil (T : M1Target) : FlushBatchAdmit inp' gOf List.nil T T
  | snocAxiom {jobs : List parse.Job} {job : parse.Job} {T₀ Tₘ : M1Target}
      (prev : FlushBatchAdmit inp' gOf jobs T₀ Tₘ)
      (hndNew : job.decl.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr Tₘ.ζ job.decl.params.val.length 0)
      (hKind : job.decl.kind = .Axiom)
      (htyD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) job.decl.ty ty₀)
      (htyP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) job.decl.ty ty₀)
      (hAxOK : Metalean.ClassicalAxiomOK Tₘ.E ty₀)
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (Tₘ.E.snoc (.axiom ty₀)) Tₘ.pre.step)
      (hext : BindingTableExtends Tₘ.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head Tₘ.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (Tₘ.E.snoc (.axiom ty₀)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor Tₘ.E η, Tₘ.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.const .axiom job.decl.params.val.length .here))
      (hBResNew : B₁.resolve job.decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        Tₘ.B.resolve n = some occ ∨ (n = job.decl.name ∧ d = declInfo job.decl ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFootJob : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)
          (DeclInputNames (staticWorld inp'.t inp'.env job.context job.context.known) job.decl job.value) n →
        (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
        ∃ occ, Tₘ.B.resolve n = some occ)
      (hSpellingsJob : ∀ sp ∈ fixedSpellings,
        match (gOf job.context).resolve sp with
        | none => Tₘ.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env job.context job.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, Tₘ.B.resolve n = some occ ∧ Tₘ.B.support sp = some occ
            else Tₘ.B.support sp = none
          | none => Tₘ.B.support sp = none)
      (hReservedJob :
        (∀ n d, (gOf job.context).resolve `Nat = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Bool = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d))
      (hNatJob : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env job.context job.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env job.context job.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env job.context job.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env job.context job.context.known) op x y r →
        Tₘ.B.resolve cname = some occ → Tₘ.B.coord occ = some rc →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ ofL : Expr (Tₘ.ζ.snoc (.const .axiom job.decl.params.val.length)) 0 0,
          litC (Tₘ.E.snoc (.axiom ty₀)) B₁ `String.ofList List.nil = some ofL →
          (∃ ofL₀ : Expr Tₘ.ζ 0 0, litC Tₘ.E Tₘ.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)) ∨
          (∃ strT A : Expr (Tₘ.ζ.snoc (.const .axiom job.decl.params.val.length)) 0 0,
            litC (Tₘ.E.snoc (.axiom ty₀)) B₁ `String List.nil = some strT ∧
            ((Tₘ.E.snoc (.axiom ty₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r ∧
          Tₘ.B.resolve cname = some occ ∧ Tₘ.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hPropProj : ∀ hE₁ : EnvWF (Tₘ.E.snoc (.axiom ty₀)),
        PropProjMotiveOK (LogicalWorld.mk _ (Tₘ.E.snoc (.axiom ty₀)) hE₁ Tₘ.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      FlushBatchAdmit inp' gOf (jobs ++ [job]) T₀
        ⟨g₁, K₁, _, Tₘ.E.snoc (.axiom ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  | snocOpaque {jobs : List parse.Job} {job : parse.Job} {T₀ Tₘ : M1Target}
      (prev : FlushBatchAdmit inp' gOf jobs T₀ Tₘ)
      (hndNew : job.decl.params.val.Nodup)
      (occNew : Occurrence)
      (val : U32) (hVal : job.value = some val)
      (ty₀ : Expr Tₘ.ζ job.decl.params.val.length 0)
      (hKind : job.decl.kind = .Opaque)
      (htyD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) job.decl.ty ty₀)
      (htyP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) job.decl.ty ty₀)
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (Tₘ.E.snoc (.opaque ty₀)) Tₘ.pre.step)
      (hext : BindingTableExtends Tₘ.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head Tₘ.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (Tₘ.E.snoc (.opaque ty₀)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor Tₘ.E η, Tₘ.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.const .opaque job.decl.params.val.length .here))
      (hBResNew : B₁.resolve job.decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        Tₘ.B.resolve n = some occ ∨ (n = job.decl.name ∧ d = declInfo job.decl ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFootJob : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)
          (DeclInputNames (staticWorld inp'.t inp'.env job.context job.context.known) job.decl job.value) n →
        (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
        ∃ occ, Tₘ.B.resolve n = some occ)
      (hSpellingsJob : ∀ sp ∈ fixedSpellings,
        match (gOf job.context).resolve sp with
        | none => Tₘ.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env job.context job.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, Tₘ.B.resolve n = some occ ∧ Tₘ.B.support sp = some occ
            else Tₘ.B.support sp = none
          | none => Tₘ.B.support sp = none)
      (hReservedJob :
        (∀ n d, (gOf job.context).resolve `Nat = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Bool = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d))
      (hNatJob : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env job.context job.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env job.context job.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env job.context job.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env job.context job.context.known) op x y r →
        Tₘ.B.resolve cname = some occ → Tₘ.B.coord occ = some rc →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ ofL : Expr (Tₘ.ζ.snoc (.const .opaque job.decl.params.val.length)) 0 0,
          litC (Tₘ.E.snoc (.opaque ty₀)) B₁ `String.ofList List.nil = some ofL →
          (∃ ofL₀ : Expr Tₘ.ζ 0 0, litC Tₘ.E Tₘ.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)) ∨
          (∃ strT A : Expr (Tₘ.ζ.snoc (.const .opaque job.decl.params.val.length)) 0 0,
            litC (Tₘ.E.snoc (.opaque ty₀)) B₁ `String List.nil = some strT ∧
            ((Tₘ.E.snoc (.opaque ty₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r ∧
          Tₘ.B.resolve cname = some occ ∧ Tₘ.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hPropProj : ∀ hE₁ : EnvWF (Tₘ.E.snoc (.opaque ty₀)),
        PropProjMotiveOK (LogicalWorld.mk _ (Tₘ.E.snoc (.opaque ty₀)) hE₁ Tₘ.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      FlushBatchAdmit inp' gOf (jobs ++ [job]) T₀
        ⟨g₁, K₁, _, Tₘ.E.snoc (.opaque ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  | snocDef {jobs : List parse.Job} {job : parse.Job} {T₀ Tₘ : M1Target}
      (prev : FlushBatchAdmit inp' gOf jobs T₀ Tₘ)
      (hndNew : job.decl.params.val.Nodup)
      (occNew : Occurrence)
      (val : U32) (hints : env.Hints) (hVal : job.value = some val)
      (ty₀ v₀ : Expr Tₘ.ζ job.decl.params.val.length 0)
      (hKind : job.decl.kind = .Definition val hints)
      (htyD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) job.decl.ty ty₀)
      (htyP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) job.decl.ty ty₀)
      (hvD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) val v₀)
      (hvP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) val v₀)
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (Tₘ.E.snoc (.def ty₀ v₀)) Tₘ.pre.step)
      (hext : BindingTableExtends Tₘ.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head Tₘ.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (Tₘ.E.snoc (.def ty₀ v₀)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor Tₘ.E η, Tₘ.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.const .def job.decl.params.val.length .here))
      (hBResNew : B₁.resolve job.decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        Tₘ.B.resolve n = some occ ∨ (n = job.decl.name ∧ d = declInfo job.decl ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFootJob : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)
          (DeclInputNames (staticWorld inp'.t inp'.env job.context job.context.known) job.decl job.value) n →
        (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
        ∃ occ, Tₘ.B.resolve n = some occ)
      (hSpellingsJob : ∀ sp ∈ fixedSpellings,
        match (gOf job.context).resolve sp with
        | none => Tₘ.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env job.context job.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, Tₘ.B.resolve n = some occ ∧ Tₘ.B.support sp = some occ
            else Tₘ.B.support sp = none
          | none => Tₘ.B.support sp = none)
      (hReservedJob :
        (∀ n d, (gOf job.context).resolve `Nat = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Bool = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d))
      (hNatJob : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env job.context job.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env job.context job.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env job.context job.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env job.context job.context.known) op x y r →
        Tₘ.B.resolve cname = some occ → Tₘ.B.coord occ = some rc →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ ofL : Expr (Tₘ.ζ.snoc (.const .def job.decl.params.val.length)) 0 0,
          litC (Tₘ.E.snoc (.def ty₀ v₀)) B₁ `String.ofList List.nil = some ofL →
          (∃ ofL₀ : Expr Tₘ.ζ 0 0, litC Tₘ.E Tₘ.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)) ∨
          (∃ strT A : Expr (Tₘ.ζ.snoc (.const .def job.decl.params.val.length)) 0 0,
            litC (Tₘ.E.snoc (.def ty₀ v₀)) B₁ `String List.nil = some strT ∧
            ((Tₘ.E.snoc (.def ty₀ v₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        (∃ rc₀, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r ∧
          Tₘ.B.resolve cname = some occ ∧ Tₘ.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
        (∃ (h' a' b' T r' : Expr (Tₘ.ζ.snoc (.const .def job.decl.params.val.length)) 0 0),
          denoteCoord (Tₘ.E.snoc (.def ty₀ v₀)) B₁ rc List.nil = some h' ∧
          litN (Tₘ.E.snoc (.def ty₀ v₀)) B₁ x = some a' ∧
          litN (Tₘ.E.snoc (.def ty₀ v₀)) B₁ y = some b' ∧
          (∀ z, r = .nat z → litN (Tₘ.E.snoc (.def ty₀ v₀)) B₁ z = some r') ∧
          (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
            ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
              denoteCoord (Tₘ.E.snoc (.def ty₀ v₀)) B₁ brc List.nil = some r') ∧
          ((Tₘ.E.snoc (.def ty₀ v₀))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)))
      (hPropProj : ∀ hE₁ : EnvWF (Tₘ.E.snoc (.def ty₀ v₀)),
        PropProjMotiveOK (LogicalWorld.mk _ (Tₘ.E.snoc (.def ty₀ v₀)) hE₁ Tₘ.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      FlushBatchAdmit inp' gOf (jobs ++ [job]) T₀
        ⟨g₁, K₁, _, Tₘ.E.snoc (.def ty₀ v₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩

/-- Executes a `FlushBatchAdmit` plan against the `DeclMetaleanSound` certificates proved by
`flush_metalean_sound`, deriving `EnvWF T₁.E`, a coherent `DeclStreamStep`,
`ForallEnv (StepOK Entry.SetSupported)`, monotonicity of resolved names, and settled coverage of
every admitted job. -/
noncomputable def FlushBatchAdmit.run {inp' : parse.Input} {gOf : synthetic.Context → GenContextC}
    {jobs : List parse.Job} {T₀ T₁ : M1Target}
    (admit : FlushBatchAdmit inp' gOf jobs T₀ T₁)
    (hE₀ : EnvWF T₀.E)
    (hWA₀ : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      T₀.g T₀.K (T₀.toLogicalWorld inp' hE₀))
    (hJobsGkm : ∀ job ∈ jobs,
      GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context))
    (hJobsSound : ∀ job ∈ jobs,
      DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
        (gOf job.context) job.decl job.value job.«theorem») :
    Σ' (hE₁ : EnvWF T₁.E)
       (st : DeclStreamStep (T₀.toCheckedWorld inp' hE₀) (T₁.toCheckedWorld inp' hE₁)),
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre ∧
      (∀ n occ, T₀.B.resolve n = some occ → T₁.B.resolve n = some occ) ∧
      (∀ job ∈ jobs, ∃ occ, T₁.B.resolve job.decl.name = some occ) := by
  induction admit with
  | nil T =>
    exact ⟨hE₀, ⟨.refl, Category.comp_id _, id⟩, .refl, fun _ _ h => h, fun _ h => by cases h⟩
  | @snocAxiom jobs job T₀ Tₘ prev hndNew occNew ty₀ hKind htyD htyP hAxOK
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
      hResolvesFootJob hSpellingsJob hReservedJob hNatJob
      hResolvesFoot hSpellings hKnown hReservedStep hNatStep hPropProj ih =>
    have hMemJob : job ∈ jobs ++ [job] := by simp
    have hPrev := ih hE₀ hWA₀
      (fun j hj => hJobsGkm j (List.mem_append_left _ hj))
      (fun j hj => hJobsSound j (List.mem_append_left _ hj))
    rcases hPrev with ⟨hEm, stM, hSuppM, hResMonoM, hCovM⟩
    have hWAm := stM.preserves hWA₀
    let Wjob := staticWorld inp'.t inp'.env job.context job.context.known
    have hWAJob : WorldAgreesC Wjob (gOf job.context) (DeclInputNames Wjob job.decl job.value)
        (LogicalWorld.mk Tₘ.ζ Tₘ.E hEm Tₘ.pre Tₘ.B
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          job.decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWAm
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew false false
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ hd _ => hd)
        (fun n occ hres => hWAm.resolveSafe n occ hres)
        hResolvesFootJob hSpellingsJob (hJobsGkm job hMemJob)
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedJob hNatJob
    have hTyEx : ∃ lv, Tₘ.E[.nil] ⊢ ty₀ : .sort lv := by
      obtain ⟨lv, ty', _, _, _, _, _, hTyUniq, _⟩ := hJobsSound job hMemJob _ hWAJob rfl rfl
      exact ⟨lv, (hTyUniq ty₀ htyD).right⟩
    have hE₁ : EnvWF (Tₘ.E.snoc (.axiom ty₀)) := .snoc hEm (.axiom hTyEx)
    have hKindInfo : (declInfo job.decl).kind = .Axiom := by
      unfold declInfo; rw [hKind]
    let hStep : DeclStreamStep (Tₘ.toCheckedWorld inp' hEm)
        (M1Target.toCheckedWorld ⟨g₁, K₁, _, Tₘ.E.snoc (.axiom ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
      { stepPre := .step .refl
        preEq := rfl
        preserves := fun hW => by
          obtain ⟨lv, hTy₀⟩ := hTyEx
          exact const_decl_step_axiom_sound (nNew := job.decl.name) (dNew := declInfo job.decl)
            (hndNew := hndNew) (occNew := occNew) hW hKindInfo htyD htyP hTy₀
            (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
            B₁ hext (fun _ _ h => h) (fun _ _ h => h) hdecInj hcoNew
            (fun n d occ hd hres => by
              rcases hDeclNew n d occ hd hres with hOld | hNew
              · exact .inl ⟨hd, hOld⟩
              · exact .inr hNew)
            hResolveSafe hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            hReservedStep hNatStep (hPropProj hE₁) }
    refine ⟨hE₁, declStreamStep_comp stM hStep,
      forallEnv_comp_local hSuppM (.step .refl hAxOK),
      fun n occ h => hext.resolve_mono n occ (hResMonoM n occ h),
      fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨occ, hocc⟩ := hCovM j hj0
      exact ⟨occ, hext.resolve_mono _ _ hocc⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨occNew, hBResNew⟩
  | @snocOpaque jobs job T₀ Tₘ prev hndNew occNew val hVal ty₀ hKind htyD htyP
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
      hResolvesFootJob hSpellingsJob hReservedJob hNatJob
      hResolvesFoot hSpellings hKnown hReservedStep hNatStep hPropProj ih =>
    have hMemJob : job ∈ jobs ++ [job] := by simp
    have hPrev := ih hE₀ hWA₀
      (fun j hj => hJobsGkm j (List.mem_append_left _ hj))
      (fun j hj => hJobsSound j (List.mem_append_left _ hj))
    rcases hPrev with ⟨hEm, stM, hSuppM, hResMonoM, hCovM⟩
    have hWAm := stM.preserves hWA₀
    let Wjob := staticWorld inp'.t inp'.env job.context job.context.known
    have hWAJob : WorldAgreesC Wjob (gOf job.context) (DeclInputNames Wjob job.decl job.value)
        (LogicalWorld.mk Tₘ.ζ Tₘ.E hEm Tₘ.pre Tₘ.B
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          job.decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWAm
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew false false
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ hd _ => hd)
        (fun n occ hres => hWAm.resolveSafe n occ hres)
        hResolvesFootJob hSpellingsJob (hJobsGkm job hMemJob)
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedJob hNatJob
    have hOpEx : ∃ lv v', (Tₘ.E[.nil] ⊢ ty₀ : .sort lv) ∧ (Tₘ.E[.nil] ⊢ v' : ty₀) := by
      obtain ⟨lv, ty', _, _, _, _, _, hTyUniq, hValPost⟩ := hJobsSound job hMemJob _ hWAJob rfl rfl
      have hTyEq : Tₘ.E[.nil] ⊢ ty' ≡ ty₀ : .sort lv := hTyUniq ty₀ htyD
      obtain ⟨v', _, _, hv', _, _, _⟩ := hValPost val hVal
      exact ⟨lv, v', hTyEq.right, hTyEq.defeqDF hv'⟩
    have hE₁ : EnvWF (Tₘ.E.snoc (.opaque ty₀)) := by
      obtain ⟨lv, v', hTy₀, hv₀⟩ := hOpEx
      exact .snoc hEm (.opaque hv₀ ⟨lv, hTy₀⟩)
    have hKindInfo : (declInfo job.decl).kind = .Opaque := by
      unfold declInfo; rw [hKind]
    let hStep : DeclStreamStep (Tₘ.toCheckedWorld inp' hEm)
        (M1Target.toCheckedWorld ⟨g₁, K₁, _, Tₘ.E.snoc (.opaque ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
      { stepPre := .step .refl
        preEq := rfl
        preserves := fun hW => by
          obtain ⟨lv, v', hTy₀, hv₀⟩ := hOpEx
          exact const_decl_step_opaque_sound (nNew := job.decl.name) (dNew := declInfo job.decl)
            (hndNew := hndNew) (occNew := occNew) hW hKindInfo htyD htyP hTy₀ hv₀
            (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
            B₁ hext (fun _ _ h => h) (fun _ _ h => h) hdecInj hcoNew
            (fun n d occ hd hres => by
              rcases hDeclNew n d occ hd hres with hOld | hNew
              · exact .inl ⟨hd, hOld⟩
              · exact .inr hNew)
            hResolveSafe hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            hReservedStep hNatStep (hPropProj hE₁) }
    refine ⟨hE₁, declStreamStep_comp stM hStep,
      forallEnv_comp_local hSuppM (.step .refl trivial),
      fun n occ h => hext.resolve_mono n occ (hResMonoM n occ h),
      fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨occ, hocc⟩ := hCovM j hj0
      exact ⟨occ, hext.resolve_mono _ _ hocc⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨occNew, hBResNew⟩
  | @snocDef jobs job T₀ Tₘ prev hndNew occNew val hints hVal ty₀ v₀ hKind htyD htyP hvD hvP
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
      hResolvesFootJob hSpellingsJob hReservedJob hNatJob
      hResolvesFoot hSpellings hKnown hReservedStep hNatStep hPropProj ih =>
    have hMemJob : job ∈ jobs ++ [job] := by simp
    have hPrev := ih hE₀ hWA₀
      (fun j hj => hJobsGkm j (List.mem_append_left _ hj))
      (fun j hj => hJobsSound j (List.mem_append_left _ hj))
    rcases hPrev with ⟨hEm, stM, hSuppM, hResMonoM, hCovM⟩
    have hWAm := stM.preserves hWA₀
    let Wjob := staticWorld inp'.t inp'.env job.context job.context.known
    have hWAJob : WorldAgreesC Wjob (gOf job.context) (DeclInputNames Wjob job.decl job.value)
        (LogicalWorld.mk Tₘ.ζ Tₘ.E hEm Tₘ.pre Tₘ.B
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          job.decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWAm
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew false false
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ hd _ => hd)
        (fun n occ hres => hWAm.resolveSafe n occ hres)
        hResolvesFootJob hSpellingsJob (hJobsGkm job hMemJob)
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedJob hNatJob
    have hDefEx : ∃ lv, (Tₘ.E[.nil] ⊢ ty₀ : .sort lv) ∧ (Tₘ.E[.nil] ⊢ v₀ : ty₀) := by
      obtain ⟨lv, ty', _, _, _, _, _, hTyUniq, hValPost⟩ := hJobsSound job hMemJob _ hWAJob rfl rfl
      have hTyEq : Tₘ.E[.nil] ⊢ ty' ≡ ty₀ : .sort lv := hTyUniq ty₀ htyD
      obtain ⟨v', _, _, _, _, _, hValUniq⟩ := hValPost val hVal
      exact ⟨lv, hTyEq.right, hTyEq.defeqDF (hValUniq v₀ hvD).right⟩
    have hE₁ : EnvWF (Tₘ.E.snoc (.def ty₀ v₀)) := by
      obtain ⟨lv, hTy₀, hv₀⟩ := hDefEx
      exact .snoc hEm (.def ⟨lv, hTy₀⟩ hv₀)
    have hKindInfo : (declInfo job.decl).kind = .Definition val hints := by
      unfold declInfo; rw [hKind]
    let hStep : DeclStreamStep (Tₘ.toCheckedWorld inp' hEm)
        (M1Target.toCheckedWorld ⟨g₁, K₁, _, Tₘ.E.snoc (.def ty₀ v₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
      { stepPre := .step .refl
        preEq := rfl
        preserves := fun hW => by
          obtain ⟨lv, hTy₀, hv₀⟩ := hDefEx
          exact const_decl_step_def_sound (nNew := job.decl.name) (dNew := declInfo job.decl)
            (hndNew := hndNew) (occNew := occNew) hW hKindInfo htyD htyP hTy₀ hvD hvP hv₀
            (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
            B₁ hext (fun _ _ h => h) (fun _ _ h => h) hdecInj hcoNew
            (fun n d occ hd hres => by
              rcases hDeclNew n d occ hd hres with hOld | hNew
              · exact .inl ⟨hd, hOld⟩
              · exact .inr hNew)
            hResolveSafe hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            hReservedStep hNatStep (hPropProj hE₁) }
    refine ⟨hE₁, declStreamStep_comp stM hStep,
      forallEnv_comp_local hSuppM (.step .refl trivial),
      fun n occ h => hext.resolve_mono n occ (hResMonoM n occ h),
      fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨occ, hocc⟩ := hCovM j hj0
      exact ⟨occ, hext.resolve_mono _ _ hocc⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨occNew, hBResNew⟩

/-- **M1 entry-point step (`M1EntryStep`):**
every constructor takes the Rust entry-point call and explicit side-conditions rather than a
caller-supplied `DeclStreamStep`, `EnvWF`, `InductiveBlockWF`, `WorldAgreesC`, `M1InputCoupled`,
or `ForallEnv`. `M1EntryStep.toDeclStep` compiles each constructor into a `DeclStreamStep` +
`EnvWF` + `M1InputCoupled` + `ForallEnv (StepOK Entry.SetSupported)` by calling §2–§4.

Explicit remaining side-conditions and scope limits:
- Framing premises: `hStoreAuth` / `hAuthEq`, the pool/catch/Arc/`map_err` specifications of the
  flushes, and the frames `NestedPassFrame`, `RecursorNamesAuthFrame`, `BuiltinsValidateFrame`,
  `ComputationRulesFrame`, `AuthorizedNatReserved` of `declareInductive`.
- Binding / target side-conditions: `hResolvesFoot` / `hSpellings` / `hKnown` / `hReservedStep` /
  `hNatStep` for new rows, `hPropProj` / `hHeadTy` / `hCkBridge` for quotients, `FlushBatchAdmit` for a
  batch, and the admission premise `hIndAdmit` of `declareInductive` (with all intermediate Rust states
  deterministically pinned to the actual execution).
- Scope: covers `str_name`, `num_name`, `level`, `node`, identical redeclaration, safe constant
  queueing (`defer_submit` or `< BATCH`), `flush` (empty & non-empty non-reserved-axiom batches),
  safe quotients, and safe non-nested inductives; excludes auto-submit inside `declare`, reserved
  axioms (`propext`/`Classical.choice`/`Quot.sound`/`Lean.trustCompiler`), unsafe/partial decls,
  and mutual definition blocks. -/
inductive M1EntryStep : (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | strName {inp inp' : parse.Input} {pre n : U32} {part : Str} {T : M1Target}
      (hRust : parse.Input.str_name inp pre part = Result.ok (n, inp'))
      (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized m)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m) :
      M1EntryStep (inp, T) (inp', T)
  | numName {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint} {T : M1Target}
      (hRust : parse.Input.num_name inp pre part = Result.ok (n, inp'))
      (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized m)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m) :
      M1EntryStep (inp, T) (inp', T)
  | level {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32} {T : M1Target}
      (hRust : parse.Input.level inp lv = Result.ok (idx, inp')) :
      M1EntryStep (inp, T) (inp', T)
  | node {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {raw : RawTerm} {T : M1Target}
      (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
      (hRust : parse.Input.node inp nd = Result.ok (idx, inp')) :
      M1EntryStep (inp, T) (inp', T)
  | declareIdentical {inp inp' : parse.Input} {d : declaration.Declaration} {T : M1Target}
      (hMapErr1 : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok ())
      (hIdent : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true))
      (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
      M1EntryStep (inp, T) (inp', T)
  | declareConst {inp inp' : parse.Input} {d : declaration.Declaration} {T : M1Target}
      (hMapErr1 : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok ())
      (hSafeDecl :
        (∃ sig, d = .Axiom sig false) ∨
        (∃ sig val hints, d = .Definition sig val hints .Safe) ∨
        (∃ sig val, d = .Theorem sig val) ∨
        (∃ sig val, d = .Opaque sig val false))
      (hNoSubmit : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val)
      (hFresh : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp'))
      (g₁ : GenContextC)
      (hResolvesFoot : ∀ n d0,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ T.K n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
        ∃ occ, T.B.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => T.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d0 =>
            if d0.unsafe_ = false ∧ d0.partial_ = false then
              ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
            else T.B.support sp = none
          | none => T.B.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d0, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
        (∀ n d0, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
        (∀ n d0, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0) ∧
        (∀ n d0, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d0 → d0.Safe →
          T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d0))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        T.B.resolve cname = some occ → T.B.coord occ = some rc →
        (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
        NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m) :
      M1EntryStep (inp, T) (inp', { T with g := g₁ })
  | flushEmpty {inp inp' : parse.Input} {T : M1Target}
      (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
        (f : F) (h : parse.checkers.Handle T0) (res : T0),
        parse.checkers.run inst f = Result.ok (.Ok h) →
        parse.checkers.Handle.wait h = Result.ok (.Ok res) →
        ∃ b, inst.call_once f () = Result.ok (res, b))
      (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
        (s : S) (o o' : O) (f : F) (r : R),
        parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
        inst.call_once f (s, o) = Result.ok (r, o'))
      (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
        (back : Option (storage.Base α) → storage.Base α),
        alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
      (hMapErrOk : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
      (hEmpty : inp.jobs.val = [])
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
      M1EntryStep (inp, T) (inp', T)
  | flushBatch {inp inp' : parse.Input} {T₀ T₁ : M1Target}
      (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
        (f : F) (h : parse.checkers.Handle T0) (res : T0),
        parse.checkers.run inst f = Result.ok (.Ok h) →
        parse.checkers.Handle.wait h = Result.ok (.Ok res) →
        ∃ b, inst.call_once f () = Result.ok (res, b))
      (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
        (s : S) (o o' : O) (f : F) (r : R),
        parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
        inst.call_once f (s, o) = Result.ok (r, o'))
      (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
        (back : Option (storage.Base α) → storage.Base α),
        alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
      (hMapErrOk : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
      (gOf : synthetic.Context → GenContextC)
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
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
      (admit : FlushBatchAdmit inp' gOf inp.jobs.val T₀ T₁) :
      M1EntryStep (inp, T₀) (inp', T₁)
  | declareQuotType {inp inp' : parse.Input} {sig : declaration.Signature}
      {T₀ : M1Target}
      (hroot : inp.root = false)
      (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig .«Type») = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp (.Quotient sig .«Type») = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (ηeq : Head T₀.ζ (.inductive Eq.sig))
      (hEqBlock : (T₀.E.get ηeq).block = Eq.block)
      (hndNew : sig.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ sig.params.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew .nil (fun _ => none) sig.ty ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) sig.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node sig.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T₀.E.snoc (.quot ηeq)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (T₀.E.snoc (.quot ηeq)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E η, T₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.quotTy .here))
      (hBResNew : B₁.resolve sig.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = sig.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr (T₀.ζ.snoc .quot) 0 0,
          litC (T₀.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = sig.params.val.length),
        ∃ H : HeadSpec (T₀.ζ.snoc .quot) ℓ,
          quotHeadSpec (T₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((T₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param sig.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ))
      (hPropProj : ∀ hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)),
        PropProjMotiveOK (LogicalWorld.mk _ (T₀.E.snoc (.quot ηeq)) hE₁ T₀.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      M1EntryStep (inp, T₀)
        (inp', ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩)
  | declareQuotMember {inp inp' : parse.Input} {sig : declaration.Signature}
      {kind : declaration.QuotientKind} {T₀ : M1Target}
      (hroot : inp.root = false)
      (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig kind) = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp (.Quotient sig kind) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (η : Head T₀.ζ .quot) (rcNew : RoleCoord (ζ := T₀.ζ))
      (hqRole : ∀ s, (declaration.QuotientKind.as_str kind = Result.ok (toStr s) →
        (s = "type" → rcNew = .quotTy η) ∧ (s = "ctor" → rcNew = .quotMk η) ∧
        (s = "lift" → rcNew = .quotLift η) ∧ (s = "ind" → rcNew = .quotInd η)))
      (hrcKind : ∃ qk : KQuotKind,
        (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
        (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
      (hndNew : sig.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ sig.params.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew .nil (fun _ => none) sig.ty ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) sig.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node sig.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable T₀.E T₀.pre)
      (hext : BindingTableExtends T₀.B B₁ .refl)
      (hdecInj : ∀ {ι : IndSig} (ηi : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor T₀.E (ηi.map .refl)),
        B₁.indDecor (ηi.map .refl) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E ηi, T₀.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
      (hcoNew : B₁.coord occNew = some rcNew)
      (hBResNew : B₁.resolve sig.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = sig.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr T₀.ζ 0 0,
          litC T₀.E B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map .refl))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map .refl)
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = sig.params.val.length) (qk : KQuotKind),
        ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
         (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
        ∃ H : HeadSpec T₀.ζ ℓ,
          quotHeadSpec T₀.E η qk ls = some H ∧
          (T₀.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param sig.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
      M1EntryStep (inp, T₀)
        (inp', ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩)
  | declareInductive {inp inp' : parse.Input} {block : declaration.InductiveBlock}
      {T₀ : M1Target} {knLive0 knLive1 : nbe.Known}
      (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
      (hbv : BuiltinsValidateFrame)
      (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
      (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok knLive0)
      (hKOut : nbe.Known.new inp'.env synthetic.Context.LIVE = Result.ok knLive1)
      (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
        (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
      (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
      (hRust : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (gLive0 gLive1 g₁ : GenContextC) (KLive0 KLive1 K₁ : U32 → Prop)
      (ι : IndSig) (I : Inductive T₀.ζ ι)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T₀.E.snoc (.inductive I)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      -- Bridge `inp.context` → `LIVE` on `inp` (reflexive retargeting)
      (hLiveBridge0 :
        (∀ n d, CFootprint (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 KLive0 n →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gLive0.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        GenKnownMatch (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 ∧
        ((∀ n d, gLive0.resolve `Nat = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.zero = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.succ = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Bool = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs cname .Definition →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname →
          NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r →
          T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      -- Bridge `LIVE` → `inp'.context` on `inp'` (reflexive retargeting)
      (hLiveBridge1 :
        (∀ n d, CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          ∃ occ, B₁.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match g₁.resolve sp with
          | none => B₁.support sp = none
          | some n =>
            match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
              else B₁.support sp = none
            | none => B₁.support sp = none) ∧
        GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ ∧
        ((∀ n d, g₁.resolve `Nat = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.zero = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.succ = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Bool = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
          B₁.resolve cname = some occ → B₁.coord occ = some rc →
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1) op x y r))
      -- The block's binding and coverage obligations over every run of `inductive.add_typed`, fed into
      -- `inductive_declare_entry_sound`; `EnvWF`, `Entry.SetSupported` and `WorldAgreesC` of the new entry and,
      -- unless a family name fills a `Known` slot, its constructors' typing are derived.
      (hIndAdmit : ∀ (hE₀ : EnvWF T₀.E) (rows : U32 → Option env.Decl),
        EnvOK inp.t inp.env inp.context rows →
        let L₀ := T₀.toLogicalWorld inp hE₀
        ∀ (inp1 : parse.Input) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
          (header : inductive.BlockHeader) (input1 input3 : parse.Input)
          (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (i0 : inductive.Ind),
          inductive.add_typed inp block = Result.ok (.Ok (), inp1) →
          inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), inp1) →
          inp'.t = inp1.t → inp'.env = inp1.env →
          (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock inp block.params tyb ind) →
          (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
            CtorFromBlock inp block.params tyb.signature.name cb c) →
          header.names.val = inds.val.map (·.d.name) →
          input1 = { inp with t := input1.t } →
          ArenaExtends inp.t.scope.nodes input1.t.scope.nodes →
          ArenaExtends inp.t.u.levels input1.t.u.levels →
          (inds.val[0]? = some i0 ∧ (blockNames inds.val ctors.val ([])).Nodup ∧
            (∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input1.env n = Result.ok false) ∧
            (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧
              rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
            EnvOK input1.t input3.env synthetic.Context.LIVE rows ∧
            nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok knLive0) →
          input3.t = input1.t → input3.checks = input1.checks →
          (∃ input1' : parse.Input, input1'.t = input1.t ∧ input1'.env = input1.env ∧ input1'.checks = input1.checks ∧
            inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) →
          (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
            inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
              Result.ok (.Ok nst, inp1') ∧
            inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) →
          nst1.mapping.val = [] ∧
          ∀ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
            (recursive reflexive : Bool) (res : U32) (ils : alloc.vec.Vec U32),
            inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) .Generated =
              Result.ok (.Ok (decls, recursive, reflexive, 0#usize, res, ils), out4) →
            (∃ (nst : inductive.Nested) (inp1' : parse.Input),
              inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
                Result.ok (.Ok nst, inp1') ∧
              inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) →
            inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) →
            (inp2.env = input3.env ∧ ArenaExtends inp.t.scope.nodes inp2.t.scope.nodes ∧
              ArenaExtends inp.t.u.levels inp2.t.u.levels) →
            StoreOK inp2.t.u.levels inp2.t.scope → LevelArenaWF inp2.t.u.levels → InstOK inp2.t →
            ∀ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
              (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
              (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
              (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
              (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms),
              Inv (engineWorld ck1.en) G1 Δ1 ck1.en →
              WorldExtends (staticWorld inp2.t inp2.env synthetic.Context.LIVE knLive0) (engineWorld ck1.en) →
              EnvOK ck1.en.t ck1.en.env ck1.en.context rows →
              (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) →
              LvlEval (arenaCell ck1.en.t.u.levels) res ul →
              List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) →
              OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs →
              params.val.length = i0.params.val →
              List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
              ils.val.length = inds.val.length →
              (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) →
              WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) →
              Inv (engineWorld ck5.en) G5 Δ5 ck5.en →
              WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) →
              t7.scope = ck5.en.t.scope → t7.instance_params = ck5.en.t.instance_params →
              ArenaExtends ck5.en.t.u.levels t7.u.levels →
              names.val = inds.val.map (·.d.name) →
              (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1' : parse.Input) (ck2 : check.Checker)
                  (input2' : parse.Input) (ck4 : check.Checker),
                term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t0) ∧
                check.Checker.with_safety t0 inp2.env synthetic.Context.LIVE inp2.checks i0.d.params i0.d.unsafe_ =
                  Result.ok ck0 ∧
                inductive.check_formers_and_domains ck0 inds.slice ctors.slice i0.params (alloc.vec.Vec.new U32) =
                  Result.ok (.Ok (res, ils), ck1, params) ∧
                inductive.has_recursive_ctor ck1.en.t inp2.env synthetic.Context.LIVE ctors.slice
                  (alloc.vec.Vec.deref names) = Result.ok recursive ∧
                inductive.declare_checked_inductives { inp2 with t := ck1.en.t, checks := ck1.en.s } inds.slice
                  ctors.slice (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) =
                  Result.ok (.Ok (), input1') ∧
                check.Checker.continuing input1'.t input1'.env synthetic.Context.LIVE input1'.checks i0.d.params
                  i0.d.unsafe_ ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
                inductive.check_ctors ck2 ctors.slice inds.slice (alloc.vec.Vec.deref params)
                  (alloc.vec.Vec.deref levels) res (alloc.vec.Vec.deref names) .Positive =
                  Result.ok (.Ok (reflexive, shapes), ck3) ∧
                inductive.declare_constructors { input1' with t := ck3.en.t, checks := ck3.en.s } ctors.slice
                  i0.params = Result.ok (.Ok (), input2') ∧
                check.Checker.continuing input2'.t input2'.env synthetic.Context.LIVE input2'.checks i0.d.params
                  i0.d.unsafe_ ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
                inductive.eliminates_only_into_prop ck4 inds.slice ctors.slice (alloc.vec.Vec.deref params) res =
                  Result.ok (.Ok b, ck5)) →
              ∀ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                (Pv Mv Miv : List (U32 × RawTerm))
                (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
                (dsMeta : List env.Decl),
                Inv (engineWorld ck7.en) G7 Δ7 ck7.en →
                WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) →
                ck7.en.t = t7 →
                (∃ e7, ck7.en.env = e7 ∧
                  check.Checker.with_safety t7 e7 synthetic.Context.LIVE ck5.en.s recps i0.d.unsafe_ = Result.ok ck7 ∧
                  (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                  (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                    Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) →
                inductive.recursor_declarations ck7 inds.slice ctors.slice
                  (alloc.vec.Vec.deref shapes) recnames.slice
                  (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) →
                selfRec.names = recnames.slice →
                selfRec.universes = recps.slice →
                selfRec.k = kLike →
                RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                  (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is →
                List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                  (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                  (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                  decls.val (inds.val.zipIdx 0) →
                (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                  ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) →
                (b = true → elim = 0#u32 ∧ recps = i0.d.params) →
                (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                  recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) →
                (List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                  EnvOK inp1.t inp1.env synthetic.Context.LIVE
                    (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                        (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                            Function.update r c.d.name (some (ctorRow i0.params c)))
                          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                            rows))))) →
                let rows4 := decls.val.foldl
                  (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  (ctors.val.foldl
                    (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                      Function.update r c.d.name (some (ctorRow i0.params c)))
                    (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
                let rowsFinal := dsMeta.foldl
                  (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
                -- Settled coverage of every newly added safe row in `rowsFinal`
                (∀ n d, rowsFinal n = some d → rows n = none → d.unsafe_ = false → d.«partial» = false →
                  ∃ occ, B₁.resolve n = some occ) ∧
                -- Monotonicity of `rows ⊆ rowsFinal`
                (∀ n d, rows n = some d → rowsFinal n = some d) ∧
                -- Feed `inductive_declare_entry_sound`'s inner syntactic/binding obligations:
                ∃ (g_ck1 : GenContextC) (hnd0 : i0.d.params.val.Nodup)
                  (h0 : ι.nnested = 0) (hnsorts : ι.nsorts = inds.val.length)
                  (hnparams : ι.nparams = i0.params.val) (hnlevels : ι.nlevels = i0.d.params.val.length)
                  (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val)
                  (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                  GenKnownMatch (engineWorld ck1.en) g_ck1 ∧
                  -- Bridge `L₀` (at LIVE) → `engineWorld ck1.en`
                  (∀ n d, CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) n →
                    (engineWorld ck1.en).decl n = some d → d.Safe → ∃ occ, L₀.B.resolve n = some occ) ∧
                  (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                    CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) ∧
                  (∀ sp ∈ fixedSpellings,
                    match g_ck1.resolve sp with
                    | none => L₀.B.support sp = none
                    | some n =>
                      match (engineWorld ck1.en).decl n with
                      | some d =>
                        if d.unsafe_ = false ∧ d.partial_ = false then
                          ∃ occ, L₀.B.resolve n = some occ ∧ L₀.B.support sp = some occ
                        else L₀.B.support sp = none
                      | none => L₀.B.support sp = none) ∧
                  ((∀ n d, g_ck1.resolve `Nat = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Nat = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d) ∧
                   (∀ n d, g_ck1.resolve `Nat.zero = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d) ∧
                   (∀ n d, g_ck1.resolve `Nat.succ = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d) ∧
                   (∀ n d, g_ck1.resolve `Bool = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                      gLive0.resolve `Bool = some n ∧ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d)) ∧
                  (∀ cname op x y r occ rc,
                    (engineWorld ck1.en).ClassIs cname .Definition → (engineWorld ck1.en).natOp cname = some op →
                    (engineWorld ck1.en).authorized cname → NativeResult (engineWorld ck1.en) op x y r →
                    L₀.B.resolve cname = some occ → L₀.B.coord occ = some rc →
                    (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op ∧
                    (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname ∧
                    NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r) ∧
                  Fin.sum ι.nctors = ctors.val.length ∧
                  (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) ∧
                  (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                    inds.val.length = 1 → ctors.val = [c] →
                    ι.nctors ⟨0, h0'⟩ = 1 ∧
                      ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) ∧
                  (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                    RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                    FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                    (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                    (∀ s c (f : Fin (ι.ctors s c).nfields),
                      ((I.ctors s c).ordinary f).level = .zero ∨
                        ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                    (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) ∧
                  (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                      (lv₀ : Level i0.d.params.val.length),
                      TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                      LvlDenotes i0.d.params.val ul lv₀ →
                      (∀ (s : Fin inds.val.length),
                        ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                            (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                          (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                          TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                          ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                            i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                          ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                          (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                      (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                      CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                      (∀ (s : Fin ι.nsorts),
                        let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                        ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                            (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                          (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                          TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                          ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                            i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                          (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                          CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                            (hnlevels ▸ (by rw [hnparams, hnindices s] :
                              ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                              (I.params ++ I.indices s)) ∧
                          TeleWF L₀.E (fun _ => True) I.params (I.indices s))) ∧
                  BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val ∧
                  KnownSlotPath (engineWorld ck1.en) L₀.E I h0 inds.val ∧
                  (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                    (engineWorld ck1.en).authorized m) ∧
                  (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                    CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                      c ∈ inds.val.map (·.d.name)) ∧
                  (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                    rc.maxBound = 0 ∧ rc.freeBound = 0) ∧
                  ((∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m) → ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
                    inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.NAT_LITERAL_NAMES)
                        (alloc.vec.Vec.deref nm) ≠ Result.ok true ∧
                      inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.STRING_LITERAL_NAMES)
                        (alloc.vec.Vec.deref nm) ≠ Result.ok true) ∧
                  CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice ∧
                  B₁.indDecor .here = some dec ∧
                  dec.onlyProp = b ∧
                  (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                    (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                    B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                    ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) ∧
                  IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val ∧
                  (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                    CtorRowBind B₁ dec
                      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                      ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                      (arenaCell inp1.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) ∧
                  RecrRowsOblig B₁ dec ck1.en.t.scope.nodes inp1.t.scope.nodes inp1.t.u.levels recps.val Pv Mv Miv i0.params
                    (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val ∧
                  (∀ n dRaw occ, rows n = some dRaw → B₁.resolve n = some occ → L₀.B.resolve n = some occ) ∧
                  (∀ n occ, B₁.resolve n = some occ →
                    ∃ d, (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d ∧ d.Safe) ∧
                  (∀ n d, CFootprint (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1) gLive1 KLive1 n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    ∃ occ, B₁.resolve n = some occ) ∧
                  (∀ sp ∈ fixedSpellings,
                    match gLive1.resolve sp with
                    | none => B₁.support sp = none
                    | some n =>
                      match (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n with
                      | some d =>
                        if d.unsafe_ = false ∧ d.partial_ = false then
                          ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                        else B₁.support sp = none
                      | none => B₁.support sp = none) ∧
                  GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1) gLive1 ∧
                  (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                    (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d →
                    B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                    ¬ ((staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d ∧ L₀.B.resolve n = some occ) →
                    ∃ ind np nf, d.kind = .Constructor ind np nf) ∧
                  (∀ n d, gLive1.resolve `Nat = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Nat = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                      (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                        litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
                  (∀ n d, gLive1.resolve `Nat.zero = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
                  (∀ n d, gLive1.resolve `Nat.succ = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
                  (∀ n d, gLive1.resolve `Bool = some n →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n = some d → d.Safe →
                    (gLive0.resolve `Bool = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d₀ ∧ d₀.Safe) ∨
                    ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                      litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                      litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                      ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) ∧
                  (∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                    litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
                    (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
                      ofL = ofL₀.map (.step .refl)) ∨
                    ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                      litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
                      ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)) ∧
                  (∀ cname op x y r occ rc,
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).ClassIs cname .Definition →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).natOp cname = some op →
                    (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).authorized cname →
                    NativeResult (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1) op x y r →
                    B₁.resolve cname = some occ → B₁.coord occ = some rc →
                    (∃ rc₀, (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs cname .Definition ∧
                      (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op ∧
                      (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname ∧
                      NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r ∧
                      L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                    ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                      denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                      litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                      litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                      (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                      (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                        ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                          denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                      ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) ∧
                  (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                    (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                    {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                    GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl))
                      (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                      sSort c hi ls
                      (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                    GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                      ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) ∧
                  NewIndPropProjOblig (pre₀ := L₀.pre) I) :
      M1EntryStep (inp, T₀)
        (inp', ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩)

/-- The quotient type `Quot` declared from `inp` by `quotient::declare` and `finish_package`: under the
premises of the typed `declareQuotType`, the logical world gains `.quot` and the coupling moves to the new
target. Shared by the typed `declare` and the NDJSON `quot` record. -/
theorem quot_type_step {inp inp1 inp' : parse.Input} {decl : env.Decl} {s : String} {kindStr : Str}
    {T₀ : M1Target} (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupled inp T₀)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K
      (T₀.toLogicalWorld inp hE₀))
    (hroot : inp.root = false) (hdk : decl.kind = .Quot s) (hsEq : s = "type")
    (hStrEq : StdModel.strOfString s = Result.ok kindStr)
    (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (ηeq : Head T₀.ζ (.inductive Eq.sig))
      (hEqBlock : (T₀.E.get ηeq).block = Eq.block)
      (hndNew : decl.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ decl.params.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        decl.params.val hndNew .nil (fun _ => none) decl.ty ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) decl.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node decl.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T₀.E.snoc (.quot ηeq)) T₀.pre.step)
      (hext : BindingTableExtends T₀.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (T₀.E.snoc (.quot ηeq)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E η, T₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.quotTy .here))
      (hBResNew : B₁.resolve decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = decl.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr (T₀.ζ.snoc .quot) 0 0,
          litC (T₀.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = decl.params.val.length),
        ∃ H : HeadSpec (T₀.ζ.snoc .quot) ℓ,
          quotHeadSpec (T₀.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((T₀.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param decl.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ))
      (hPropProj : ∀ hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)),
        PropProjMotiveOK (LogicalWorld.mk _ (T₀.E.snoc (.quot ηeq)) hE₁ T₀.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
    ∃ hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)),
      (ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels) ∧
      Nonempty (Σ' (st : DeclStreamStep (T₀.toCheckedWorld inp hE₀)
          (M1Target.toCheckedWorld ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁)),
        M1InputCoupled inp' ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ ∧
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  have hE₁ : EnvWF (T₀.E.snoc (.quot ηeq)) := .snoc hE₀ (.quot hEqBlock)
  let T₁ : M1Target := ⟨g₁, K₁, _, T₀.E.snoc (.quot ηeq), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  have hAll :
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₁) ∧
      M1InputCoupled inp' T₁ ∧
      ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels := by
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
      hQ, hMk, hEq, _, _, _, _, _, _, _, _, huns, hpart, hnone,
      hnt', _, _, hN3, _, hDK3, hNG3, hNK3, hCkE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
      hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL,
      _, _, hjb', _, hpb', hst', hvw', _, htf', hctx', hgen', hchkInv', hPost⟩ :=
      quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf hdk hStrEq hqd hfp
    have hDeclEqCk : ∀ n, (engineWorld ck6.en).decl n =
        (staticWorld inp.t inp.env inp.context inp.context.known).decl n := fun n => by
      have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
      rw [hEW, staticWorld_decl_eq_rows hCkE3, staticWorld_decl_eq_rows hE]
    obtain ⟨hGkmW, hAuthW, hFootW, hSpellW, hResW, hNatW⟩ :=
      hCkBridge ck6 e3 hCkEnv hCkCtx hKn3 hKnNew3 hCkSt hCkLv hCkNo hCkMe hCkLoc
        ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ hDeclEqCk hDK3 hNG3 hNK3 hExN hExL
    obtain ⟨⟨_, hE'ctx, hok', hlw', hinst', hxN', hxL', _⟩, hMeta⟩ :=
      hPost gCk Ghost.init (hChkInv _ _) hGkmW hAuthW
    have hWACk : WorldAgreesC (engineWorld ck6.en) gCk (CTermNames (engineWorld ck6.en).node decl.ty)
        (LogicalWorld.mk T₀.ζ T₀.E hE₀ T₀.pre T₀.B
          (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
          decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWA₀
        (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        decl.params.val hndNew false false
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk)
        (fun n _ _ hd _ => by rw [← hDeclEqCk n]; exact hd)
        (fun n occ hres => by rw [hDeclEqCk n]; exact hWA₀.resolveSafe n occ hres)
        hFootW hSpellW hGkmW
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW]; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact staticWorld_levels_eval l v h)
        hResW hNatW
    obtain ⟨lv, ty', _, _, _, hTyUniq⟩ := hMeta _ hWACk rfl rfl
    have htyDCk : ExprDenotes T₀.E .all T₀.B (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        decl.params.val hndNew .nil (fun _ => none) decl.ty ty₀ := by
      have h1 := exprDenotes_map_env (bindingTableExtends_self T₀.B)
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk) htyD
      have hmap : Expr.map Sigs.Prefix.refl ty₀ = ty₀ :=
        (Expr.functor decl.params.val.length 0).map_id_apply T₀.ζ ty₀
      change ExprDenotes _ _ _ _ _ _ _ .nil _ _ (Expr.map Sigs.Prefix.refl ty₀) at h1
      rw [hmap] at h1
      exact h1
    have hTy₀ : T₀.E[.nil] ⊢ ty₀ : .sort lv := (hTyUniq ty₀ htyDCk).right
    have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₁) := by
      dsimp only [M1Target.toLogicalWorld] at hWA₀ ⊢
      exact quot_decl_step_type_sound (nNew := decl.name) (dNew := declInfo decl)
        (hndNew := hndNew) (occNew := occNew) (ηeq := ηeq) (ty₀ := ty₀)
        hWA₀ hEqBlock (by unfold declInfo; rw [hdk, hsEq])
        (by exact htyD) (by exact htyP) (by exact hTy₀)
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
        B₁ hext (fun k nd hk => hxN' k nd hk) (fun k v hk => hxL' k v hk)
        hdecInj hcoNew
        (fun n d occ hd hres => by
          rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl⟩
          · exact .inl hOld
          · have hdEq : d = declInfo decl := by
              rw [staticWorld_decl_eq_rows hE'ctx] at hd
              simp [Function.update] at hd; exact hd.symm
            exact .inr ⟨rfl, hdEq, rfl⟩)
        hResolveSafe hResolvesFoot hSpellings hKnown
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedStep hNatStep
        (fun ls hlen => hHeadTy ls hlen)
        (hPropProj hE₁)
    have hxNm : ArenaExtends inp.env.names inp'.env.names := by
      rw [hN3]; exact (hNK3 hE.namesWF).2
    have hSubRows : ∀ n d', rows n = some d' → Function.update rows decl.name (some decl) n = some d' := by
      intro n d' hr
      have hne : n ≠ decl.name := fun heq => by rw [heq, hnone] at hr; cases hr
      simp [Function.update, hne, hr]
    have hStores' := storePool_extend_rows hE'ctx hxN' hxL' hxNm hSubRows
      hst' (by rw [hgen']) (Or.inl hctx') (fun j hj => Or.inl (by rw [hjb'] at hj; exact hj))
      (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
    have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
      intro slot text hsm
      rw [hctx'] at hsm ⊢
      have h0 := hknOK slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hC₁ : M1InputCoupled inp' T₁ := by
      refine ⟨Function.update rows decl.name (some decl), hok', hlw', hinst', hnt', hE'ctx,
        by rw [hctx']; exact hlive, by rw [hctx', hgen']; exact hgenLe, hknOK',
        by rw [hvw']; exact hvwCur, by rw [hvw']; exact hvwLoc, htf', by rw [hpb']; exact hNoPb,
        hStores', hchkInv', ?_, by rw [hjb']; exact hJobsGenUniq, ?_⟩
      · intro job hj
        rw [hjb'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows decl.name (some decl)) :=
          envOK_change_ctx hE'ctx (fun text n hrt hres => by
            have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
              unfold synthetic.resolve at hres ⊢
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hxNm n.val text (h8.reservedNamed text n hrt hres0))
        exact ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen']; exact h5, by rw [hctx']; exact h6, hknJ', hEJ'⟩
      · intro n d' hr hu hp
        by_cases hne : n = decl.name
        · subst hne; exact Or.inl ⟨occNew, hBResNew⟩
        · simp only [Function.update, hne] at hr
          rcases hCov n d' hr hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
          · exact Or.inl ⟨occ, hext.resolve_mono n occ hocc⟩
          · exact Or.inr ⟨j, by rw [hjb']; exact hj, hjn⟩
    exact ⟨hWA1, hC₁, hxN', hxL'⟩
  exact ⟨hE₁, ⟨hAll.2.2.1, hAll.2.2.2⟩, ⟨⟨⟨.step .refl, rfl, fun _ => hAll.1⟩, hAll.2.1, .step .refl trivial⟩⟩⟩


/-- A member of the quotient package (`Quot.mk`, `Quot.lift`, `Quot.ind`) declared from `inp` by
`quotient::declare` and `finish_package`: under the premises of the typed `declareQuotMember`, the coupling
moves to the new target over the same logical environment. Shared by the typed `declare` and the NDJSON
`quot` record. -/
theorem quot_member_step {inp inp1 inp' : parse.Input} {dName : U32} {dParams : alloc.vec.Vec U32} {dTy : U32}
    {dKind : env.Kind} {dUns dPart : Bool} {dId : Option (alloc.sync.Arc env.Identity)} {s : String} {kindStr : Str}
    {T₀ : M1Target} (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupled inp T₀)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K
      (T₀.toLogicalWorld inp hE₀))
    (hroot : inp.root = false) (hdk : dKind = .Quot s) (hksToS : kindStr = toStr s)
    (hStrEq : StdModel.strOfString s = Result.ok kindStr)
    (hqd : quotient.declare inp ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩ kindStr = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (η : Head T₀.ζ .quot) (rcNew : RoleCoord (ζ := T₀.ζ))
      (hqRole : ∀ s, (kindStr = toStr s →
        (s = "type" → rcNew = .quotTy η) ∧ (s = "ctor" → rcNew = .quotMk η) ∧
        (s = "lift" → rcNew = .quotLift η) ∧ (s = "ind" → rcNew = .quotInd η)))
      (hrcKind : ∃ qk : KQuotKind,
        (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
        (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
      (hndNew : dParams.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T₀.ζ dParams.val.length 0)
      (htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        dParams.val hndNew .nil (fun _ => none) dTy ty₀)
      (htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) dTy ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node dTy) n → W.decl n = some d → d.Safe →
          ∃ occ, T₀.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T₀.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T₀.B.resolve n = some occ ∧ T₀.B.support sp = some occ
              else T₀.B.support sp = none
            | none => T₀.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T₀.B.resolve cname = some occ → T₀.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable T₀.E T₀.pre)
      (hext : BindingTableExtends T₀.B B₁ .refl)
      (hdecInj : ∀ {ι : IndSig} (ηi : Head T₀.ζ (.inductive ι))
        (dec₁ : IndBlockDecor T₀.E (ηi.map .refl)),
        B₁.indDecor (ηi.map .refl) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T₀.E ηi, T₀.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
      (hcoNew : B₁.coord occNew = some rcNew)
      (hBResNew : B₁.resolve dName = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T₀.B.resolve n = some occ) ∨
        (n = dName ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T₀.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr T₀.ζ 0 0,
          litC T₀.E B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T₀.ζ 0 0, litC T₀.E T₀.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map .refl))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T₀.B.resolve cname = some occ ∧ T₀.B.coord occ = some rc₀ ∧ rc = rc₀.map .refl)
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dParams.val.length) (qk : KQuotKind),
        ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
         (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
        ∃ H : HeadSpec T₀.ζ ℓ,
          quotHeadSpec T₀.E η qk ls = some H ∧
          (T₀.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param dParams.val.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    (ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels) ∧
    Nonempty (Σ' (st : DeclStreamStep (T₀.toCheckedWorld inp hE₀)
        (M1Target.toCheckedWorld ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₀)),
      M1InputCoupled inp' ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩ ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  let decl : env.Decl := ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩
  let T₁ : M1Target := ⟨g₁, K₁, T₀.ζ, T₀.E, T₀.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩
  have hAll :
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₀) ∧
      M1InputCoupled inp' T₁ ∧
      ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels := by
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
      hQ, hMk, hEq, _, _, _, _, _, _, _, _, huns, hpart, hnone,
      hnt', _, _, hN3, _, hDK3, hNG3, hNK3, hCkE3, hKn3, hKnNew3, hCkEnv, hCkCtx,
      hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL,
      _, _, hjb', _, hpb', hst', hvw', _, htf', hctx', hgen', hchkInv', hPost⟩ :=
      quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf hdk hStrEq hqd hfp
    have hDeclEqCk : ∀ n, (engineWorld ck6.en).decl n =
        (staticWorld inp.t inp.env inp.context inp.context.known).decl n := fun n => by
      have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
      rw [hEW, staticWorld_decl_eq_rows hCkE3, staticWorld_decl_eq_rows hE]
    obtain ⟨hGkmW, hAuthW, hFootW, hSpellW, hResW, hNatW⟩ :=
      hCkBridge ck6 e3 hCkEnv hCkCtx hKn3 hKnNew3 hCkSt hCkLv hCkNo hCkMe hCkLoc
        ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ hDeclEqCk hDK3 hNG3 hNK3 hExN hExL
    obtain ⟨⟨_, hE'ctx, hok', hlw', hinst', hxN', hxL', _⟩, hMeta⟩ :=
      hPost gCk Ghost.init (hChkInv _ _) hGkmW hAuthW
    have hWACk : WorldAgreesC (engineWorld ck6.en) gCk (CTermNames (engineWorld ck6.en).node dTy)
        (LogicalWorld.mk T₀.ζ T₀.E hE₀ T₀.pre T₀.B
          (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
          dParams.val hndNew false false) :=
      worldAgreesC_retarget hWA₀
        (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        dParams.val hndNew false false
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk)
        (fun n _ _ hd _ => by rw [← hDeclEqCk n]; exact hd)
        (fun n occ hres => by rw [hDeclEqCk n]; exact hWA₀.resolveSafe n occ hres)
        hFootW hSpellW hGkmW
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun e nd h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW]; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact h)
        (fun l v h => by
          have hEW := engineWorld_eq_staticWorld (en := ck6.en) rfl hCkEnv hCkCtx rfl
          rw [hEW] at h; exact staticWorld_levels_eval l v h)
        hResW hNatW
    obtain ⟨lv, ty', _, _, _, hTyUniq⟩ := hMeta _ hWACk rfl rfl
    have htyDCk : ExprDenotes T₀.E .all T₀.B (arenaCell ck6.en.t.scope.nodes) (arenaCell ck6.en.t.u.levels)
        dParams.val hndNew .nil (fun _ => none) dTy ty₀ := by
      have h1 := exprDenotes_map_env (bindingTableExtends_self T₀.B)
        (fun k nd hk => hExN k nd hk) (fun k v hk => hExL k v hk) htyD
      have hmap : Expr.map Sigs.Prefix.refl ty₀ = ty₀ :=
        (Expr.functor dParams.val.length 0).map_id_apply T₀.ζ ty₀
      change ExprDenotes _ _ _ _ _ _ _ .nil _ _ (Expr.map Sigs.Prefix.refl ty₀) at h1
      rw [hmap] at h1
      exact h1
    have hTy₀ : T₀.E[.nil] ⊢ ty₀ : .sort lv := (hTyUniq ty₀ htyDCk).right
    have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        g₁ K₁ (T₁.toLogicalWorld inp' hE₀) := by
      exact quot_decl_step_member_sound (L₀ := T₀.toLogicalWorld inp hE₀) (nNew := dName) (dNew := declInfo decl)
        (hndNew := hndNew) (occNew := occNew) (q := s) (η := η) (rcNew := rcNew)
        (ty₀ := ty₀) hWA₀ (by unfold declInfo; dsimp only [decl]; rw [hdk])
        (hqRole s hksToS) hrcKind htyD htyP hTy₀
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
        B₁ hext (fun k nd hk => hxN' k nd hk) (fun k v hk => hxL' k v hk)
        hdecInj hcoNew
        (fun n d occ hd hres => by
          rcases hDeclNew n d occ hd hres with hOld | ⟨rfl, rfl⟩
          · exact .inl hOld
          · have hdEq : d = declInfo decl := by
              rw [staticWorld_decl_eq_rows hE'ctx] at hd
              simp [Function.update] at hd; exact hd.symm
            exact .inr ⟨rfl, hdEq, rfl⟩)
        hResolveSafe hResolvesFoot hSpellings hKnown
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedStep hNatStep
        (fun ls hlen qk hqk => hHeadTy ls hlen qk hqk)
    have hxNm : ArenaExtends inp.env.names inp'.env.names := by
      rw [hN3]; exact (hNK3 hE.namesWF).2
    have hSubRows : ∀ n d', rows n = some d' → Function.update rows dName (some decl) n = some d' := by
      intro n d' hr
      have hne : n ≠ dName := fun heq => by rw [heq, hnone] at hr; cases hr
      simp [Function.update, hne, hr]
    have hStores' := storePool_extend_rows hE'ctx hxN' hxL' hxNm hSubRows
      hst' (by rw [hgen']) (Or.inl hctx') (fun j hj => Or.inl (by rw [hjb'] at hj; exact hj))
      (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
    have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
      intro slot text hsm
      rw [hctx'] at hsm ⊢
      have h0 := hknOK slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hC₁ : M1InputCoupled inp' T₁ := by
      refine ⟨Function.update rows dName (some decl), hok', hlw', hinst', hnt', hE'ctx,
        by rw [hctx']; exact hlive, by rw [hctx', hgen']; exact hgenLe, hknOK',
        by rw [hvw']; exact hvwCur, by rw [hvw']; exact hvwLoc, htf', by rw [hpb']; exact hNoPb,
        hStores', hchkInv', ?_, by rw [hjb']; exact hJobsGenUniq, ?_⟩
      · intro job hj
        rw [hjb'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows dName (some decl)) :=
          envOK_change_ctx hE'ctx (fun text n hrt hres => by
            have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
              unfold synthetic.resolve at hres ⊢
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hxNm n.val text (h8.reservedNamed text n hrt hres0))
        exact ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen']; exact h5, by rw [hctx']; exact h6, hknJ', hEJ'⟩
      · intro n d' hr hu hp
        by_cases hne : n = dName
        · subst hne; exact Or.inl ⟨occNew, hBResNew⟩
        · simp only [Function.update, decl, hne] at hr
          rcases hCov n d' hr hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
          · exact Or.inl ⟨occ, hext.resolve_mono n occ hocc⟩
          · exact Or.inr ⟨j, by rw [hjb']; exact hj, hjn⟩
    exact ⟨hWA1, hC₁, hxN', hxL'⟩
  exact ⟨⟨hAll.2.2.1, hAll.2.2.2⟩, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2.1, .refl⟩⟩⟩

/-- `flush` with no queued job (`parse.rs:2079-2083`) keeps the coupling with the flush name tables, the
interning table and the name keys, and leaves the logical world where it was. -/
theorem flush_empty_stepF {inp inp' : parse.Input} {T : M1Target}
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hEmpty : inp.jobs.val = [])
    (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
    (hE₀ : EnvWF T.E) (hC₀ : M1InputCoupledF inp T)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀)) :
    (inp'.env.name_intern = inp.env.name_intern ∧
      ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    Nonempty (Σ' (st : DeclStreamStep (T.toCheckedWorld inp hE₀) (T.toCheckedWorld inp' hE₀)),
      M1InputCoupledF inp' T ∧ Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  have hAll :
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        T.g T.K (T.toLogicalWorld inp' hE₀) ∧
      M1InputCoupledF inp' T ∧
      (inp'.env.name_intern = inp.env.name_intern ∧
        ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) := by
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨_, htf', hjb', _, hpb', hvw', _, hctx', hgen', hchk', hok', hlw', hinst',
      hcn', _, hcl', _, _, hni', _, hcnE', hckE', hntF', hE', hStores', _⟩ :=
      flush_metalean_sound (gOf := fun _ => T.g) hPool hCatch hArcGetMut hMapErrOk
        hok hlw hinst hnt hE hNoPb hStores
        (fun j hj => by rw [hEmpty] at hj; cases hj)
        (fun j hj => by rw [hEmpty] at hj; cases hj)
        (fun j hj => by rw [hEmpty] at hj; cases hj)
        (fun j hj => by rw [hEmpty] at hj; cases hj)
        (fun j hj => by rw [hEmpty] at hj; cases hj)
        (fun j hj => by rw [hEmpty] at hj; cases hj)
        (fun j hj => by rw [hEmpty] at hj; cases hj) hRust
    have hWEq : staticWorld inp'.t inp'.env inp'.context inp'.context.known =
        staticWorld inp.t inp.env inp.context inp.context.known := by
      rw [hctx']
      exact staticWorld_congr_env_cells hlive hE (by rw [← hctx']; exact hE') hcn' hcl' hcnE' hckE'
    have hL₀Eq : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
      unfold M1Target.toLogicalWorld
      congr 1
      · funext k; exact hcn' k
      · funext k; exact hcl' k
    have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        T.g T.K (T.toLogicalWorld inp' hE₀) := by
      rw [hWEq, hL₀Eq]; exact hWA₀
    have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
      intro slot text hsm
      rw [hctx'] at hsm ⊢
      have h0 := hknOK slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    have hC₁ : M1InputCoupledF inp' T := by
      refine ⟨rows, hok', hlw', hinst', hntF', hE', (by rw [hctx']; exact hlive),
        (by rw [hctx', hgen']; exact hgenLe), hknOK', (by rw [hvw']; exact hvwCur),
        (by rw [hvw']; exact hvwLoc), htf', hpb', hStores', (by rw [hchk']; exact hChkInv),
        (fun j hj => by rw [hjb'] at hj; cases hj),
        (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1),
        (fun n d hr hu hp => ?_)⟩
      rcases hCov n d hr hu hp with hRes | ⟨j, hj, _⟩
      · exact Or.inl hRes
      · rw [hEmpty] at hj; cases hj
    exact ⟨hWA1, hC₁, hni', hckE'⟩
  exact ⟨hAll.2.2, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2.1, .refl⟩⟩⟩


#print axioms flush_empty_stepF

/-- `flush` of a batch (`parse.rs:2079-2083`) keeps the coupling with the flush name tables, the interning table
and the name keys, and moves the logical world by the batch's admission. -/
theorem flush_batch_stepF {inp inp' : parse.Input} {T₀ T₁ : M1Target}
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (gOf : synthetic.Context → GenContextC)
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
    (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
    (admit : FlushBatchAdmit inp' gOf inp.jobs.val T₀ T₁)
    (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupledF inp T₀)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K
      (T₀.toLogicalWorld inp hE₀)) :
    (inp'.env.name_intern = inp.env.name_intern ∧
      ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    ∃ (hE₁ : EnvWF T₁.E),
      Nonempty (Σ' (st : DeclStreamStep (T₀.toCheckedWorld inp hE₀) (T₁.toCheckedWorld inp' hE₁)),
        M1InputCoupledF inp' T₁ ∧ Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  have hFlushPrep :
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known =
        staticWorld inp.t inp.env inp.context inp.context.known) ∧
      (T₀.toLogicalWorld inp' hE₀ = T₀.toLogicalWorld inp hE₀) ∧
      (∀ job ∈ inp.jobs.val,
        GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)) ∧
      (∀ job ∈ inp.jobs.val,
        DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
          (gOf job.context) job.decl job.value job.«theorem») ∧
      ((∀ n occ, T₀.B.resolve n = some occ → T₁.B.resolve n = some occ) →
        (∀ j ∈ inp.jobs.val, ∃ occ, T₁.B.resolve j.decl.name = some occ) →
        M1InputCoupledF inp' T₁) ∧
      (inp'.env.name_intern = inp.env.name_intern ∧
        ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) := by
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨_, htf', hjb', _, hpb', hvw', _, hctx', hgen', hchk', hok', hlw', hinst',
      hcn', _, hcl', _, _, hni', _, hcnE', hckE', hntF', hE', hStores', hJobsSoundIdx⟩ :=
      flush_metalean_sound (gOf := gOf) hPool hCatch hArcGetMut hMapErrOk
        hok hlw hinst hnt hE hNoPb hStores
        (fun j hj => (hJobsInv j hj).1)
        hJobsKindOrName
        (fun j hj => ⟨(hJobsInv j hj).2.2.2.1, (hJobsInv j hj).2.2.2.2.1, (hJobsInv j hj).2.2.2.2.2.1⟩)
        (fun j hj => (hJobsInv j hj).2.2.2.2.2.2.1)
        (fun j hj => (hJobsInv j hj).2.2.2.2.2.2.2)
        hJobsGenUniq hJobsWorld hRust
    have hWEq : staticWorld inp'.t inp'.env inp'.context inp'.context.known =
        staticWorld inp.t inp.env inp.context inp.context.known := by
      rw [hctx']
      exact staticWorld_congr_env_cells hlive hE (by rw [← hctx']; exact hE') hcn' hcl' hcnE' hckE'
    have hL₀Eq : T₀.toLogicalWorld inp' hE₀ = T₀.toLogicalWorld inp hE₀ := by
      unfold M1Target.toLogicalWorld
      congr 1
      · funext k; exact hcn' k
      · funext k; exact hcl' k
    have hJobsGkm' : ∀ job ∈ inp.jobs.val,
        GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context) := by
      intro job hj
      have hEj0 := (hJobsInv job hj).2.2.2.2.2.2.2
      have hEj' : EnvOK inp'.t inp'.env job.context rows :=
        envOK_change_ctx hE' (fun text n hrt hres => by
          have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
            unfold synthetic.resolve at hres ⊢
            simp only [(hJobsInv job hj).2.2.2.1, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
          rw [hcnE']; exact hEj0.reservedNamed text n hrt hres0)
      rw [staticWorld_congr_env_cells (hJobsInv job hj).2.2.2.1 hEj0 hEj' hcn' hcl' hcnE' hckE']
      exact (hJobsWorld job hj).2
    have hJobsSoundMem : ∀ job ∈ inp.jobs.val,
        DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
          (gOf job.context) job.decl job.value job.«theorem» := by
      intro job hj
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
      exact hJobsSoundIdx idx hidx
    have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
      intro slot text hsm
      rw [hctx'] at hsm ⊢
      have h0 := hknOK slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
    refine ⟨hWEq, hL₀Eq, hJobsGkm', hJobsSoundMem, fun hResMono hCovBatch => ?_, hni', hckE'⟩
    refine ⟨rows, hok', hlw', hinst', hntF', hE', (by rw [hctx']; exact hlive),
      (by rw [hctx', hgen']; exact hgenLe), hknOK', (by rw [hvw']; exact hvwCur),
      (by rw [hvw']; exact hvwLoc), htf', hpb', hStores', (by rw [hchk']; exact hChkInv),
      (fun j hj => by rw [hjb'] at hj; cases hj),
      (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1),
      (fun n d hr hu hp => ?_)⟩
    rcases hCov n d hr hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
    · exact Or.inl ⟨occ, hResMono n occ hocc⟩
    · subst hjn; exact Or.inl (hCovBatch j hj)
  have hWA0' : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      T₀.g T₀.K (T₀.toLogicalWorld inp' hE₀) := by
    rw [hFlushPrep.1, hFlushPrep.2.1]; exact hWA₀
  let ⟨hE₁, stBatch, hSuppBatch, hResMono, hCovBatch⟩ :=
    admit.run hE₀ hWA0' hFlushPrep.2.2.1 hFlushPrep.2.2.2.1
  let hStPre : DeclStreamStep (T₀.toCheckedWorld inp hE₀) (T₀.toCheckedWorld inp' hE₀) :=
    { stepPre := .refl
      preEq := Category.comp_id _
      preserves := fun hW => by dsimp only [M1Target.toCheckedWorld] at hW ⊢; rw [hFlushPrep.1, hFlushPrep.2.1]; exact hW }
  let hSt : DeclStreamStep (T₀.toCheckedWorld inp hE₀) (T₁.toCheckedWorld inp' hE₁) :=
    declStreamStep_comp hStPre stBatch
  exact ⟨hFlushPrep.2.2.2.2.2, hE₁, ⟨⟨hSt, hFlushPrep.2.2.2.2.1 hResMono hCovBatch, forallEnv_comp_local .refl hSuppBatch⟩⟩⟩


#print axioms flush_batch_stepF

/-- **Compilation of every `M1EntryStep` into `EnvWF` + `DeclStreamStep` + `M1InputCoupled`
+ `ForallEnv (StepOK Entry.SetSupported)`:** calls §2 (`input_str_name_sound`, `input_num_name_sound`,
`input_level_sound`, `input_node_sound`, `worldAgreesC_of_builder_step`), §3 (`flush_metalean_sound`,
`FlushBatchAdmit.run`), and §4 (`declare_ok_dispatch`, `input_install_safe_ok`,
`quotient_declare_entry_sound`, `inductive_declare_entry_sound`) directly, deriving `EnvWF`,
`DeclStreamStep`, `WorldAgreesC`, and `M1InputCoupled` from the entry-point calls and the explicit
side-conditions recorded on `M1EntryStep`. -/
theorem M1EntryStep.toDeclStep {p₀ p₁ : parse.Input × M1Target}
    (step : M1EntryStep p₀ p₁) (hE₀ : EnvWF p₀.2.E)
    (hC₀ : M1InputCoupled p₀.1 p₀.2)
    (hWA₀ : WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀)) :
    ∃ (hE₁ : EnvWF p₁.2.E),
      Nonempty (Σ' (st : DeclStreamStep (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁)),
        M1InputCoupled p₁.1 p₁.2 ∧
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  cases step with
  | @strName inp inp' pre n part T hRust hAuthEq hStoreAuth =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', hDK, hNG, hNK, hNC, hxNm, hnt', hE', _⟩ := input_str_name_sound hnt hE hRust
      have htEq : inp'.t = inp.t := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
        rw [staticWorld_decl_eq_rows (by rw [hctxEq]; exact hE'), staticWorld_decl_eq_rows hE]
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := by
        intro m op hdne hnop
        rw [hDeclEq m, staticWorld_decl_eq_rows hE] at hdne
        cases hr : rows m with
        | none => rw [hr] at hdne; exact (hdne rfl).elim
        | some d =>
          have hmLt : m.val < arenaLen inp.env.names := hE.rowsNamed m d hr
          obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
          have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp'.env.names (UScalar.cast .Usize m) =
              verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp.env.names (UScalar.cast .Usize m) := by
            unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
            have hg0 : verified_arena.Arena.try_get inp.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE.namesWF, arenaCell_eq_append hE.namesWF]
            have hg1 : verified_arena.Arena.try_get inp'.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp'.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE'.namesWF, arenaCell_eq_append hE'.namesWF]
            unfold verified_arena.Arena.try_get at hg0 hg1
            simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
            rw [hg0, hg1]
            have hc0 : arenaCell inp.env.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
            rw [hc0, hxNm _ _ hc0]
          dsimp only [staticWorld] at hnop ⊢
          split at hnop
          · rename_i h1
            have hEqOp : h1.choose = op := Option.some.inj hnop
            obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
            obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
            obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
            obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
            rw [hIdxEq] at ha1
            have hs1' : (do
              let a ← env.Environment.impl.names inp.env
              let i ← lift (UScalar.cast .Usize m)
              let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
              Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
              rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs1
            split
            · rename_i h0
              obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
              rw [hs1'] at hs0'
              cases Result.ok_injective hs0'
              rw [hnat1] at hnat0
              rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
            · rename_i h0
              exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
          · cases hnop
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g := by
        rw [hctxEq]; cases hWA₀.knownMatch; constructor <;> assumption
      have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [htEq]; exact ArenaExtends.refl _
      have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [htEq]; exact ArenaExtends.refl _
      have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) (ctx := inp.context)
        (kn := inp.context.known) hE hWA₀ rfl rfl
        (by simpa [hctxEq] using hDeclEq) (by simpa [hctxEq] using hAuthEq)
        (by simpa [hctxEq] using hNatOpEq) hxN hxL (by simpa [hctxEq] using hkm₁)
      have hC₁ : M1InputCoupled inp' T := by
        have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
          intro slot text hsm
          rw [hctxEq] at hsm ⊢
          have h0 := hknOK slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
        have hStores' := storePool_extend_rows hE'ctx hxN hxL hxNm (fun _ _ h => h)
          (by rw [hinp']) (by rw [hinp']) (Or.inl hctxEq) (fun j hj => Or.inl (by rw [hinp'] at hj; exact hj))
          (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
        refine ⟨rows, by rw [htEq]; exact hok, by rw [htEq]; exact hlw, by rw [htEq]; exact hinst,
          hnt', hE'ctx, by rw [hctxEq]; exact hlive,
          by rw [hinp']; exact hgenLe, hknOK', by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', by rw [hinp']; exact hChkInv, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6, hknJ',
          (by rw [htEq]; exact h8.intern hDK hNG hNK hNC)⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @numName inp inp' pre n part T hRust hAuthEq hStoreAuth =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', hDK, hNG, hNK, hNC, hxNm, hnt', hE', _⟩ := input_num_name_sound hnt hE hRust
      have htEq : inp'.t = inp.t := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
        rw [staticWorld_decl_eq_rows (by rw [hctxEq]; exact hE'), staticWorld_decl_eq_rows hE]
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := by
        intro m op hdne hnop
        rw [hDeclEq m, staticWorld_decl_eq_rows hE] at hdne
        cases hr : rows m with
        | none => rw [hr] at hdne; exact (hdne rfl).elim
        | some d =>
          have hmLt : m.val < arenaLen inp.env.names := hE.rowsNamed m d hr
          obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
          have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp'.env.names (UScalar.cast .Usize m) =
              verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp.env.names (UScalar.cast .Usize m) := by
            unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
            have hg0 : verified_arena.Arena.try_get inp.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE.namesWF, arenaCell_eq_append hE.namesWF]
            have hg1 : verified_arena.Arena.try_get inp'.env.names (UScalar.cast .Usize m) =
                Result.ok (arenaCell inp'.env.names (UScalar.cast .Usize m).val) := by
              rw [arena_try_get_eq_append _ hE'.namesWF, arenaCell_eq_append hE'.namesWF]
            unfold verified_arena.Arena.try_get at hg0 hg1
            simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
            rw [hg0, hg1]
            have hc0 : arenaCell inp.env.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
            rw [hc0, hxNm _ _ hc0]
          dsimp only [staticWorld] at hnop ⊢
          split at hnop
          · rename_i h1
            have hEqOp : h1.choose = op := Option.some.inj hnop
            obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
            obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
            obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
            obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
            rw [hIdxEq] at ha1
            have hs1' : (do
              let a ← env.Environment.impl.names inp.env
              let i ← lift (UScalar.cast .Usize m)
              let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
              Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
              rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs1
            split
            · rename_i h0
              obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
              rw [hs1'] at hs0'
              cases Result.ok_injective hs0'
              rw [hnat1] at hnat0
              rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
            · rename_i h0
              exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
          · cases hnop
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g := by
        rw [hctxEq]; cases hWA₀.knownMatch; constructor <;> assumption
      have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [htEq]; exact ArenaExtends.refl _
      have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [htEq]; exact ArenaExtends.refl _
      have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) (ctx := inp.context)
        (kn := inp.context.known) hE hWA₀ rfl rfl
        (by simpa [hctxEq] using hDeclEq) (by simpa [hctxEq] using hAuthEq)
        (by simpa [hctxEq] using hNatOpEq) hxN hxL (by simpa [hctxEq] using hkm₁)
      have hC₁ : M1InputCoupled inp' T := by
        have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
          intro slot text hsm
          rw [hctxEq] at hsm ⊢
          have h0 := hknOK slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
        have hStores' := storePool_extend_rows hE'ctx hxN hxL hxNm (fun _ _ h => h)
          (by rw [hinp']) (by rw [hinp']) (Or.inl hctxEq) (fun j hj => Or.inl (by rw [hinp'] at hj; exact hj))
          (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
        refine ⟨rows, by rw [htEq]; exact hok, by rw [htEq]; exact hlw, by rw [htEq]; exact hinst,
          hnt', hE'ctx, by rw [hctxEq]; exact hlive,
          by rw [hinp']; exact hgenLe, hknOK', by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', by rw [hinp']; exact hChkInv, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        have hknJ' : KnownOK inp'.env job.context job.context.known := by
          intro slot text hsm
          have h0 := h7 slot text hsm
          unfold synthetic.resolve at h0 ⊢
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6, hknJ',
          (by rw [htEq]; exact h8.intern hDK hNG hNK hNC)⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @level inp inp' lv idx T hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', ht', hok', hlw', hinst', hxL, _, hE'⟩ := input_level_sound hok hlw hinst hE hRust
      have hevEq : inp'.env = inp.env := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have hscEq : inp'.t.scope = inp.t.scope := by rw [ht']
      have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [hscEq]; exact ArenaExtends.refl _
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun _ => by rw [hevEq]; rfl
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp.context inp.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := fun _ _ _ hn => by
        rw [hevEq] at hn; exact hn
      have hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).authorized m =
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized m := fun m => by
        simp only [staticWorld, hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env inp.context rows m hok hlw hE hxN hxL]
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.g := by
        cases hWA₀.knownMatch; constructor <;> assumption
      have hWBuild := worldAgreesC_of_builder_step hE hWA₀ rfl rfl hDeclEq hAuthEq hNatOpEq hxN hxL hkm₁
      have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
      have hStores' : ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s := by
        intro s hs
        rw [hinp'] at hs
        rcases hStores s hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
        · exact Or.inl hNone
        · have hcE' : EnvOK inp'.t inp'.env ctx rows := by
            rw [hevEq]; exact hcE.grow hxN hlw.mem hlw'.mem hxL
          have hWE := worldExtends_staticWorld_dead hcE hcE' hxN hxL (by rw [hevEq]; exact ArenaExtends.refl _)
            (fun _ _ h => h) (fun m hm => by
              rw [hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env ctx rows m hok hlw hcE hxN hxL]; exact hm)
          exact Or.inr ⟨ctx, G, hsgen, hclive, by rw [hinp']; exact hcgen,
            by rw [hctxEq]; exact hcctx, by rw [hinp']; exact hcjb,
            by rw [hevEq]; exact hckn, hcE',
            by rw [hevEq]; exact hcinv.mono_world (by rw [hevEq] at hWE; exact hWE), hcloc⟩
      have hC₁ : M1InputCoupled inp' T := by
        refine ⟨rows, hok', hlw', hinst', by rw [hevEq]; exact hnt,
          hE'ctx, by rw [hctxEq]; exact hlive, by rw [hinp']; exact hgenLe,
          by rw [hevEq, hctxEq]; exact hknOK, by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', by rw [hinp']; exact hChkInv, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6,
          by rw [hevEq]; exact h7,
          by rw [hevEq]; exact h8.grow hxN hlw.mem hlw'.mem hxL⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @node inp inp' nd idx raw T hraw hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          T.g T.K (T.toLogicalWorld inp' hE₀) ∧
        M1InputCoupled inp' T := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨hinp', ht', hok', hlw', hinst', hxN, _, _, hE'⟩ := input_node_sound hok hlw hinst hE hraw hRust
      have hevEq : inp'.env = inp.env := by rw [hinp']
      have hctxEq : inp'.context = inp.context := by rw [hinp']
      have huEq : inp'.t.u = inp.t.u := by rw [ht']
      have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [huEq]; exact ArenaExtends.refl _
      have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
          (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun _ => by rw [hevEq]; rfl
      have hNatOpEq : ∀ m op,
          (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m ≠ none →
          (staticWorld inp'.t inp'.env inp.context inp.context.known).natOp m = some op →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp m = some op := fun _ _ _ hn => by
        rw [hevEq] at hn; exact hn
      have hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).authorized m =
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized m := fun m => by
        simp only [staticWorld, hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env inp.context rows m hok hlw hE hxN hxL]
      have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.g := by
        cases hWA₀.knownMatch; constructor <;> assumption
      have hWBuild := worldAgreesC_of_builder_step hE hWA₀ rfl rfl hDeclEq hAuthEq hNatOpEq hxN hxL hkm₁
      have hE'ctx : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctxEq]; exact hE'
      have hStores' : ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s := by
        intro s hs
        rw [hinp'] at hs
        rcases hStores s hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
        · exact Or.inl hNone
        · have hcE' : EnvOK inp'.t inp'.env ctx rows := by
            rw [hevEq]; exact hcE.grow hxN hlw.mem hlw'.mem hxL
          have hWE := worldExtends_staticWorld_dead hcE hcE' hxN hxL (by rw [hevEq]; exact ArenaExtends.refl _)
            (fun _ _ h => h) (fun m hm => by
              rw [hevEq, nativeAuthorizedFrame inp.t inp'.t inp.env ctx rows m hok hlw hcE hxN hxL]; exact hm)
          exact Or.inr ⟨ctx, G, hsgen, hclive, by rw [hinp']; exact hcgen,
            by rw [hctxEq]; exact hcctx, by rw [hinp']; exact hcjb,
            by rw [hevEq]; exact hckn, hcE',
            by rw [hevEq]; exact hcinv.mono_world (by rw [hevEq] at hWE; exact hWE), hcloc⟩
      have hC₁ : M1InputCoupled inp' T := by
        refine ⟨rows, hok', hlw', hinst', by rw [hevEq]; exact hnt,
          hE'ctx, by rw [hctxEq]; exact hlive, by rw [hinp']; exact hgenLe,
          by rw [hevEq, hctxEq]; exact hknOK, by rw [hinp']; exact hvwCur,
          by rw [hinp']; exact hvwLoc, by rw [hinp']; exact htf, by rw [hinp']; exact hNoPb,
          hStores', by rw [hinp']; exact hChkInv, ?_, by rw [hinp']; exact hJobsGenUniq,
          by rw [hinp']; exact hCov⟩
        intro job hj
        rw [hinp'] at hj
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
        exact ⟨h1, h2, h3, h4, by rw [hinp']; exact h5, by rw [hctxEq]; exact h6,
          by rw [hevEq]; exact h7,
          by rw [hevEq]; exact h8.grow hxN hlw.mem hlw'.mem hxL⟩
      exact ⟨by simpa [M1Target.toLogicalWorld, hctxEq] using hWBuild.1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @declareIdentical inp inp' d T hMapErr1 hIdent hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hEq : inp' = inp := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hvwCur, _⟩ := hC₀
      obtain ⟨_, _, _, _, hCases⟩ := declare_ok_dispatch hMapErr1 hvwCur hRust
      rcases hCases with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · rfl
      · rw [hIdent] at hbad; cases Result.ok_injective hbad
    subst hEq
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, id⟩, hC₀, .refl⟩⟩⟩
  | @declareConst inp inp' d T hMapErr1 hSafeDecl hNoSubmit hFresh hRust
      g₁ hResolvesFoot hSpellings hKnown hReservedStep hNatStep hStoreAuth =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hAll :
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) ∧
        M1InputCoupled inp' { T with g := g₁ } := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      obtain ⟨_, htfOut, _, _, hCases⟩ := declare_ok_dispatch hMapErr1 hvwCur hRust
      rcases hCases with ⟨hid, _⟩ | ⟨_, hArm⟩
      · rw [hFresh] at hid; cases Result.ok_injective hid
      · -- Extract the safe `parse.Input.install` call from the 4 safe const arms of `DeclareArm`:
        have hInstCall : ∃ (d0 : env.Decl) (valOpt : Option U32) (thm fp : Bool),
            d0.unsafe_ = false ∧ d0.«partial» = false ∧
            (d0.kind = .Axiom ∨ (∃ v hints, d0.kind = .Definition v hints ∧ valOpt = some v) ∨ d0.kind = .Opaque) ∧
            d0.name.val < arenaLen inp.env.names ∧
            parse.Input.install inp d0 valOpt thm fp = Result.ok (.Ok (), inp') := by
          rcases hSafeDecl with ⟨sig, rfl⟩ | ⟨sig, val, hints, rfl⟩ | ⟨sig, val, rfl⟩ | ⟨sig, val, rfl⟩
          · obtain ⟨d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, none, false, false, hu, hp, .inl hk, arenaCell_some_lt hE.namesWF hnm, hinstC⟩
          · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, some val, false, false, hu, hp, .inr (.inl ⟨val, hints, hk, rfl⟩),
              arenaCell_some_lt hE.namesWF hnm, hinstC⟩
          · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, some val, true, true, hu, hp, .inr (.inr hk),
              arenaCell_some_lt hE.namesWF hnm, hinstC⟩
          · obtain ⟨_, d0, hsig, hinstC⟩ := hArm
            obtain ⟨_, _, _, hk, hu, hp, _, ⟨_, hnm⟩, _, _⟩ := signature_into_decl_ok hsig
            exact ⟨d0, some val, false, false, hu, hp, .inr (.inr hk),
              arenaCell_some_lt hE.namesWF hnm, hinstC⟩
        obtain ⟨d0, valOpt, thm, fp, huns0, hpart0, hkind0, hnamed0, hinstC⟩ := hInstCall
        obtain ⟨hNone0, _, _, d1, inpMid, lim, hd1Name, _, _, _, hd1Uns, hd1Part,
          htM, hchkM, hpdM, hpbM, hstM, hvwM, htrM, htfM, hdefM,
          henN, henNM, henNK, henNI, hntM, hliveM, hgenStepM, hknOKM, _, hEM, hjbM, hNoAutoOrSub⟩ :=
          input_install_safe_ok hok hnt hE hlive hknOK hvwLoc ⟨huns0, hpart0⟩ hkind0 hnamed0 hinstC
        have hinp'Eq : inp' = { inpMid with count := inp'.count } := by
          rcases hNoAutoOrSub with heq | ⟨hdefFalse, hgeBatch, _⟩
          · exact heq
          · exfalso
            rcases hNoSubmit with hdefT | hlt
            · rw [hdefM] at hdefFalse; rw [hdefT] at hdefFalse; cases hdefFalse
            · rw [hjbM] at hgeBatch; simp at hgeBatch; omega
        have ht' : inp'.t = inp.t := by rw [hinp'Eq]; exact htM
        have henv' : inp'.env = inpMid.env := by rw [hinp'Eq]
        have hctx' : inp'.context = inpMid.context := by rw [hinp'Eq]
        have hgen' : inp'.generations = inpMid.generations := by rw [hinp'Eq]
        have hjb' : inp'.jobs.val = inp.jobs.val ++
            [{ decl := d1, value := valOpt, «theorem» := thm, limits := lim, context := inp'.context }] := by
          rw [hctx', hinp'Eq]; exact hjbM
        have hE' : EnvOK inp'.t inp'.env inp'.context (Function.update rows d0.name (some d1)) := by
          rw [hinp'Eq]; exact hEM
        have hSubRows : ∀ n d', rows n = some d' → Function.update rows d0.name (some d1) n = some d' := by
          intro n d' hr
          have hne : n ≠ d0.name := fun heq => by rw [heq, hNone0] at hr; cases hr
          simp [Function.update, hne, hr]
        have hDeclOld : ∀ n d' occ,
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' →
            T.B.resolve n = some occ →
            (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d' := by
          intro n d' occ hd' hres
          obtain ⟨dOld, hdOld, _⟩ := hWA₀.resolveSafe n occ hres
          have hne : n ≠ d0.name := by
            intro heq; rw [heq, staticWorld_decl_eq_rows hE, hNone0] at hdOld; cases hdOld
          rw [staticWorld_decl_eq_rows hE'] at hd'
          rw [staticWorld_decl_eq_rows hE]
          simpa [Function.update, hne] using hd'
        have hResolveSafe' : ∀ n occ, T.B.resolve n = some occ →
            ∃ d', (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d' ∧ d'.Safe := by
          intro n occ hres
          obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA₀.resolveSafe n occ hres
          rw [staticWorld_decl_eq_rows hE] at hdOld
          cases hr : rows n with
          | none => simp [hr] at hdOld
          | some dr =>
            simp only [hr, Option.map_some, Option.some.injEq] at hdOld
            subst hdOld
            refine ⟨declInfo dr, ?_, hsafeOld⟩
            rw [staticWorld_decl_eq_rows hE', hSubRows n dr hr]; rfl
        have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
            g₁ T.K (M1Target.toLogicalWorld { T with g := g₁ } inp' hE₀) :=
          worldAgreesC_retarget hWA₀ (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
            T.ps T.hnodup T.unsafe_ T.partial_
            (fun _ _ h => by rw [ht']; exact h) (fun _ _ h => by rw [ht']; exact h)
            hDeclOld hResolveSafe' hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            hReservedStep hNatStep
        have hGenLe' : inp.generations.val ≤ inp'.generations.val ∧
            inp'.context.generation.val ≤ inp'.generations.val ∧
            (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) := by
          rw [hctx', hgen']
          rcases hgenStepM with ⟨hce, hge⟩ | ⟨hlt, hcg, _, _, _⟩
          · exact ⟨by rw [hge], by rw [hce, hge]; exact hgenLe, Or.inl hce⟩
          · exact ⟨Nat.le_of_lt hlt, by rw [hcg], Or.inr (by rw [hcg]; exact hlt)⟩
        have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [ht']; exact ArenaExtends.refl _
        have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [ht']; exact ArenaExtends.refl _
        have hxNm : ArenaExtends inp.env.names inp'.env.names := by
          rw [henv', henN]; exact ArenaExtends.refl _
        have hStores' := storePool_extend_rows hE' hxN hxL hxNm hSubRows
          (by rw [hinp'Eq]; exact hstM) hGenLe'.1 hGenLe'.2.2
          (fun j hj => by
            rw [hjb'] at hj
            rcases List.mem_append.mp hj with h0 | h1
            · exact Or.inl h0
            · simp only [List.mem_singleton] at h1; exact Or.inr (by rw [h1]))
          (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
        have hC₁ : M1InputCoupled inp' { T with g := g₁ } := by
          refine ⟨Function.update rows d0.name (some d1),
            by rw [ht']; exact hok, by rw [ht']; exact hlw, by rw [ht']; exact hinst,
            by rw [henv']; exact hntM, hE',
            by rw [hctx']; exact hliveM, hGenLe'.2.1, by rw [henv', hctx']; exact hknOKM,
            by rw [hinp'Eq, hvwM]; exact hvwCur, by rw [hinp'Eq, hvwM]; exact hvwLoc,
            htfOut, by rw [hinp'Eq, hpbM]; exact hNoPb, hStores',
            by rw [hinp'Eq, hchkM]; exact hChkInv, ?_, ?_, ?_⟩
          · intro job hj
            rw [hjb'] at hj
            rcases List.mem_append.mp hj with hj0 | hj1
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj0
              have hknJ' : KnownOK inp'.env job.context job.context.known := by
                intro slot text hsm
                have h0 := h7 slot text hsm
                unfold synthetic.resolve at h0 ⊢
                simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
              have hEJ' : EnvOK inp'.t inp'.env job.context (Function.update rows d0.name (some d1)) :=
                envOK_change_ctx hE' (fun text n hrt hres => by
                  have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
                    unfold synthetic.resolve at hres ⊢
                    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
                  exact hxNm n.val text (h8.reservedNamed text n hrt hres0))
              have hCtxJ' : job.context.generation = inp'.context.generation → job.context = inp'.context := by
                intro heq
                rcases hGenLe'.2.2 with hce | hlt
                · rw [hce] at heq ⊢; exact h6 heq
                · have hval : job.context.generation.val = inp'.context.generation.val := congrArg UScalar.val heq
                  omega
              exact ⟨h1, h2, hSubRows _ _ h3, h4, Nat.le_trans h5 hGenLe'.1, hCtxJ', hknJ', hEJ'⟩
            · simp only [List.mem_singleton] at hj1
              subst hj1
              exact ⟨hd1Uns, hd1Part, by simp [Function.update, hd1Name],
                by rw [hctx']; exact hliveM, hGenLe'.2.1, fun _ => rfl,
                by rw [henv', hctx']; exact hknOKM, hE'⟩
          · intro j1 hj1 j2 hj2 hgenEq
            rw [hjb'] at hj1 hj2
            rcases List.mem_append.mp hj1 with h1a | h1b <;> rcases List.mem_append.mp hj2 with h2a | h2b
            · exact hJobsGenUniq j1 h1a j2 h2a hgenEq
            · simp only [List.mem_singleton] at h2b; subst h2b
              obtain ⟨_, _, _, _, h5, h6, _, _⟩ := hJobsInv j1 h1a
              rcases hGenLe'.2.2 with hce | hlt
              · rw [hce] at hgenEq ⊢; exact h6 hgenEq
              · dsimp only at hgenEq
                have hval : j1.context.generation.val = inp'.context.generation.val := congrArg UScalar.val hgenEq
                omega
            · simp only [List.mem_singleton] at h1b; subst h1b
              obtain ⟨_, _, _, _, h5, h6, _, _⟩ := hJobsInv j2 h2a
              rcases hGenLe'.2.2 with hce | hlt
              · rw [hce] at hgenEq ⊢; exact (h6 hgenEq.symm).symm
              · dsimp only at hgenEq
                have hval : inp'.context.generation.val = j2.context.generation.val := congrArg UScalar.val hgenEq
                omega
            · simp only [List.mem_singleton] at h1b h2b; rw [h1b, h2b]
          · intro n d' hr hu hp
            by_cases hne : n = d0.name
            · subst hne
              exact Or.inr ⟨{ decl := d1, value := valOpt, «theorem» := thm, limits := lim, context := inp'.context },
                by rw [hjb']; simp, hd1Name⟩
            · simp only [Function.update, hne] at hr
              rcases hCov n d' hr hu hp with hRes | ⟨j, hj, hjn⟩
              · exact Or.inl hRes
              · exact Or.inr ⟨j, by rw [hjb']; exact List.mem_append_left _ hj, hjn⟩
        exact ⟨hWA1, hC₁⟩
    exact ⟨hE₀, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hAll.1⟩, hAll.2, .refl⟩⟩⟩
  | @flushEmpty inp inp' T hPool hCatch hArcGetMut hMapErrOk hEmpty hRust =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hnt : NameTablesOK inp.env := by obtain ⟨_, _, _, _, h, _⟩ := hC₀; exact h
    obtain ⟨⟨hi, hk⟩, ⟨⟨st, hCF, hst⟩⟩⟩ :=
      flush_empty_stepF hPool hCatch hArcGetMut hMapErrOk hEmpty hRust hE₀ hC₀.toF hWA₀
    exact ⟨hE₀, ⟨⟨st, hCF.toFull hnt hi hk, hst⟩⟩⟩
  | @flushBatch inp inp' T₀ T₁ hPool hCatch hArcGetMut hMapErrOk gOf
      hJobsKindOrName hJobsWorld hRust admit =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hnt : NameTablesOK inp.env := by obtain ⟨_, _, _, _, h, _⟩ := hC₀; exact h
    obtain ⟨⟨hi, hk⟩, hE₁, ⟨⟨st, hCF, hst⟩⟩⟩ :=
      flush_batch_stepF hPool hCatch hArcGetMut hMapErrOk gOf hJobsKindOrName hJobsWorld hRust admit hE₀ hC₀.toF hWA₀
    exact ⟨hE₁, ⟨⟨st, hCF.toFull hnt hi hk, hst⟩⟩⟩
  | @declareQuotType inp inp' sig T₀ hroot hFresh hRust hStoreAuth ηeq hEqBlock
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj
      hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy hPropProj =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hC₀' := hC₀
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hvwCur, -⟩ := hC₀'
    obtain ⟨kindStr, s, decl, inp1, -, -, -, -, -, -, -, -, -, hks, hStrEq, hsig, hdk, -, hqd, hfp, -⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hdName, hdParams, hdTy, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig
    rcases decl with ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩
    dsimp only at hdName hdParams hdTy hdk
    subst hdName hdParams hdTy
    have hksEq : kindStr = toStr "type" := by
      unfold declaration.QuotientKind.as_str at hks; exact (Result.ok_injective hks).symm
    have hsEq : s = "type" :=
      (strOfString_eq_toStr hStrEq (b := "type") (by
        have : ("type").toByteArray.size = 4 := by decide
        rw [this]; scalar_tac)).mp hksEq
    obtain ⟨hE₁, -, hst⟩ := quot_type_step hE₀ hC₀ hWA₀ hroot hdk hsEq hStrEq hqd hfp hStoreAuth ηeq hEqBlock
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew
      hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj
    exact ⟨hE₁, hst⟩
  | @declareQuotMember inp inp' sig kind T₀ hroot hFresh hRust hStoreAuth η rcNew hqRole hrcKind
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj
      hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    have hC₀' := hC₀
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hvwCur, -⟩ := hC₀'
    obtain ⟨kindStr, s, decl, inp1, -, -, -, -, -, -, -, -, -, hks, hStrEq, hsig, hdk, -, hqd, hfp, -⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hdName, hdParams, hdTy, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig
    rcases decl with ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩
    dsimp only at hdName hdParams hdTy hdk
    subst hdName hdParams hdTy
    have hksToS : kindStr = toStr s := by
      cases kind with
      | «Type» =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "type" := (Result.ok_injective hks).symm
        have hs : s = "type" := (strOfString_eq_toStr hStrEq (b := "type") (by
          have : ("type").toByteArray.size = 4 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
      | Constructor =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "ctor" := (Result.ok_injective hks).symm
        have hs : s = "ctor" := (strOfString_eq_toStr hStrEq (b := "ctor") (by
          have : ("ctor").toByteArray.size = 4 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
      | Lift =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "lift" := (Result.ok_injective hks).symm
        have hs : s = "lift" := (strOfString_eq_toStr hStrEq (b := "lift") (by
          have : ("lift").toByteArray.size = 4 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
      | Induction =>
        unfold declaration.QuotientKind.as_str at hks
        have hk : kindStr = toStr "ind" := (Result.ok_injective hks).symm
        have hs : s = "ind" := (strOfString_eq_toStr hStrEq (b := "ind") (by
          have : ("ind").toByteArray.size = 3 := by decide
          rw [this]; scalar_tac)).mp hk
        rw [hs, hk]
    exact ⟨hE₀, (quot_member_step hE₀ hC₀ hWA₀ hroot hdk hksToS hStrEq hqd hfp hStoreAuth η rcNew
      (fun s' h => hqRole s' (h ▸ hks)) hrcKind hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁
      B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy).2⟩
  | @declareInductive inp inp' block T₀ knLive0 knLive1
      hNP hRA hbv hccr hNR hKI hKOut hSafeBlock hFresh hRust
      hStoreAuth gLive0 gLive1 g₁ KLive0 KLive1 K₁ ι I ps₁ hnodup₁ u₁ p₁ B₁ hext
      hLiveBridge0 hLiveBridge1 hIndAdmit =>
    dsimp only at hE₀ hC₀ hWA₀ ⊢
    let T₁ : M1Target := ⟨g₁, K₁, _, T₀.E.snoc (.inductive I), T₀.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
    have hAll :
        EnvWF T₁.E ∧
        (∀ hE₁ : EnvWF T₁.E,
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
            g₁ K₁ (T₁.toLogicalWorld inp' hE₁)) ∧
        M1InputCoupled inp' T₁ ∧
        Metalean.StepOK Entry.SetSupported T₀.E (.inductive I) := by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
        htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
      have hWALive0 : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0)
          gLive0 KLive0 (T₀.toLogicalWorld inp hE₀) :=
        worldAgreesC_retarget hWA₀ (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
          T₀.ps T₀.hnodup T₀.unsafe_ T₀.partial_ (fun _ _ h => h) (fun _ _ h => h)
          (fun n _ _ hd _ => hd) (fun n occ hres => hWA₀.resolveSafe n occ hres)
          hLiveBridge0.1 hLiveBridge0.2.1 hLiveBridge0.2.2.1
          (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
          hLiveBridge0.2.2.2.1 hLiveBridge0.2.2.2.2
      obtain ⟨inp1, hadd, hfp, htEq, hevEq, hjb', _, hpb', hst', hvw', _, htf', hctx', hgen',
        hchkInv', hDeadCtx, _, inds, ctors, header, input1, input3, recnames, nst1, i0,
        hcb, hIndsB, hCtorsB, hHdrNames, _, hInp1Eq, hxN01, hxL01, hi0At, _, _, hNodupB, hTakenB, _, _, _, hRecTakenB,
        ht3Eq, hchk3Eq, _, hE3, hK3, hrrn, hNstProv, hGenInner⟩ :=
        inductive_declare_entry_sound hNP hRA hbv hccr hNR
          hok hlw hinst hnt hE hlive hKI
          (fun en _ henv _ _ => ⟨Ghost.init, by rw [← henv]; exact hChkInv _ _⟩)
          hSafeBlock hvwCur hFresh hRust hKOut hWALive0 rfl rfl
      have hAdmit1 := hIndAdmit hE₀ rows hE inp1 inds ctors header input1 input3 recnames nst1 i0
        hadd hcb htEq hevEq hIndsB hCtorsB hHdrNames hInp1Eq hxN01 hxL01
        ⟨hi0At, hNodupB, hTakenB, hRecTakenB, hE3, hK3⟩ ht3Eq hchk3Eq hrrn hNstProv
      obtain ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, hnest0, hgn, hNstProv2, hgi,
        hEnv2Eq, hxN2, hxL2, _, hok2, hlw2, hinst2, _, _, _, _, _, hMeta2⟩ := hGenInner hAdmit1.1
      have hAdmit2 := hAdmit1.2 inp2 out4 decls recursive reflexive res ils (hnest0 ▸ hgn) hNstProv2 hgi ⟨hEnv2Eq, hxN2, hxL2⟩ hok2 hlw2 hinst2
      obtain ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7,
        hInv1, hWExt1, hECk1, hEnvCk1, _, _, _, hLvl1, hLvls1, _, _, _, _, hRun1, hPlen1, _, hDs1, hIlsLen1,
        hInv3, hWExt3, _, _, _, _, _, _, _, hInv5, hWExt5, _, _, _, _, _, _, _, ht7Sc, ht7Ip, ht7Lv,
        hNamesMap, hGenProv, hMeta7⟩ := hMeta2
      have hAdmit3 := hAdmit2 ck1 G1 Δ1 ul params pqs names levels ds ck3 G3 Δ3 shapes ck5 G5 Δ5 b t7
        hInv1 hWExt1 hECk1 hEnvCk1 hLvl1 hLvls1 hRun1 hPlen1 hDs1 hIlsLen1 hInv3 hWExt3 hInv5 hWExt5 ht7Sc ht7Ip ht7Lv
        hNamesMap hGenProv
      obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is,
        hInv7, hWExt7, hCk7T, hCk7Prov, hRecDecl, hSrNames, hSrUniv, hSrK, hCerts7, hDeclOut, hkEq, hbt, hbf,
        dsMeta, _, hMetaRow,
        hok1, hlw1, hinst1, hnt1, hxN1, hxL1, hxNm1, _, _, _, _, hELive1, _, _, hFinal⟩ :=
        hMeta7
      have hAdmit4 := hAdmit3 ck7 G7 Δ7 ck8 recps kLike elim selfRec Pv Mv Miv Rs Is dsMeta
        hInv7 hWExt7 hCk7T hCk7Prov hRecDecl hSrNames hSrUniv hSrK hCerts7 hDeclOut hkEq hbt hbf ⟨hMetaRow, hELive1⟩
      obtain ⟨hCovNew, hSubRows, g_ck1, hnd0, h0, hnsorts, hnparams, hnlevels, hnindices, dec,
        hGkmCk1, hFootCk1, hBlockFootCk1, hSpellCk1, hResCk1, hNatCk1,
        hSum, h00, h01, h02, h03, h04, hKnP, h04a, h04b, h04c, h04d, h05, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := hAdmit4
      have hWACk1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, T₀.B.resolve c = some occ)
          (LogicalWorld.mk T₀.ζ T₀.E hE₀ T₀.pre T₀.B
            (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) := by
        have hDeclEqCk1 : ∀ n, (engineWorld ck1.en).decl n =
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n := fun n => by
          have hEW := engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl
          rw [hEW, staticWorld_decl_eq_rows hECk1, staticWorld_decl_eq_rows (envOK_live_of_nameTablesOK hE hnt)]
        let nodes₁' : Nat → Option expr_ast.Node := fun k =>
          if k < 2 ^ 32 then arenaCell ck1.en.t.scope.nodes k else arenaCell inp.t.scope.nodes k
        let src₁' : Nat → Option level_ast.Univ := fun k =>
          if k < 2 ^ 32 then arenaCell ck1.en.t.u.levels k else arenaCell inp.t.u.levels k
        have hN' : ∀ e : U32, arenaCell ck1.en.t.scope.nodes e.val = nodes₁' e.val := fun e => by
          have hlt : e.val < 2 ^ 32 := e.hBounds
          simp only [nodes₁', hlt, ↓reduceIte]
        have hS' : ∀ l : U32, arenaCell ck1.en.t.u.levels l.val = src₁' l.val := fun l => by
          have hlt : l.val < 2 ^ 32 := l.hBounds
          simp only [src₁', hlt, ↓reduceIte]
        have hW' := worldAgreesC_retarget hWALive0 nodes₁' src₁' i0.d.params.val hnd0 false false
          (fun k nd hk => by
            dsimp only [nodes₁']
            split
            · rename_i hlt
              have h2 := hWExt1.node ⟨k, hlt⟩ nd (hxN2 k nd hk)
              rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
            · exact hk)
          (fun k v hk => by
            dsimp only [src₁']
            split
            · rename_i hlt
              have h2 := hWExt1.srcLevel ⟨k, hlt⟩ v (hxL2 k v hk)
              rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
            · exact hk)
          (fun n _ _ hd _ => by rw [← hDeclEqCk1 n]; exact hd)
          (fun n occ hres => by rw [hDeclEqCk1 n]; exact hWALive0.resolveSafe n occ hres)
          hFootCk1 hSpellCk1 hGkmCk1
          (fun e nd h => by rw [← hN' e]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
          (fun e nd h => by rw [← hN' e] at h; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl]; exact h)
          (fun l v h => by rw [← hS' l]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
          (fun l v h => by
            rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h
            exact rawUnivEval_congr_u32 (fun x => (hS' x).symm) (staticWorld_levels_eval l v h))
          hResCk1 hNatCk1
        exact worldAgreesC_congr_u32 hW' hN' hS'
      obtain ⟨_, _, hSetSupp, hE₁, hWALive1⟩ :=
        hFinal (g₁ := gLive1) (g_ck1 := g_ck1) (K₁ := KLive1) hnd0
          hGkmCk1 hWACk1 hBlockFootCk1
          I h0 hnsorts hnparams hnlevels hnindices hSum h00 h01 h02 h03 h04 hKnP h04a h04b h04c h04d h05
          ps₁ hnodup₁ u₁ p₁ B₁ dec h10 h11 hext h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
      have hWALive1' : WorldAgreesC (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1)
          gLive1 KLive1 (T₁.toLogicalWorld inp' hE₁) := by
        dsimp only [T₁, M1Target.toLogicalWorld]
        rw [htEq, hevEq]
        exact hWALive1.1
      have hWA1 : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          g₁ K₁ (T₁.toLogicalWorld inp' hE₁) :=
        worldAgreesC_retarget hWALive1' (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          ps₁ hnodup₁ u₁ p₁ (fun _ _ h => h) (fun _ _ h => h)
          (fun _ _ _ hd _ => hd) (fun n occ hres => hWALive1'.resolveSafe n occ hres)
          hLiveBridge1.1 hLiveBridge1.2.1 hLiveBridge1.2.2.1
          (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
          hLiveBridge1.2.2.2.1 hLiveBridge1.2.2.2.2
      have hxN' : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [htEq]; exact hxN1
      have hxL' : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [htEq]; exact hxL1
      have hxNm' : ArenaExtends inp.env.names inp'.env.names := by rw [hevEq]; exact hxNm1
      have hE'ctx := hDeadCtx _ hxNm' (by rw [htEq, hevEq]; exact hELive1)
      have hStores' := storePool_extend_rows hE'ctx hxN' hxL' hxNm' hSubRows
        hst' (by rw [hgen']) (Or.inl hctx') (fun j hj => Or.inl (by rw [hjb'] at hj; exact hj))
        (fun s hs hg ctx hl hsg _ => hStoreAuth s hs hg ctx hl hsg) hStores
      have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
        intro slot text hsm
        rw [hctx'] at hsm ⊢
        have h0 := hknOK slot text hsm
        unfold synthetic.resolve at h0 ⊢
        simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
      have hC₁ : M1InputCoupled inp' T₁ := by
        refine ⟨_, by rw [htEq]; exact hok1, by rw [htEq]; exact hlw1, by rw [htEq]; exact hinst1,
          by rw [hevEq]; exact hnt1, hE'ctx, by rw [hctx']; exact hlive,
          by rw [hctx', hgen']; exact hgenLe, hknOK', by rw [hvw']; exact hvwCur,
          by rw [hvw']; exact hvwLoc, htf', by rw [hpb']; exact hNoPb,
          hStores', hchkInv', ?_, by rw [hjb']; exact hJobsGenUniq, ?_⟩
        · intro job hj
          rw [hjb'] at hj
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
          have hknJ' : KnownOK inp'.env job.context job.context.known := by
            intro slot text hsm
            have h0 := h7 slot text hsm
            unfold synthetic.resolve at h0 ⊢
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h0
          have hEJ' := envOK_change_ctx (ctx' := job.context) hE'ctx (fun text n hrt hres => by
            have hres0 : synthetic.resolve inp.env job.context text = Result.ok (some n) := by
              unfold synthetic.resolve at hres ⊢
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact hres
            exact hxNm' n.val text (h8.reservedNamed text n hrt hres0))
          exact ⟨h1, h2, hSubRows _ _ h3, h4, by rw [hgen']; exact h5, by rw [hctx']; exact h6, hknJ', hEJ'⟩
        · intro n d' hr hu hp
          cases h0r : rows n with
          | none => exact Or.inl (hCovNew n d' hr h0r hu hp)
          | some dOld =>
            have hdEq : d' = dOld := Option.some.inj (hr.symm.trans (hSubRows n dOld h0r))
            subst hdEq
            rcases hCov n d' h0r hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
            · exact Or.inl ⟨occ, hext.resolve_mono n occ hocc⟩
            · exact Or.inr ⟨j, by rw [hjb']; exact hj, hjn⟩
      exact ⟨hE₁, fun _ => hWA1, hC₁, hSetSupp⟩
    exact ⟨hAll.1, ⟨⟨⟨.step .refl, rfl, fun _ => hAll.2.1 hAll.1⟩, hAll.2.2.1, .step .refl hAll.2.2.2⟩⟩⟩

/-- Multi-step M1 entry-point execution trace starting from `parse.Input.new`. -/
inductive M1EntryTrace : (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | nil (p : parse.Input × M1Target) : M1EntryTrace p p
  | snoc {p₀ p₁ p₂ : parse.Input × M1Target} :
      M1EntryTrace p₀ p₁ → M1EntryStep p₁ p₂ → M1EntryTrace p₀ p₂

/-- Genuinely compiles any `M1EntryTrace` from an initial coupled state into a derived `EnvWF`,
a coherent `DeclStream`, final `M1InputCoupled`, and `AllStepOK (StepOK Entry.SetSupported)`. -/
theorem M1EntryTrace.toDeclStream : {p₀ p₁ : parse.Input × M1Target} →
    M1EntryTrace p₀ p₁ → (hE₀ : EnvWF p₀.2.E) →
    M1InputCoupled p₀.1 p₀.2 →
    WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀) →
    ∃ (hE₁ : EnvWF p₁.2.E),
      Nonempty (Σ' (tr : DeclStream (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁)),
        M1InputCoupled p₁.1 p₁.2 ∧
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr)
  | _, _, .nil p, hE₀, hC₀, _ => ⟨hE₀, ⟨⟨.nil _, hC₀, .nil _⟩⟩⟩
  | _, _, .snoc tr step, hE₀, hC₀, hWA₀ => by
    obtain ⟨hEm, ⟨⟨tr', hCm, htr⟩⟩⟩ := tr.toDeclStream hE₀ hC₀ hWA₀
    have hWAm := (declStream_worldAgreesC tr' hWA₀).2
    obtain ⟨hE₁, ⟨⟨st, hC₁, hst⟩⟩⟩ := step.toDeclStep hEm hCm hWAm
    exact ⟨hE₁, ⟨⟨.snoc tr' st, hC₁, .snoc htr hst⟩⟩⟩

theorem input_new_coupled_init
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {K₀ : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp₀) :
    M1InputCoupled inp₀ (M1Target.init K₀) ∧
    WorldAgreesC (staticWorld inp₀.t inp₀.env inp₀.context inp₀.context.known)
      (M1Target.init K₀).g (M1Target.init K₀).K
      ((M1Target.init K₀).toLogicalWorld inp₀ Metalean.Checker.Value.punitEnv_wf) := by
  have hlive0 : inp₀.context.live = false := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      unfold parse.Input.new at hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨ev, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨c0, hc0, hnew⟩ := bind_eq_ok hnew
      obtain ⟨c, hc, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
      cases Result.ok_injective hnew
      simp only [lift, alloc.sync.Arc.new] at hc
      cases Result.ok_injective hc
      have hcl := (knownOK_of_context_new (ev := ev) hc0).1
      unfold nbe.Known.new synthetic.known
      simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    exact (input_new_entry_sound (K := K₀) hnew hkn).2.2.2.2.2.2.2.2.1
  have hkn0 : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hjb, _, hpb, hst, htf, _, hvwC, hvwL, hlive, hgen0, hcgen0, hok, hlw, hinst,
    hECtx, _, hknOK, hnt, hchk, hWA, hnd0, hlv0, _⟩ := input_new_entry_sound (K := K₀) hnew hkn0
  have hC₀ : M1InputCoupled inp₀ (M1Target.init K₀) := by
    refine ⟨fun _ => none, hok, hlw, hinst, hnt, hECtx, hlive,
      (by rw [hgen0, hcgen0]), hknOK, hvwC, hvwL, htf, hpb,
      (fun s hs => by rw [hst] at hs; cases hs), hchk,
      (fun j hj => by rw [hjb] at hj; cases hj),
      (fun j1 hj1 => by rw [hjb] at hj1; cases hj1),
      (fun _ _ hr => by cases hr)⟩
  have hL₀Eq : (M1Target.init K₀).toLogicalWorld inp₀ Metalean.Checker.Value.punitEnv_wf =
      initLogicalWorld inputNewSrcLevels := by
    unfold M1Target.toLogicalWorld M1Target.init initLogicalWorld
    congr 1
    · exact hnd0.symm
    · exact hlv0.symm
  exact ⟨hC₀, by rw [hL₀Eq]; exact hWA⟩

/-- **§5 Headline Theorem 1 (`m1_entry_stream_sound`):**
Every M1 entry-point trace starting from `parse.Input.new threads = Result.ok inp₀` genuinely
derives `EnvWF T₁.E`, `M1InputCoupled inp₁ T₁` (with settled coverage), `WorldAgreesC`, and
`ForallEnv (StepOK Entry.SetSupported) T₁.pre` at the final state. -/
theorem m1_entry_stream_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) T₁.pre := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩⟩ := tr.toDeclStream Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
  exact ⟨hE₁, hC₁, (declStream_worldAgreesC ds hWA₀).2, ds.forallEnv_of_allStepOK .refl hAll⟩

/-- **§5 Headline Theorem 2 (`m1_entry_stream_classical_model_exists`):**
Every M1 entry-point trace starting from `parse.Input.new` derives `EnvWF T₁.E`, couples `inp₁`
to `T₁`, and constructs a ZFC `Env.Model.{0}` of the final Metalean environment `T₁.E` extending
`punitModel`. -/
theorem m1_entry_stream_classical_model_exists
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Nonempty (Σ m : Env.Model.{0} T₁.E,
        Metalean.ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) punitModel T₁.pre m) := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩⟩ := tr.toDeclStream Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
  obtain ⟨hW₁, hMod⟩ := declStream_classical_model_exists ds hWA₀ .refl hAll
  exact ⟨hE₁, hC₁, hW₁, hMod⟩

/-- **§5 Headline Theorem 3 (`m1_entry_stream_consistent`):**
Every M1 entry-point trace starting from `parse.Input.new` derives `EnvWF T₁.E`, couples `inp₁`
to `T₁`, and proves logical consistency of the final environment
(`T₁.E.Con ∧ ¬ ∃ e, T₁.E[.nil] ⊢ e : Expr.falseTy`). -/
theorem m1_entry_stream_consistent
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      T₁.E.Con ∧ ¬ ∃ e : Expr T₁.ζ 0 0, T₁.E[.nil] ⊢ e : Expr.falseTy := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩⟩ := tr.toDeclStream Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
  obtain ⟨hW₁, hCon, hNoFalse⟩ := declStream_consistent ds hWA₀ .refl hAll
  exact ⟨hE₁, hC₁, hW₁, hCon, hNoFalse⟩

/-! ### 6. Concrete Compile-Time End-to-End Chaining Test (`new → str_name → level → node → declare → flush`) -/

private theorem input_new_nameGet_empty
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input}
    (hnew : parse.Input.new threads = Result.ok inp) :
    ∀ q n, nameGet inp.env q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
  unfold parse.Input.new at hnew
  obtain ⟨t, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨ev, hev, hnew⟩ := bind_eq_ok hnew
  iterate 11 obtain ⟨_, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  exact (env_new_invariants (t := t) hev).2.2

private theorem myDef_knownTexts_safe :
    ∀ K ∈ knownTexts, K.length ≤ 1000 ∧ K ≠ "" ∧ K ≠ "myDef" ∧ K ≠ "«myDef»" ∧
      ¬ ('.' :: "myDef".toList) <:+ K.toList ∧ ¬ ('.' :: "«myDef»".toList) <:+ K.toList := by
  decide

private theorem myDefDisplay_ne {ev : env.Environment} {pre : U32} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre (toStr "myDef")) = Result.ok (some d)) {K : String} (hK : K ∈ knownTexts) :
    d ≠ toStr K := by
  obtain ⟨hKl, _, h1, h2, h3, h4⟩ := myDef_knownTexts_safe K hK
  intro hdK
  have hKf := lit_fits K hKl
  obtain ⟨S, hS, hd⟩ := keyDisplay_lit (p := "myDef") (by
    have := lit_size "myDef"
    have : ("myDef" : String).length = 5 := by decide
    rw [u32_max_val]; omega) h
  have hS' : S = "myDef" ∨ S = "«myDef»" := by
    rcases hS with rfl | rfl
    · exact .inl rfl
    · exact .inr (by decide)
  rcases hd with hd | ⟨P, hd⟩
  · have := (strOfString_eq_toStr hd hKf).mp hdK
    rcases hS' with rfl | rfl
    · exact h1 this.symm
    · exact h2 this.symm
  · have hP := (strOfString_eq_toStr hd hKf).mp hdK
    have hsuf : ('.' :: S.toList) <:+ K.toList :=
      ⟨P.toList, by rw [← hP]; simp [String.toList_append, String.toList_push]⟩
    rcases hS' with rfl | rfl
    · exact h3 hsuf
    · exact h4 hsuf

private theorem genKnownMatch_empty_of_resolve_none
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    (hknOK : KnownOK ev ctx ctx.known)
    (hEag : synthetic.resolve ev ctx nbe.EAGER_REDUCE_NAME = Result.ok ctx.known.eager_reduce)
    (hAnd : synthetic.resolve ev ctx (toStr "And") = Result.ok ctx.known.and)
    (hNone : ∀ K ∈ knownTexts, ∀ n, synthetic.resolve ev ctx (toStr K) ≠ Result.ok (some n)) :
    GenKnownMatch (staticWorld t ev ctx ctx.known) emptyGen := by
  have hSlot : ∀ (o : Option U32) (K : String), K ∈ knownTexts →
      synthetic.resolve ev ctx (toStr K) = Result.ok o → o = none := by
    intro o K hK hr
    cases o with
    | none => rfl
    | some n => exact (hNone K hK n hr).elim
  have hSlotMem : ∀ (o : Option U32) (K : String), (o, toStr K) ∈ knownSlots ctx.known → K ∈ knownTexts → o = none :=
    fun o K hm hK => hSlot o K hK (hknOK o (toStr K) hm)
  exact
    { nat := hSlotMem ctx.known.nat "Nat" (by simp [knownSlots]) (by simp [knownTexts])
      nat_zero := hSlotMem ctx.known.nat_zero "Nat.zero" (by simp [knownSlots]) (by simp [knownTexts])
      nat_succ := hSlotMem ctx.known.nat_succ "Nat.succ" (by simp [knownSlots]) (by simp [knownTexts])
      string := hSlotMem ctx.known.string "String" (by simp [knownSlots]) (by simp [knownTexts])
      string_of_list := hSlotMem ctx.known.string_of_list "String.ofList" (by simp [knownSlots]) (by simp [knownTexts])
      char_ := hSlotMem ctx.known.char_ "Char" (by simp [knownSlots]) (by simp [knownTexts])
      char_of_nat := hSlotMem ctx.known.char_of_nat "Char.ofNat" (by simp [knownSlots]) (by simp [knownTexts])
      list := hSlotMem ctx.known.list "List" (by simp [knownSlots]) (by simp [knownTexts])
      list_nil := hSlotMem ctx.known.list_nil "List.nil" (by simp [knownSlots]) (by simp [knownTexts])
      list_cons := hSlotMem ctx.known.list_cons "List.cons" (by simp [knownSlots]) (by simp [knownTexts])
      bool_true := hSlotMem ctx.known.bool_true "Bool.true" (by simp [knownSlots]) (by simp [knownTexts])
      bool_false := hSlotMem ctx.known.bool_false "Bool.false" (by simp [knownSlots]) (by simp [knownTexts])
      eager_reduce := hSlot ctx.known.eager_reduce "eagerReduce" (by simp [knownTexts])
        (by simpa [nbe.EAGER_REDUCE_NAME] using hEag)
      and_ := hSlot ctx.known.and "And" (by simp [knownTexts]) hAnd }

/-- **Concrete compile-time end-to-end chaining theorem (`B2` witness, H1 + H4 fixed):**
chains `parse.Input.new → parse.Input.str_name → parse.Input.level .Zero → parse.Input.level (.Succ u0)
→ parse.Input.node (.Sort u0) → parse.Input.node (.Sort u1) → declaration.Input.declare (def myDef : Sort 1 := Sort 0)
→ parse.Input.flush` through `M1EntryTrace` and `m1_entry_stream_consistent`, deriving `EnvWF`,
`M1InputCoupled`, `WorldAgreesC`, logical consistency (`E.Con ∧ ¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy`),
AND settled coverage (`∃ occ, T₇.B.resolve nm = some occ`) of the declared definition.
Derives `hKnown6` directly from the actual `Input.new` + `str_name` + `declare` execution
(including the `context_reset` generation bump `0 → 1`) with no `hCtxKeep` premise. -/
theorem m1_chain_new_level_node_declare_flush
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ inp₂ inp₃ inp₄ inp₅ inp₆ inp₇ : parse.Input}
    {nm u0 u1 valIdx tyIdx : U32} {hints : env.Hints}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hname : parse.Input.str_name inp₀ 0#u32 (toStr "myDef") = Result.ok (nm, inp₁))
    (hlev0 : parse.Input.level inp₁ .Zero = Result.ok (u0, inp₂))
    (hlev1 : parse.Input.level inp₂ (.Succ u0) = Result.ok (u1, inp₃))
    (hndVal : parse.Input.node inp₃ (.«Sort» u0) = Result.ok (valIdx, inp₄))
    (hndTy : parse.Input.node inp₄ (.«Sort» u1) = Result.ok (tyIdx, inp₅))
    (hFresh : declaration.identical.Input.identical_redeclaration inp₅
      (.Definition { «name» := nm, params := alloc.vec.Vec.new U32, ty := tyIdx } valIdx hints .Safe) =
      Result.ok (.Ok false))
    (hdecl : declaration.Input.declare inp₅
      (.Definition { «name» := nm, params := alloc.vec.Vec.new U32, ty := tyIdx } valIdx hints .Safe) =
      Result.ok (.Ok (), inp₆))
    (hflush : parse.Input.flush inp₆ = Result.ok (.Ok (), inp₇))
    (hAuthStr : ∀ m, (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known).authorized m =
      (staticWorld inp₀.t inp₀.env inp₀.context inp₀.context.known).authorized m)
    (hNoAuth6 : ∀ m, ¬ (staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known).authorized m) :
    ∃ (T₇ : M1Target) (hE₇ : EnvWF T₇.E),
      M1InputCoupled inp₇ T₇ ∧
      WorldAgreesC (staticWorld inp₇.t inp₇.env inp₇.context inp₇.context.known)
        T₇.g T₇.K (T₇.toLogicalWorld inp₇ hE₇) ∧
      T₇.E.Con ∧
      (¬ ∃ e : Expr T₇.ζ 0 0, T₇.E[.nil] ⊢ e : Expr.falseTy) ∧
      (∃ occ, T₇.B.resolve nm = some occ) := by
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := fun _ => False) hnew
  let T₀ := M1Target.init (fun _ => False)
  -- Step 1: `str_name`
  have hStores0Empty : inp₀.stores.val = [] := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      obtain ⟨_, _, _, _, _, _, hlive0, _⟩ := hC₀
      unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
    exact (input_new_entry_sound (K := fun _ => False) hnew hkn).2.2.2.1
  let s1 : M1EntryStep (inp₀, T₀) (inp₁, T₀) :=
    .strName hname hAuthStr (fun s hs => by rw [hStores0Empty] at hs; cases hs)
  -- Step 2: `level .Zero`
  let s2 : M1EntryStep (inp₁, T₀) (inp₂, T₀) := .level hlev0
  -- Step 3: `level (.Succ u0)`
  let s3 : M1EntryStep (inp₂, T₀) (inp₃, T₀) := .level hlev1
  -- Step 4: `node (.Sort u0)`
  let s4 : M1EntryStep (inp₃, T₀) (inp₄, T₀) :=
    .node (nd := .«Sort» u0) (raw := .sort u0) rfl hndVal
  -- Step 5: `node (.Sort u1)`
  let s5 : M1EntryStep (inp₄, T₀) (inp₅, T₀) :=
    .node (nd := .«Sort» u1) (raw := .sort u1) rfl hndTy
  -- Track concrete state across Steps 1–5 so Steps 6–7 discharge all obligations without effort:
  have htr5 : M1EntryTrace (inp₀, T₀) (inp₅, T₀) :=
    .snoc (.snoc (.snoc (.snoc (.snoc (.nil _) s1) s2) s3) s4) s5
  obtain ⟨hE₅, hC₅, hWA₅, _⟩ := m1_entry_stream_sound hnew htr5
  -- Track framing across steps 1–5:
  have ⟨rows0, hok0, hlw0, hinst0, hnt0, hE0, hlive0, _⟩ := hC₀
  have hRows0None : ∀ n, rows0 n = none := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
    have hE0None := (input_new_entry_sound (K := fun _ => False) hnew hkn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro n
    cases hr : rows0 n with
    | none => rfl
    | some d =>
      have h1 := (env_get_rows hE0.table n d).mpr hr
      have h2 := (env_get_rows hE0None.table n d).mp h1
      cases h2
  obtain ⟨hinp1, _, _, _, _, _, hnt1, hE1, _⟩ := input_str_name_sound hnt0 hE0 hname
  obtain ⟨hinp2, ht2, hok2, hlw2, hinst2, hxL2, hu0Cell2, hE2⟩ :=
    input_level_sound (by rw [hinp1]; exact hok0)
      (by rw [hinp1]; exact hlw0) (by rw [hinp1]; exact hinst0) hE1 hlev0
  obtain ⟨hinp3, ht3, hok3, hlw3, hinst3, hxL3, hu1Cell3, hE3⟩ :=
    input_level_sound hok2 hlw2 hinst2 hE2 hlev1
  obtain ⟨hinp4, ht4, hok4, hlw4, hinst4, hxN4, _, hdenVal4, hE4⟩ :=
    input_node_sound hok3 hlw3 hinst3 hE3 (nd := .«Sort» u0) (raw := .sort u0) rfl hndVal
  obtain ⟨hinp5, ht5, hok5, hlw5, hinst5, hxN5, _, hdenTy5, hE5⟩ :=
    input_node_sound hok4 hlw4 hinst4 hE4 (nd := .«Sort» u1) (raw := .sort u1) rfl hndTy
  have hJobs0Empty : inp₀.jobs.val = [] := by
    have hkn : nbe.Known.new inp₀.env inp₀.context = Result.ok inp₀.context.known := by
      unfold nbe.Known.new synthetic.known; simp only [hlive0, Bool.false_eq_true, ↓reduceIte]
    exact (input_new_entry_sound (K := fun _ => False) hnew hkn).1
  have hJobs5Empty : inp₅.jobs.val = [] := by
    rw [hinp5, hinp4, hinp3, hinp2, hinp1]; exact hJobs0Empty
  have hStores5Empty : inp₅.stores.val = [] := by
    rw [hinp5, hinp4, hinp3, hinp2, hinp1]; exact hStores0Empty
  have hCtx5Eq : inp₅.context = inp₀.context := by
    rw [hinp5, hinp4, hinp3, hinp2, hinp1]
  have hNoKnown1 : ∀ K ∈ knownTexts, ∀ n, nameGet inp₁.env (toStr K) ≠ Result.ok (some n) := by
    have hStrEnv : env.Environment.str_name inp₀.env 0#u32 (toStr "myDef") = Result.ok (nm, inp₁.env) := by
      unfold parse.Input.str_name at hname
      obtain ⟨⟨n', e'⟩, hs, hname⟩ := bind_eq_ok hname
      have hinj := Prod.mk.inj (Result.ok_injective hname)
      rw [← hinj.1, ← hinj.2]; exact hs
    have hTabs := (str_name_tables hnt0 hStrEnv).2.1
    have hNg0 := input_new_nameGet_empty hnew
    intro K hK n hng
    rcases hTabs (toStr K) with heq | ⟨d, hd, hKd, _⟩
    · rw [heq] at hng
      obtain ⟨hEqEmpty, _⟩ := hNg0 (toStr K) n hng
      have hKl := (myDef_knownTexts_safe K hK).1
      have hne := (myDef_knownTexts_safe K hK).2.1
      have hEmp : K = "" :=
        (strOfString_eq_toStr (strOfString_toStr (lit_fits K hKl)) (lit_fits "" (by decide))).mp hEqEmpty
      exact hne hEmp
    · exact myDefDisplay_ne hd hK hKd.symm
  -- Step 6: `declare (.Definition { name := nm, params := [], ty := tyIdx } valIdx hints .Safe)`
  have hNoSub5 : inp₅.defer_submit = true ∨ inp₅.jobs.val.length + 1 < parse.BATCH.val := by
    right; rw [hJobs5Empty]; simp only [List.length_nil, Nat.zero_add]; unfold parse.BATCH; decide
  -- Track the single queued job in `inp₆.jobs.val` AND derive `hKnown6` directly from `hdecl`!
  obtain ⟨_, _, _, _, _, _, hlive5C, _, hknOK5C, hvwCur5C, hvwLoc5C, _⟩ := hC₅
  obtain ⟨_, _, _, _, hCases6⟩ := declare_ok_dispatch hMapErr1 hvwCur5C hdecl
  have hJob6 : ∃ (d1 : env.Decl) (lim : limits.Limits),
      d1.name = nm ∧ d1.params.val = [] ∧ d1.ty = tyIdx ∧ d1.kind = .Definition valIdx hints ∧
      d1.unsafe_ = false ∧ d1.«partial» = false ∧
      inp₆.t = inp₅.t ∧
      GenKnownMatch (staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known) emptyGen ∧
      EnvOK inp₆.t inp₆.env inp₆.context (Function.update rows0 nm (some d1)) ∧
      inp₆.jobs.val = [{ decl := d1, value := some valIdx, «theorem» := false, limits := lim, context := inp₆.context }] := by
    rcases hCases6 with ⟨hid, _⟩ | ⟨_, _, d0, hsig0, hinst0⟩
    · rw [hFresh] at hid; cases Result.ok_injective hid
    · obtain ⟨hd0n, hd0p, hd0ty, hd0k, hd0u, hd0pt, _, ⟨_, hd0nm⟩, _, _⟩ := signature_into_decl_ok hsig0
      have hE5' : EnvOK inp₅.t inp₅.env inp₅.context rows0 := by rw [hCtx5Eq]; exact hE5
      have hnt5 : NameTablesOK inp₅.env := by rw [hinp5, hinp4, hinp3, hinp2]; exact hnt1
      obtain ⟨_, _, _, d1, inpMid, lim, hd1n, hd1p, hd1ty, hd1k, hd1u, hd1pt,
        htM, _, _, _, _, _, _, _, hdefM, _, henNM, _, _, _, _, hgenStepM, hknOKM, _, hEM, hjbM, hNoAuto⟩ :=
        input_install_safe_ok hok5 hnt5 hE5' hlive5C hknOK5C hvwLoc5C
          ⟨hd0u, hd0pt⟩ (.inr (.inl ⟨valIdx, hints, hd0k, rfl⟩))
          (arenaCell_some_lt hE5'.namesWF hd0nm) hinst0
      have hinp6Eq : inp₆ = { inpMid with count := inp₆.count } := by
        rcases hNoAuto with heq | ⟨hdefF, hge, _⟩
        · exact heq
        · exfalso
          rcases hNoSub5 with hdefT | hlt
          · rw [hdefM] at hdefF; rw [hdefT] at hdefF; cases hdefF
          · rw [hjbM] at hge; simp at hge; omega
      have hKnown6' : GenKnownMatch (staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known) emptyGen := by
        rcases hgenStepM with ⟨hce, _⟩ | ⟨_, _, hResGet, hEag, hAnd⟩
        · have hkm5 := hWA₅.knownMatch
          cases hkm5
          constructor <;> (dsimp only [staticWorld]; rw [hinp6Eq]; dsimp only; rw [hce]; assumption)
        · have hNoKnown6 : ∀ K ∈ knownTexts, ∀ n,
              synthetic.resolve inpMid.env inpMid.context (toStr K) ≠ Result.ok (some n) := by
            intro K hK n hres
            have hng := hResGet (toStr K) n hres
            have hnmEq : inpMid.env.name_map = inp₁.env.name_map := by
              rw [henNM, hinp5, hinp4, hinp3, hinp2]
            unfold nameGet at hng
            rw [hnmEq] at hng
            exact hNoKnown1 K hK n hng
          have hkmM := genKnownMatch_empty_of_resolve_none (t := inpMid.t) hknOKM hEag hAnd hNoKnown6
          rw [hinp6Eq]; exact hkmM
      have hjb6 : inp₆.jobs.val = [{ decl := d1, value := some valIdx, «theorem» := false, limits := lim, context := inp₆.context }] := by
        rw [hinp6Eq]; dsimp only
        rw [hjbM, hJobs5Empty, List.nil_append]
      refine ⟨d1, lim, hd1n.trans hd0n, by rw [hd1p, hd0p]; rfl, hd1ty.trans hd0ty,
        hd1k.trans hd0k, hd1u, hd1pt, by rw [hinp6Eq]; exact htM, hKnown6', ?_, hjb6⟩
      rw [hinp6Eq]; rw [hd0n] at hEM; exact hEM
  obtain ⟨d1, lim, hd1n, hd1p, hd1ty, hd1k, hd1u, hd1pt, ht6Eq, hKnown6, hE6, hjb6⟩ := hJob6
  let sigDef : declaration.Signature := { «name» := nm, params := alloc.vec.Vec.new U32, ty := tyIdx }
  let dDef : declaration.Declaration := .Definition sigDef valIdx hints .Safe
  let s6 : M1EntryStep (inp₅, T₀) (inp₆, T₀) :=
    .declareConst hMapErr1 (.inr (.inl ⟨sigDef, valIdx, hints, rfl⟩)) hNoSub5 hFresh hdecl emptyGen
      (fun n d hfoot hd hs => by
        -- `T₀.K = fun _ => False` and `emptyGen.resolve _ = none`, so `CFootprint` is empty!
        exfalso; clear hs hd d
        induction hfoot with
        | ofKey hk => exact hk
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun _ _ => rfl)
      hKnown6
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun _ _ _ _ _ _ _ _ _ _ _ hres => by cases hres)
      (fun s hs => by rw [hStores5Empty] at hs; cases hs)
  -- Step 7: `flush` admitting `d1 : Sort 1 := Sort 0` into `T₇`!
  let job0 : parse.Job := { decl := d1, value := some valIdx, «theorem» := false, limits := lim, context := inp₆.context }
  have htr6 : M1EntryTrace (inp₀, T₀) (inp₆, T₀) := .snoc htr5 s6
  obtain ⟨hE₆, hC₆, hWA₆, _⟩ := m1_entry_stream_sound hnew htr6
  -- Build the concrete `BindingTable` `B₇` for `punitEnv.snoc (.def (.sort (.succ .zero)) (.sort .zero))`:
  let tyExpr : Expr Metalean.Checker.Value.punitSigs d1.params.val.length 0 := .sort (.succ .zero)
  let valExpr : Expr Metalean.Checker.Value.punitSigs d1.params.val.length 0 := .sort .zero
  let occ0 : Occurrence := ⟨0, 0, 0⟩
  let E₇ := Metalean.Checker.Value.punitEnv.snoc (.def tyExpr valExpr)
  let pre₇ : Metalean.Checker.Value.punitEnv.as ⟶ E₇.as := Env.Prefix.refl.step
  let B₇ : BindingTable E₇ pre₇ :=
    { resolve := fun n => if n = nm then some occ0 else none
      coord := fun o => if o = occ0 then some (.const .def d1.params.val.length .here) else none
      indDecor := fun _ => none
      coordInj := fun o₁ o₂ rc h1 h2 => by
        split at h1 <;> split at h2
        · subst_vars; rfl
        · cases h2
        · cases h1
        · cases h1
      seedPriv := fun o rc h1 => by
        split at h1
        · cases Option.some.inj h1
          dsimp only [RoleCoord.entryIndex, Head.map, Head.position]
          exact (by decide : Metalean.Checker.Value.punitSigs.length ≠ 0)
        · cases h1
      support := fun _ => none }
  have hExt7 : BindingTableExtends emptyBinding B₇ (.step .refl) :=
    { pre_sigs := rfl
      resolve_mono := fun _ _ h => by cases h
      coord_mono := fun _ _ h => by cases h
      support_mono := fun _ _ h => by cases h
      indDecor_mono := fun _ _ h => by cases h }
  -- Pull cell facts forward to `inp₇`:
  obtain ⟨rows6, hok6, hlw6, hinst6, hnt6, hE6C, hlive6C, _, _, _, _, _, hNoPb6, hStores6, _, hJobsInv6, hJobsGenUniq6, _⟩ := hC₆
  obtain ⟨_, _, hjb7Empty, _, _, _, _, hCtx76, _, _, _, _, _,
    hcn76, _, hcl76, _, _, _, _, hcnE76, hckE76, _, hE6', _, _⟩ :=
    flush_metalean_sound (gOf := fun _ => emptyGen) hPool hCatch hArcGetMut hMapErrOk
      hok6 hlw6 hinst6 hnt6.flush hE6C hNoPb6 hStores6
      (fun j hj => (hJobsInv6 j hj).1)
      (fun j hj => by rw [hjb6, List.mem_singleton] at hj; subst hj; exact .inl ⟨valIdx, hints, hd1k⟩)
      (fun j hj => ⟨(hJobsInv6 j hj).2.2.2.1, (hJobsInv6 j hj).2.2.2.2.1, (hJobsInv6 j hj).2.2.2.2.2.1⟩)
      (fun j hj => (hJobsInv6 j hj).2.2.2.2.2.2.1)
      (fun j hj => (hJobsInv6 j hj).2.2.2.2.2.2.2)
      hJobsGenUniq6
      (fun j hj => by
        rw [hjb6, List.mem_singleton] at hj; subst hj
        exact ⟨fun m hm => (hNoAuth6 m hm).elim, hKnown6⟩)
      hflush
  have hE7rows : EnvOK inp₇.t inp₇.env inp₇.context (Function.update rows0 nm (some d1)) := by
    have hEqRows : rows6 = Function.update rows0 nm (some d1) := by
      funext n
      cases hr : Function.update rows0 nm (some d1) n with
      | some d => exact (env_get_rows hE6C.table n d).mp ((env_get_rows hE6.table n d).mpr hr)
      | none =>
        cases hr2 : rows6 n with
        | none => rfl
        | some d =>
          have := (env_get_rows hE6.table n d).mp ((env_get_rows hE6C.table n d).mpr hr2)
          rw [hr] at this; cases this
    rw [← hEqRows]; exact hE6'
  have hu0Cell7 : arenaCell inp₇.t.u.levels u0.val = some .Zero := by
    rw [hcl76, ht6Eq, ht5, ht4]; exact hxL3 u0.val .Zero hu0Cell2
  have hu1Cell7 : arenaCell inp₇.t.u.levels u1.val = some (.Succ u0) := by
    rw [hcl76, ht6Eq, ht5, ht4]; exact hu1Cell3
  have hvalCell7 : arenaCell inp₇.t.scope.nodes valIdx.val = some (.«Sort» u0) := by
    cases hdenVal4 with
    | sort hnd =>
      rw [hcn76, ht6Eq]; exact hxN5 valIdx.val _ hnd
  have htyCell7 : arenaCell inp₇.t.scope.nodes tyIdx.val = some (.«Sort» u1) := by
    cases hdenTy5 with
    | sort hnd =>
      rw [hcn76, ht6Eq]; exact hnd
  have hW76Eq : staticWorld inp₇.t inp₇.env inp₇.context inp₇.context.known =
      staticWorld inp₆.t inp₆.env inp₆.context inp₆.context.known := by
    rw [hCtx76]
    exact staticWorld_congr_env_cells hlive6C
      hE6 (by rw [← hCtx76]; exact hE7rows) hcn76 hcl76 hcnE76 hckE76
  have hnd1 : d1.params.val.Nodup := by rw [hd1p]; exact .nil
  let admit7 : FlushBatchAdmit inp₇ (fun _ => emptyGen) (List.nil ++ [job0]) T₀
      ⟨emptyGen, fun _ => False, _, E₇, pre₇, B₇, List.nil, .nil, false, false⟩ :=
    .snocDef (job := job0) (.nil T₀) hnd1 occ0 valIdx hints rfl tyExpr valExpr hd1k
      (by rw [hd1ty]; exact .sort htyCell7 ⟨.succ .zero, .succ hu1Cell7 (.zero hu0Cell7), rfl⟩)
      (by rw [hd1ty]; exact .sort htyCell7)
      (.sort hvalCell7 ⟨.zero, .zero hu0Cell7, rfl⟩)
      (.sort hvalCell7)
      emptyGen (fun _ => False) List.nil .nil false false B₇ hExt7
      (fun _ _ h => by cases h)
      (by dsimp only [B₇, job0, T₀]; simp only [↓reduceIte]; rfl)
      (by dsimp only [B₇, job0, T₀]; rw [hd1n]; simp only [↓reduceIte])
      (fun n d occ hd hres => by
        dsimp [B₇] at hres
        split at hres
        · rename_i heq; subst heq
          cases Option.some.inj hres
          rw [staticWorld_decl_eq_rows hE7rows] at hd
          simp only [Function.update, _root_.dite_true] at hd
          exact Or.inr ⟨hd1n.symm, (Option.some.inj hd).symm, rfl⟩
        · cases hres)
      (fun n occ hres => by
        dsimp [B₇] at hres
        split at hres
        · rename_i heq; subst heq
          refine ⟨declInfo d1, ?_, ⟨hd1u, hd1pt⟩⟩
          rw [staticWorld_decl_eq_rows hE7rows]; simp [Function.update]
        · cases hres)
      (fun n d hfoot hd hs => by
        exfalso; clear hs hd d
        have hNoConst : ∀ {e u c}, arenaCell inp₇.t.scope.nodes e.val = some (.Sort u) →
            ¬ CTermNames (staticWorld inp₇.t inp₇.env inp₇.context inp₇.context.known).node e c := by
          intro e u c hcell hct
          cases hct with
          | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
          | piDom h _ | piBody h _ | letTy h _ | letVal h _ | letBody h _ =>
            dsimp only [staticWorld] at h; rw [hcell] at h; cases h
        induction hfoot with
        | ofKey hk =>
          rcases hk with ht | ⟨v, hv, hvt⟩
          · rw [hd1ty] at ht; exact hNoConst htyCell7 ht
          · cases Option.some.inj hv; exact hNoConst hvalCell7 hvt
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun _ _ => rfl)
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun _ _ _ _ _ _ _ _ _ _ _ hres => by cases hres)
      (fun n d hfoot hd hs => by
        exfalso; clear hs hd d
        induction hfoot with
        | ofKey hk => exact hk
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun _ _ => rfl)
      (by rw [hW76Eq]; exact hKnown6)
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h),
       (fun _ hofL => by dsimp [litC, B₇] at hofL; cases hofL)⟩
      (fun cname _ _ _ _ _ _ _ _ hauth => by rw [hW76Eq] at hauth; exact (hNoAuth6 cname hauth).elim)
      (fun _ => by
        intro ι η sSort c _ _ _ fieldIdx _ _
        cases η with
        | there η0 =>
          cases η0 with
          | here => rcases fieldIdx with f | r; exact f.elim0; exact r.elim0
          | there η1 => cases η1)
  have hAdmit7' : FlushBatchAdmit inp₇ (fun _ => emptyGen) inp₆.jobs.val T₀
      ⟨emptyGen, fun _ => False, _, E₇, pre₇, B₇, [], .nil, false, false⟩ := by
    rw [hjb6]; exact admit7
  let T₇ : M1Target := ⟨emptyGen, fun _ => False, _, E₇, pre₇, B₇, [], .nil, false, false⟩
  let s7 : M1EntryStep (inp₆, T₀) (inp₇, T₇) :=
    .flushBatch hPool hCatch hArcGetMut hMapErrOk (fun _ => emptyGen)
      (fun j hj => by rw [hjb6, List.mem_singleton] at hj; subst hj; exact .inl ⟨valIdx, hints, hd1k⟩)
      (fun j hj => by
        rw [hjb6, List.mem_singleton] at hj; subst hj
        exact ⟨fun m hm => (hNoAuth6 m hm).elim, hKnown6⟩)
      hflush hAdmit7'
  let tr7 : M1EntryTrace (inp₀, T₀) (inp₇, T₇) := .snoc htr6 s7
  obtain ⟨hE₇, hC₇, hWA₇, hCon₇, hNoFalse₇⟩ := m1_entry_stream_consistent hnew tr7
  have hCovNm : ∃ occ, T₇.B.resolve nm = some occ :=
    hC₇.settled_coverage hjb7Empty
      ((env_get_rows hE7rows.table nm d1).mpr (by simp [Function.update])) hd1u hd1pt
  exact ⟨T₇, hE₇, hC₇, hWA₇, hCon₇, hNoFalse₇, hCovNm⟩

private theorem env_name_of_nameGet_some {ev ev' : env.Environment} {s : Str} {n0 n : U32}
    (hget : nameGet ev s = Result.ok (some n0))
    (h : env.Environment.name ev s = Result.ok (n, ev')) :
    n = n0 ∧ ev' = ev := by
  unfold env.Environment.name at h
  obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
  simp only [lift] at hm0
  cases Result.ok_injective hm0
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hEqO : o = some n0 := Result.ok_injective (ho.symm.trans hget)
  subst hEqO
  exact Prod.mk.inj (Result.ok_injective h).symm

private theorem roleCoord_map_step_inj {ζ : Sigs} {σ : Sig} {rc1 rc2 : RoleCoord (ζ := ζ)}
    (h : rc1.map (Sigs.Prefix.step (sig := σ) .refl) = rc2.map (Sigs.Prefix.step (sig := σ) .refl)) :
    rc1 = rc2 := by
  cases rc1 <;> cases rc2 <;> simp only [RoleCoord.map, Head.map] at h
  all_goals (cases h; try rfl)

/-- **Concrete quotient chaining theorem (H3 witness):**
instantiates `M1EntryStep.declareQuotType` and compiles it through `M1EntryStep.toDeclStep` on an
environment containing `Eq` (no definitions, no known builtin names), mechanically discharging
`hCkBridge` (using the H3 `nbe.Known.new` + `env.Environment.name` provenance equations), `hHeadTy`
(via `quotHeadSpec_wf`), and `hPropProj` (vacuously on `punitEnv.snoc Eq.block.snoc .quot`), and
deriving `EnvWF`, `M1InputCoupled`, `WorldAgreesC`, and settled coverage of `Quot`. -/
theorem m1_chain_declare_quot_type
    {inp inp' : parse.Input}
    {B₀ : BindingTable (Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block)) Env.Prefix.refl.step}
    {sig : declaration.Signature}
    {uName uIdx l0Idx b0Idx b1Idx s0Idx suIdx piInnerIdx piRelIdx piOuterIdx : U32}
    {occNew : Occurrence}
    (hE₀ : EnvWF (Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block)))
    (hC₀ : M1InputCoupled inp ⟨emptyGen, fun _ => False, _,
      Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block), Env.Prefix.refl.step, B₀, [], .nil, false, false⟩)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) emptyGen (fun _ => False)
      (M1Target.toLogicalWorld ⟨emptyGen, fun _ => False, _,
        Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block), Env.Prefix.refl.step, B₀, [], .nil, false, false⟩
        inp hE₀))
    (hNoKnown : ∀ K ∈ knownTexts, nameGet inp.env (toStr K) = Result.ok none)
    (hInterned : (∃ q, nameGet inp.env (toStr "Quot") = Result.ok (some q)) ∧
      (∃ m, nameGet inp.env (toStr "Quot.mk") = Result.ok (some m)) ∧
      (∃ e, nameGet inp.env (toStr "Eq") = Result.ok (some e)))
    (hNoDef : ∀ n, ¬ (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs n .Definition)
    (hB₀Supp : ∀ sp, B₀.support sp = none)
    (hStoresEmpty : inp.stores.val = [])
    (hOccFresh : ∀ o, B₀.coord o ≠ none → o ≠ occNew)
    (hSigParams : sig.params.val = [uName])
    (hU : arenaCell inp.t.u.levels uIdx.val = some (.Param uName))
    (hL0 : arenaCell inp.t.u.levels l0Idx.val = some .Zero)
    (hSu : arenaCell inp.t.scope.nodes suIdx.val = some (.«Sort» uIdx))
    (hS0 : arenaCell inp.t.scope.nodes s0Idx.val = some (.«Sort» l0Idx))
    (hB0 : arenaCell inp.t.scope.nodes b0Idx.val = some (.Bound 0#u32))
    (hB1 : arenaCell inp.t.scope.nodes b1Idx.val = some (.Bound 1#u32))
    (hPiIn : arenaCell inp.t.scope.nodes piInnerIdx.val = some (.Pi b1Idx s0Idx))
    (hPiRel : arenaCell inp.t.scope.nodes piRelIdx.val = some (.Pi b0Idx piInnerIdx))
    (hPiOut : arenaCell inp.t.scope.nodes piOuterIdx.val = some (.Pi piRelIdx suIdx))
    (hSigTy : arenaCell inp.t.scope.nodes sig.ty.val = some (.Pi suIdx piOuterIdx))
    (hroot : inp.root = false)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig .«Type») = Result.ok (.Ok false))
    (hRust : declaration.Input.declare inp (.Quotient sig .«Type») = Result.ok (.Ok (), inp')) :
    ∃ (T₁ : M1Target) (hE₁ : EnvWF T₁.E),
      M1InputCoupled inp' T₁ ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp' hE₁) ∧
      (∃ occ, T₁.B.resolve sig.name = some occ) ∧
      Nonempty (Σ' st : DeclStreamStep
        (M1Target.toCheckedWorld ⟨emptyGen, fun _ => False, _,
          Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block), Env.Prefix.refl.step, B₀, [], .nil, false, false⟩ inp hE₀)
        (T₁.toCheckedWorld inp' hE₁),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  let E₀ := Metalean.Checker.Value.punitEnv.snoc (.inductive Eq.block)
  let T₀ : M1Target := ⟨emptyGen, fun _ => False, _, E₀, Env.Prefix.refl.step, B₀, [], .nil, false, false⟩
  let E₁ := E₀.snoc (.quot (Head.here : Head (Metalean.Checker.Value.punitSigs.snoc (.inductive Eq.sig)) (.inductive Eq.sig)))
  have hndNew : sig.params.val.Nodup := by rw [hSigParams]; exact List.nodup_singleton uName
  have hParamLen : sig.params.val.length = 1 := by rw [hSigParams]; rfl
  let uP : Level sig.params.val.length := .param ⟨0, by omega⟩
  let ty₀ : Expr T₀.ζ sig.params.val.length 0 :=
    .forallE (.sort uP) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort uP))
  have hU_den : Leap.EndStatement.UnivDenotes (arenaCell inp.t.u.levels) sig.params.val hndNew uIdx uP :=
    ⟨.param ⟨0, by omega⟩, .param hU (by simp [hSigParams]), rfl⟩
  have hL0_den : Leap.EndStatement.UnivDenotes (arenaCell inp.t.u.levels) sig.params.val hndNew l0Idx .zero :=
    ⟨.zero, .zero hL0, rfl⟩
  have htyD : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
      sig.params.val hndNew .nil (fun _ => none) sig.ty ty₀ := by
    have hD_su : ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalTele T₀.ζ sig.params.val.length n m} {φ : U32 → Option (Var n)},
        ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
          sig.params.val hndNew Ξ φ suIdx (.sort uP) :=
      .sort hSu hU_den
    have hD_s0 : ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalTele T₀.ζ sig.params.val.length n m} {φ : U32 → Option (Var n)},
        ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
          sig.params.val hndNew Ξ φ s0Idx (.sort .zero) :=
      .sort hS0 hL0_den
    have hD_b0 : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew (Leap.EndStatement.LocalTele.nil.snocVar (.sort uP))
        (Leap.EndStatement.liftFree (fun _ => none)) b0Idx (.var ⟨0, by omega⟩) :=
      .bound (by decide) hB0
    have hD_b1 : ExprDenotes T₀.E .all T₀.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        sig.params.val hndNew ((Leap.EndStatement.LocalTele.nil.snocVar (.sort uP)).snocVar (.var ⟨0, by omega⟩))
        (Leap.EndStatement.liftFree (Leap.EndStatement.liftFree (fun _ => none))) b1Idx (.var ⟨0, by omega⟩) :=
      .bound (by decide) hB1
    exact .pi hSigTy hD_su (.pi hPiOut (.pi hPiRel hD_b0 (.pi hPiIn hD_b1 hD_s0)) hD_su)
  have htyP : ExprProjTeleOK T₀.E T₀.B (arenaCell inp.t.scope.nodes) sig.ty ty₀ :=
    .pi hSigTy (.sort hSu) (.pi hPiOut (.pi hPiRel (.bound hB0) (.pi hPiIn (.bound hB1) (.sort hS0))) (.sort hSu))
  -- Build `B₁` extending `B₀` with `sig.name ↦ occNew ↦ .quotTy .here`:
  let B₁ : BindingTable E₁ T₀.pre.step :=
    { resolve := fun n => if n = sig.name then some occNew else B₀.resolve n
      coord := fun o => if o = occNew then some (.quotTy .here)
        else (B₀.coord o).map (RoleCoord.map (.step .refl))
      indDecor := fun {ι} η =>
        match η with
        | .there η₀ => (B₀.indDecor η₀).map (fun d =>
            { ctorPerm := d.ctorPerm
              srcFields := fun s c => (d.srcFields s c).map (.step .refl)
              onlyProp := d.onlyProp })
      coordInj := fun o₁ o₂ rc h1 h2 => by
        by_cases ho1 : o₁ = occNew <;> by_cases ho2 : o₂ = occNew
        · rw [ho1, ho2]
        · simp only [ho1, ho2, ↓reduceIte] at h1 h2
          cases Option.some.inj h1
          cases hc2 : B₀.coord o₂ with
          | none => rw [hc2] at h2; cases h2
          | some rc2 =>
            rw [hc2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
            cases rc2 <;> simp [RoleCoord.map, Head.map] at h2
        · simp only [ho1, ho2, ↓reduceIte] at h1 h2
          cases Option.some.inj h2
          cases hc1 : B₀.coord o₁ with
          | none => rw [hc1] at h1; cases h1
          | some rc1 =>
            rw [hc1] at h1; simp only [Option.map_some, Option.some.injEq] at h1
            cases rc1 <;> simp [RoleCoord.map, Head.map] at h1
        · simp only [ho1, ho2, ↓reduceIte] at h1 h2
          cases hc1 : B₀.coord o₁ with
          | none => rw [hc1] at h1; cases h1
          | some rc1 =>
            cases hc2 : B₀.coord o₂ with
            | none => rw [hc2] at h2; cases h2
            | some rc2 =>
              rw [hc1] at h1; rw [hc2] at h2
              simp only [Option.map_some, Option.some.injEq] at h1 h2
              have hrcEq : rc1 = rc2 := roleCoord_map_step_inj (h1.trans h2.symm)
              subst hrcEq
              exact B₀.coordInj o₁ o₂ rc1 hc1 hc2
      seedPriv := fun o rc h1 => by
        by_cases ho : o = occNew
        · simp only [ho, ↓reduceIte] at h1; cases Option.some.inj h1
          dsimp only [T₀, RoleCoord.entryIndex, Head.map, Head.position]
          decide
        · simp only [ho, ↓reduceIte] at h1
          cases hc : B₀.coord o with
          | none => rw [hc] at h1; cases h1
          | some rc0 =>
            rw [hc] at h1; simp only [Option.map_some, Option.some.injEq] at h1
            subst h1
            have h0 := B₀.seedPriv o rc0 hc
            cases rc0 <;> simp only [RoleCoord.entryIndex, RoleCoord.map, Head.map, Head.position] at h0 ⊢ <;> exact h0
      support := fun _ => none }
  have ⟨rows, hok, hlw, hinst, hnt, hE, hlive, _, _, hvwCur, _, _, _, _, _, _, _, _⟩ := hC₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hQuns, hQpart, hQnone, _, _, hE'ctx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
  have hSigNone : rows sig.name = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsig', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnone', _⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hdName, _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
    rw [← hdName]; exact hnone'
  have hB₀SigNone : B₀.resolve sig.name = none := by
    cases hr : B₀.resolve sig.name with
    | none => rfl
    | some occ =>
      obtain ⟨d, hd, _⟩ := hWA₀.resolveSafe sig.name occ hr
      rw [staticWorld_decl_eq_rows hE, hSigNone] at hd; cases hd
  have hExt : BindingTableExtends B₀ B₁ (.step .refl) :=
    { pre_sigs := rfl
      resolve_mono := fun n occ hres => by
        have hne : n ≠ sig.name := fun heq => by rw [heq, hB₀SigNone] at hres; cases hres
        dsimp only [B₁]; simp only [hne, ↓reduceIte]; exact hres
      coord_mono := fun o rc hc => by
        have hne : o ≠ occNew := hOccFresh o (by rw [hc]; simp)
        dsimp only [B₁]; simp only [hne, ↓reduceIte, hc]; rfl
      support_mono := fun sp occ hs => by
        rw [hB₀Supp sp] at hs; cases hs
      indDecor_mono := fun η dec hd => by
        change (B₀.indDecor η).map _ = _
        rw [hd]; rfl }
  -- Helper: `CTermNames` on `sig.ty` is empty under any arena extending `inp.t.scope.nodes`!
  have hTyNoConst : ∀ (nd : Nat → Option expr_ast.Node),
      (∀ k v, arenaCell inp.t.scope.nodes k = some v → nd k = some v) →
      ∀ c, ¬ CTermNames (fun e => nd e.val) sig.ty c := by
    intro nd hExtNd c hct
    have h1 := hExtNd _ _ hSigTy
    have h2 := hExtNd _ _ hSu
    have h3 := hExtNd _ _ hPiOut
    have h4 := hExtNd _ _ hPiRel
    have h5 := hExtNd _ _ hB0
    have h6 := hExtNd _ _ hPiIn
    have h7 := hExtNd _ _ hB1
    have h8 := hExtNd _ _ hS0
    have hNoLeaf : ∀ {e} (hcell : nd e.val = some (.«Sort» uIdx) ∨ nd e.val = some (.«Sort» l0Idx) ∨
        nd e.val = some (.Bound 0#u32) ∨ nd e.val = some (.Bound 1#u32)),
        ¬ CTermNames (fun x => nd x.val) e c := by
      intro e hcell hc
      cases hc with
      | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
      | piDom h _ | piBody h _ | letTy h _ | letVal h _ | letBody h _ =>
        rcases hcell with hc0 | hc0 | hc0 | hc0 <;> (rw [hc0] at h; cases h)
    cases hct with
    | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
    | letTy h _ | letVal h _ | letBody h _ => rw [h1] at h; cases h
    | piDom h hct' => rw [h1] at h; cases h; exact hNoLeaf (.inl h2) hct'
    | piBody h hct' =>
      rw [h1] at h; cases h
      cases hct' with
      | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
      | letTy h _ | letVal h _ | letBody h _ => rw [h3] at h; cases h
      | piBody h hct'' => rw [h3] at h; cases h; exact hNoLeaf (.inl h2) hct''
      | piDom h hct'' =>
        rw [h3] at h; cases h
        cases hct'' with
        | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
        | letTy h _ | letVal h _ | letBody h _ => rw [h4] at h; cases h
        | piDom h hct3 => rw [h4] at h; cases h; exact hNoLeaf (.inr (.inr (.inl h5))) hct3
        | piBody h hct3 =>
          rw [h4] at h; cases h
          cases hct3 with
          | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
          | letTy h _ | letVal h _ | letBody h _ => rw [h6] at h; cases h
          | piDom h hct4 => rw [h6] at h; cases h; exact hNoLeaf (.inr (.inr (.inr h7))) hct4
          | piBody h hct4 => rw [h6] at h; cases h; exact hNoLeaf (.inr (.inl h8)) hct4
  -- Helper: `nbe.Known.new inp.env LIVE = ok kn` with `hNoKnown` forces all 14 fields of `kn` to `none`!
  have hKnownNoneOfEnv : ∀ (kn : nbe.Known),
      nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok kn →
      kn.nat = none ∧ kn.nat_zero = none ∧ kn.nat_succ = none ∧ kn.string = none ∧
      kn.string_of_list = none ∧ kn.char_ = none ∧ kn.char_of_nat = none ∧ kn.list = none ∧
      kn.list_nil = none ∧ kn.list_cons = none ∧ kn.bool_true = none ∧ kn.bool_false = none ∧
      kn.eager_reduce = none ∧ kn.and = none := by
    intro kn hkn
    have hcall : ∀ K ∈ knownTexts,
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call inp.env (toStr K) = Result.ok none := by
      intro K hK
      have h0 := hNoKnown K hK
      unfold nameGet at h0
      unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
      simp only [bind_ok]
      rw [h0]
      simp only [core.option.OptionShared0T.copied, bind_ok]
    unfold nbe.Known.new synthetic.known nbe.Known.resolved at hkn
    simp only [synthetic.Context.LIVE, ↓reduceIte, nbe.EAGER_REDUCE_NAME,
      hcall "Nat" (by simp [knownTexts]), hcall "Nat.zero" (by simp [knownTexts]),
      hcall "Nat.succ" (by simp [knownTexts]), hcall "String" (by simp [knownTexts]),
      hcall "String.ofList" (by simp [knownTexts]), hcall "Char" (by simp [knownTexts]),
      hcall "Char.ofNat" (by simp [knownTexts]), hcall "List" (by simp [knownTexts]),
      hcall "List.nil" (by simp [knownTexts]), hcall "List.cons" (by simp [knownTexts]),
      hcall "Bool.true" (by simp [knownTexts]), hcall "Bool.false" (by simp [knownTexts]),
      hcall "eagerReduce" (by simp [knownTexts]), hcall "And" (by simp [knownTexts]),
      bind_ok] at hkn
    cases Result.ok_injective hkn
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Construct `M1EntryStep.declareQuotType`!
  let stepQ : M1EntryStep (inp, T₀)
      (inp', ⟨emptyGen, fun _ => False, _, E₁, T₀.pre.step, B₁, [], .nil, false, false⟩) :=
    .declareQuotType hroot hFresh hRust
      (fun s hs => by rw [hStoresEmpty] at hs; cases hs)
      Head.here (by simp [T₀, E₀, Env.get, Entry.map, Entry.block]) hndNew occNew ty₀ htyD htyP emptyGen
      (fun ck6 e3 hCkEnv hCkCtx _ hKnNew3 _ _ _ _ _ hNames3 hDeclEqCk _ _ _ hExN _ => by
        obtain ⟨quot, mk, eq, eA, eB, hQ, hMk, hEq⟩ := hNames3
        obtain ⟨⟨q0, hq0⟩, ⟨m0, hm0⟩, ⟨e0, he0⟩⟩ := hInterned
        have heA : eA = inp.env := (env_name_of_nameGet_some hq0 hQ).2
        subst heA
        have heB : eB = inp.env := (env_name_of_nameGet_some hm0 hMk).2
        subst heB
        have he3 : e3 = inp.env := (env_name_of_nameGet_some he0 hEq).2
        subst he3
        obtain ⟨hkn0, hkn1, hkn2, hkn3, hkn4, hkn5, hkn6, hkn7, hkn8, hkn9, hkn10, hkn11, hkn12, hkn13⟩ :=
          hKnownNoneOfEnv ck6.en.known hKnNew3
        have hGkmCk : GenKnownMatch (engineWorld ck6.en) emptyGen :=
          { nat := hkn0, nat_zero := hkn1, nat_succ := hkn2, string := hkn3, string_of_list := hkn4,
            char_ := hkn5, char_of_nat := hkn6, list := hkn7, list_nil := hkn8, list_cons := hkn9,
            bool_true := hkn10, bool_false := hkn11, eager_reduce := hkn12, and_ := hkn13 }
        refine ⟨hGkmCk,
          (fun _ _ =>
            ⟨(fun z hz => by change ck6.en.known.nat_zero = some z at hz; rw [hkn1] at hz; cases hz),
             (fun s hs => by change ck6.en.known.nat_succ = some s at hs; rw [hkn2] at hs; cases hs)⟩),
          (fun n d hfoot hd hs => by
            exfalso; clear hs hd d
            induction hfoot with
            | ofKey hk => exact hTyNoConst (arenaCell ck6.en.t.scope.nodes) hExN _ hk
            | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
            | step _ _ ih => exact ih),
          (fun sp _ => by dsimp only [emptyGen]; exact hB₀Supp sp),
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩,
          (fun cname _ _ _ _ _ _ hCls => by
            exfalso
            unfold World.ClassIs World.cls at hCls
            rw [hDeclEqCk] at hCls
            exact hNoDef cname hCls)⟩)
      emptyGen (fun _ => False) (List.nil : List U32) .nil false false B₁ hExt
      (fun η dec₁ hd => by
        change (B₀.indDecor η).map _ = some dec₁ at hd
        cases h0 : B₀.indDecor η with
        | none => rw [h0] at hd; cases hd
        | some dec₀ =>
          rw [h0] at hd
          refine ⟨dec₀, rfl, ?_⟩
          cases Option.some.inj hd
          rfl)
      (by dsimp only [B₁]; simp only [↓reduceIte])
      (by dsimp only [B₁]; simp only [↓reduceIte])
      (fun n d occ hd hres => by
        dsimp only [B₁] at hres
        by_cases hn : n = sig.name
        · subst hn; simp only [↓reduceIte] at hres; exact Or.inr ⟨rfl, (Option.some.inj hres).symm⟩
        · simp only [hn, ↓reduceIte] at hres
          obtain ⟨dOld, hdOld, _⟩ := hWA₀.resolveSafe n occ hres
          obtain ⟨_, _, decl, _, _, _, _, _, _, _, _, _, _, _, _, hsig', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, hE'1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
          obtain ⟨hdName', _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
          have hDeclOld : (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n =
              (staticWorld inp.t inp.env inp.context inp.context.known).decl n := by
            change (staticWorld inp.t inp'.env inp'.context inp'.context.known).decl n = _
            rw [staticWorld_decl_eq_rows hE'1, staticWorld_decl_eq_rows hE, hdName', Function.update_of_ne hn]
          rw [hDeclOld] at hd
          exact Or.inl ⟨hd, hres⟩)
      (fun n occ hres => by
        dsimp only [B₁] at hres
        obtain ⟨_, _, decl, _, _, _, _, _, _, _, _, _, _, _, _, hsig', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdu, hdp, _,
          _, _, hE'1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
        obtain ⟨hdName', _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
        by_cases hn : n = sig.name
        · subst hn
          refine ⟨declInfo decl, ?_, ⟨hdu, hdp⟩⟩
          change (staticWorld inp.t inp'.env inp'.context inp'.context.known).decl sig.name = _
          rw [staticWorld_decl_eq_rows hE'1, hdName']; simp [Function.update]
        · simp only [hn, ↓reduceIte] at hres
          obtain ⟨dOld, hdOld, hsafeOld⟩ := hWA₀.resolveSafe n occ hres
          refine ⟨dOld, ?_, hsafeOld⟩
          change (staticWorld inp.t inp'.env inp'.context inp'.context.known).decl n = _
          rw [staticWorld_decl_eq_rows hE'1, hdName', Function.update_of_ne hn, ← staticWorld_decl_eq_rows hE]
          exact hdOld)
      (fun n d hfoot hd hs => by
        exfalso; clear hs hd d
        induction hfoot with
        | ofKey hk => exact hk
        | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
        | step _ _ ih => exact ih)
      (fun sp _ => by
        change B₁.support sp = none
        dsimp only [B₁])
      (by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctx', _, _, _⟩ :=
          quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
        have hkm0 := hWA₀.knownMatch
        cases hkm0
        constructor <;> (dsimp only [staticWorld]; rw [hctx']; assumption))
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ hofL => by dsimp only [litC, B₁] at hofL; cases hofL)⟩
      (fun cname _ _ _ _ _ _ hCls => by
        exfalso
        obtain ⟨_, _, decl, _, _, _, _, _, _, _, _, _, _, _, _, hsig', hdk', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, hE'1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
        obtain ⟨hdName', _, _, _, _, _, _, _, _, _⟩ := signature_into_decl_ok hsig'
        unfold World.ClassIs World.cls at hCls
        change classOf ((staticWorld inp.t inp'.env inp'.context inp'.context.known).decl cname) =
            nbe.Class.Definition ∧ nbe.Class.Definition ≠ nbe.Class.Opaque at hCls
        rw [staticWorld_decl_eq_rows hE'1, hdName'] at hCls
        by_cases hn : cname = sig.name
        · subst hn
          simp only [Function.update_self, Option.map_some, classOf, declInfo, hdk'] at hCls
          have h1 := hCls.1
          split_ifs at h1
        · rw [Function.update_of_ne hn, ← staticWorld_decl_eq_rows hE] at hCls
          exact hNoDef cname hCls)
      (fun {ℓ} ls hlen => by
        cases ls with
        | nil => simp [hParamLen] at hlen
        | cons l rest =>
          cases rest with
          | cons _ _ => simp [hParamLen] at hlen
          | nil =>
            refine ⟨_, rfl, ?_⟩
            have hEqT : (HeadSpec.type {
                arity := 2,
                tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
                body := .quot (Head.here : Head (T₀.ζ.snoc .quot) .quot) l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
                ret := .sort l }) =
                (ty₀.map (.step .refl)){fun i : Param sig.params.val.length =>
                  ([l] : List (Level ℓ))[i.val]'(by have := i.isLt; omega)} := by
              simp [HeadSpec.type, ty₀, uP, Quot.relType, Expr.map, Ctx.pi]
            have hEqL : (HeadSpec.type {
                arity := 2,
                tele := #t[.sort l, Quot.relType (.var ⟨0, by omega⟩)],
                body := .quot (Head.here : Head (T₀.ζ.snoc .quot) .quot) l (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
                ret := .sort l }) =
                .forallE (.sort l) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l)) := by
              simp [HeadSpec.type, Ctx.pi]
            have h0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ ok :=
              (Tele.Forall.nil : E₁[.nil] ⊢ ok).snoc ⟨_, .sortDF⟩
            have hvar0 : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢ .var ⟨0, by omega⟩ : .sort l := by
              simpa [Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom] using h0.var ⟨0, by omega⟩
            have hrel : E₁[(#t[.sort l] : Metalean.Ctx _ ℓ 0 1)] ⊢
                Quot.relType (.var ⟨0, by omega⟩) : .sort (.imax l (.imax l .one)) :=
              Quot.relType_congr hvar0
            have hT : E₁[.nil] ⊢
                .forallE (.sort l) (.forallE (Quot.relType (.var ⟨0, by omega⟩)) (.sort l)) :
                .sort (.imax (.succ l) (.imax (.imax l (.imax l .one)) (.succ l))) :=
              .forallEDF .sortDF (.forallEDF hrel .sortDF .sortDF) (.forallEDF hrel .sortDF .sortDF)
            rw [← hEqT, hEqL]
            exact Relation.TransGen.single ⟨_, hT⟩)
      (fun _ => by
        intro ι η sSort c hi _ _ fieldIdx _ _
        cases η with
        | there η0 =>
          cases η0 with
          | here =>
            have hs0 : sSort = ⟨0, by decide⟩ := Subsingleton.elim _ _
            subst hs0
            exact (hi.false ⟨0, by decide⟩).elim
          | there η1 =>
            cases η1 with
            | here => rcases fieldIdx with f | r; exact f.elim0; exact r.elim0
            | there η2 => cases η2)
  obtain ⟨hE₁, ⟨⟨st, hC₁, hSupp⟩⟩⟩ := stepQ.toDeclStep hE₀ hC₀ hWA₀
  exact ⟨⟨emptyGen, fun _ => False, _, E₁, T₀.pre.step, B₁, [], .nil, false, false⟩,
    hE₁, hC₁, st.preserves hWA₀, ⟨occNew, by dsimp [B₁]; simp⟩, ⟨⟨st, hSupp⟩⟩⟩

#print axioms levelArenaWF_of_cells_eq
#print axioms arenasOK_of_cells_eq
#print axioms envOK_live_of_nameTablesOK
#print axioms cache_release_empty
#print axioms cache_has_of_empty
#print axioms input_new_entry_sound
#print axioms input_str_name_sound
#print axioms input_num_name_sound
#print axioms input_level_sound
#print axioms input_node_sound
#print axioms worldAgreesC_of_builder_step
#print axioms arena_freeze_ok
#print axioms arena_fork_leased_ok
#print axioms arena_retire_ok
#print axioms terms_retire_ok
#print axioms arena_truncate_private_at_base
#print axioms arena_drain_from_private_at_base
#print axioms terms_freeze_ok
#print axioms terms_fork_leased_ok
#print axioms terms_rewind_private_at_base
#print axioms snapshot_for_checking_framing
#print axioms retire_snapshot_framing
#print axioms finish_framing
#print axioms dispatch_loop_workers_ok
#print axioms submit_jobs_ok
#print axioms builtins_validate_nonreserved_eq
#print axioms batchWorkerInv_of_fork
#print axioms batchWorkerInv_step
#print axioms finish_batch_metalean_sound
#print axioms submit_ok
#print axioms env_get_ok_of_decls_cache
#print axioms get_dependency_ok_of_views_decls_cache
#print axioms submit_dep_frame
#print axioms flush_ok
#print axioms flush_metalean_sound
#print axioms signature_into_decl_ok
#print axioms views_context_ok
#print axioms input_install_views_frame
#print axioms input_install_safe_ok
#print axioms inductive_add_typed_outer_eq
#print axioms finish_package_ok
#print axioms declare_inner_views_frame
#print axioms declare_ok_dispatch
#print axioms quotient_declare_entry_sound
#print axioms inductive_declare_entry_sound
#print axioms M1InputCoupled.settled_coverage
#print axioms M1EntryStep.toDeclStep
#print axioms M1EntryTrace.toDeclStream
#print axioms m1_entry_stream_sound
#print axioms m1_entry_stream_classical_model_exists
#print axioms m1_entry_stream_consistent
#print axioms m1_chain_new_level_node_declare_flush
#print axioms m1_chain_declare_quot_type

end Layered.Check
