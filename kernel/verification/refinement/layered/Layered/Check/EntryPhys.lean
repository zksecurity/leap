import Layered.Check.NdjsonLines

/-!
# The Physical Tables Between Entry Points

Between entry points the input keeps its ingest index maps live, records no job ownership, keeps the plain
dependency table closed and has no open mutual block (`EntryPhys`). A read relies on these tables; every entry
point leaves them so.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The input `read_inner` flushes: the read's input with deferred submission and dependency recording
off and the job tables of dependency recording cleared (`parse.rs:597-603`). -/
def flushInput (self2 : parse.Input) : parse.Input :=
  { self2 with
      defer_submit := false
      recording_deps := false
      dep_graph :=
        { self2.dep_graph with
            owner := (alloc.vec.Vec.new Std.U32)
            name_to_job := (alloc.vec.Vec.new Std.U32)
            stamp := (alloc.vec.Vec.new Std.U32) }
      dep_todo := (alloc.vec.Vec.new Std.U32)
      expr_param_ok := (alloc.vec.Vec.new Std.U8)
      param_todo := (alloc.vec.Vec.new Std.U32)
      param_marked := (alloc.vec.Vec.new (Std.U32 × Std.U8)) }

/-- The dependency-recording mode a read takes (`parse.rs:521-527`): on with no transaction, no queued
job and no checked dependency. -/
def readRecording (inp : parse.Input) : Result Bool :=
  if core.option.Option.is_none inp.transaction then do
    let b2 ← alloc.vec.Vec.is_empty alloc.alloc.Global inp.jobs
    if b2 then alloc.vec.Vec.is_empty alloc.alloc.Global inp.dependencies else Result.ok false
  else Result.ok false

/-- The capacity a read with a size hint reserves before its lines (`parse.rs:574-581`). -/
noncomputable def readReserve (inp : parse.Input) (size : Option U64) : Result parse.Input :=
  match size with
  | none => Result.ok inp
  | some size1 => do
    let i ← size1 / 54#u64
    let r1 ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from i
    let nodes ← lift (core.result.Result.unwrap_or r1 core.num.Usize.MAX)
    let t ← term.Terms.reserve inp.t nodes
    let v ← alloc.vec.Vec.reserve alloc.alloc.Global inp.exprs.dense nodes
    let i1 ← nodes / 64#usize
    let i2 ← lift (core.cmp.impls.OrdUsize.max i1 64#usize)
    let v1 ← alloc.vec.Vec.reserve alloc.alloc.Global inp.names.dense i2
    let e ← env.Environment.reserve_for_export inp.env nodes
    Result.ok { inp with t, env := e, names := { inp.names with dense := v1 }, exprs := { inp.exprs with dense := v } }

/-- `Environment::reserve_for_export` (`env.rs:335-347`) only reserves capacity: it keeps the declarations and the
name tables, and clears the checking cache of a fresh environment. -/
theorem reserve_for_export_frame (hArc : ArcGetMutLaw) {ev ev' : env.Environment} {nodes : Usize}
    (h : env.Environment.reserve_for_export ev nodes = Result.ok ev') :
    ev'.decls = ev.decls ∧ ev'.name_map = ev.name_map ∧ ev'.name_intern = ev.name_intern ∧ ev'.names = ev.names ∧
      ev'.name_keys = ev.name_keys ∧ (ev'.checking_cache = ev.checking_cache ∨ ev'.checking_cache = none) := by
  unfold env.Environment.reserve_for_export at h
  obtain ⟨i, -, h1⟩ := bind_eq_ok h
  split at h1
  · cases Result.ok_injective h1
    exact ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  obtain ⟨m, -, h2⟩ := bind_eq_ok h1
  obtain ⟨i1, -, h3⟩ := bind_eq_ok h2
  split at h3
  · cases Result.ok_injective h3
    exact ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  obtain ⟨i2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨ne, -, h5⟩ := bind_eq_ok h4
  obtain ⟨i3, -, h6⟩ := bind_eq_ok h5
  obtain ⟨de, -, h7⟩ := bind_eq_ok h6
  obtain ⟨a, ha, h8⟩ := bind_eq_ok h7
  obtain ⟨a1, ha1, h9⟩ := bind_eq_ok h8
  obtain ⟨m1, hm1, h10⟩ := bind_eq_ok h9
  obtain ⟨⟨m2, nmb⟩, hnm, h11⟩ := bind_eq_ok h10
  obtain ⟨m3, hm3, h12⟩ := bind_eq_ok h11
  obtain ⟨⟨m4, dmb⟩, hdm, h13⟩ := bind_eq_ok h12
  obtain ⟨m5, hm5, h14⟩ := bind_eq_ok h13
  cases Result.ok_injective h14
  cases arena_reserve_eq hArc ha
  cases arena_reserve_eq hArc ha1
  cases map_reserve_eq hm1
  cases map_reserve_eq hm3
  cases map_reserve_eq hm5
  obtain ⟨hn2, hb2⟩ := name_map_mut_eq hnm
  obtain ⟨hmap, hnames, hkeys, hint⟩ := hb2 m2
  have hdec := name_map_mut_decls hnm m2
  obtain ⟨hm4, hdecls, hcc, hnames', hmap', hkeys', hint'⟩ := decls_mut_back hdm m4
  refine ⟨by rw [hdecls, hm4, hdec], by rw [hmap', hmap, hn2]; rfl, by rw [hint', hint], by rw [hnames', hnames],
    by rw [hkeys', hkeys], .inr hcc⟩

#print axioms reserve_for_export_frame

/-- The reserve of a read only reserves capacity: the input keeps everything but the environment's checking cache
and bookkeeping. -/
theorem readReserve_frame (hArc : ArcGetMutLaw) {inp inp₁ : parse.Input} {size : Option U64}
    (h : readReserve inp size = Result.ok inp₁) :
    ∃ ev' : env.Environment, inp₁ = { inp with env := ev' } ∧ ev'.decls = inp.env.decls ∧
      ev'.name_map = inp.env.name_map ∧ ev'.name_intern = inp.env.name_intern ∧ ev'.names = inp.env.names ∧
      ev'.name_keys = inp.env.name_keys ∧
      (ev'.checking_cache = inp.env.checking_cache ∨ ev'.checking_cache = none) := by
  cases size with
  | none =>
    cases Result.ok_injective h
    exact ⟨inp.env, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  | some size1 =>
    unfold readReserve at h
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold term.Terms.reserve at ht
    obtain ⟨a, ha, ht⟩ := bind_eq_ok ht
    obtain ⟨a1, ha1, ht⟩ := bind_eq_ok ht
    cases Result.ok_injective ht
    cases arena_reserve_eq hArc ha
    cases arena_reserve_eq hArc ha1
    cases vec_reserve_eq hv
    cases vec_reserve_eq hv1
    exact ⟨e, rfl, reserve_for_export_frame hArc he⟩

#print axioms readReserve_frame

/-- The tables an entry point keeps whatever the open mutual block: live ingest index maps, dependency recording
off with an empty owner table, and a closed plain dependency table. -/
def PhysCore (inp : parse.Input) : Prop :=
  IngestTablesOK inp ∧ inp.recording_deps = false ∧ inp.dep_graph.owner.val = [] ∧ DepClosed inp

/-- The tables between entry points: `PhysCore` with no open mutual block. -/
def EntryPhys (inp : parse.Input) : Prop :=
  PhysCore inp ∧ inp.clique = none

/-- `flush` (`parse.rs:2079-2083`) succeeds by a successful `submit`, a successful `finish`, and no open mutual
block. -/
theorem flush_steps {inp inp' : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    ∃ (sb : Usize) (i1 : parse.Input), parse.Input.submit inp sb = Result.ok (.Ok (), i1) ∧
      parse.Input.finish i1 = Result.ok (.Ok (), inp') ∧ inp'.clique = none := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · cases Result.ok_injective hrdy
    obtain ⟨sb, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, self2⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, hand2, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨be, hbe, h⟩ := bind_eq_ok h
    cases res with
    | Err e =>
      unfold core.result.Result.is_err at hbe
      cases Result.ok_injective hbe
      simp only [↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      cases u
      unfold core.result.Result.is_err at hbe
      cases Result.ok_injective hbe
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      cases r2 with
      | Err _ =>
        unfold core.result.Result.and_then at hand2
        simp at hand2
      | Ok u2 =>
        cases u2
        unfold core.result.Result.and_then at hand2
        obtain ⟨⟨rr, bb⟩, hcc0, hand2⟩ := bind_eq_ok hand2
        obtain ⟨r1', hcc, hcc0⟩ := bind_eq_ok hcc0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcc0)
        cases Result.ok_injective hand2
        change parse.Input.clique_complete inp' = Result.ok (.Ok ()) at hcc
        have hcl : inp'.clique = none := by
          unfold parse.Input.clique_complete at hcc
          cases hq : inp'.clique with
          | none => rfl
          | some q =>
            rw [hq] at hcc
            simp only at hcc
            iterate 9 obtain ⟨_, -, hcc⟩ := bind_eq_ok hcc
            cases Result.ok_injective hcc
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
        cases r1 with
        | Err _ => simp [bind_ok] at hand1
        | Ok u1 =>
          cases u1
          obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
          obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
          have hinjC := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at hinjC
          obtain ⟨rfl, rfl, rfl⟩ := hinjC
          unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
            at hcal2
          obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcal2)
          simp at hand1
          rw [hand1.1, hand1.2] at hfin5
          exact ⟨sb, self1, hsub, hfin5, hcl⟩

#print axioms flush_steps

/-- A successful `flush` keeps the tables of an entry point and closes the mutual block. -/
theorem flush_physCore
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : FlushNameTablesOK inp.env) (hP : PhysCore inp)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    PhysCore inp' ∧ inp'.clique = none := by
  obtain ⟨sb, i1, hsub, hfin, hcl⟩ := flush_steps h
  obtain ⟨hT, hrec, hown, hdc⟩ := hP
  obtain ⟨hMF1, -, hrd1, -, hown1, hok1, hlw1, hinst1, hcn1, hcl1, -, -, -, -, -, hck1, hnt1, -⟩ :=
    submit_dep_frame hMapErrOk hArcGetMut hok hlw hinst hnt hsub
  have hdc1 := (submit_depClosed hMapErrOk hArcGetMut hok hlw hinst hnt hdc hsub).1
  obtain ⟨hDF2, hMF2, -, -, -, hcn2, hcl2, hd2, -, -, hcc2, -, hck2, -⟩ :=
    finish_dep_frame hMapErrOk hok1 hlw1 hinst1 hnt1 hfin
  refine ⟨⟨IngestTablesOK.transfer hT ⟨hMF2.1.trans hMF1.1, hMF2.2.1.trans hMF1.2.1, hMF2.2.2.1.trans hMF1.2.2.1⟩
      (arenaExtends_of_cells fun k => (hck2 k).trans (hck1 k)) (arenaExtends_of_cells fun k => (hcn2 k).trans (hcn1 k))
      (arenaExtends_of_cells fun k => (hcl2 k).trans (hcl1 k)),
    hDF2.2.1.trans (hrd1.trans hrec), ?_, DepClosed.grow hdc1 hok1 (arenaExtends_of_cells hcn2)
      (fun n ⟨d, hd⟩ => ⟨d, get_dependency_ok_of_views_decls_cache hDF2.1 hcc2 hd2 hd⟩) hDF2.2.1 hDF2.2.2.2
      hDF2.2.2.1⟩, hcl⟩
  rw [hDF2.2.2.2]
  rcases hown1 with h1 | h1
  · rw [h1]; exact hown
  · exact h1

#print axioms flush_physCore

/-- The dependency table a read starts with is closed (`parse.rs:582-583`): the plain table when it does not
record, and in recording mode, which needs an empty plain table, the empty owner table. -/
theorem PhysCore.readDep {inp : parse.Input} {b : Bool} (h : PhysCore inp) (hb : readRecording inp = Result.ok b) :
    DepClosed { inp with defer_submit := true, recording_deps := b } := by
  obtain ⟨-, hrec, hown, hdc⟩ := h
  cases b with
  | false => exact DepClosed.tables (b := inp) ⟨rfl, rfl, rfl, hrec.symm, rfl, rfl⟩ hdc
  | true =>
    have hdeps : inp.dependencies.val = [] := by
      unfold readRecording at hb
      split at hb
      · obtain ⟨b2, hb2, hb⟩ := bind_eq_ok hb
        cases b2
        · cases Result.ok_injective hb
        · simp only [↓reduceIte, alloc.vec.Vec.is_empty] at hb
          simpa using Result.ok_injective hb
      · cases Result.ok_injective hb
    unfold DepClosed
    simp only [↓reduceIte]
    refine ⟨⟨fun u x hm => ?_, fun u hm => ?_⟩, hdeps⟩ <;>
    · obtain ⟨o, ho, -⟩ := hm
      simp [hown] at ho

#print axioms PhysCore.readDep

/-- The input a read flushes (`parse.rs:646-655`) has the tables of an entry point when the read kept its index
maps live and its dependency table closed. -/
theorem physCore_flushInput {s : parse.Input} (hT : IngestTablesOK s) (hdc : DepClosed s) :
    PhysCore (flushInput s) := by
  refine ⟨hT, rfl, rfl, ?_⟩
  unfold DepClosed at hdc ⊢
  simp only [flushInput, Bool.false_eq_true, ↓reduceIte]
  split at hdc
  · exact ⟨fun u x hm => by simp [MarkedB, hdc.2] at hm, fun u hm => by simp [MarkedB, hdc.2] at hm⟩
  · exact hdc.congr fun n => declared_congr rfl rfl

#print axioms physCore_flushInput

theorem IngestTablesOK.transferNames {a b : parse.Input} (hT : IngestTablesOK a)
    (hm : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs)
    (hnta : NameTablesOK a.env) (hntb : NameTablesOK b.env) (hxNm : ArenaExtends a.env.names b.env.names)
    (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hxL : ArenaExtends a.t.u.levels b.t.u.levels) :
    IngestTablesOK b := by
  obtain ⟨hn, hl, hx⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact hT.1.mono fun _ h => nameOK_of_names_extend hnta hntb hxNm h
  · rw [hl]; exact hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩
  · rw [hx]; exact hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩

/-- The tables of an entry point carry over to an input whose arenas extend, with the same index maps and a closed
dependency table in the same mode and with the same owner table. -/
theorem PhysCore.frame' {a b : parse.Input} (h : PhysCore a) (hnta : NameTablesOK a.env) (hntb : NameTablesOK b.env)
    (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hxL : ArenaExtends a.t.u.levels b.t.u.levels)
    (hxNm : ArenaExtends a.env.names b.env.names) (hmaps : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs)
    (hdc : DepClosed b) (hrec : b.recording_deps = a.recording_deps) (hown : b.dep_graph.owner = a.dep_graph.owner) :
    PhysCore b :=
  ⟨h.1.transferNames hmaps hnta hntb hxNm hxN hxL, hrec.trans h.2.1, by rw [hown]; exact h.2.2.1, hdc⟩

/-- The tables of an entry point carry over to an input whose arenas extend and whose declared constants stay,
with the same index maps and dependency tables. -/
theorem PhysCore.frame {a b : parse.Input} (h : PhysCore a) (hok : StoreOK a.t.u.levels a.t.scope)
    (hca : a.views.current = none) (hcb : b.views.current = none)
    (hnta : NameTablesOK a.env) (hntb : NameTablesOK b.env)
    (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hxL : ArenaExtends a.t.u.levels b.t.u.levels)
    (hxNm : ArenaExtends a.env.names b.env.names)
    (hget : ∀ n d, env.Environment.get a.env n = Result.ok (.Ok d) → env.Environment.get b.env n = Result.ok (.Ok d))
    (hmaps : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs) (hdk : DepKeep b a) : PhysCore b :=
  h.frame' hnta hntb hxN hxL hxNm hmaps
    (DepClosed.grow h.2.2.2 hok hxN (fun n hn => (declared_iff_get hcb n).mpr
      (let ⟨d, hd⟩ := (declared_iff_get hca n).mp hn; ⟨d, hget n d hd⟩)) hdk.1 hdk.2.2 hdk.2.1) hdk.1 hdk.2.2

theorem get_update_mono {ev ev' : env.Environment} {rows : U32 → Option env.Decl} {m : U32} {x : env.Decl}
    (hE : EnvRows ev rows) (hE' : EnvRows ev' (Function.update rows m (some x))) (hm : rows m = none)
    (n : U32) (d : env.Decl) (h : env.Environment.get ev n = Result.ok (.Ok d)) :
    env.Environment.get ev' n = Result.ok (.Ok d) := by
  have hr := (env_get_rows hE n d).mp h
  have hne : n ≠ m := fun he => by rw [he, hm] at hr; cases hr
  exact (env_get_rows hE' n d).mpr (by rw [Function.update_of_ne hne]; exact hr)

theorem finish_package_tables {inp inp' : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) : InputOuterEq inp' inp ∧ DepKeep inp' inp := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨InputOuterEq.refl _, DepKeep.refl _⟩

/-- Every typed entry step keeps the tables of an entry point, and no step opens a mutual block. -/
theorem M1EntryStep.physCore (hbv : BuiltinsValidateFrame) {p₀ p₁ : parse.Input × M1Target}
    (step : M1EntryStep p₀ p₁) (hE₀ : EnvWF p₀.2.E) (hC₀ : M1InputCoupled p₀.1 p₀.2)
    (hWA₀ : WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀))
    (hC₁ : M1InputCoupled p₁.1 p₁.2) (hP : PhysCore p₀.1) :
    PhysCore p₁.1 ∧ (p₀.1.clique = none → p₁.1.clique = none) := by
  cases step with
  | @strName inp inp' _ _ _ _ hRust _ _ =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨rows, hok, -, -, hnt, hE, -, -, -, hvwCur, -⟩ := hC₀
    obtain ⟨-, -, -, -, hnt', -, -, -, -, hvwCur', -⟩ := hC₁
    obtain ⟨hinp', -, -, -, -, hxNm, -, hE', -⟩ := input_str_name_sound hnt hE hRust
    have ht : inp'.t = inp.t := by rw [hinp']
    refine ⟨hP.frame hok hvwCur hvwCur' hnt hnt' (by rw [ht]; exact ArenaExtends.refl _)
      (by rw [ht]; exact ArenaExtends.refl _) hxNm
      (fun n d hd => (env_get_rows hE'.table n d).mpr ((env_get_rows hE.table n d).mp hd))
      (by rw [hinp']; exact ⟨rfl, rfl, rfl⟩) (by rw [hinp']; exact DepKeep.refl _), fun h => by rw [hinp']; exact h⟩
  | @numName inp inp' _ _ _ _ hRust _ _ =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨rows, hok, -, -, hnt, hE, -, -, -, hvwCur, -⟩ := hC₀
    obtain ⟨-, -, -, -, hnt', -, -, -, -, hvwCur', -⟩ := hC₁
    obtain ⟨hinp', -, -, -, -, hxNm, -, hE', -⟩ := input_num_name_sound hnt hE hRust
    have ht : inp'.t = inp.t := by rw [hinp']
    refine ⟨hP.frame hok hvwCur hvwCur' hnt hnt' (by rw [ht]; exact ArenaExtends.refl _)
      (by rw [ht]; exact ArenaExtends.refl _) hxNm
      (fun n d hd => (env_get_rows hE'.table n d).mpr ((env_get_rows hE.table n d).mp hd))
      (by rw [hinp']; exact ⟨rfl, rfl, rfl⟩) (by rw [hinp']; exact DepKeep.refl _), fun h => by rw [hinp']; exact h⟩
  | @level inp inp' _ _ _ hRust =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, -, -, -, hvwCur, -⟩ := hC₀
    obtain ⟨-, -, -, -, hnt', -, -, -, -, hvwCur', -⟩ := hC₁
    obtain ⟨hinp', ht', -, -, -, hxL, -, -⟩ := input_level_sound hok hlw hinst hE hRust
    have he : inp'.env = inp.env := by rw [hinp']
    refine ⟨hP.frame hok hvwCur hvwCur' hnt hnt' (by rw [ht']; exact ArenaExtends.refl _) hxL
      (by rw [he]; exact ArenaExtends.refl _) (fun n d hd => by rw [he]; exact hd)
      (by rw [hinp']; exact ⟨rfl, rfl, rfl⟩) (by rw [hinp']; exact DepKeep.refl _), fun h => by rw [hinp']; exact h⟩
  | @node inp inp' _ _ _ _ hraw hRust =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, -, -, -, hvwCur, -⟩ := hC₀
    obtain ⟨-, -, -, -, hnt', -, -, -, -, hvwCur', -⟩ := hC₁
    obtain ⟨hinp', ht', -, -, -, hxN, -, -, -⟩ := input_node_sound hok hlw hinst hE hraw hRust
    have he : inp'.env = inp.env := by rw [hinp']
    refine ⟨hP.frame hok hvwCur hvwCur' hnt hnt' hxN (by rw [ht']; exact ArenaExtends.refl _)
      (by rw [he]; exact ArenaExtends.refl _) (fun n d hd => by rw [he]; exact hd)
      (by rw [hinp']; exact ⟨rfl, rfl, rfl⟩) (by rw [hinp']; exact DepKeep.refl _), fun h => by rw [hinp']; exact h⟩
  | @declareIdentical inp inp' _ _ hMapErr1 hIdent hRust =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, hvwCur, _⟩ := hC₀
    obtain ⟨_, _, _, _, hCases⟩ := declare_ok_dispatch hMapErr1 hvwCur hRust
    rcases hCases with ⟨_, rfl⟩ | ⟨hbad, _⟩
    · exact ⟨hP, id⟩
    · rw [hIdent] at hbad; cases Result.ok_injective hbad
  | @declareConst inp inp' d _ hMapErr1 hSafeDecl hNoSubmit hFresh hRust _ _ _ _ _ _ _ =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, hknOK, hvwCur, hvwLoc, -⟩ := hC₀
    obtain ⟨-, -, -, -, hnt', -⟩ := hC₁
    obtain ⟨_, _, _, _, hCases⟩ := declare_ok_dispatch hMapErr1 hvwCur hRust
    rcases hCases with ⟨hid, _⟩ | ⟨_, hArm⟩
    · rw [hFresh] at hid; cases Result.ok_injective hid
    · have hInstCall : ∃ (d0 : env.Decl) (valOpt : Option U32) (thm fp : Bool),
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
      obtain ⟨-, hty0, hval0, d1, inpMid, lim, -, -, -, -, -, -, htM, -, -, -, -, -, -, -, hdefM, henN, -, -, -, -, -,
        -, -, -, -, hjbM, hNoAutoOrSub⟩ :=
        input_install_safe_ok hok hnt hE hlive hknOK hvwLoc ⟨huns0, hpart0⟩ hkind0 hnamed0 hinstC
      have hinp'Eq : inp' = { inpMid with count := inp'.count } := by
        rcases hNoAutoOrSub with heq | ⟨hdefFalse, hgeBatch, _⟩
        · exact heq
        · exfalso
          rcases hNoSubmit with hdefT | hlt
          · rw [hdefM] at hdefFalse; rw [hdefT] at hdefFalse; cases hdefFalse
          · rw [hjbM] at hgeBatch; simp at hgeBatch; omega
      obtain ⟨⟨hdc', -⟩, hmk, hrec', hown'⟩ := install_depClosed hbv hok hlw hinst hE.table hP.2.2.2 hNoSubmit
        (fun h => by rw [hP.2.1] at h; cases h) hok.terms.nodesWF (ArenaExtends.refl _) hty0.decodes
        (fun v hv => (hval0 v hv).decodes) hinstC
      have ht' : inp'.t = inp.t := by rw [hinp'Eq]; exact htM
      have hn' : inp'.env.names = inp.env.names := by rw [hinp'Eq]; exact henN
      exact ⟨hP.frame' hnt hnt' (by rw [ht']; exact ArenaExtends.refl _) (by rw [ht']; exact ArenaExtends.refl _)
        (by rw [hn']; exact ArenaExtends.refl _) ⟨hmk.1, hmk.2.1, hmk.2.2.1⟩ hdc' hrec' (hown' hP.2.1),
        fun h => hmk.2.2.2.1.trans h⟩
  | @flushEmpty inp inp' _ _ _ hArcGetMut hMapErrOk _ hRust =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨-, hok, hlw, hinst, hnt, -⟩ := hC₀
    obtain ⟨h1, h2⟩ := flush_physCore hMapErrOk hArcGetMut hok hlw hinst hnt.flush hP hRust
    exact ⟨h1, fun _ => h2⟩
  | @flushBatch inp inp' _ _ _ _ hArcGetMut hMapErrOk _ _ _ hRust _ =>
    dsimp only at hC₀ hC₁ hP ⊢
    obtain ⟨-, hok, hlw, hinst, hnt, -⟩ := hC₀
    obtain ⟨h1, h2⟩ := flush_physCore hMapErrOk hArcGetMut hok hlw hinst hnt.flush hP hRust
    exact ⟨h1, fun _ => h2⟩
  | @declareQuotType inp inp' sig T₀ hroot hFresh hRust hStoreAuth ηeq hEqBlock
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj
      hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy hPropProj =>
    dsimp only at hE₀ hC₀ hWA₀ hC₁ hP ⊢
    have hC₀' := hC₀
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hvwCur, -⟩ := hC₀'
    obtain ⟨-, -, -, -, hnt', -, -, -, -, hvwCur', -⟩ := hC₁
    obtain ⟨kindStr, s, decl, inp1, _, _, _, _, _, _, _, e3, _, hks, hStrEq, hsig, hdk, -, hqd, hfp,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hnone, -, -, hEctx, hN3, -, -, -, hNK3, -⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hO, hDK, -⟩ := quotient_declare_outer_tables hqd
    obtain ⟨hO2, hDK2⟩ := finish_package_tables hfp
    have hmk := (hO2.trans hO).maps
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
    obtain ⟨_, ⟨hxN, hxL⟩, -⟩ := quot_type_step hE₀ hC₀ hWA₀ hroot hdk hsEq hStrEq hqd hfp hStoreAuth ηeq hEqBlock
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew
      hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj
    exact ⟨hP.frame hok hvwCur hvwCur' hnt hnt' hxN hxL (by rw [hN3]; exact (hNK3 hnt.1).2)
      (get_update_mono hE.table hEctx.table hnone) ⟨hmk.1, hmk.2.1, hmk.2.2.1⟩ (hDK2.trans hDK),
      fun h => hmk.2.2.2.1.trans h⟩
  | @declareQuotMember inp inp' sig kind T₀ hroot hFresh hRust hStoreAuth η rcNew hqRole hrcKind
      hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj
      hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy =>
    dsimp only at hE₀ hC₀ hWA₀ hC₁ hP ⊢
    have hC₀' := hC₀
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hvwCur, -⟩ := hC₀'
    obtain ⟨-, -, -, -, hnt', -, -, -, -, hvwCur', -⟩ := hC₁
    obtain ⟨kindStr, s, decl, inp1, _, _, _, _, _, _, _, e3, _, hks, hStrEq, hsig, hdk, -, hqd, hfp,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hnone, -, -, hEctx, hN3, -, -, -, hNK3, -⟩ :=
      quotient_declare_entry_sound hok hlw hinst hnt hE hlive hvwCur hroot hFresh hRust
    obtain ⟨hO, hDK, -⟩ := quotient_declare_outer_tables hqd
    obtain ⟨hO2, hDK2⟩ := finish_package_tables hfp
    have hmk := (hO2.trans hO).maps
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
    obtain ⟨⟨hxN, hxL⟩, -⟩ := quot_member_step hE₀ hC₀ hWA₀ hroot hdk hksToS hStrEq hqd hfp hStoreAuth η rcNew
      (fun s' h => hqRole s' (h ▸ hks)) hrcKind hndNew occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁
      B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep
      hNatStep hHeadTy
    exact ⟨hP.frame hok hvwCur hvwCur' hnt hnt' hxN hxL (by rw [hN3]; exact (hNK3 hnt.1).2)
      (get_update_mono hE.table hEctx.table hnone) ⟨hmk.1, hmk.2.1, hmk.2.2.1⟩ (hDK2.trans hDK),
      fun h => hmk.2.2.2.1.trans h⟩
  | @declareInductive inp inp' block T₀ knLive0 knLive1
      hNP hRA hbv' hccr hNR hKI hKOut hSafeBlock hFresh hRust
      hStoreAuth gLive0 gLive1 g₁ KLive0 KLive1 K₁ ι I ps₁ hnodup₁ u₁ p₁ B₁ hext
      hLiveBridge0 hLiveBridge1 hIndAdmit =>
    dsimp only at hE₀ hC₀ hWA₀ hC₁ hP ⊢
    obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
      htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
    obtain ⟨-, -, -, -, hnt', -⟩ := hC₁
    have hWALive0 : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0)
        gLive0 KLive0 (T₀.toLogicalWorld inp hE₀) :=
      worldAgreesC_retarget hWA₀ (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        T₀.ps T₀.hnodup T₀.unsafe_ T₀.partial_ (fun _ _ h => h) (fun _ _ h => h)
        (fun n _ _ hd _ => hd) (fun n occ hres => hWA₀.resolveSafe n occ hres)
        hLiveBridge0.1 hLiveBridge0.2.1 hLiveBridge0.2.2.1
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hLiveBridge0.2.2.2.1 hLiveBridge0.2.2.2.2
    obtain ⟨inp1, hadd, hfp, htEq, hevEq, _, _, _, _, _, _, _, _, _,
      _, _, _, inds, ctors, header, input1, input3, recnames, nst1, i0,
      hcb, hIndsB, hCtorsB, hHdrNames, _, hInp1Eq, hxN01, hxL01, hi0At, _, _, hNodupB, hTakenB, _, _, _, hRecTakenB,
      ht3Eq, hchk3Eq, _, hE3, hK3, hrrn, hNstProv, hGenInner⟩ :=
      inductive_declare_entry_sound hNP hRA hbv' hccr hNR
        hok hlw hinst hnt hE hlive hKI
        (fun en _ henv _ _ => ⟨Ghost.init, by rw [← henv]; exact hChkInv _ _⟩)
        hSafeBlock hvwCur hFresh hRust hKOut hWALive0 rfl rfl
    have hAdmit1 := hIndAdmit hE₀ rows hE inp1 inds ctors header input1 input3 recnames nst1 i0
      hadd hcb htEq hevEq hIndsB hCtorsB hHdrNames hInp1Eq hxN01 hxL01
      ⟨hi0At, hNodupB, hTakenB, hRecTakenB, hE3, hK3⟩ ht3Eq hchk3Eq hrrn hNstProv
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hMeta2⟩ := hGenInner hAdmit1.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hMeta7⟩ := hMeta2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -,
      _, hDep, -, -, -, -, -, hxN1, hxL1, hxNm1, -⟩ := hMeta7
    obtain ⟨hdc1, hrec1, hown1⟩ := hDep hP.2.2.2
    obtain ⟨hOf, hDKf⟩ := finish_package_tables hfp
    have hO := inductive_add_typed_outer_eq hadd
    have hmk := (hOf.trans hO).maps
    have hdc' : DepClosed inp' := DepClosed.tables
      ⟨htEq, hevEq, hOf.2.2.2.2.1, hDKf.1, hDKf.2.2, hDKf.2.1⟩ hdc1
    exact ⟨hP.frame' hnt hnt' (by rw [htEq]; exact hxN1) (by rw [htEq]; exact hxL1)
      (by rw [hevEq]; exact hxNm1) ⟨hmk.1, hmk.2.1, hmk.2.2.1⟩ hdc' (hDKf.1.trans hrec1)
      (hDKf.2.2.trans (hown1 hP.2.1)), fun h => hmk.2.2.2.1.trans h⟩

#print axioms M1EntryStep.physCore

theorem indexMap_default_ok {P : U32 → Prop} {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = Result.ok m) : IndexMapOK P m := by
  unfold parse.IndexMap.Insts.CoreDefaultDefault.default at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
  have hv' := (Result.ok_injective hv).symm
  have hc : hm.contents = KernelModel.FiniteMap.empty := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
    rw [← Result.ok_injective hhm]
  refine ⟨fun x hx => ?_, fun k x hk => ?_⟩
  · rw [hv'] at hx; simp [alloc.vec.Vec.new] at hx
  · rw [hc] at hk; simp [fmLook, KernelModel.FiniteMap.empty] at hk

/-- `Input::new` (`parse.rs:378-430`) starts with the tables of an entry point: the index maps hold the root name
and level, nothing is recorded, and no mutual block is open. -/
theorem input_new_entryPhys {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} (hnew : parse.Input.new threads = Result.ok inp₀) : EntryPhys inp₀ := by
  obtain ⟨⟨-, -, -, -, hnt, -⟩, -⟩ := input_new_coupled_init (K₀ := fun _ => True) hnew
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, him, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, him1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, hdg, hnew⟩ := bind_eq_ok hnew
  iterate 8 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have hlv : arenaCell t.u.levels (0#u32).val = some .Zero := (terms_new_invariants ht).2.2.2.2 0
  have hsingle : ∀ {P : U32 → Prop}, P 0#u32 → IndexMapOK P im := by
    intro P hP
    unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at him
    obtain ⟨m0, hm0, him⟩ := bind_eq_ok him
    obtain ⟨it, hit, him⟩ := bind_eq_ok him
    unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop at him
    obtain ⟨⟨o, it1⟩, hn, him⟩ := bind_eq_ok him
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter] at hit
    cases Result.ok_injective hit
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext] at hn
    cases Result.ok_injective hn
    obtain ⟨m1, hm1, him⟩ := bind_eq_ok him
    unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop at him
    obtain ⟨⟨o2, it2⟩, hn2, him⟩ := bind_eq_ok him
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext] at hn2
    cases Result.ok_injective hn2
    cases Result.ok_injective him
    exact indexMap_insert_ok (indexMap_default_ok hm0) hP hm1
  have hown : dg.owner.val = [] := by
    unfold parse.DepGraph.Insts.CoreDefaultDefault.default at hdg
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hdg
    cases Result.ok_injective hdg
    rfl
  refine ⟨⟨⟨hsingle ⟨_, hnt.2.2.2.1⟩, hsingle ⟨_, hlv⟩, indexMap_default_ok him1⟩, rfl, hown, ?_⟩, rfl⟩
  unfold DepClosed
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun u x hm => by simp [MarkedB, alloc.vec.Vec.new] at hm, fun u hm => by simp [MarkedB, alloc.vec.Vec.new] at hm⟩

#print axioms input_new_entryPhys

end Layered.Check
