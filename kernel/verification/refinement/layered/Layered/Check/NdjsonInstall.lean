import Layered.Check.CommitRewind
import Layered.Check.NdjsonFootprint
import Layered.Check.InstallUninterpreted
import Layered.Check.NdjsonRecords

/-!
# The Dependency Tables across `install` (`parse.rs:1276-1369`)

While a stream is read, submission is deferred, and `install` changes the dependency tables only by its
dependency walks over the declaration's type and value. It keeps the table in use closed, and when the type
and value decode in an earlier arena the input extends, it marks nothing outside that arena.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- `check_dependencies_for` from a root that decodes in an arena of length `N`, which the current one
extends, marks only nodes below `N`. -/
theorem MarksBelow.of_dep_for {self self' : parse.Input} {root owner_id : U32}
    {a : verified_arena.Arena expr_ast.Node}
    (hid : owner_id ≠ core.num.U32.MAX) (hwf : InMemoryArenaWF self.t.scope.nodes) (hwa : InMemoryArenaWF a)
    (hdc : DepClosed self) (hrec : self.recording_deps = true)
    (hx : ArenaExtends a self.t.scope.nodes) (hroot : ∃ raw, RawTermDenotes (arenaCell a) root raw)
    (hmb : MarksBelow self (arenaLen a))
    (h : parse.Input.check_dependencies_for self root owner_id = Result.ok (.Ok (), self')) :
    MarksBelow self' (arenaLen a) := by
  unfold DepClosed at hdc
  simp only [hrec, ↓reduceIte] at hdc
  obtain ⟨-, -, -, h0, -, -, hb⟩ := dep_for_ok hid hwf hdc.1 h
  intro u hu
  unfold DepMarked at hu
  rw [h0, hrec] at hu
  simp only [↓reduceIte] at hu
  rcases hb _ (decodes_childClosed hx) (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hroot) u hu with hm | ⟨raw, hr⟩
  · exact hmb u (by unfold DepMarked; simp only [hrec, ↓reduceIte]; exact hm)
  · obtain ⟨y, hy⟩ := rawTermDenotes_cell hr
    exact arenaCell_some_lt hwa hy

/-- The ingest index maps and the open mutual block of two inputs agree. -/
def MapsKeep (a b : parse.Input) : Prop :=
  a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs ∧ a.clique = b.clique ∧
    a.defer_submit = b.defer_submit

theorem MapsKeep.trans {a b c : parse.Input} (h1 : MapsKeep a b) (h2 : MapsKeep b c) : MapsKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

theorem InputOuterEq.maps {a b : parse.Input} (h : InputOuterEq a b) : MapsKeep a b := h.2.2.2.2.2.2.2.2.2

/-- `fingerprint_of` changes only its cache. -/
theorem fingerprint_of_frame {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧ self'.recording_deps = self.recording_deps ∧
      self'.dep_graph = self.dep_graph ∧ self'.dependencies = self.dependencies ∧
      self'.defer_submit = self.defer_submit ∧ self'.jobs = self.jobs ∧ MapsKeep self' self := by
  unfold declaration.identical.fingerprint_of at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `Input::context` changes only the context and its bookkeeping. -/
theorem views_context_frame {s s' : parse.Input} {c : alloc.sync.Arc synthetic.Context}
    (hc : parse.views.Input.context s = Result.ok (c, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ s'.views = s.views ∧ s'.recording_deps = s.recording_deps ∧
      s'.dep_graph = s.dep_graph ∧ s'.dependencies = s.dependencies ∧ s'.defer_submit = s.defer_submit ∧
      s'.jobs = s.jobs ∧ MapsKeep s' s := by
  unfold parse.views.Input.context at hc
  unwind hc
  all_goals (cases Result.ok_injective hc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Inserting a row keeps every declared constant declared. -/
theorem declared_insert {a b : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hr : EnvRows a.env rows) (hv : b.views = a.views)
    (hi : env.Environment.insert a.env d = Result.ok (.Ok (), b.env)) :
    ∀ n, Declared a n → Declared b n := by
  obtain ⟨-, hr', -⟩ := env_insert_rows hr hi
  intro n hn
  obtain ⟨d', hd'⟩ := declared_rows hr hn
  refine declared_of_rows hr' hv hn ?_
  by_cases he : n = d.name
  · exact ⟨d, by rw [he, Function.update_self]⟩
  · exact ⟨d', by rw [Function.update_of_ne he]; exact hd'⟩

/-- The dependency facts the checks of `install` keep, for a bound arena `a`: outside recording mode the owner
table stays. -/
def InstallKeeps (inp : parse.Input) (a : verified_arena.Arena expr_ast.Node) (s : parse.Input) : Prop :=
  InputInstallCoreEq s inp ∧ s.recording_deps = inp.recording_deps ∧ DepClosed s ∧
    (MarksBelow inp (arenaLen a) → MarksBelow s (arenaLen a)) ∧
    (inp.recording_deps = false → s.dep_graph.owner = inp.dep_graph.owner)

theorem InstallKeeps.refl {inp : parse.Input} {a : verified_arena.Arena expr_ast.Node} (hdc : DepClosed inp) :
    InstallKeeps inp a inp :=
  ⟨InputInstallCoreEq.refl _, rfl, hdc, id, fun _ => rfl⟩

theorem InstallKeeps.tables {inp s s' : parse.Input} {a : verified_arena.Arena expr_ast.Node}
    (hk : InstallKeeps inp a s) (hc : InputInstallCoreEq s' s) (ht : DepTablesEq s' s) :
    InstallKeeps inp a s' := by
  obtain ⟨-, -, -, hr, ho, hd⟩ := ht
  refine ⟨hc.trans hk.1, hr.trans hk.2.1, hk.2.2.1.tables ⟨hc.1, hc.2.1, hc.2.2.2.2.2.2.2.2.1, hr, ho, hd⟩,
    fun hm u hu => ?_, fun h0 => ho.trans (hk.2.2.2.2 h0)⟩
  refine hk.2.2.2.1 hm u ?_
  unfold DepMarked at hu ⊢
  rw [hr, ho, hd] at hu
  exact hu

theorem InstallKeeps.dep {inp s s' : parse.Input} {a : verified_arena.Arena expr_ast.Node} {root : U32}
    (hk : InstallKeeps inp a s) (hwf : InMemoryArenaWF inp.t.scope.nodes) (hwa : InMemoryArenaWF a)
    (hx : ArenaExtends a inp.t.scope.nodes) (hroot : ∃ raw, RawTermDenotes (arenaCell a) root raw)
    (h : parse.Input.check_dependencies s root = Result.ok (.Ok (), s')) : InstallKeeps inp a s' := by
  have ht : s.t = inp.t := hk.1.1
  have hwf' : InMemoryArenaWF s.t.scope.nodes := by rw [ht]; exact hwf
  obtain ⟨-, -, -, hr, hdc', -, -⟩ := dep_ok hwf' hk.2.2.1 h
  exact ⟨(check_dependencies_install_core h).trans hk.1, hr.trans hk.2.1, hdc', fun hm =>
    MarksBelow.of_dep hwf' hwa hk.2.2.1 (by rw [ht]; exact hx) hroot (hk.2.2.2.1 hm) h,
    fun h0 => (congrArg parse.DepGraph.owner (check_dependencies_dep_graph (hk.2.1.trans h0) h)).trans
      (hk.2.2.2.2 h0)⟩

theorem InstallKeeps.dep_for {inp s s' : parse.Input} {a : verified_arena.Arena expr_ast.Node} {root owner : U32}
    (hk : InstallKeeps inp a s) (hid : owner ≠ core.num.U32.MAX) (hrec : s.recording_deps = true)
    (hwf : InMemoryArenaWF inp.t.scope.nodes) (hwa : InMemoryArenaWF a)
    (hx : ArenaExtends a inp.t.scope.nodes) (hroot : ∃ raw, RawTermDenotes (arenaCell a) root raw)
    (h : parse.Input.check_dependencies_for s root owner = Result.ok (.Ok (), s')) : InstallKeeps inp a s' := by
  have ht : s.t = inp.t := hk.1.1
  have hwf' : InMemoryArenaWF s.t.scope.nodes := by rw [ht]; exact hwf
  obtain ⟨-, -, -, hr, hdc', -⟩ := dep_for_closed h hid hwf' hk.2.2.1 hrec
  exact ⟨(check_dependencies_for_install_core h).trans hk.1, hr.trans hk.2.1, hdc', fun hm =>
    MarksBelow.of_dep_for hid hwf' hwa hk.2.2.1 hrec (by rw [ht]; exact hx) hroot (hk.2.2.2.1 hm) h,
    fun h0 => by rw [hk.2.1, h0] at hrec; cases hrec⟩

theorem InstallKeeps.scope {inp s s' : parse.Input} {a : verified_arena.Arena expr_ast.Node} {root : U32}
    {params : Slice U32} {nm : U32} (hk : InstallKeeps inp a s)
    (h : parse.Input.check_universe_scope s root params nm = Result.ok (.Ok (), s')) : InstallKeeps inp a s' :=
  hk.tables (check_universe_scope_install_core h) (universe_scope_tables h)

/-- The input after a tail that leaves the expressions, views and dependency tables of `s` and only adds
declared constants keeps the table in use closed and its marks. -/
theorem InstallKeeps.grow {inp s s' : parse.Input} {a : verified_arena.Arena expr_ast.Node}
    (hk : InstallKeeps inp a s) (hok : StoreOK s.t.u.levels s.t.scope)
    (hx : ArenaExtends s.t.scope.nodes s'.t.scope.nodes) (hdecl : ∀ n, Declared s n → Declared s' n)
    (hr : s'.recording_deps = s.recording_deps) (ho : s'.dep_graph.owner = s.dep_graph.owner)
    (hd : s'.dependencies = s.dependencies) :
    DepClosed s' ∧ (MarksBelow inp (arenaLen a) → MarksBelow s' (arenaLen a)) := by
  refine ⟨DepClosed.grow hk.2.2.1 hok hx hdecl hr ho hd, fun hm u hu => hk.2.2.2.1 hm u ?_⟩
  unfold DepMarked at hu ⊢
  rw [hr, ho, hd] at hu
  exact hu

/-- `Environment::insert_arc` of a fresh `Arc` is `Environment::insert` of its declaration. -/
theorem insert_arc_new {ev ev' : env.Environment} {x : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : env.Environment.insert_arc ev (alloc.sync.Arc.new x) = Result.ok (r, ev')) :
    env.Environment.insert ev x = Result.ok (r, ev') := by
  unfold env.Environment.insert
  simp only [lift, bind_ok]
  exact h

/-- The fields of the input the tail of `install` leaves. -/
def TailFrame (a b : parse.Input) : Prop :=
  a.t = b.t ∧ a.env = b.env ∧ a.views = b.views ∧ a.recording_deps = b.recording_deps ∧
    a.dep_graph = b.dep_graph ∧ a.dependencies = b.dependencies ∧ a.defer_submit = b.defer_submit ∧ a.jobs = b.jobs ∧
    MapsKeep a b

/-- `install` (`parse.rs:1276-1369`) without a submission (deferred, or a batch below `BATCH`) keeps the dependency
table in use closed; when the declaration's type and value decode in an arena the input extends, it marks nothing
outside it. -/
theorem install_depClosed (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool} {rows : U32 → Option env.Decl} {a : verified_arena.Arena expr_ast.Node}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hrows : EnvRows inp.env rows) (hdc : DepClosed inp)
    (hNoSub : inp.defer_submit = true ∨ inp.jobs.val.length + 1 < parse.BATCH.val)
    (hjobs : inp.recording_deps = true → inp.jobs.val.length < 2 ^ 32 - 1)
    (hwa : InMemoryArenaWF a) (hx : ArenaExtends a inp.t.scope.nodes)
    (hty : ∃ raw, RawTermDenotes (arenaCell a) d.ty raw)
    (hval : ∀ v, value = some v → ∃ raw, RawTermDenotes (arenaCell a) v raw)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    (DepClosed inp' ∧ (MarksBelow inp (arenaLen a) → MarksBelow inp' (arenaLen a))) ∧ MapsKeep inp' inp ∧
      inp'.recording_deps = inp.recording_deps ∧
      (inp.recording_deps = false → inp'.dep_graph.owner = inp.dep_graph.owner) := by
  have hwf := hok.terms.nodesWF
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b0, _, h⟩ := bind_eq_ok h
  cases b0
  case true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, _, h⟩ := bind_eq_ok h
  cases b1
  case true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r1, _, h⟩ := bind_eq_ok h
  cases r1
  case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
  cases sVal
  case inr p =>
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    have hErr : ∃ e, p.1 = .Err e := by
      cases value with
      | none => cases Result.ok_injective hsVal
      | some v =>
        obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
        cases r2 with
        | Ok _ => cases Result.ok_injective hsVal
        | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
    obtain ⟨_, he⟩ := hErr
    rw [he] at hp1
    cases hp1
  rename_i value1
  have hv1 : value1 = value := by
    cases value with
    | none => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
    | some v =>
      obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
      cases r2 with
      | Ok _ => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
      | Err _ => cases Result.ok_injective hsVal
  obtain ⟨unint, hun, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have K0 : InstallKeeps inp a inp := InstallKeeps.refl hdc
  -- the checks
  cases s1 with
  | inr p =>
    exfalso
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    unwind hs1
    all_goals first
      | (simp at hs1; done)
      | (cases Result.ok_injective hs1; done)
      | (have h0 := Sum.inr.inj (Result.ok_injective hs1); rw [← h0] at hp1; cases hp1)
  | inl tup =>
  obtain ⟨self1, k, value2⟩ := tup
  have hK1 : InstallKeeps inp a self1 := by
    split at hs1
    · -- uninterpreted: structural checks only
      unwind hs1 using [check_uninterpreted_expr_install_core, check_uninterpreted_expr_sp]
      all_goals first
        | (simp at hs1; done)
        | (cases Result.ok_injective hs1
           first
             | exact K0.tables (by assumption) (by obtain ⟨sp, rfl⟩ := ‹SPOnly _ inp›; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
             | exact (K0.tables (by assumption) (by obtain ⟨sp, rfl⟩ := ‹SPOnly _ inp›; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)).tables
                 (by assumption) (by obtain ⟨sp, rfl⟩ := ‹SPOnly _ _›; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · rename_i hunf
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hs2e : s2 = .inl (self1, k, value2) := by cases s2 <;> exact Result.ok_injective hs1
      subst hs2e
      split at hs2
      · rename_i hrec
        obtain ⟨job_idx, hj, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨sv, iv, ov⟩, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨r2, sA⟩, hd1, hs2⟩ := bind_eq_ok hs2
        cases r2
        case Err => cases Result.ok_injective hs2
        have hji : job_idx ≠ core.num.U32.MAX := by
          simp only [lift] at hj
          cases Result.ok_injective hj
          intro he
          have hl : (alloc.vec.Vec.len inp.jobs).val = inp.jobs.val.length := by simp [alloc.vec.Vec.len]
          have h1 : (UScalar.cast .U32 (alloc.vec.Vec.len inp.jobs)).val = inp.jobs.val.length := by
            rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hl]
            exact Nat.mod_eq_of_lt (by have := hjobs hrec; omega)
          rw [he] at h1
          have h2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have := hjobs hrec
          omega
        have K1 : InstallKeeps inp a
            ({ inp with dep_graph := { inp.dep_graph with stamp := sv, in_deg := iv, out_deg := ov } } : parse.Input) :=
          K0.tables ⟨rfl, rfl, rfl, rfl, InputOuterEq.refl _⟩ (DepTablesEq.refl _)
        have K2 := K1.dep_for hji hrec hwf hwa hx hty hd1
        obtain ⟨⟨r3, sB⟩, hu1, hs2⟩ := bind_eq_ok hs2
        cases r3
        case Err => cases Result.ok_injective hs2
        have K3 := K2.scope hu1
        obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
        have hs4e : s4 = .inl (self1, k, value2) := by cases s4 <;> exact Result.ok_injective hs2
        subst hs4e
        cases value1 with
        | none => cases Result.ok_injective hs4; exact K3
        | some v =>
          obtain ⟨⟨r4, sC⟩, hd2, hs4⟩ := bind_eq_ok hs4
          cases r4
          case Err => cases Result.ok_injective hs4
          have K4 := K3.dep_for hji (K3.2.1.trans hrec) hwf hwa hx (hval v hv1.symm) hd2
          obtain ⟨⟨k', b2⟩, -, hs4⟩ := bind_eq_ok hs4
          simp only [Aeneas.Std.uncurry_apply_pair] at hs4
          split at hs4
          · obtain ⟨⟨r5, sD⟩, hu2, hs4⟩ := bind_eq_ok hs4
            cases r5
            case Err => cases Result.ok_injective hs4
            cases Result.ok_injective hs4
            exact K4.scope hu2
          · cases Result.ok_injective hs4
            exact K4
      · rename_i hrec
        obtain ⟨⟨r2, sA⟩, hd1, hs2⟩ := bind_eq_ok hs2
        cases r2
        case Err => cases Result.ok_injective hs2
        have K2 := K0.dep hwf hwa hx hty hd1
        obtain ⟨⟨r3, sB⟩, hu1, hs2⟩ := bind_eq_ok hs2
        cases r3
        case Err => cases Result.ok_injective hs2
        have K3 := K2.scope hu1
        cases value1 with
        | none => cases Result.ok_injective hs2; exact K3
        | some v =>
          obtain ⟨⟨r4, sC⟩, hd2, hs2⟩ := bind_eq_ok hs2
          cases r4
          case Err => cases Result.ok_injective hs2
          have K4 := K3.dep hwf hwa hx (hval v hv1.symm) hd2
          obtain ⟨⟨k', b2⟩, -, hs2⟩ := bind_eq_ok hs2
          simp only [Aeneas.Std.uncurry_apply_pair] at hs2
          split at hs2
          · obtain ⟨⟨r5, sD⟩, hu2, hs2⟩ := bind_eq_ok hs2
            cases r5
            case Err => cases Result.ok_injective hs2
            cases Result.ok_injective hs2
            exact K4.scope hu2
          · cases Result.ok_injective hs2
            exact K4
  -- the tail: an identity, then the row and, for a checked declaration, its job
  have hc1 := hK1.1
  have hok1 : StoreOK self1.t.u.levels self1.t.scope := by rw [hc1.1]; exact hok
  have hrows1 : EnvRows self1.env rows := by rw [hc1.2.1]; exact hrows
  dsimp only at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases s2 with
  | inr p =>
    exfalso
    have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
    unwind hs2
    all_goals first
      | (simp at hs2; done)
      | (cases Result.ok_injective hs2; done)
      | (have h0 := Sum.inr.inj (Result.ok_injective hs2); rw [← h0] at hp1; cases hp1)
  | inl q =>
  obtain ⟨self2, o⟩ := q
  have hF2 : TailFrame self2 self1 := by
    unwind hs2 using [fingerprint_of_frame]
    all_goals first
      | (simp at hs2; done)
      | (cases Result.ok_injective hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (cases Result.ok_injective hs2; clear_steps; simp_all only [TailFrame, MapsKeep, and_true])
  obtain ⟨ht2, he2, hv2, hr2, hg2, hd2, hdf2, hjb2, hm2⟩ := hF2
  have hmI : MapsKeep self2 inp := hm2.trans hK1.1.2.2.2.2.maps
  dsimp only at h
  split at h
  · -- an uninterpreted row
    obtain ⟨⟨r2, t1⟩, hval1, h⟩ := bind_eq_ok h
    cases r2
    case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
    obtain ⟨⟨r3, e⟩, hins, h⟩ := bind_eq_ok h
    cases r3
    case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    have hok2 : StoreOK self2.t.u.levels self2.t.scope := by rw [ht2]; exact hok1
    obtain ⟨-, -, -, hxt, -⟩ := hbv _ _ _ _ _ _ hval1 hok2 (by rw [ht2, hc1.1]; exact hlw) (by rw [ht2, hc1.1]; exact hinst)
    refine ⟨hK1.grow hok1 (by rw [← ht2]; exact hxt) (fun n hn => ?_) hr2 (by rw [hg2]) hd2, hmI,
      hr2.trans hK1.2.1, fun h0 => (congrArg parse.DepGraph.owner hg2).trans (hK1.2.2.2.2 h0)⟩
    refine declared_insert (a := self2) (b := { self2 with t := t1, env := e }) (by rw [he2]; exact hrows1) rfl hins n ?_
    exact (declared_congr hv2 he2).mpr hn
  · -- a checked row and its job
    obtain ⟨job_idx, -, h⟩ := bind_eq_ok h
    obtain ⟨dg, hdg, h⟩ := bind_eq_ok h
    have hdgo : dg.owner = self2.dep_graph.owner := by
      split at hdg
      · obtain ⟨_, -, hdg⟩ := bind_eq_ok hdg
        obtain ⟨_, -, hdg⟩ := bind_eq_ok hdg
        obtain ⟨_, -, hdg⟩ := bind_eq_ok hdg
        cases Result.ok_injective hdg
        rfl
      · cases Result.ok_injective hdg
        rfl
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ctx, self3⟩, hctx, h⟩ := bind_eq_ok h
    obtain ⟨ht3, he3, hv3, hr3, hg3, hd3, hdf3, hjb3, hm3⟩ := views_context_frame hctx
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, e⟩, hins, h⟩ := bind_eq_ok h
    cases r2
    case Err => cases (Prod.mk.inj (Result.ok_injective h)).1
    obtain ⟨l, -, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hdf : self3.defer_submit = inp.defer_submit := hdf3.trans (hdf2.trans hc1.2.2.2.1)
    have hres : ∃ i1, inp' = { self3 with env := e, count := i1, jobs := v } := by
      cases hdq : self3.defer_submit
      · simp only [hdq, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hge
          have hlen : v.val.length = inp.jobs.val.length + 1 := by
            rw [Layered.Nbe.vec_push hv, List.length_append, hjb3, hjb2, hc1.2.2.2.2.1]; rfl
          rcases hNoSub with hd | hlt
          · rw [← hdf, hdq] at hd; cases hd
          · have : parse.BATCH.val ≤ v.val.length := by simpa [alloc.vec.Vec.len] using hge
            omega
        · obtain ⟨i1, -, h⟩ := bind_eq_ok h
          exact ⟨i1, (Prod.mk.inj (Result.ok_injective h)).2.symm⟩
      · simp only [hdq, ↓reduceIte] at h
        obtain ⟨i1, -, h⟩ := bind_eq_ok h
        exact ⟨i1, (Prod.mk.inj (Result.ok_injective h)).2.symm⟩
    obtain ⟨i1, rfl⟩ := hres
    simp only [lift, alloc.sync.Arc.clone] at hd1 ha1
    cases Result.ok_injective hd1
    cases Result.ok_injective ha1
    have hins' := insert_arc_new hins
    have hgo : self3.dep_graph.owner = self1.dep_graph.owner := by rw [hg3]; exact hdgo.trans (by rw [hg2])
    refine ⟨hK1.grow hok1 (by rw [ht3, ht2]; exact ArenaExtends.refl _) (fun n hn => ?_) (hr3.trans hr2)
      hgo (hd3.trans hd2),
      MapsKeep.trans (b := self3) ⟨rfl, rfl, rfl, rfl, by rw [hdf]⟩ (hm3.trans hmI),
      (hr3.trans hr2).trans hK1.2.1, fun h0 => hgo.trans (hK1.2.2.2.2 h0)⟩
    refine declared_insert (a := self3) (b := { self3 with env := e }) (by rw [he3, he2]; exact hrows1) rfl hins' n ?_
    exact (declared_congr (hv3.trans hv2) (he3.trans he2)).mpr hn

#print axioms install_depClosed

/-- A constant record keeps the dependency table in use closed and marks nothing outside the input's
expressions: its type and value are expressions of the index map, and a mutual block leaves the tables. -/
theorem constantArm_depClosed (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {v : json.Value}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp) (hdc : DepClosed inp)
    (hdefer : inp.defer_submit = true) (hjobs : inp.jobs.val.length < 2 ^ 32 - 1)
    (h : ConstantArm inp inp' v) :
    DepClosed inp' ∧ (MarksBelow inp (arenaLen inp.t.scope.nodes) → MarksBelow inp' (arenaLen inp.t.scope.nodes)) := by
  have dec : ∀ {w : json.Value} {e : U32}, parse.Input.expr inp w = Result.ok (.Ok e) →
      ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) e raw := fun hw => by
    obtain ⟨raw, hr, -⟩ := expr_ok hT hw
    exact ⟨raw, hr⟩
  rcases h with ⟨d, value, thm, ⟨kind, d0, hb, hcases⟩, hdecl⟩ | ⟨d, all, safety, -, -, hcm⟩
  · unfold parse.Input.declaration at hdecl
    obtain ⟨-, -, -, ⟨w, hw⟩, -, -⟩ := base_decl_ok hb
    have hty0 := dec hw
    have hcore : (∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty raw) ∧
        ∀ x, value = some x → ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) x raw := by
      rcases hcases with ⟨-, rfl, rfl⟩ | ⟨e, hints, x, wa, wb, -, rfl, -, hwb, -, -, u, p, rfl⟩ |
        ⟨-, rfl, x, w', rfl, hw'⟩
      · exact ⟨hty0, fun _ h => by cases h⟩
      · exact ⟨hty0, fun y hy => by cases hy; exact dec hwb⟩
      · exact ⟨hty0, fun y hy => by cases hy; exact dec hw'⟩
    exact (install_depClosed hbv hok hlw hinst hE.table hdc (.inl hdefer) (fun _ => hjobs) hok.terms.nodesWF
      (ArenaExtends.refl _) hcore.1 hcore.2 hdecl).1
  · obtain ⟨defs, -, -, -, -, hcl⟩ := clique_member_ok hcm
    rcases hcl with ⟨cl, -, rfl⟩ | ⟨sf, -, hmb⟩
    · exact ⟨hdc.tables ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hm u hu => hm u hu⟩
    · have hdc0 : DepClosed { inp with clique := none } := hdc.tables ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hfr := mutual_definition_block_frame (inp := { inp with clique := none }) hok hE hmb
      refine ⟨mutual_definition_block_depClosed (inp := { inp with clique := none }) hok hE hdc0 hmb,
        fun hm u hu => hm u ?_⟩
      rw [hfr] at hu
      exact hu

#print axioms constantArm_depClosed

/-- Inputs with the same dependency tables mark the same nodes. -/
theorem DepKeep.marksBelow {a b : parse.Input} {N : Nat} (hk : DepKeep a b) (h : MarksBelow b N) :
    MarksBelow a N := fun u hu => h u (by
  unfold DepMarked at hu ⊢
  rw [hk.1, hk.2.1, hk.2.2] at hu
  exact hu)

/-- A quotient record (`quotient.rs:9-15`) and `finish_package` leave the dependency tables as they were:
the table in use stays closed once the arena grows and the declared constants stay declared, and it
marks the same nodes. -/
theorem quotArm_depClosed {inp inp1 inp' : parse.Input} {v : json.Value} {N : Nat}
    (hq : quotient.add inp v = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp'))
    (hdc : DepClosed inp) (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes) (hdecl : ∀ n, Declared inp n → Declared inp' n) :
    DepClosed inp' ∧ (MarksBelow inp N → MarksBelow inp' N) := by
  obtain ⟨_, _, _, _, _, hqd⟩ := quotient_add_frame hq
  have hk1 := quotient_declare_depKeep hqd
  unfold parse.Input.finish_package at hfp
  obtain ⟨s, -, hfp⟩ := bind_eq_ok hfp
  obtain ⟨i, -, hfp⟩ := bind_eq_ok hfp
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hfp)
  exact ⟨DepClosed.grow hdc hok hxN hdecl hk1.1 hk1.2.2 hk1.2.1, fun hm => hk1.marksBelow hm⟩

#print axioms quotArm_depClosed

end Layered.Check
