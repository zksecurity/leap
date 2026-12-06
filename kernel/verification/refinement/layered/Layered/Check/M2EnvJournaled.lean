import Layered.Check.EnvOps
import Layered.Check.Transaction
import Layered.Check.EntryPointsSoundness

/-!
# M2 `EnvJournaled` Preservation across `with_saved_decls`, `flush`, `install`, and `declare`

Wires M2's environment undo-journal invariant `EnvJournaled` into the M1 declaration/flush pipeline
and `with_saved_decls` (`restore_decls`):
- `with_saved_decls_journaled`: `save_decls` + `restore_decls` preserves `EnvJournaled` while
  keeping names interned by the inner pass,
- `env_name_journaled`: `env.Environment.name` preserves `EnvJournaled`,
- `finish_journaled`, `submit_jobs_journaled`, `submit_journaled`, `flush_journaled`: batch
  submission and settlement preserve `EnvJournaled`, `NameTablesOK`, `EnvOK`, and term-store
  invariants,
- `input_install_safe_journaled`: `parse.Input.install` on safe declarations preserves
  `EnvJournaled` (including the auto-submit path),
- `quotient_declare_journaled` and `declare_safe_ordinary_or_quot_journaled`: `quotient.declare`
  and `declaration.Input.declare` (duplicates, safe `Axiom`/`Definition`/`Theorem`/`Opaque`,
  and `Quotient`) preserve `EnvJournaled`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Metalean
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. General `EnvJournaled` Congruence and `with_saved_decls` (`restore_decls`) -/

/-- `EnvJournaled` depends on `names` and `name_keys` only through `arenaVals`. -/
theorem EnvJournaled.congr_vals {ev ev' : env.Environment} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps)
    (hd : ev'.decls = ev.decls) (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hn : arenaVals ev'.names = arenaVals ev.names)
    (hk : arenaVals ev'.name_keys = arenaVals ev.name_keys) :
    EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold EnvJournaled
  rw [hd, hm, hi]
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw hn hk⟩

/-- `parse.Input.with_saved_decls` (`save_decls` + `restore_decls`) preserves `EnvJournaled`:
`restore_decls` reinstates the saved `decls` map (with its intact undo journal) while keeping the
inner step's journaled `name_map`, `name_intern`, `names`, and `name_keys`. -/
theorem with_saved_decls_journaled {T T1 : Type}
    {inst : core.ops.function.FnOnce T1 parse.Input
      (core.result.Result T (error_ast.Error error.Diagnostic) × parse.Input)}
    {inp inp' : parse.Input} {f : T1} {x : T} {snaps : List env.Environment}
    (hj : EnvJournaled inp.env snaps)
    (h : parse.Input.with_saved_decls inst inp f = Result.ok (.Ok x, inp'))
    (hInner : ∀ inp0 inp1,
      inp0.env.decls = inp.env.decls → inp0.env.checking_cache = inp.env.checking_cache →
      inp0.env.names = inp.env.names → inp0.env.name_map = inp.env.name_map →
      inp0.env.name_keys = inp.env.name_keys → inp0.env.name_intern = inp.env.name_intern →
      EnvJournaled inp0.env snaps →
      inst.call_once f inp0 = Result.ok (.Ok x, inp1) → EnvJournaled inp1.env snaps) :
    EnvJournaled inp'.env snaps := by
  obtain ⟨inp0, inp1, hd0, hc0, hn0, hm0, hk0, hi0, -, -, hcall, hd', -, hn', hm', hk', hi', -, -⟩ :=
    with_saved_decls_ok h
  have hj0 : EnvJournaled inp0.env snaps := hj.congr hd0 hm0 hi0 hn0 hk0
  have hj1 : EnvJournaled inp1.env snaps := hInner inp0 inp1 hd0 hc0 hn0 hm0 hk0 hi0 hj0 hcall
  obtain ⟨hjd, hfd, -, -, -, -, -⟩ := hj
  obtain ⟨-, -, hjn, hfn, hji, hfi, hpw⟩ := hj1
  unfold EnvJournaled
  rw [hd', hm', hi']
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw (by rw [hn']) (by rw [hk'])⟩

/-! ### 2. `env.Environment.name` Journal Preservation -/

private theorem env_name_loop_journaled (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res →
      ∀ snaps : List env.Environment, EnvJournaled ev snaps → EnvJournaled res.2 snaps := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h snaps hj
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, -, h⟩ := bind_eq_ok h
    have hj1 : EnvJournaled ev1 snaps := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Sum.inr.inj (Result.ok_injective hs1)
            exact hj
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          exact str_name_journaled hj hsn
        · cases Result.ok_injective hb2
          exact hj
    exact ih ev1 n1 start1 i3 res h snaps hj1
  · cases Result.ok_injective h
    exact hj

/-- `Environment::name` (`env.rs`) preserves `EnvJournaled`. -/
theorem env_name_journaled {ev ev' : env.Environment} {s : Str} {n : U32}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.name ev s = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hj
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact env_name_loop_journaled s bytes ev 0#u32 0#usize 0#usize (n, ev') h snaps hj

/-! ### 3. `finish`, `submit_jobs`, `submit`, and `flush` Journal Preservation -/

/-- `parse.Input.finish` preserves `EnvJournaled`, `NameTablesOK`, `EnvOK`, and term invariants. -/
theorem finish_journaled
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (hj : EnvJournaled inp.env snaps)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps ∧ NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hok', hlw', hinst', -, -, -, -, -,
    hd, hm, hi, -, hcn, hck, hnt', hE', -⟩ := finish_framing hMapErrOk hok hlw hinst hnt.flush hE h
  exact ⟨hj.congr_vals hd hm hi
    (arenaVals_eq_of_cells hnt.1 hnt'.1 hcn)
    (arenaVals_eq_of_cells hnt.2.1 hnt'.2.1 hck), NameTablesOK.of_flush hnt' hnt hi hck, hE', hok', hlw', hinst'⟩

/-- `parse.Input.submit_jobs` preserves `EnvJournaled`, `NameTablesOK`, `EnvOK`, and term invariants. -/
theorem submit_jobs_journaled
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (hj : EnvJournaled inp.env snaps)
    (h : parse.Input.submit_jobs inp store_budget = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps ∧ NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -,
    hd, hm, hi, -, hcn, hck, hnt', hE', -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hok', hlw', hinst', -⟩ :=
    submit_jobs_ok hPool hArcGetMut (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
      hok hlw hinst hnt.flush h
  exact ⟨hj.congr_vals hd hm hi
    (arenaVals_eq_of_cells hnt.1 hnt'.1 hcn)
    (arenaVals_eq_of_cells hnt.2.1 hnt'.2.1 hck), NameTablesOK.of_flush hnt' hnt hi hck, hE' ctx rows hE, hok', hlw',
    hinst'⟩

/-- `parse.Input.submit` preserves `EnvJournaled`, `NameTablesOK`, `EnvOK`, and term invariants. -/
theorem submit_journaled
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {store_budget : Usize} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (hj : EnvJournaled inp.env snaps)
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps ∧ NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t := by
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨inp1, hfin, -, -, -, hcase⟩ := submit_ok hMapErr1 h
  obtain ⟨hj1, hnt1, hE1, hok1, hlw1, hinst1⟩ :=
    finish_journaled hMapErrOk hok hlw hinst hnt hE hj hfin
  rcases hcase with ⟨-, rfl⟩ | ⟨-, hsub, -, -, -, -⟩
  · exact ⟨hj1, hnt1, hE1, hok1, hlw1, hinst1⟩
  · exact submit_jobs_journaled (inp := { inp1 with transaction_failed := true })
      (inp' := { inp' with transaction_failed := true })
      hPool hArcGetMut hok1 hlw1 hinst1 hnt1 hE1 hj1 hsub

/-- `parse.Input.flush` preserves `EnvJournaled`, `NameTablesOK`, `EnvOK`, and term invariants. -/
theorem flush_journaled
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (hj : EnvJournaled inp.env snaps)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps ∧ NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t := by
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨-, -, -, -, -, -, -, -, inp1, inp2, hfin1, hmid, hfin2⟩ := flush_ok hMapErr1 h
  obtain ⟨hj1, hnt1, hE1, hok1, hlw1, hinst1⟩ :=
    finish_journaled hMapErrOk hok hlw hinst hnt hE hj hfin1
  rcases hmid with ⟨-, rfl⟩ | ⟨-, sb, -, hsub⟩
  · exact finish_journaled hMapErrOk hok1 hlw1 hinst1 hnt1 hE1 hj1 hfin2
  · obtain ⟨hj2, hnt2, hE2, hok2, hlw2, hinst2⟩ :=
      submit_jobs_journaled (inp := { inp1 with transaction_failed := true })
        (inp' := { inp2 with transaction_failed := true })
        hPool hArcGetMut hok1 hlw1 hinst1 hnt1 hE1 hj1 hsub
    exact finish_journaled (inp := inp2) hMapErrOk hok2 hlw2 hinst2 hnt2 hE2 hj2 hfin2

/-! ### 4. `parse.Input.install`, `quotient.declare`, and `declaration.Input.declare` Journal Preservation -/

private theorem env_insert_arc_journaled {ev ev' : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hi : env.Environment.insert_arc ev d = Result.ok (r, ev')) :
    EnvJournaled ev' snaps := by
  have hi' : env.Environment.insert ev d = Result.ok (r, ev') := by
    unfold env.Environment.insert
    simpa [lift, alloc.sync.Arc.new, bind_ok] using hi
  exact env_insert_journaled hj hi'

private theorem env_insert_arc_nameTables {ev ev' : env.Environment} {d : env.Decl}
    {rows : U32 → Option env.Decl} (hRows : EnvRows ev rows) (hnt : NameTablesOK ev)
    (hi : env.Environment.insert_arc ev d = Result.ok (.Ok (), ev')) :
    NameTablesOK ev' := by
  have hi' : env.Environment.insert ev d = Result.ok (.Ok (), ev') := by
    unfold env.Environment.insert
    simpa [lift, alloc.sync.Arc.new, bind_ok] using hi
  obtain ⟨_, _, hn, hm, hk, hint⟩ := env_insert_rows hRows hi'
  exact hnt.congr hn hm hk hint

/-- `parse.Input.install` on a safe declaration preserves `EnvJournaled`, including when
auto-submit triggers. -/
theorem input_install_safe_journaled
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hj : EnvJournaled inp.env snaps)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps := by
  obtain ⟨-, hTyCl, hValCl, -⟩ :=
    input_install_safe_ok hok hnt hE hlive hknOK hNoLoc hSafe hKind hNamed h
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
        | Ok u1 =>
          cases u1
          obtain ⟨sVal, hsVal, hM⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            have hp1 := (Prod.mk.inj (Result.ok_injective hM)).1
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
            have hveq1 : value1 = value := by
              cases value with
              | none => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
              | some v =>
                obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
                cases r2 with
                | Err _ => cases Result.ok_injective hsVal
                | Ok u2 => cases u2; exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
            subst value1
            obtain ⟨unint, hunint, hM⟩ := bind_eq_ok hM
            have huF : unint = false := by
              rw [hSafe.1, hSafe.2] at hunint
              simp only [Bool.false_eq_true, ↓reduceIte] at hunint
              exact (Result.ok_injective hunint).symm
            subst huF
            obtain ⟨s1, hs1, hAfter1⟩ := bind_eq_ok hM
            have hS1All : match s1 with
                | Sum.inr p => ∃ e, p.1 = core.result.Result.Err e
                | Sum.inl (self1, k1, value2) => InputInstallCoreEq self1 inp ∧ k1 = d.kind ∧ value2 = value := by
              have hs := hs1
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              obtain ⟨s2, hs2, hEq⟩ := bind_eq_ok hs
              have hsEq : s2 = s1 := by cases s2 <;> exact Result.ok_injective hEq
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
                        | false => cases Result.ok_injective hs4; exact ⟨hC3', hkEq, rfl⟩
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
                        | false => cases Result.ok_injective hs2; exact ⟨hC3', hkEq, rfl⟩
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
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok hAfter1
              cases s2 with
              | inr p =>
                exfalso
                have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
                unwind hs2
                all_goals first
                  | (simp at hs2; done)
                  | (cases Result.ok_injective hs2; done)
                  | (have h0 := Sum.inr.inj (Result.ok_injective hs2); rw [← h0] at hp1; cases hp1)
              | inl tup2 =>
                rcases tup2 with ⟨self2, idOpt⟩
                have hCore2 : InputInstallCoreEq self2 self1 := by
                  unwind hs2 using [fingerprint_of_install_core]
                  all_goals first
                    | (simp at hs2; done)
                    | (cases Result.ok_injective hs2; done)
                    | (cases Sum.inl.inj (Result.ok_injective hs2);
                       first | exact InputInstallCoreEq.refl _ | assumption)
                have hCore20 : InputInstallCoreEq self2 inp := hCore2.trans hCore1
                simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
                obtain ⟨dg, _, h⟩ := bind_eq_ok h
                simp only [alloc.sync.Arc.new] at h
                obtain ⟨⟨ctx3, self3⟩, hctx3, h⟩ := bind_eq_ok h
                simp only [alloc.sync.Arc.clone] at h
                obtain ⟨⟨rIns, e4⟩, hins, h⟩ := bind_eq_ok h
                cases rIns with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok uIns =>
                  cases uIns
                  obtain ⟨lim, _, h⟩ := bind_eq_ok h
                  obtain ⟨vJobs, _, h⟩ := bind_eq_ok h
                  have hE2 : EnvOK self2.t self2.env self2.context rows := by
                    rw [hCore20.1, hCore20.2.1, hCore20.2.2.2.2.2.2.2.2.2.2.2.1]; exact hE
                  have hnt2 : NameTablesOK self2.env := by rw [hCore20.2.1]; exact hnt
                  have hlive2 : self2.context.live = false := by
                    rw [hCore20.2.2.2.2.2.2.2.2.2.2.2.1]; exact hlive
                  have hknOK2 : KnownOK self2.env self2.context self2.context.known := by
                    rw [hCore20.2.1, hCore20.2.2.2.2.2.2.2.2.2.2.2.1]; exact hknOK
                  have hNoLoc2 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
                      U32.Insts.Leap_kernelStorageStableHash self2.views.«local» = Result.ok 0#usize := by
                    rw [hCore20.2.2.2.2.2.2.2.2.1]; exact hNoLoc
                  obtain ⟨ht3, he3, -, -, -, -, -, -, -, -, -, -, -, -, -, hE3⟩ :=
                    views_context_ok (self := { self2 with dep_graph := dg }) hnt2 hE2 hlive2 hknOK2 hNoLoc2 hctx3
                  have hEnv3 : self3.env = inp.env := he3.trans hCore20.2.1
                  have hT3 : self3.t = inp.t := ht3.trans hCore20.1
                  let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
                  have hins' : env.Environment.insert self3.env d1 = Result.ok (.Ok (), e4) := by
                    unfold env.Environment.insert
                    simp only [lift, alloc.sync.Arc.new, bind_ok]
                    exact hins
                  have hj4 : EnvJournaled e4 snaps := env_insert_arc_journaled (hEnv3 ▸ hj) hins
                  have hnt4 : NameTablesOK e4 := env_insert_arc_nameTables hE3.table (hEnv3 ▸ hnt) hins
                  have hRowD1 : RowOK self3.t self3.env d1 := by
                    refine ⟨hT3 ▸ hTyCl, ?_, ?_, ?_, ?_, fun _ _ _ => hSafe, hEnv3 ▸ hNamed, ?_⟩
                    · intro val hints hk
                      rcases hKind with hA | ⟨v, hi, hD, hveq⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk; exact hT3 ▸ hValCl val hveq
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
                    · intro q hk
                      rcases hKind with hA | ⟨_, _, hD, _⟩ | hO
                      · rw [hA] at hk; cases hk
                      · rw [hD] at hk; cases hk
                      · rw [hO] at hk; cases hk
                  have hE4 : EnvOK self3.t e4 self3.context (Function.update rows d.name (some d1)) :=
                    hE3.insert hins' hRowD1
                  cases hds : self3.defer_submit with
                  | true =>
                    rw [hds] at h; simp only [↓reduceIte] at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact hj4
                  | false =>
                    rw [hds] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                    split at h
                    · obtain ⟨sb, _, h⟩ := bind_eq_ok h
                      obtain ⟨⟨r3, self4⟩, hsub, h⟩ := bind_eq_ok h
                      cases r3 with
                      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                      | Ok u3 =>
                        cases u3
                        obtain ⟨_, _, h⟩ := bind_eq_ok h
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact (submit_journaled hPool hArcGetMut hMapErrOk
                          (hT3 ▸ hok) (hT3 ▸ hlw) (hT3 ▸ hinst) hnt4 hE4 hj4 hsub).1
                    · obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact hj4

private theorem display_journaled (inp : parse.Input) :
    ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      ∀ snaps : List env.Environment, EnvJournaled inp.env snaps → EnvJournaled res.2.env snaps := by
  partial_induct parse.views.Input.display
  intro loop ih n res h snaps hj
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  cases o1 with
  | some _ =>
    cases Result.ok_injective h
    exact hj
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nk1, _, h⟩ := bind_eq_ok h
    cases nk1 with
    | Root =>
      cases Result.ok_injective h
      exact hj
    | Str pre s =>
      obtain ⟨⟨p, self1⟩, hrec, h⟩ := bind_eq_ok h
      have hj1 := ih pre (p, self1) hrec snaps hj
      change (if p = pre then _ else _) = _ at h
      by_cases hpeq : p = pre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        cases Result.ok_injective h
        exact hj1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨s1, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨n1, e⟩, hsn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact str_name_journaled hj1 hsn
    | Num pre i =>
      obtain ⟨⟨p, self1⟩, hrec, h⟩ := bind_eq_ok h
      have hj1 := ih pre (p, self1) hrec snaps hj
      change (if p = pre then _ else _) = _ at h
      by_cases hpeq : p = pre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        cases Result.ok_injective h
        exact hj1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨⟨n1, e⟩, hnn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact num_name_journaled hj1 hnn

private theorem display_name_journaled {inp inp' : parse.Input} {n d : U32}
    {snaps : List env.Environment} (hj : EnvJournaled inp.env snaps)
    (h : parse.views.Input.display_name inp n = Result.ok (d, inp')) :
    EnvJournaled inp'.env snaps := by
  unfold parse.views.Input.display_name at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  by_cases hi : i = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    by_cases hi1 : i1 = 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi1)] at h
      exact display_journaled inp n (d, inp') h snaps hj
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at h
    exact display_journaled inp n (d, inp') h snaps hj

private theorem quotient_prerequisite_journaled {inp inp' : parse.Input} {text : Str} {n : U32}
    {snaps : List env.Environment}
    (h : quotient.prerequisite inp text = Result.ok (n, inp'))
    (hj : EnvJournaled inp.env snaps) :
    EnvJournaled inp'.env snaps := by
  unfold quotient.prerequisite at h
  obtain ⟨⟨n0, e⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    obtain ⟨n1, _, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact env_name_journaled hj he
  | false =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact env_name_journaled hj he

/-- `quotient.declare` preserves `EnvJournaled`. -/
theorem quotient_declare_journaled {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    {snaps : List env.Environment} (hj : EnvJournaled inp.env snaps)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps := by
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
      have hj1 : EnvJournaled input1.env snaps := by
        cases bRoot with
        | false =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hdisp
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
          exact hj
        | true =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hdisp
          obtain ⟨⟨d1, inp2⟩, hdn, hdisp⟩ := bind_eq_ok hdisp
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
          exact display_name_journaled hj hdn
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
          have hj2 := quotient_prerequisite_journaled hpr1 hj1
          obtain ⟨⟨_, input3⟩, hpr2, h⟩ := bind_eq_ok h
          have hj3 := quotient_prerequisite_journaled hpr2 hj2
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
              have hj5 := quotient_prerequisite_journaled hpr3 hj3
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
                                                          exact env_insert_journaled hj5 hins
                  | _ =>
                    rw [hvk] at h; dsimp only at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- `declaration.Input.declare` preserves `EnvJournaled` on identical redeclarations,
safe `Axiom`/`Definition`/`Theorem`/`Opaque` declarations, and `Quotient` declarations. -/
theorem declare_safe_ordinary_or_quot_journaled
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {d : declaration.Declaration}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoMod : inp.views.current = none)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hForm :
      (∃ sig, d = .Axiom sig false) ∨
      (∃ sig val hints, d = .Definition sig val hints .Safe) ∨
      (∃ sig val, d = .Theorem sig val) ∨
      (∃ sig val, d = .Opaque sig val false) ∨
      (∃ sig kind, d = .Quotient sig kind))
    (hj : EnvJournaled inp.env snaps)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    EnvJournaled inp'.env snaps := by
  have hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () := fun r t t' h0 => (hMapErrOk r t t' h0).1
  obtain ⟨-, -, -, -, hcases⟩ := declare_ok_dispatch hMapErr1 hNoMod h
  rcases hcases with ⟨-, rfl⟩ | ⟨-, harm⟩
  · exact hj
  · rcases hForm with ⟨sig, rfl⟩ | ⟨sig, val, hints, rfl⟩ | ⟨sig, val, rfl⟩ |
        ⟨sig, val, rfl⟩ | ⟨sig, kind, rfl⟩
    · obtain ⟨decl, hid, hins⟩ := harm
      obtain ⟨-, -, -, hk, hu, hp, -, ⟨_, hcell⟩, -, -⟩ := signature_into_decl_ok hid
      exact input_install_safe_journaled hPool hArcGetMut hMapErrOk hok hlw hinst hnt hE hlive hknOK
        hNoLoc ⟨hu, hp⟩ (.inl hk) (arenaCell_some_lt hnt.1 hcell) hj hins
    · obtain ⟨-, decl, hid, hins⟩ := harm
      obtain ⟨-, -, -, hk, hu, hp, -, ⟨_, hcell⟩, -, -⟩ := signature_into_decl_ok hid
      exact input_install_safe_journaled hPool hArcGetMut hMapErrOk hok hlw hinst hnt hE hlive hknOK
        hNoLoc ⟨hu, hp⟩ (.inr (.inl ⟨val, hints, hk, rfl⟩)) (arenaCell_some_lt hnt.1 hcell) hj hins
    · obtain ⟨-, decl, hid, hins⟩ := harm
      obtain ⟨-, -, -, hk, hu, hp, -, ⟨_, hcell⟩, -, -⟩ := signature_into_decl_ok hid
      exact input_install_safe_journaled hPool hArcGetMut hMapErrOk hok hlw hinst hnt hE hlive hknOK
        hNoLoc ⟨hu, hp⟩ (.inr (.inr hk)) (arenaCell_some_lt hnt.1 hcell) hj hins
    · obtain ⟨-, decl, hid, hins⟩ := harm
      obtain ⟨-, -, -, hk, hu, hp, -, ⟨_, hcell⟩, -, -⟩ := signature_into_decl_ok hid
      exact input_install_safe_journaled hPool hArcGetMut hMapErrOk hok hlw hinst hnt hE hlive hknOK
        hNoLoc ⟨hu, hp⟩ (.inr (.inr hk)) (arenaCell_some_lt hnt.1 hcell) hj hins
    · obtain ⟨kindStr, s, decl, inp1, -, -, -, hq, hfp⟩ := harm
      obtain ⟨-, -, hEnvEq, -⟩ := finish_package_ok hfp
      rw [hEnvEq]
      exact quotient_declare_journaled hj hq

#print axioms with_saved_decls_journaled
#print axioms env_name_journaled
#print axioms finish_journaled
#print axioms submit_jobs_journaled
#print axioms submit_journaled
#print axioms flush_journaled
#print axioms input_install_safe_journaled
#print axioms quotient_declare_journaled
#print axioms declare_safe_ordinary_or_quot_journaled

end Layered.Check
