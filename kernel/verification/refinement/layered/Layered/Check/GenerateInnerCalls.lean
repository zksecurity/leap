import Layered.Check.PackageVerdicts
import Layered.Check.FreshEngine
import Layered.Check.Iter
import Model.ProofParts

/-! # Context and store selection at the checker binds of inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe.Physical
namespace Layered.Check

/-- A stage's context read and store selection: `stage_store` (`parse.rs`) at the entry input's context, from
the checking store handed to the stage. -/
structure PackageCapture (entry : parse.Input) (checks : nbe.Store) where
  ctx : synthetic.Context
  selected : nbe.Store
  rest : nbe.Store
  capture : parse.views.Input.context entry = Result.ok ctx
  selectStore : parse.Input.stage_store entry checks ctx = Result.ok (selected, rest)

/-- The captured context is the entry input's context. -/
theorem PackageCapture.ctx_eq {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks) :
    p.ctx = entry.context :=
  input_context_eq p.capture

/-- Under `scope`, a verdict map `vs` tagged with `k` is eligible whenever a nonlive context resolves `k`. -/
def ScopeHolder (scope : CheckScope) (k : nbe.Known) (vs : NativeVerdicts) : Prop :=
  match scope with
  | .full => True
  | .package eligible =>
    ∀ (ev : env.Environment) (c : synthetic.Context), c.live = false →
      KnownResolutions ev c k → ∀ n, (n, true) ∈ vs.contents.entries → eligible k n

theorem ScopeHolder.of_provenance {scope : CheckScope} {s out : nbe.Store}
    {base : nbe.Known × NativeVerdicts}
    (old : ScopeHolder scope s.verdict_known s.native)
    (imported : ScopeHolder scope base.1 base.2) (src : VerdictsFrom out s base) :
    ScopeHolder scope out.verdict_known out.native := by
  cases scope with
  | full => trivial
  | package eligible =>
    intro ev c hlive hres n hmem
    rcases src n hmem with ⟨h, key⟩ | ⟨h, key⟩
    · rw [key] at hres ⊢
      exact old ev c hlive hres n h
    · rw [key] at hres ⊢
      exact imported ev c hlive hres n h

theorem ScopeHolder.of_eq {scope : CheckScope} {s out : nbe.Store}
    (h : ScopeHolder scope s.verdict_known s.native)
    (hn : out.native = s.native) (hk : out.verdict_known = s.verdict_known) :
    ScopeHolder scope out.verdict_known out.native := by
  rw [hn, hk]; exact h

theorem ScopeHolder.nativeOK_static {scope : CheckScope} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {s : nbe.Store} {reader : env.Environment}
    (hs : ScopeHolder scope s.verdict_known s.native)
    (hkey : s.verdict_known = kn) (hlive : ctx.live = false) (hres : KnownResolutions ev ctx kn)
    (hcur : VerdictsOK t ev ctx s.native) :
    NativeOK (scope.world (staticWorld t ev ctx kn)) ⟨s, reader⟩ := by
  cases scope with
  | full => exact hcur.nativeOK_static
  | package eligible =>
    intro n yes hmem hy
    subst yes
    have hauth : (CheckScope.world (.package eligible) (staticWorld t ev ctx kn)).authorized n :=
      ⟨hcur n hmem, hkey ▸ hs ev ctx hlive (hkey ▸ hres) n hmem⟩
    exact ⟨fun _ _ => hauth, fun _ _ => hauth, fun _ => hauth⟩

theorem ScopeHolder.nativeOK_engine {scope : CheckScope} {ck : check.Checker}
    {s : nbe.Store} {reader : env.Environment}
    (hs : ScopeHolder scope s.verdict_known s.native)
    (hkey : s.verdict_known = ck.en.known) (hlive : ck.en.context.live = false)
    (hres : KnownResolutions ck.en.env ck.en.context ck.en.known)
    (hcur : VerdictsOK ck.en.t ck.en.env ck.en.context s.native) :
    NativeOK (scopedEngineWorld scope ck.en) ⟨s, reader⟩ := by
  cases scope with
  | full => exact hcur.nativeOK_for
  | package eligible =>
    intro n yes hmem hy
    subst yes
    have hauth : (scopedEngineWorld (.package eligible) ck.en).authorized n :=
      ⟨hcur n hmem, by change eligible ck.en.known n; rw [← hkey]; exact hs ck.en.env ck.en.context hlive (hkey ▸ hres) n hmem⟩
    exact ⟨fun _ _ => hauth, fun _ _ => hauth, fun _ => hauth⟩

/-- The selected store is justified at a checker over the entry's terms and environment at the captured context. -/
theorem PackageCapture.checker_native {scope : CheckScope} {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    {ck : check.Checker} (cache : KnownResolutions entry.env entry.context entry.context.known)
    (hlive : entry.context.live = false)
    (holder : HolderOK entry.t entry.env checks.verdict_known checks.native)
    (base : HolderOK entry.t entry.env entry.base_verdicts.1 entry.base_verdicts.2)
    (hS : ScopeHolder scope checks.verdict_known checks.native)
    (hB : ScopeHolder scope entry.base_verdicts.1 entry.base_verdicts.2)
    (ht : ck.en.t = entry.t) (he : ck.en.env = entry.env) (hc : ck.en.context = p.ctx)
    (hkn : ck.en.known = p.ctx.known) :
    VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native ∧
    NativeOK (scopedEngineWorld scope ck.en) ⟨p.selected, entry.env⟩ := by
  have res : KnownResolutions entry.env p.ctx p.ctx.known := by
    rw [p.ctx_eq]
    exact cache
  obtain ⟨_, _, _, _, _, valid, _⟩ := stage_store_frame res holder base p.selectStore
  obtain ⟨hKey, hProv⟩ := stage_store_from p.selectStore
  have v : VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native := by
    rw [ht, he, hc]
    exact valid
  refine ⟨v, (ScopeHolder.of_provenance hS hB hProv).nativeOK_engine (hKey.trans hkn.symm)
    (by rw [hc, p.ctx_eq]; exact hlive) (by rw [he, hc, hkn]; exact res) v⟩

/-- At an input with a clean cache, the live environment invariant holds at the captured context, over any terms. -/
theorem PackageCapture.envCtx {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : CachedContextOK entry) (names : NameMapTotal entry.env) (route : SpellingRouteTotal entry) :
    ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' entry.env synthetic.Context.LIVE rows' → EnvOK t' entry.env p.ctx rows' :=
  fun _ _ live => input_context_envOK live cache names route p.capture

/-- The locals a checker saves before handing back its parts are the engine's locals. -/
theorem saved_locals_eq {en : nbe.Engine} {s : Slice (U32 × Option U32)} {sl : alloc.vec.Vec (U32 × Option U32)}
    (hs : nbe.Engine.impl.locals en = Result.ok s)
    (hsl : alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s = Result.ok sl) : sl = en.locals := by
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) (alloc.vec.Vec.deref en.locals)
    (fun _ _ => rfl)
  rw [hsl, WP.spec_ok] at hsp
  exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using (congrArg Slice.val hsp).symm)

private theorem map_err_ok_eq {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {op : O} {v : T}
    (h : core.result.Result.map_err inst r op = Result.ok (.Ok v)) : r = .Ok v := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok x => cases Result.ok_injective h; rfl
  | Err e => obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h

open scoped Model.ProofParts

start_proof generate_inner_calls_parts {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive result indexLevels}
    (run : inductive.generate_inner inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 formCtorNames shapes recPs elim,
      ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1,
      ∃ saved evSaved savedWritten tempInp,
      ∃ p2 : PackageCapture tempInp checks1,
      ∃ ck2 end2 t4 checks2 restored truncated inp1 checks3 before2 before3 t7 e7,
      ∃ p3 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck3 end3 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.init_projs_eta inds recursive = Result.ok (.Ok ()) ∧
      inductive.init_k_target t2 inds ctors result = Result.ok (.Ok ()) ∧
      inductive.check_large_elim t2 inds result = Result.ok (.Ok ()) ∧
      env.Environment.save_decls inp.env = Result.ok (saved, evSaved) ∧
      env.Environment.written_len evSaved = Result.ok savedWritten ∧
      inductive.declare_inductive_formers_as_axioms
        { inp with t := t2, env := evSaved, transaction_failed := true } inds = Result.ok (.Ok (), tempInp) ∧
      check.Checker.continuing cfg tempInp.t tempInp.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result i.is_impredicative .Positive = Result.ok (.Ok shapes, end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      inductive.check_eta_certified_shape inds (alloc.vec.Vec.deref shapes) = Result.ok (.Ok ()) ∧
      env.Environment.restore_decls tempInp.env saved = Result.ok restored ∧
      env.Environment.truncate_writes restored savedWritten = Result.ok truncated ∧
      parse.views.Input.refresh_context
        { tempInp with t := t4, transaction_failed := inp.transaction_failed, env := truncated } false =
        Result.ok inp1 ∧
      nbe.Store.reset_keeping_verdicts checks2 = Result.ok checks3 ∧
      inductive.declare_checked_inductives inp1 inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      inductive.declare_constructors before2 ctors i.params = Result.ok (.Ok (), before3) ∧
      (if i.has_large_elim then do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)
        else Result.ok (before3.t, before3.env, ps, 0#u32)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety cfg t7 e7 p3.ctx p3.selected recPs i.d.unsafe_ = Result.ok ck3 ∧
      inductive.recursor_declarations ck3 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) i.is_k i.has_large_elim elim =
        Result.ok (.Ok decls, end3) ∧
      check.Checker.into_parts end3 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  unfold inductive.generate_inner at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default] at run
  obtain ⟨table, collectEq, run⟩ := bind_eq_ok run
  obtain ⟨i, at0, run⟩ := bind_eq_ok run
  simp only [at0, bind_ok] at run
  obtain ⟨ps, clone0, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, paramsEq, run⟩ := bind_eq_ok run
  obtain ⟨ctx1, capEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨store1, take1⟩, sel1, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms1, empty1⟩, termsEq1, run⟩ := bind_eq_ok run
  have termsSame1 := take_terms termsEq1
  subst terms1
  obtain ⟨vp1, clone1, run⟩ := bind_eq_ok run
  obtain ⟨ck1, open1, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, end1, params⟩, formers, run⟩ := bind_eq_ok run
  obtain ⟨ls, lsEq1, run⟩ := bind_eq_ok run
  obtain ⟨local1, localEq1, run⟩ := bind_eq_ok run
  obtain ⟨bs1, bsEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨t2, checks1⟩, partsEq1, run⟩ := bind_eq_ok run
  obtain ⟨r1m, mapEq1, run⟩ := bind_eq_ok run
  obtain ⟨v1, rfl⟩ : ∃ v1, r1m = .Ok v1 := by
    cases r1m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok v1 => exact ⟨v1, rfl⟩
  have hr1 : r1 = .Ok v1 := map_err_ok_eq mapEq1
  rw [hr1] at formers
  rcases v1 with ⟨res, ils⟩
  obtain ⟨rec, recursiveEq, run⟩ := bind_eq_ok run
  obtain ⟨rProjs, projsEq, run⟩ := bind_eq_ok run
  obtain ⟨rProjsM, mapProjs, run⟩ := bind_eq_ok run
  obtain ⟨uProjs, rfl⟩ : ∃ uProjs, rProjsM = .Ok uProjs := by
    cases rProjsM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uProjs => exact ⟨uProjs, rfl⟩
  cases uProjs
  have hrProjs : rProjs = .Ok () := map_err_ok_eq mapProjs
  rw [hrProjs] at projsEq
  obtain ⟨rK, kEq, run⟩ := bind_eq_ok run
  obtain ⟨rKM, mapK, run⟩ := bind_eq_ok run
  obtain ⟨uK, rfl⟩ : ∃ uK, rKM = .Ok uK := by
    cases rKM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uK => exact ⟨uK, rfl⟩
  cases uK
  have hrK : rK = .Ok () := map_err_ok_eq mapK
  rw [hrK] at kEq
  obtain ⟨rLE, leEq, run⟩ := bind_eq_ok run
  obtain ⟨rLEM, mapLE, run⟩ := bind_eq_ok run
  obtain ⟨uLE, rfl⟩ : ∃ uLE, rLEM = .Ok uLE := by
    cases rLEM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok uLE => exact ⟨uLE, rfl⟩
  cases uLE
  have hrLE : rLE = .Ok () := map_err_ok_eq mapLE
  rw [hrLE] at leEq
  obtain ⟨⟨checked, inp1, capOut⟩, withRestored, run⟩ := bind_eq_ok run
  obtain ⟨checks3, resetEq, run⟩ := bind_eq_ok run
  obtain ⟨shapes, rfl⟩ : ∃ shapes, checked = .Ok shapes := by
    cases checked with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok shapes => exact ⟨shapes, rfl⟩
  clear * - cfg inp out checks checksOut inds ctors names decls recursive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq projsEq kEq leEq inp1 capOut withRestored checks3 resetEq shapes res ils

resume_proof generate_inner_calls_parts := by
  -- unpack `with_restored_decls`, then `guarded`, then `closure_5`
  unfold parse.Input.with_restored_decls0VecVecOptionPairU32Usizegenerate_innerclosure_5 at withRestored
  obtain ⟨⟨saved, evSaved⟩, saveEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨savedWritten, writtenEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨⟨rGuard, self1, c1⟩, hGuard, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨restored, restoreEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨truncated, truncEq, withRestored⟩ := bind_eq_ok withRestored
  obtain ⟨inp1', refreshEq, withRestored⟩ := bind_eq_ok withRestored
  have hEqW := Result.ok_injective withRestored
  simp only [Prod.mk.injEq] at hEqW
  obtain ⟨rfl, rfl, rfl⟩ := hEqW
  unfold parse.Input.guarded0VecVecOptionPairU32Usizegenerate_innerclosure_5 at hGuard
  simp only [core.mem.replace] at hGuard
  obtain ⟨⟨rCl, cCl, selfCl⟩, hCl, hGuard⟩ := bind_eq_ok hGuard
  have hEqG := Result.ok_injective hGuard
  simp only [Prod.mk.injEq] at hEqG
  obtain ⟨rfl, rfl, rfl⟩ := hEqG
  unfold inductive.generate_inner.closure_5.Insts.CoreOpsFunctionFnOnceTupleMut10InputResultVecVecOptionPairU32UsizeErrorDiagnostic.call_once
    at hCl
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at hCl
  obtain ⟨⟨rAx, tempInp⟩, axiomsEq, hCl⟩ := bind_eq_ok hCl
  obtain ⟨rAxM, mapAx, hCl⟩ := bind_eq_ok hCl
  obtain ⟨uAx, rfl⟩ : ∃ uAx, rAxM = .Ok uAx := by
    cases rAxM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCl)).1
    | Ok uAx => exact ⟨uAx, rfl⟩
  cases uAx
  have hrAx : rAx = .Ok () := map_err_ok_eq mapAx
  obtain ⟨ctx2, capEq2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨⟨store2, take2⟩, sel2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨⟨terms2, empty2⟩, termsEq2, hCl⟩ := bind_eq_ok hCl
  have termsSame2 := take_terms termsEq2
  rw [termsSame2] at hCl
  obtain ⟨vp2, clone2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨ck2, open2, hCl⟩ := bind_eq_ok hCl
  simp only [at0, bind_ok] at hCl
  obtain ⟨⟨rCtor, end2⟩, ctorsEq, hCl⟩ := bind_eq_ok hCl
  obtain ⟨⟨t4, checks2⟩, partsEq2, hCl⟩ := bind_eq_ok hCl
  obtain ⟨rCtorM, mapCtor, hCl⟩ := bind_eq_ok hCl
  obtain ⟨shapes', rfl⟩ : ∃ shapes', rCtorM = .Ok shapes' := by
    cases rCtorM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCl)).1
    | Ok shapes' => exact ⟨shapes', rfl⟩
  have hrCtor : rCtor = .Ok shapes' := map_err_ok_eq mapCtor
  rw [hrCtor] at ctorsEq
  obtain ⟨rEta, etaEq, hCl⟩ := bind_eq_ok hCl
  obtain ⟨rEtaM, mapEta, hCl⟩ := bind_eq_ok hCl
  obtain ⟨uEta, rfl⟩ : ∃ uEta, rEtaM = .Ok uEta := by
    cases rEtaM with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hCl)).1
    | Ok uEta => exact ⟨uEta, rfl⟩
  cases uEta
  have hrEta : rEta = .Ok () := map_err_ok_eq mapEta
  rw [hrEta] at etaEq
  have hEqC := Result.ok_injective hCl
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEqC
  obtain ⟨hShapes, rfl, rfl⟩ := hEqC
  subst shapes'
  dsimp only at resetEq
  clear * - cfg inp out checks checksOut inds ctors names decls recursive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq projsEq kEq leEq saved evSaved saveEq savedWritten writtenEq tempInp axiomsEq hrAx ctx2 capEq2 store2 take2 sel2 clone2 ck2 open2 end2 ctorsEq t4 checks2 partsEq2 etaEq restored restoreEq truncated truncEq inp1 refreshEq checks3 resetEq shapes res ils

resume_proof generate_inner_calls_parts := by
  obtain ⟨⟨d2, before2⟩, declare2, run⟩ := bind_eq_ok run
  obtain ⟨d2m, mapD2, run⟩ := bind_eq_ok run
  obtain ⟨u2, rfl⟩ : ∃ u2, d2m = .Ok u2 := by
    cases d2m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok u2 => exact ⟨u2, rfl⟩
  cases u2
  have hd2 : d2 = .Ok () := map_err_ok_eq mapD2
  rw [hd2] at declare2
  obtain ⟨⟨d3, before3⟩, declare3, run⟩ := bind_eq_ok run
  obtain ⟨d3m, mapD3, run⟩ := bind_eq_ok run
  obtain ⟨u3, rfl⟩ : ∃ u3, d3m = .Ok u3 := by
    cases d3m with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok u3 => exact ⟨u3, rfl⟩
  cases u3
  have hd3 : d3 = .Ok () := map_err_ok_eq mapD3
  rw [hd3] at declare3
  obtain ⟨rp0, cloneRps, run⟩ := bind_eq_ok run
  obtain ⟨⟨input7, rps, elim⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨t7, e7, rfl, branch⟩ : ∃ t7 e7, input7 = { before3 with t := t7, env := e7 } ∧
      (if i.has_large_elim then do
        let (n, e) ← inductive.fresh_universe before3.env ps.deref
        let recps ← alloc.vec.Vec.insert rp0 0#usize n
        let (level, t) ← term.Terms.level before3.t (.Param n)
        Result.ok (t, e, recps, level)
      else Result.ok (before3.t, before3.env, rp0, 0#u32)) = Result.ok (t7, e7, rps, elim) := by
    split at step
    · rename_i h
      obtain ⟨⟨n, e⟩, fresh, step⟩ := bind_eq_ok step
      obtain ⟨ps', ins, step⟩ := bind_eq_ok step
      obtain ⟨⟨level, t'⟩, lvl, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      refine ⟨t', e, rfl, ?_⟩
      rw [ite_eq_left h, fresh, bind_ok]
      change Aeneas.Std.bind (alloc.vec.Vec.insert rp0 0#usize n) (fun ps' =>
        Aeneas.Std.bind (term.Terms.level before3.t (.Param n)) (fun lt =>
          Result.ok (lt.2, e, ps', lt.1))) = _
      rw [ins, bind_ok, lvl, bind_ok]
    · rename_i h
      cases Result.ok_injective step
      exact ⟨_, _, rfl, by rw [ite_eq_right h]⟩
  obtain ⟨ctx3, capEq3, run⟩ := bind_eq_ok run
  obtain ⟨⟨store3, take3⟩, sel3, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms3, empty3⟩, termsEq3, run⟩ := bind_eq_ok run
  have termsSame3 := take_terms termsEq3
  subst terms3
  obtain ⟨vp3, clone3, run⟩ := bind_eq_ok run
  clear * - inp out checks checksOut inds ctors names decls recursive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq projsEq kEq leEq saved evSaved saveEq savedWritten writtenEq tempInp axiomsEq hrAx ctx2 capEq2 store2 take2 sel2 clone2 ck2 open2 end2 ctorsEq t4 checks2 partsEq2 etaEq restored restoreEq truncated truncEq inp1 refreshEq checks3 resetEq shapes res ils before2 declare2 before3 declare3 rp0 cloneRps t7 e7 rps elim branch ctx3 store3 take3 capEq3 sel3 vp3 clone3

finish_proof generate_inner_calls_parts := by
  obtain ⟨ck3, open3, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, end3⟩, recs, run⟩ := bind_eq_ok run
  obtain ⟨⟨t9, checks4⟩, partsEq4, run⟩ := bind_eq_ok run
  obtain ⟨r4m, mapR4, run⟩ := bind_eq_ok run
  cases r4m with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok ds =>
  have hr4 : r4 = .Ok ds := map_err_ok_eq mapR4
  rw [hr4] at recs
  obtain ⟨depCtx, depCapture, run⟩ := bind_eq_ok run
  obtain ⟨known, key, run⟩ := bind_eq_ok run
  obtain ⟨dep, deps, run⟩ := bind_eq_ok run
  obtain ⟨depm, mapDep, run⟩ := bind_eq_ok run
  cases depm with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok uDep =>
  cases uDep
  have hdep : dep = .Ok () := map_err_ok_eq mapDep
  rw [hdep] at deps
  obtain ⟨without, withoutEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d, declared⟩, declareD, run⟩ := bind_eq_ok run
  obtain ⟨dm, mapDecl, run⟩ := bind_eq_ok run
  cases dm with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok uDecl =>
  cases uDecl
  have hd : d = .Ok () := map_err_ok_eq mapDecl
  rw [hd] at declareD
  obtain ⟨⟨cr, checked, rulesChecks⟩, checkD, run⟩ := bind_eq_ok run
  obtain ⟨crm, mapCr, run⟩ := bind_eq_ok run
  cases crm with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok uCr =>
  cases uCr
  have hcr : cr = .Ok () := map_err_ok_eq mapCr
  rw [hcr] at checkD
  obtain ⟨⟨last, finalChecks⟩, install, run⟩ := bind_eq_ok run
  obtain ⟨ret, tail⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail
  have fields := core.result.Result.Ok.inj ret
  simp only [Prod.mk.injEq] at fields
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fields
  rw [vec_clone_ok (fun _ => rfl) rps] at clone3
  cases Result.ok_injective clone3
  rw [vec_clone_ok (fun _ => rfl) ps] at clone1 clone2 cloneRps
  cases Result.ok_injective clone1
  cases Result.ok_injective clone2
  cases Result.ok_injective cloneRps
  rw [vec_clone_ok (fun _ => rfl) i.d.params] at clone0
  rw [vec_clone_ok (fun _ => rfl) end1.en.local_binders] at bsEq1
  have namesEq : table.val = inds.val.map (·.d.name) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at collectEq
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collectEq
    obtain ⟨l, hl, collectEq⟩ := bind_eq_ok collectEq
    have hl' := iterToList_spec (map_pops
      (f := inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (x : inductive.Ind) => x.d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
    split at collectEq
    · cases Result.ok_injective collectEq
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at collectEq
  exact ⟨t, i, ps, levels, params, local1, bs1, table, shapes, rps, elim,
    ⟨ctx1, store1, take1, capEq1, sel1⟩, ck1, end1, t2, checks1,
    saved, evSaved, savedWritten, tempInp,
    ⟨ctx2, store2, take2, capEq2, sel2⟩,
    ck2, end2, t4, checks2, restored, truncated, inp1, checks3, before2, before3, t7, e7,
    ⟨ctx3, store3, take3, capEq3, sel3⟩,
    ck3, end3, t9, checks4, depCtx, known, without, declared, checked, rulesChecks,
    at0, (Result.ok_injective clone0).symm, namesEq,
    saved_locals_eq lsEq1 localEq1, (Result.ok_injective bsEq1).symm,
    paramsEq, open1, formers, partsEq1, recursiveEq, projsEq, kEq, leEq,
    saveEq, writtenEq, hrAx ▸ axiomsEq, open2, ctorsEq, partsEq2, etaEq,
    restoreEq, truncEq, refreshEq, resetEq, declare2, declare3, branch, open3, recs, partsEq4,
    depCapture, key, deps, withoutEq, declareD, checkD, install⟩

/-- Successful generation checks three stages, each with a checker on the store `stage_store` selects from the
checking store the previous stage handed back (with constructor checking running inside `with_restored_decls`
over temporary axiom formers, followed by `reset_keeping_verdicts`). Dependencies read the context once more. -/
theorem generate_inner_calls {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive result indexLevels}
    (run : inductive.generate_inner inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 formCtorNames shapes recPs elim,
      ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1,
      ∃ saved evSaved savedWritten tempInp,
      ∃ p2 : PackageCapture tempInp checks1,
      ∃ ck2 end2 t4 checks2 restored truncated inp1 checks3 before2 before3 t7 e7,
      ∃ p3 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck3 end3 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.init_projs_eta inds recursive = Result.ok (.Ok ()) ∧
      inductive.init_k_target t2 inds ctors result = Result.ok (.Ok ()) ∧
      inductive.check_large_elim t2 inds result = Result.ok (.Ok ()) ∧
      env.Environment.save_decls inp.env = Result.ok (saved, evSaved) ∧
      env.Environment.written_len evSaved = Result.ok savedWritten ∧
      inductive.declare_inductive_formers_as_axioms
        { inp with t := t2, env := evSaved, transaction_failed := true } inds = Result.ok (.Ok (), tempInp) ∧
      check.Checker.continuing cfg tempInp.t tempInp.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result i.is_impredicative .Positive = Result.ok (.Ok shapes, end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      inductive.check_eta_certified_shape inds (alloc.vec.Vec.deref shapes) = Result.ok (.Ok ()) ∧
      env.Environment.restore_decls tempInp.env saved = Result.ok restored ∧
      env.Environment.truncate_writes restored savedWritten = Result.ok truncated ∧
      parse.views.Input.refresh_context
        { tempInp with t := t4, transaction_failed := inp.transaction_failed, env := truncated } false =
        Result.ok inp1 ∧
      nbe.Store.reset_keeping_verdicts checks2 = Result.ok checks3 ∧
      inductive.declare_checked_inductives inp1 inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      inductive.declare_constructors before2 ctors i.params = Result.ok (.Ok (), before3) ∧
      (if i.has_large_elim then do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)
        else Result.ok (before3.t, before3.env, ps, 0#u32)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety cfg t7 e7 p3.ctx p3.selected recPs i.d.unsafe_ = Result.ok ck3 ∧
      inductive.recursor_declarations ck3 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) i.is_k i.has_large_elim elim =
        Result.ok (.Ok decls, end3) ∧
      check.Checker.into_parts end3 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  exact generate_inner_calls_parts run

/-- Checking a recursor's computation rules changes only the input's terms. -/
theorem check_recursor_rules_frame {cfg : limits.Config} {entry out : parse.Input} {checks checks' : nbe.Store} {d r}
    (h : inductive.check_recursor_rules entry cfg checks d = Result.ok (r, out, checks')) :
    out = { entry with t := out.t } := by
  unfold inductive.check_recursor_rules at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem check_computation_rules_loop_frame {cfg : limits.Config} :
    ∀ it inp checks res, inductive.check_computation_rules_loop it inp cfg checks = Result.ok res →
      res.2.1 = { inp with t := res.2.1.t } := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih it inp checks res h
  obtain ⟨⟨item, it'⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some d =>
    obtain ⟨⟨answer, inp1, checks1⟩, hcheck, h⟩ := bind_eq_ok h
    have hf := check_recursor_rules_frame hcheck
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases answer with
    | Err err => cases Result.ok_injective h; exact hf
    | Ok u =>
      have hout := ih _ _ _ _ h
      rw [hout, hf]

theorem check_computation_rules_frame {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store} {recs r}
    (run : inductive.check_computation_rules inp cfg checks recs = Result.ok (r, out, checks')) :
    out = { inp with t := out.t } := by
  unfold inductive.check_computation_rules at run
  obtain ⟨it, _, run⟩ := bind_eq_ok run
  exact check_computation_rules_loop_frame it inp checks _ run


end Layered.Check
