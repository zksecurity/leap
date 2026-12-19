import Layered.Nbe.Physical.Inv
import Layered.Nbe.TableHas

/-!
# What a refusal carries

An engine refusal stores a `Failure` in `en.failure` and returns `nbe.Fail` (`Unit`). A pending diagnostic records the engine's diagnostic state when it was raised, a kind holding the values, environments and source terms the message reads, and, for every binder it passed on the way out, the binder's state and domain. `nbe::diagnostic::exception` reads these back: it restores each recorded state and quotes or evaluates the recorded payload there. `FailureOK` is the payload invariant this needs: every recorded value and environment reads in the store, below the depth recorded with it, with an origin the checker's context allows, and every recorded source term satisfies a node predicate `Nd`. Engine growth keeps it.

Inside the engine the node predicate is definedness in the world (`FailureIn`): the engine reads nodes through its view, which `WorldMatches` maps into `W.node`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

/-- A recorded value reads in the store, below the depth recorded with it, with an allowed origin. -/
def ValAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) (v : nbe.V) : Prop :=
  ∃ a, ReadsVal R v a ∧ a.Below d.val ∧ (G.handles.val v).Allows Δ

/-- A recorded environment reads in the store, below the depth recorded with it, with an allowed origin. -/
def EnvAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) (env : nbe.EnvId) : Prop :=
  ∃ σ, EnvRep R env σ ∧ σ.Below d.val ∧ (G.handles.env env).Allows Δ

/-- The payload of a diagnostic expression. A source term satisfies the node predicate `Nd`. -/
def ExprAt (G : Ghost) (Δ : Ctx) (R : Rd) (Nd : U32 → Prop) (d : U32) : nbe.diagnostic.DiagnosticExpr → Prop
  | .Value v => ValAt G Δ R d v
  | .Source env e => EnvAt G Δ R d env ∧ Nd e
  | .Application f a => ValAt G Δ R d f ∧ ValAt G Δ R d a
  | .Projection v _ _ => ValAt G Δ R d v

/-- The payload of a recorded type: a value, or an environment to evaluate a term in. -/
def TyAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) : nbe.Ty → Prop
  | .Value v => ValAt G Δ R d v
  | .Term env _ => EnvAt G Δ R d env

/-- The payload of a diagnostic kind. A mismatch also records the application term it walks. -/
def KindAt (G : Ghost) (Δ : Ctx) (R : Rd) (Nd : U32 → Prop) (d : U32) : nbe.diagnostic.DiagnosticKind → Prop
  | .Mismatch m => ValAt G Δ R d m.dom ∧ ValAt G Δ R d m.at ∧ TyAt G Δ R d m.fn_type ∧ EnvAt G Δ R d m.env ∧
      Nd m.e
  | .FunExpected x _ => ExprAt G Δ R Nd d x
  | .TypeExpected x => ExprAt G Δ R Nd d x
  | .InvalidProj x _ => ExprAt G Δ R Nd d x
  | .ExprTypeMismatch a b => ValAt G Δ R d a ∧ ValAt G Δ R d b
  | .LetTypeMismatch _ a b => ValAt G Δ R d a ∧ ValAt G Δ R d b
  | .AppTypeMismatch x ty v => ExprAt G Δ R Nd d x ∧ TyAt G Δ R d ty ∧ ValAt G Δ R d v

/-- Every value, environment and source term a failure records reads at the depth recorded with it. -/
def FailureOK (G : Ghost) (Δ : Ctx) (R : Rd) (Nd : U32 → Prop) : nbe.Failure → Prop
  | .Error _ => True
  | .Diagnostic p => KindAt G Δ R Nd p.state.d p.kind ∧ ∀ b ∈ p.binders.val, ValAt G Δ R b.1.d b.2.1

/-- `FailureOK` inside the engine: any pending failure in `en.failure` has its payload in `en` and source terms in `W`. -/
abbrev FailureIn (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (_f : nbe.Fail := ()) : Prop :=
  ∀ f, en.failure = some f → FailureOK G Δ (EngineRd en) (fun e => (W.node e).isSome) f

/-- Any pending failure stored on `en` is a plain `.Error` (carries no diagnostic payload). -/
def EngineFailurePlain (en : nbe.Engine) : Prop :=
  ∀ f, en.failure = some f → ∃ e, f = .Error e

theorem FailureIn.of_plain {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {u : nbe.Fail}
    (h : EngineFailurePlain en) : FailureIn W G Δ en u := fun f hf => by
  obtain ⟨e, rfl⟩ := h f hf
  trivial

/-! ### Engine growth keeps the payload -/

section Mono

variable {G G' : Ghost} {Δ : Ctx} {R R' : Rd} {Nd Nd' : U32 → Prop} {d : U32}

theorem ValAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) {v : nbe.V} :
    ValAt G Δ R d v → ValAt G' Δ R' d v := fun ⟨a, hr, hb, ho⟩ =>
  ⟨a, hr.mono hx, hb, by rw [hg.valOrigin hr]; exact ho⟩

theorem EnvAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) {env : nbe.EnvId} :
    EnvAt G Δ R d env → EnvAt G' Δ R' d env := fun ⟨σ, hr, hb, ho⟩ =>
  ⟨σ, hr.mono hx, hb, by rw [hg.envOrigin hr]; exact ho⟩

theorem ExprAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e, Nd e → Nd' e) :
    ∀ {x : nbe.diagnostic.DiagnosticExpr}, ExprAt G Δ R Nd d x → ExprAt G' Δ R' Nd' d x
  | .Value _, h => ValAt.mono hx hg h
  | .Source _ _, h => ⟨EnvAt.mono hx hg h.1, hn _ h.2⟩
  | .Application _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .Projection _ _ _, h => ValAt.mono hx hg h

theorem TyAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) :
    ∀ {ty : nbe.Ty}, TyAt G Δ R d ty → TyAt G' Δ R' d ty
  | .Value _, h => ValAt.mono hx hg h
  | .Term _ _, h => EnvAt.mono hx hg h

theorem KindAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e, Nd e → Nd' e) :
    ∀ {k : nbe.diagnostic.DiagnosticKind}, KindAt G Δ R Nd d k → KindAt G' Δ R' Nd' d k
  | .Mismatch _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2.1, TyAt.mono hx hg h.2.2.1,
      EnvAt.mono hx hg h.2.2.2.1, hn _ h.2.2.2.2⟩
  | .FunExpected _ _, h => ExprAt.mono hx hg hn h
  | .TypeExpected _, h => ExprAt.mono hx hg hn h
  | .InvalidProj _ _, h => ExprAt.mono hx hg hn h
  | .ExprTypeMismatch _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .LetTypeMismatch _ _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .AppTypeMismatch _ _ _, h => ⟨ExprAt.mono hx hg hn h.1, TyAt.mono hx hg h.2.1, ValAt.mono hx hg h.2.2⟩

theorem FailureOK.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e, Nd e → Nd' e) :
    ∀ {f : nbe.Failure}, FailureOK G Δ R Nd f → FailureOK G' Δ R' Nd' f
  | .Error _, _ => trivial
  | .Diagnostic _, h => ⟨KindAt.mono hx hg hn h.1, fun b hb => ValAt.mono hx hg (h.2 b hb)⟩

theorem ValAt.post {W : World} {en en' : nbe.Engine} {v : nbe.V} (hp : EnginePost W G Δ en en' G')
    (h : ValAt G Δ (EngineRd en) en.d v) : ValAt G' Δ (EngineRd en') en'.d v := by
  rw [hp.sameD]; exact ValAt.mono hp.ext hp.ghost h

theorem EnvAt.post {W : World} {en en' : nbe.Engine} {env : nbe.EnvId} (hp : EnginePost W G Δ en en' G')
    (h : EnvAt G Δ (EngineRd en) en.d env) : EnvAt G' Δ (EngineRd en') en'.d env := by
  rw [hp.sameD]; exact EnvAt.mono hp.ext hp.ghost h

theorem TyAt.post {W : World} {en en' : nbe.Engine} {t : nbe.Ty} (hp : EnginePost W G Δ en en' G')
    (h : TyAt G Δ (EngineRd en) en.d t) : TyAt G' Δ (EngineRd en') en'.d t := by
  rw [hp.sameD]; exact TyAt.mono hp.ext hp.ghost h

/-- An engine post-state keeps the payload of a failure value. -/
theorem FailureOK.post {W : World} {en en' : nbe.Engine} {f : nbe.Failure}
    (hp : EnginePost W G Δ en en' G')
    (h : FailureOK G Δ (EngineRd en) (fun e => (W.node e).isSome) f) :
    FailureOK G' Δ (EngineRd en') (fun e => (W.node e).isSome) f :=
  FailureOK.mono hp.ext hp.ghost (fun _ he => he) h

/-- An engine post-state that preserves `failure` keeps `FailureIn`. -/
theorem FailureIn.post {W : World} {en en' : nbe.Engine} {u u' : nbe.Fail}
    (hp : EnginePost W G Δ en en' G') (hfail : en'.failure = en.failure)
    (h : FailureIn W G Δ en u) : FailureIn W G' Δ en' u' := fun f hf =>
  FailureOK.mono hp.ext hp.ghost (fun _ he => he) (h f (hfail ▸ hf))

/-- Changing only fields outside `EngineRd` and `failure` preserves `FailureIn`. -/
theorem FailureIn.of_rd_failure {W : World} {en en' : nbe.Engine} {u u' : nbe.Fail}
    (hRd : EngineRd en' = EngineRd en) (hfail : en'.failure = en.failure)
    (h : FailureIn W G Δ en u) : FailureIn W G Δ en' u' := fun f hf =>
  hRd ▸ h f (hfail ▸ hf)

end Mono

/-! ### Engine posts for failure-only updates -/

/-- Updating only `en.failure` preserves the engine invariant and all store/static fields. -/
theorem EnginePost.of_failure {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {o : Option nbe.Failure} (hinv : Inv W G Δ en) :
    EnginePost W G Δ en { en with failure := o } G :=
  hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals

theorem fail_engine_eq {T1 : Type} {inst : core.convert.Into T1 nbe.Failure}
    {en en' : nbe.Engine} {x : T1} {u : nbe.Fail}
    (h : nbe.Engine.fail inst en x = Result.ok (u, en')) :
    ∃ f, inst.into x = Result.ok f ∧ en' = { en with failure := some f } := by
  unfold nbe.Engine.fail at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨f, hf, rfl⟩

theorem fail_str_engine_eq {en en' : nbe.Engine} {msg : Str} {u : nbe.Fail}
    (h : nbe.Engine.fail_str en msg = Result.ok (u, en')) :
    ∃ f, core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str msg = Result.ok f ∧
      en' = { en with failure := some f } := by
  unfold nbe.Engine.fail_str at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨f, hf, rfl⟩

theorem fail_lookup_engine_eq {en en' : nbe.Engine} {err : nbe.LookupErr} {u : nbe.Fail}
    (h : nbe.Engine.fail_lookup en err = Result.ok (u, en')) :
    ∃ f, nbe.LookupErr.into_failure err = Result.ok f ∧
      en' = { en with failure := some f } := by
  unfold nbe.Engine.fail_lookup at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨f, hf, rfl⟩

theorem fail_depth_limit_engine_eq {en en' : nbe.Engine} {u : nbe.Fail}
    (h : nbe.Engine.fail_depth_limit en = Result.ok (u, en')) :
    ∃ f, en' = { en with failure := some f } ∧ ∃ e, f = .Error e := by
  unfold nbe.Engine.fail_depth_limit at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
    nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at hf
  exact ⟨f, rfl, error_ast.Error.Unsupported e, (Result.ok_injective hf).symm⟩

theorem unknown_decl_engine_eq {en en' : nbe.Engine} {n : U32} {u : nbe.Fail}
    (h : nbe.Engine.unknown_decl en n = Result.ok (u, en')) :
    ∃ f, en' = { en with failure := some f } ∧ ∃ e, f = .Error e := by
  unfold nbe.Engine.unknown_decl at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  obtain ⟨f, hf, rfl⟩ := fail_engine_eq h
  unfold core.convert.IntoFrom core.convert.IntoFrom.into
    nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
    nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at hf
  exact ⟨f, rfl, e, (Result.ok_injective hf).symm⟩

theorem EnginePost.of_fail {W : World} {G : Ghost} {Δ : Ctx} {T1 : Type}
    {inst : core.convert.Into T1 nbe.Failure} {en en' : nbe.Engine} {x : T1} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.fail inst en x = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, -, rfl⟩ := fail_engine_eq h
  exact EnginePost.of_failure hinv

theorem EnginePost.of_fail_str {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {msg : Str} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.fail_str en msg = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, -, rfl⟩ := fail_str_engine_eq h
  exact EnginePost.of_failure hinv

theorem EnginePost.of_fail_lookup {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {err : nbe.LookupErr} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.fail_lookup en err = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, -, rfl⟩ := fail_lookup_engine_eq h
  exact EnginePost.of_failure hinv

theorem EnginePost.of_fail_depth_limit {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {u : nbe.Fail} (hinv : Inv W G Δ en) (h : nbe.Engine.fail_depth_limit en = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, rfl, -⟩ := fail_depth_limit_engine_eq h
  exact EnginePost.of_failure hinv

theorem EnginePost.of_unknown_decl {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {n : U32} {u : nbe.Fail} (hinv : Inv W G Δ en)
    (h : nbe.Engine.unknown_decl en n = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, rfl, -⟩ := unknown_decl_engine_eq h
  exact EnginePost.of_failure hinv

theorem Inv.of_decl {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {n : U32}
    {r : core.result.Result env.Decl nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.decl en n = Result.ok (r, en')) :
    EnginePost W G Δ en en' G ∧
      (∀ d, r = .Ok d → en' = en ∧ env.Environment.get_opt en.env n = Result.ok (some d)) := by
  unfold nbe.Engine.decl at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨⟨u, en1⟩, hu, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.of_unknown_decl hinv hu, fun _ hc => by cases hc⟩
  | some d =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨EnginePost.refl hinv, fun d' hd' => by cases hd'; exact ⟨rfl, ho⟩⟩

/-- A returned declaration leaves the engine alone and is the world's declaration. -/
theorem Inv.of_decl_ok {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {n : U32} {d : env.Decl}
    (hinv : Inv W G Δ en) (h : nbe.Engine.decl en n = Result.ok (.Ok d, en')) :
    en' = en ∧ ∃ di, W.decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
      di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» := by
  obtain ⟨-, hd⟩ := Inv.of_decl hinv h
  obtain ⟨rfl, hg⟩ := hd d rfl
  exact ⟨rfl, hinv.world.decl _ n d rfl (by unfold nbe.View.decl; exact hg)⟩

theorem Inv.of_known {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {k : Option U32} {what : Str} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.impl.known en k what = Result.ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (∀ n, r = .Ok n → en' = en) := by
  unfold nbe.Engine.impl.known at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl n1 =>
    obtain ⟨⟨r1, en1⟩, hd, h⟩ := bind_eq_ok h
    obtain ⟨hp, hok⟩ := hinv.of_decl hd
    cases r1 with
    | Ok d =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hp, fun _ _ => (hok d rfl).1⟩
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hp, fun _ hc => by cases hc⟩
  | inr p =>
    cases Result.ok_injective h
    cases k with
    | some _ => cases Result.ok_injective hs
    | none =>
      obtain ⟨r0, -, hs⟩ := bind_eq_ok hs
      cases r0 with
      | Ok _ => cases Result.ok_injective hs
      | Err err =>
        obtain ⟨⟨u, en1⟩, hf, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        exact ⟨EnginePost.of_fail hinv hf, fun _ hc => by cases hc⟩

/-! ### Raising and propagating a refusal -/

private theorem push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

theorem diagnostic_engine_eq {en en' : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {u : nbe.Fail} (h : nbe.diagnostic.Engine.diagnostic' en kind = Result.ok (u, en')) :
    ∃ state, nbe.diagnostic.Engine.diagnostic_state en = Result.ok state ∧
      en' = { en with failure := some (.Diagnostic {
        kind, state,
        binders := alloc.vec.Vec.new (nbe.diagnostic.DiagnosticState × nbe.V × Option U32) }) } := by
  unfold nbe.diagnostic.Engine.diagnostic' at h
  obtain ⟨state, hst, h⟩ := bind_eq_ok h
  obtain ⟨f, hf, rfl⟩ := fail_engine_eq h
  unfold core.convert.IntoFrom core.convert.IntoFrom.into core.convert.FromSame
    core.convert.FromSame.from at hf
  cases Result.ok_injective hf
  exact ⟨state, hst, rfl⟩

theorem EnginePost.of_diagnostic {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.diagnostic.Engine.diagnostic' en kind = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, -, rfl⟩ := diagnostic_engine_eq h
  exact EnginePost.of_failure hinv

/-- A diagnostic raised over a payload that reads at the engine's depth records its payload. -/
theorem diagnostic_failureOK {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {Nd : U32 → Prop}
    {kind : nbe.diagnostic.DiagnosticKind} {u : nbe.Fail}
    (hk : KindAt G Δ (EngineRd en) Nd en.d kind)
    (h : nbe.diagnostic.Engine.diagnostic' en kind = Result.ok (u, en')) :
    ∀ f, en'.failure = some f → FailureOK G Δ (EngineRd en') Nd f := by
  obtain ⟨state, hst, rfl⟩ := diagnostic_engine_eq h
  unfold nbe.diagnostic.Engine.diagnostic_state at hst
  cases Result.ok_injective hst
  intro f hf
  cases Option.some.inj hf
  exact ⟨hk, fun b hb => by simp [alloc.vec.Vec.new] at hb⟩

theorem diagnostic_failureIn {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind} {u : nbe.Fail}
    (hk : KindAt G Δ (EngineRd en) (fun e => (W.node e).isSome) en.d kind)
    (h : nbe.diagnostic.Engine.diagnostic' en kind = Result.ok (u, en')) :
    FailureIn W G Δ en' u :=
  diagnostic_failureOK hk h

theorem binder_failure_engine_eq {en en' : nbe.Engine} {dom : nbe.V} {u : nbe.Fail}
    (h : nbe.diagnostic.Engine.binder_failure en dom = Result.ok (u, en')) :
    ∃ o, en' = { en with failure := o } := by
  unfold nbe.diagnostic.Engine.binder_failure at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, back⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩
  | some f =>
    cases f with
    | Error _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, rfl⟩
    | Diagnostic p =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, rfl⟩

theorem EnginePost.of_binder_failure {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {dom : nbe.V} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.diagnostic.Engine.binder_failure en dom = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, rfl⟩ := binder_failure_engine_eq h
  exact EnginePost.of_failure hinv

/-- Leaving a binder records its state and domain on a pending diagnostic. -/
theorem binder_failure_failureOK {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {Nd : U32 → Prop}
    {dom : nbe.V} {u : nbe.Fail}
    (hf : ∀ f, en.failure = some f → FailureOK G Δ (EngineRd en) Nd f)
    (hdom : ValAt G Δ (EngineRd en) en.d dom)
    (h : nbe.diagnostic.Engine.binder_failure en dom = Result.ok (u, en')) :
    ∀ f, en'.failure = some f → FailureOK G Δ (EngineRd en') Nd f := by
  unfold nbe.diagnostic.Engine.binder_failure at h
  obtain ⟨state, hst, h⟩ := bind_eq_ok h
  unfold nbe.diagnostic.Engine.diagnostic_state at hst
  cases Result.ok_injective hst
  obtain ⟨⟨o, back⟩, has, h⟩ := bind_eq_ok h
  unfold core.option.Option.as_mut at has
  cases hfail : en.failure with
  | none =>
    rw [hfail] at has
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective has)
    simp only at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro f hf'
    cases hf'
  | some f0 =>
    rw [hfail] at has
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective has)
    simp only at h
    have hf0 := hf f0 hfail
    cases f0 with
    | Error _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      intro f hf'
      cases Option.some.inj hf'
      trivial
    | Diagnostic p =>
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      intro f hf'
      cases Option.some.inj hf'
      refine ⟨hf0.1, fun b hb => ?_⟩
      rw [push_val hv] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hf0.2 b hb
      · obtain rfl := List.mem_singleton.mp hb
        exact hdom

theorem binder_failure_failureIn {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {dom : nbe.V} {u0 u : nbe.Fail}
    (hf : FailureIn W G Δ en u0) (hdom : ValAt G Δ (EngineRd en) en.d dom)
    (h : nbe.diagnostic.Engine.binder_failure en dom = Result.ok (u, en')) :
    FailureIn W G Δ en' u :=
  binder_failure_failureOK hf hdom h

theorem source_binder_engine_eq {en en' : nbe.Engine} {binder : U32} {u : nbe.Fail}
    (h : nbe.diagnostic.Engine.source_binder en binder = Result.ok (u, en')) :
    ∃ o, en' = { en with failure := o } := by
  unfold nbe.diagnostic.Engine.source_binder at h
  obtain ⟨⟨o, back⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, rfl⟩
  | some f =>
    cases f with
    | Error _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨_, rfl⟩
    | Diagnostic p =>
      change (if alloc.vec.Vec.len p.binders > 0#usize then _ else _) = ok (u, en') at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨⟨_, _, _⟩, _⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨_, rfl⟩
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨_, rfl⟩

theorem EnginePost.of_source_binder {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {binder : U32} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.diagnostic.Engine.source_binder en binder = Result.ok (u, en')) :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, rfl⟩ := source_binder_engine_eq h
  exact EnginePost.of_failure hinv

/-- Naming the binder of the last recorded domain keeps the payload. -/
theorem source_binder_failureOK {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {Nd : U32 → Prop}
    {binder : U32} {u : nbe.Fail}
    (hf : ∀ f, en.failure = some f → FailureOK G Δ (EngineRd en) Nd f)
    (h : nbe.diagnostic.Engine.source_binder en binder = Result.ok (u, en')) :
    ∀ f, en'.failure = some f → FailureOK G Δ (EngineRd en') Nd f := by
  unfold nbe.diagnostic.Engine.source_binder at h
  obtain ⟨⟨o, back⟩, has, h⟩ := bind_eq_ok h
  unfold core.option.Option.as_mut at has
  cases hfail : en.failure with
  | none =>
    rw [hfail] at has
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective has)
    simp only at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    intro f hf'
    cases hf'
  | some f0 =>
    rw [hfail] at has
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective has)
    simp only at h
    have hf0 := hf f0 hfail
    cases f0 with
    | Error _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      intro f hf'
      cases Option.some.inj hf'
      trivial
    | Diagnostic p =>
      change (if alloc.vec.Vec.len p.binders > 0#usize then _ else _) = ok (u, en') at h
      split at h
      · obtain ⟨i, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨⟨ds, v, o0⟩, idxBack⟩, hidx, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        intro f hf'
        cases Option.some.inj hf'
        have hold : (ds, v, o0) ∈ p.binders.val := List.mem_of_getElem? (vec_index_mut_val hidx).1
        refine ⟨hf0.1, fun b hb => ?_⟩
        rcases vec_index_mut_mem hidx _ b hb with rfl | hb
        · exact hf0.2 (ds, v, o0) hold
        · exact hf0.2 b hb
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        intro f hf'
        cases Option.some.inj hf'
        exact hf0

theorem source_binder_failureIn {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {binder : U32} {u0 u : nbe.Fail}
    (hf : FailureIn W G Δ en u0)
    (h : nbe.diagnostic.Engine.source_binder en binder = Result.ok (u, en')) :
    FailureIn W G Δ en' u :=
  source_binder_failureOK hf h

theorem replace_invalid_proj_engine_eq {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    (h : nbe.diagnostic.Engine.replace_invalid_proj en env1 e = Result.ok en') :
    ∃ o, en' = { en with failure := o } := by
  unfold nbe.diagnostic.Engine.replace_invalid_proj at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, back⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨_, rfl⟩
  | some f =>
    cases f with
    | Error _ =>
      cases Result.ok_injective h
      exact ⟨_, rfl⟩
    | Diagnostic p =>
      rcases p with ⟨kind, st, binders⟩
      simp only at h
      cases kind with
      | InvalidProj _ _ =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨_, rfl⟩
      | Mismatch _ | FunExpected _ _ | TypeExpected _ | ExprTypeMismatch _ _
      | LetTypeMismatch _ _ _ | AppTypeMismatch _ _ _ =>
        cases Result.ok_injective h
        exact ⟨_, rfl⟩

theorem EnginePost.of_replace_invalid_proj {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32}
    (hinv : Inv W G Δ en) (h : nbe.diagnostic.Engine.replace_invalid_proj en env1 e = Result.ok en') :
    EnginePost W G Δ en en' G := by
  obtain ⟨_, rfl⟩ := replace_invalid_proj_engine_eq h
  exact EnginePost.of_failure hinv

/-- Replacing an `InvalidProj` diagnostic payload with a source term keeps the payload invariant. -/
theorem replace_invalid_proj_failureOK {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {Nd : U32 → Prop}
    {env1 : nbe.EnvId} {e : U32}
    (hf : ∀ f, en.failure = some f → FailureOK G Δ (EngineRd en) Nd f)
    (henv : EnvAt G Δ (EngineRd en) en.d env1) (he : Nd e)
    (h : nbe.diagnostic.Engine.replace_invalid_proj en env1 e = Result.ok en') :
    ∀ f, en'.failure = some f → FailureOK G Δ (EngineRd en') Nd f := by
  unfold nbe.diagnostic.Engine.replace_invalid_proj at h
  obtain ⟨state, hst, h⟩ := bind_eq_ok h
  unfold nbe.diagnostic.Engine.diagnostic_state at hst
  cases Result.ok_injective hst
  obtain ⟨⟨o, back⟩, has, h⟩ := bind_eq_ok h
  unfold core.option.Option.as_mut at has
  cases hfail : en.failure with
  | none =>
    rw [hfail] at has
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective has)
    simp only at h
    cases Result.ok_injective h
    intro f hf'; cases hf'
  | some f0 =>
    rw [hfail] at has
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective has)
    simp only at h
    have hf0 := hf f0 hfail
    cases f0 with
    | Error _ =>
      cases Result.ok_injective h
      intro f hf'; cases Option.some.inj hf'; trivial
    | Diagnostic p =>
      rcases p with ⟨kind, st, binders⟩
      cases kind with
      | InvalidProj x e1 =>
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold alloc.vec.Vec.clear at hv
        cases Result.ok_injective hv
        intro f hf'
        cases Option.some.inj hf'
        exact ⟨⟨henv, he⟩, fun b hb => by simp [alloc.vec.Vec.new] at hb⟩
      | Mismatch _ | FunExpected _ _ | TypeExpected _ | ExprTypeMismatch _ _
      | LetTypeMismatch _ _ _ | AppTypeMismatch _ _ _ =>
        cases Result.ok_injective h
        intro f hf'
        cases Option.some.inj hf'
        exact hf0

theorem replace_invalid_proj_failureIn {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {u0 u : nbe.Fail}
    (hf : FailureIn W G Δ en u0)
    (henv : EnvAt G Δ (EngineRd en) en.d env1) (he : (W.node e).isSome)
    (h : nbe.diagnostic.Engine.replace_invalid_proj en env1 e = Result.ok en') :
    FailureIn W G Δ en' u :=
  replace_invalid_proj_failureOK hf henv he h

/-- Leaving a binder on a refusal (`under`): the refusal of the body, read in the engine `under` returns, gains the
binder's state at the restored depth and its domain. -/
theorem FailureIn.under_exit {W : World} {G : Ghost} {Δ : Ctx} {en' en2 en3 : nbe.Engine}
    {u0 u : nbe.Fail} {dom : nbe.V}
    (hRd : EngineRd en' = EngineRd en2) (hfail : en'.failure = en2.failure)
    (hf0 : FailureIn W G Δ en2 u0) (hdom : ValAt G Δ (EngineRd en') en'.d dom)
    (h : nbe.diagnostic.Engine.binder_failure en' dom = Result.ok (u, en3)) :
    FailureIn W G Δ en3 u :=
  binder_failure_failureOK (FailureIn.of_rd_failure (u' := ()) hRd hfail hf0) hdom h

/-- A refusal over a source term the engine read (`infer_compound` on a projection it cannot type, `nbe.rs`): the
environment is the call's, read at the call's depth, and the term is a node of the world. -/
theorem source_failureIn {W : World} {G G1 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine} {vw : nbe.View}
    {env1 : nbe.EnvId} {e : U32} {σ : CEnv} {p : scope_backend.PackedNode} {msg : error_ast.Error error.Diagnostic}
    {u : nbe.Fail} (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hb : σ.Below en.d.val)
    (ha : (G.handles.env env1).Allows Δ) (hvw : nbe.Engine.view en = Result.ok vw)
    (hn : nbe.View.impl.packed vw e = Result.ok p) (hp : EnginePost W G Δ en en1 G1)
    (h : nbe.diagnostic.Engine.diagnostic' en1 (.InvalidProj (.Source env1 e) msg) = Result.ok (u, en2)) :
    FailureIn W G1 Δ en2 u := by
  refine diagnostic_failureOK ?_ h
  simp only [KindAt, ExprAt]
  obtain ⟨n, hne, -⟩ := hinv.world.packed vw e p hvw hn
  exact ⟨EnvAt.mono hp.ext hp.ghost (by rw [hp.sameD]; exact ⟨σ, hrep, hb, ha⟩),
    by rw [hne]; rfl⟩

end Layered.Nbe.Physical
