import Probe.DomainTactics

/-!
# Middle Link: Deriving Outside-Mutual Checker Specifications & Three-Row Final Theorem

Connects the 53-component mutual contract (`StepOneContract`) and the 8 non-mutual leaf helpers
(`OutsideHelpers`) up through `quote`, `nbe.diagnostic.exception` / `verdict`, `check_telescope`,
`check_value`, `check_typed`, `check_declaration` (`CheckDeclSpec`), and `stepOne_threeRow_final`
(with a compile-time binder audit verifying zero `EvalWorld`/`EnvWF`/`EnvDeclSound`/typing
parameters beyond the initial `StoreInv`).
-/

open Aeneas Aeneas.Std Aeneas.Std.Result Metalean Metalean.Checker.Value CategoryTheory
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms Leap.Refinement.Models
open Probe.Mutual Probe.Tactics Probe.DomainTactics

namespace Probe

/-! ### 1. Arena / World Reflection & Semantic Bridge Helpers -/

theorem EvalWorld.withArenas_self {W : EvalWorld} {t : Kernel.term.Terms}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hm : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i) :
    W.withArenas t = W := by
  cases W; simp only [EvalWorld.withArenas]; congr 1 <;> exact funext (by assumption)

theorem WorldCompat.ofEngineTerms {W : EvalWorld} {en : Kernel.nbe.Engine}
    {t' : Kernel.term.Terms} (hen : SliceEngineWF W en) (ht : TermsPrefixStable en.t t') :
    WorldCompat W (W.withArenas t') :=
  WorldCompat.ofTermsExtends hen.1.arenaNodesAgree hen.1.arenaMetaAgree
    hen.1.srcLevelsAgree ht.1 ht.2.1 ht.2.2

theorem rawUnivDenotes_reflect_wf {a₁ a₂ : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hwf : LevelArenaWF a₁) (hext : ArenaExtends a₁ a₂)
    {ps : List U32} {hnd : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (hden : RawUnivDenotes (arenaCell a₂) ps hnd l r)
    (hin : ∃ u, arenaCell a₁ l.val = some u) :
    RawUnivDenotes (arenaCell a₁) ps hnd l r := by
  have cellOfLt : ∀ {i : Nat}, i < arenaLen a₁ → ∃ u, arenaCell a₁ i = some u := fun hlt => by
    rw [arenaCell_eq_append hwf.mem]
    exact ⟨_, List.getElem?_eq_getElem (by simpa [arenaLen, hwf.mem.baseLen] using hlt)⟩
  have ltOfCell : ∀ {i : Nat} {u}, arenaCell a₁ i = some u → i < arenaLen a₁ := fun h1 => by
    rw [arenaCell_eq_append hwf.mem] at h1
    simpa [arenaLen, hwf.mem.baseLen] using (List.getElem?_eq_some_iff.mp h1).1
  induction hden with
  | @zero l h2 =>
    rcases hin with ⟨u, h1⟩; have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    exact .zero h1
  | @param l p idx h2 hidx =>
    rcases hin with ⟨u, h1⟩; have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    exact .param h1 hidx
  | @succ l a r h2 _ ih =>
    rcases hin with ⟨u, h1⟩; have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    exact .succ h1 (ih (cellOfLt (Nat.lt_trans (hwf.earlier l.val (.Succ a) h1) (ltOfCell h1))))
  | @max l a b ra rb h2 _ _ iha ihb =>
    rcases hin with ⟨u, h1⟩; have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    obtain ⟨ha, hb⟩ := hwf.earlier l.val (.Max a b) h1
    exact .max h1 (iha (cellOfLt (Nat.lt_trans ha (ltOfCell h1))))
      (ihb (cellOfLt (Nat.lt_trans hb (ltOfCell h1))))
  | @imax l a b ra rb h2 _ _ iha ihb =>
    rcases hin with ⟨u, h1⟩; have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    obtain ⟨ha, hb⟩ := hwf.earlier l.val (.IMax a b) h1
    exact .imax h1 (iha (cellOfLt (Nat.lt_trans ha (ltOfCell h1))))
      (ihb (cellOfLt (Nat.lt_trans hb (ltOfCell h1))))

theorem ExprDenotes.reflect_arenas_of_infer {W : EvalWorld} {t t' : Kernel.term.Terms}
    {env : Kernel.env.Environment}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hlwf : LevelArenaWF t.u.levels) (hnl : NodesLevelsWF t) (ht : TermsPrefixStable t t')
    {e : U32} (hinf : StepOneInferExpr W env e) :
    ∀ {m n : Nat} (Δ : LocalTele W.ζ W.ps.length m n) (fv : U32 → Option (Var m))
      (e' : Expr W.ζ W.ps.length m),
      ExprDenotes W.E W.K W.B (W.withArenas t').nodes (W.withArenas t').srcLevels
        W.ps W.hnodup Δ fv e e' →
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup Δ fv e e' := by
  have hnodes : ∀ i nd, W.nodes i = some nd → (W.withArenas t').nodes i = some nd := fun i nd h =>
    ht.1 i nd ((hn i).trans h)
  induction hinf with
  | @bound e idx hnd =>
    intro m n Δ fv e' hden; cases hden with
    | bound hlt hn2 => rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2; exact .bound hlt hnd
    | _ => simp_all [hnodes _ _ hnd]
  | @sort e l hnd =>
    intro m n Δ fv e' hden; cases hden with
    | sort hn2 hu =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      rcases hu with ⟨r, hr, rfl⟩
      have hr1 := rawUnivDenotes_reflect_wf hlwf ht.2.2 hr (hnl.1 _ _ ((hn _).trans hnd))
      exact .sort hnd ⟨r, by simpa only [funext hl] using hr1, rfl⟩
    | _ => simp_all [hnodes _ _ hnd]
  | @constMono e cname hnd =>
    intro m n Δ fv e' hden; cases hden with
    | const hn2 hres hcoord hls hlen =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      cases hls with | nil => exact .const hnd hres hcoord .nil hlen
    | _ => simp_all [hnodes _ _ hnd]
  | @lam e d b hnd _ _ _ _ ihd ihb =>
    intro m n Δ fv e' hden; cases hden with
    | lam hn2 hd hb =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2; exact .lam hnd (ihd _ _ _ hd) (ihb _ _ _ hb)
    | _ => simp_all [hnodes _ _ hnd]
  | @pi e d b hnd _ _ _ _ ihd ihb =>
    intro m n Δ fv e' hden; cases hden with
    | pi hn2 hd hb =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2; exact .pi hnd (ihd _ _ _ hd) (ihb _ _ _ hb)
    | _ => simp_all [hnodes _ _ hnd]
  | @app e f a hnd _ _ _ _ _ ihf iha =>
    intro m n Δ fv e' hden; cases hden with
    | app hn2 hf ha =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2; exact .app hnd (ihf _ _ _ hf) (iha _ _ _ ha)
    | _ => simp_all [hnodes _ _ hnd]

private theorem exprDenotes_mono_fn {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {n₁ n₂ : Nat → Option Kernel.expr_ast.Node}
    {l₁ l₂ : Nat → Option Kernel.level_ast.Univ}
    (hn : ∀ i nd, n₁ i = some nd → n₂ i = some nd)
    (hl : ∀ i u, l₁ i = some u → l₂ i = some u)
    {ps : List U32} {hnd : ps.Nodup} {m n : Nat} {Δ : LocalTele ζ ps.length m n}
    {fv : U32 → Option (Var m)} {e : U32} {e' : Expr ζ ps.length m}
    (hden : ExprDenotes E K B n₁ l₁ ps hnd Δ fv e e') :
    ExprDenotes E K B n₂ l₂ ps hnd Δ fv e e' := by
  induction hden with
  | bound hlt h1 => exact .bound hlt (hn _ _ h1)
  | free h1 hfv => exact .free (hn _ _ h1) hfv
  | sort h1 hu => exact .sort (hn _ _ h1) (univDenotes_mono_fn hl hu)
  | const h1 hres hcoord hls hlen =>
    exact .const (hn _ _ h1) hres hcoord (List.Forall₂.imp (fun _ _ hu => univDenotes_mono_fn hl hu) hls) hlen
  | app h1 _ _ ihf iha => exact .app (hn _ _ h1) ihf iha
  | lam h1 _ _ ihd ihb => exact .lam (hn _ _ h1) ihd ihb
  | pi h1 _ _ ihd ihb => exact .pi (hn _ _ h1) ihd ihb
  | letE h1 _ _ _ iht ihv ihb => exact .letE (hn _ _ h1) iht ihv ihb
  | proj h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11 ih => exact .proj (hn _ _ h1) h2 h3 h4 h5 h6 h7 ih h9 h10 h11
  | natLit h1 h2 => exact .natLit (hn _ _ h1) h2
  | strLit h1 h2 => exact .strLit (hn _ _ h1) h2

theorem ExprDenotes.mono_arenas {W : EvalWorld} {t t' : Kernel.term.Terms}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (ht : TermsPrefixStable t t')
    {m n : Nat} {Δ : LocalTele W.ζ W.ps.length m n} {fv : U32 → Option (Var m)}
    {e : U32} {e' : Expr W.ζ W.ps.length m}
    (hden : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup Δ fv e e') :
    ExprDenotes W.E W.K W.B (W.withArenas t').nodes (W.withArenas t').srcLevels
      W.ps W.hnodup Δ fv e e' :=
  exprDenotes_mono_fn (fun i nd h => ht.1 i nd ((hn i).trans h))
    (fun i u h => ht.2.2 i u ((hl i).trans h)) hden

theorem envRepOn_root (W : EvalWorld) {s : Kernel.nbe.Store} (hc : StoreCore W s) (P : Nat → Prop) :
    EnvRepOn W s .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param Fin.elim0 P :=
  ⟨NONE_U32, fun _ => none, EnvDenotes.ofRoot hc, SubstDenotes.none_self W s,
    fun i h _ => (Nat.not_lt_zero i h).elim⟩

private theorem root_env_rep {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s)
    {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n)) :
    EnvRepOn W s Γ ρ ROOT_ENV W.ps W.hnodup 0 Level.param (fun x => x.elim0) (fun _ => True) ∧
    EnvRigidsBelow s 0 ROOT_ENV :=
  ⟨⟨NONE_U32, fun _ => none, EnvDenotes.ofRoot hCore, Or.inl ⟨rfl, rfl, fun _ => rfl⟩,
    fun i hi => by omega⟩,
   .mk (EnvDenotes.ofRoot hCore) (fun _ _ h => by cases h)⟩

private theorem envTypedOn_id {W : EvalWorld} {k : Nat} {Γ : Ctx W.ζ W.ps.length 0 k}
    (hΓ : CtxWFR W.E W.K Γ) (P : Nat → Prop) : EnvTypedOn W Γ Subst.id P :=
  fun i hi _ => ⟨Γ.get ⟨k - 1 - i, by omega⟩, by rw [W.hK] at hΓ ⊢; exact hΓ.var ⟨k - 1 - i, by omega⟩⟩

/-- Shared semantic bridge: combine `InferFullPost` + `SortLevelPost` at `Subst.id` to obtain
a typed sort reading `W.E[Γ] ⊢[W.K] e' : .sort u` with `UnivDenotes ... l u`. -/
private theorem inferFull_sortLevel_typed {W : EvalWorld} {s₁ s₂ s : Kernel.nbe.Store}
    {envId e vt l : U32} {k : Nat} {Γ : Ctx W.ζ W.ps.length 0 k} {ρ : Nat → Option (Var k)}
    (hse1 : StoreExtends s₁ s) (hse2 : StoreExtends s₂ s) (hCore : StoreCore W s)
    (hΓ : CtxWFR W.E W.K Γ)
    (hEnv : EnvRepOn W s Γ ρ envId W.ps W.hnodup k Level.param Subst.id (fun _ => True))
    (hIF : InferFullPost W s₁ envId e vt) (hSL : SortLevelPost W s₂ vt l) :
    ∃ (e' : Expr W.ζ W.ps.length k) (u : Level W.ps.length),
      UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e' ∧
      (W.E[Γ] ⊢[W.K] e' : .sort u) := by
  obtain ⟨e', T', hDenE, hRepT, hTypE, _⟩ := hIF.2.2 W s (WorldCompat.refl W) rfl rfl rfl
    hse1 hCore Γ ρ Subst.id hΓ hEnv.weaken (envTypedOn_id hΓ _)
  rw [Expr.subst_id] at hTypE
  obtain ⟨lS, hTS⟩ : ∃ lS : Level W.ps.length, W.E[Γ] ⊢[W.K] T' : .sort lS := by
    rw [W.hK] at hTypE ⊢; exact hTypE.regular
  obtain ⟨u, hDenL, hEqSort⟩ := hSL.2 W s (WorldCompat.refl W) hse2 hCore Γ ρ T' (.sort lS) hΓ hRepT hTS
  exact ⟨e', u, hDenL, hDenE, by rw [W.hK] at hTypE hEqSort ⊢; exact hEqSort.defeqDF hTypE⟩

/-- Shared semantic bridge: combine `InferOnlyPost` + `SortLevelPost` at any compatible future world `W'`. -/
private theorem inferOnly_sortLevel_typed {W W' : EvalWorld} {s₁ s₂ s' : Kernel.nbe.Store}
    {envId e vt l : U32} {n k : Nat} {Γ' : Ctx W'.ζ W'.ps.length 0 n} {ρ' : Nat → Option (Var n)}
    {ps₀ : List U32} {hnd₀ : ps₀.Nodup} {ls : Param ps₀.length → Level W'.ps.length}
    {σ : Subst W'.ζ W'.ps.length k n} {e' : Expr W'.ζ ps₀.length k} {T : Expr W'.ζ W'.ps.length n}
    (hW' : WorldCompat W W') (hse1 : StoreExtends s₁ s') (hse2 : StoreExtends s₂ s')
    (hCore' : StoreCore W' s') (hΓ' : CtxWFR W'.E W'.K Γ')
    (hEnv' : EnvRepOn W' s' Γ' ρ' envId ps₀ hnd₀ k ls σ (fun _ => True))
    (hDen' : ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e')
    (hTyp' : W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : T)
    (hIO : InferOnlyPost W s₁ envId e vt) (hSL : SortLevelPost W s₂ vt l) :
    ∃ u' : Level W'.ps.length,
      UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l u' ∧
      (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : .sort u') := by
  obtain ⟨T₁, hRepT₁, hTyp₁⟩ := hIO.2.2 W' s' hW' hse1 hCore' Γ' ρ' ps₀ hnd₀ k ls σ e' T
    hΓ' hDen' hEnv'.weaken hTyp'
  obtain ⟨lS, hTS⟩ : ∃ lS : Level W'.ps.length, W'.E[Γ'] ⊢[W'.K] T₁ : .sort lS := by
    rw [W'.hK] at hTyp₁ ⊢; exact hTyp₁.regular
  obtain ⟨u', hDenL, hEqSort⟩ := hSL.2 W' s' hW' hse2 hCore' Γ' ρ' T₁ (.sort lS) hΓ' hRepT₁ hTS
  exact ⟨u', hDenL, by rw [W'.hK] at hTyp₁ hEqSort ⊢; exact hEqSort.defeqDF hTyp₁⟩

/-- Shared semantic bridge: evaluate a sort-typed expression via `EvalPost` and produce `RepR`,
definitional equality, and `CtxWFR (Γ'.snoc D'')`. -/
private theorem eval_sort_eq {W W' : EvalWorld} {s₁ s' : Kernel.nbe.Store}
    {envId e v : U32} {n k : Nat} {Γ' : Ctx W'.ζ W'.ps.length 0 n} {ρ' : Nat → Option (Var n)}
    {ps₀ : List U32} {hnd₀ : ps₀.Nodup} {ls : Param ps₀.length → Level W'.ps.length}
    {σ : Subst W'.ζ W'.ps.length k n} {e' : Expr W'.ζ ps₀.length k} {u : Level W'.ps.length}
    (hW' : WorldCompat W W') (hse : StoreExtends s₁ s') (hCore' : StoreCore W' s')
    (hΓ' : CtxWFR W'.E W'.K Γ')
    (hEnv' : EnvRepOn W' s' Γ' ρ' envId ps₀ hnd₀ k ls σ (fun _ => True))
    (hDen' : ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e')
    (hTyp' : W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : .sort u)
    (hEv : EvalPost W s₁ envId e v) :
    ∃ D'', RepR W' s' Γ' ρ' v D'' ∧
      (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ ≡ D'' : .sort u) ∧
      (W'.E[Γ'] ⊢[W'.K] D'' : .sort u) ∧
      CtxWFR W'.E W'.K (Γ'.snoc D'') := by
  obtain ⟨D'', hRep, hEqFn⟩ := hEv.2.2 W' s' hW' hse hCore' Γ' ρ' ps₀ hnd₀ k ls σ e' hΓ' hDen' hEnv'.weaken
  have hEq := hEqFn (.sort u) hTyp'
  have hTyp'' : W'.E[Γ'] ⊢[W'.K] D'' : .sort u := by rw [W'.hK] at hEq ⊢; exact hEq.right
  exact ⟨D'', hRep, hEq, hTyp'', by rw [W'.hK] at hΓ' hTyp'' ⊢; exact .snoc hΓ' ⟨u, hTyp''⟩⟩

/-- Shared semantic bridge: combine `InferFullPost` + `SortLevelPost` at `ROOT_ENV` into `CheckTelescopePost`. -/
private theorem checkTelescopePost_of_infer_sortLevel {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store}
    {ty vt l : U32} (hse : StoreExtends s₁ s₂) (hCore : StoreCore W s₂)
    (hpf : ProjFree W.nodes ty)
    (hIF : InferFullPost W s₁ ROOT_ENV ty vt) (hSL : SortLevelPost W s₂ vt l) :
    CheckTelescopePost W s₂ ty l := by
  have hΓnil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := by rw [W.hK]; exact .nil
  have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
  have hEnvId : EnvRepOn W s₂ .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param Subst.id (fun _ => True) :=
    hSubId ▸ (root_env_rep hCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)).1
  obtain ⟨ty', u, hDenL, hDenTy, hTypSort⟩ :=
    inferFull_sortLevel_typed hse (StoreExtends.refl _) hCore hΓnil hEnvId hIF hSL
  exact ⟨hSL.1, ty', u, hDenL,
    ⟨hDenTy, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypSort,
     fun r' hr' => by
       cases ExprDenotes.functional_projFree hpf hDenTy hr'
       simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypSort⟩⟩

/-- Combine `InferFullPost`, `EvalPost`, and `StrongConvPost` at `ROOT_ENV` into `CheckValuePost`. -/
theorem checkValuePost_of_infer_eval_conv {W : EvalWorld} {s : Kernel.nbe.Store}
    {value ty vt tyv : U32} (hc : StoreCore W s)
    (hinf : InferFullPost W s ROOT_ENV value vt)
    (heval : EvalPost W s ROOT_ENV ty tyv)
    (hconv : StrongConvPost W s vt tyv) :
    CheckValuePost W value ty := by
  intro ty' u htrTy
  have hsub0 : (Fin.elim0 : Subst W.ζ W.ps.length 0 0) = Subst.id := funext fun x => x.elim0
  have hCtxNil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := .nil
  have hTyTyped : W.E[.nil] ⊢[W.K] ty' : .sort u := by
    simpa only [LocalTele.toCtx, LocalTele.letSubst, hsub0, Expr.subst_id] using htrTy.2.1
  obtain ⟨rTy, hRepTy, hEqTy, hrTy_wf, _⟩ :=
    eval_sort_eq (WorldCompat.refl W) (StoreExtends.refl s) hc hCtxNil
      (envRepOn_root W hc _) htrTy.1 (by simpa [Expr.instL_param, hsub0, Expr.subst_id] using hTyTyped) heval
  have hEqTy' : W.E[.nil] ⊢[W.K] ty' ≡ rTy : .sort u := by
    simpa [Expr.instL_param, hsub0, Expr.subst_id] using hEqTy
  obtain ⟨v', T, hDenV, hRepT, hTypV, hUniqV⟩ :=
    hinf.2.2 W s (WorldCompat.refl W) rfl rfl rfl (StoreExtends.refl s) hc
      .nil (fun _ => none) Fin.elim0 hCtxNil (envRepOn_root W hc _) (fun i h _ => (Nat.not_lt_zero i h).elim)
  rw [hsub0, Expr.subst_id] at hTypV
  have hK := W.hK
  have hTypV_all : W.E[.nil] ⊢ v' : T := by rwa [hK] at hTypV
  obtain ⟨uT, hT_wf⟩ := hTypV_all.regular
  have hConvTR := hconv W s (WorldCompat.refl W) (StoreExtends.refl s) hc
    .nil (fun _ => none) T rTy (.sort uT) (.sort u) hCtxNil hRepT hRepTy (by rwa [hK]) hrTy_wf
  rw [hK] at hConvTR hEqTy' hrTy_wf
  obtain ⟨_, hSortEq'⟩ := (Defeq.uniqTy W.hE .nil hrTy_wf hConvTR.right).sort_uniq W.hE .nil
  have hConvT_ty' : W.E[.nil] ⊢ T ≡ ty' : .sort uT := hConvTR.trans (hSortEq'.defeqDF hEqTy'.symm)
  refine ⟨v', hDenV, by simp only [LocalTele.toCtx, LocalTele.letSubst, hsub0, Expr.subst_id]; rw [hK]; exact hConvT_ty'.defeqDF hTypV_all,
    fun r' hr' => ?_⟩
  have hEqV := hUniqV r' hr'; simp only [LocalTele.toCtx, LocalTele.letSubst]; rw [hK] at hEqV ⊢
  exact hConvT_ty'.defeqDF hEqV

/-! ### 2. `SameCoreArenas` & Single-Field Store/Engine Frame Lemmas -/

/-- Shared builder when `s'` agrees with `s` on every core arena (`u`, `vals`, `envs`,
`frame_values`, `spines`, `spine_args`, `lists`, `substs`, `nats`, `locals`, interning tables). -/
structure SameCoreArenas (s s' : Kernel.nbe.Store) : Prop where
  u : s'.u = s.u
  vals : s'.vals = s.vals
  envs : s'.envs = s.envs
  frame_values : s'.frame_values = s.frame_values
  spines : s'.spines = s.spines
  spine_args : s'.spine_args = s.spine_args
  lists : s'.lists = s.lists
  substs : s'.substs = s.substs
  nats : s'.nats = s.nats
  locals : s'.locals = s.locals
  imported : s'.imported = s.imported
  sorts : s'.sorts = s.sorts
  vars : s'.vars = s.vars
  prop_val : s'.prop_val = s.prop_val
  extended : s'.extended = s.extended
  subst_ids : s'.subst_ids = s.subst_ids
  insts : s'.insts = s.insts

theorem SameCoreArenas.symm {s s' : Kernel.nbe.Store} (h : SameCoreArenas s s') : SameCoreArenas s' s :=
  ⟨h.u.symm, h.vals.symm, h.envs.symm, h.frame_values.symm, h.spines.symm, h.spine_args.symm,
   h.lists.symm, h.substs.symm, h.nats.symm, h.locals.symm, h.imported.symm, h.sorts.symm,
   h.vars.symm, h.prop_val.symm, h.extended.symm, h.subst_ids.symm, h.insts.symm⟩

theorem SameCoreArenas.toStoreExtends {s s' : Kernel.nbe.Store} (h : SameCoreArenas s s') :
    StoreExtends s s' := by
  cases s; cases s'
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨ArenaExtends.refl _, le_rfl, fun _ _ => rfl, le_rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
    le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl⟩

theorem SameCoreArenas.storeCore {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hc : SameCoreArenas s s') (h : StoreCore W s) (hSc : ScopesInv s') : StoreCore W s' := by
  have hse := hc.toStoreExtends; have hseB := hc.symm.toStoreExtends
  cases s; cases s'
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine {
    uLevelsWF := h.uLevelsWF, srcZeroLevel := h.srcZeroLevel, valsNonEmpty := h.valsNonEmpty,
    envsNonEmpty := h.envsNonEmpty, listsNonEmpty := h.listsNonEmpty, spinesNonEmpty := h.spinesNonEmpty,
    acyclic := ⟨fun i hi => by
        have ha := h.acyclic.1 i hi; dsimp only at ha ⊢; split
        all_goals rename_i hm; try simp only [hm] at ha
        all_goals try exact ha
        · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hd.mono hseB)⟩
        · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hd.mono hseB)⟩
        · exact ⟨ha.1, ha.2.1, fun k sub get hd => ha.2.2 k sub get (hd.mono hseB)⟩,
      fun e he => let ⟨k, sub, get, hd⟩ := h.acyclic.2.1 e he; ⟨k, sub, get, hd.mono hse⟩,
      h.acyclic.2.2.1, h.acyclic.2.2.2.1, h.acyclic.2.2.2.2⟩,
    envIndexInv := fun i hi hne => by
      obtain ⟨he, h1, h2, hfs, hp, hlen, hsub, hden⟩ := h.envIndexInv i hi hne
      exact ⟨he, h1, h2, hfs, hp, hlen, hsub, fun k sub getP hd =>
        let ⟨getE, hdE, hg⟩ := hden k sub getP (hd.mono hseB); ⟨getE, hdE.mono hse, hg⟩⟩,
    instsWF := h.instsWF, scopesInv := hSc, sortsInv := h.sortsInv, varsInv := h.varsInv,
    importedInv := h.importedInv, propValInv := h.propValInv, substIdsInv := h.substIdsInv }

theorem SameCoreArenas.sliceStore {W : EvalWorld} {env : Kernel.env.Environment}
    {s s' : Kernel.nbe.Store} (hc : SameCoreArenas s s') (h : SliceStore W env s) :
    SliceStore W env s' := by
  have hseB := hc.symm.toStoreExtends
  cases s; cases s'
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun i hi => ?_, h.2⟩
  have h0 := h.1 i hi; dsimp only at h0 ⊢; split
  all_goals rename_i hm; try simp only [hm] at h0; try exact h0
  exact ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd => h0.2.2.2 k sub get (hd.mono hseB)⟩

theorem SameCoreArenas.cachesInv_sameCaches {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hc : SameCoreArenas s s') (h : CachesInv W s)
    (heval : s'.eval = s.eval) (hconsts : s'.consts = s.consts)
    (hinfer : s'.infer = s.infer) (hcinfer : s'.const_infer = s.const_infer)
    (hcty : s'.const_types = s.const_types)
    (htypes : s'.types = s.types) (hprops : s'.props = s.props) (heq : s'.equal = s.equal)
    (hInferSc : ∀ i (hi : i < s.infer.slots.val.length) (_hne : (s.infer.slots.val[i]'hi).key ≠ EMPTY_KEY),
      let p := (s.infer.slots.val[i]'hi).value
      (p.2 ≠ 0#u32 → p.2 ≠ ANY_SCOPE → ∃ k, (k, p.2) ∈ s'.scopes.contents.entries) ∧
      ∀ W', WorldCompat W W' →
        ((p.2 = ANY_SCOPE ∧ W'.unsafe_ = false) ∨ (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches s' p.2 W'.ps W'.unsafe_ W'.partial_)) →
        ((p.2 = ANY_SCOPE ∧ W'.unsafe_ = false) ∨ (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches s p.2 W'.ps W'.unsafe_ W'.partial_)))
    (hCInferSc : ∀ i (hi : i < s.const_infer.slots.val.length) (_hne : (s.const_infer.slots.val[i]'hi).key ≠ EMPTY_KEY),
      let p := (s.const_infer.slots.val[i]'hi).value
      (p.2.2 ≠ 0#u32 → ∃ k, (k, p.2.2) ∈ s'.scopes.contents.entries) ∧
      ∀ W', WorldCompat W W' →
        (p.2.2 ≠ 0#u32 ∧ ScopeMatches s' p.2.2 W'.ps W'.unsafe_ W'.partial_) →
        (p.2.2 ≠ 0#u32 ∧ ScopeMatches s p.2.2 W'.ps W'.unsafe_ W'.partial_))
    (hLevEqs : HashMapInv s'.level_eqs fun p b =>
      p.1.val < arenaLen s'.u.levels ∧ p.2.val < arenaLen s'.u.levels ∧
      (b = true → ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
        UnivDenotes (arenaCell s'.u.levels) ps' hnd' p.1 u₁ →
        UnivDenotes (arenaCell s'.u.levels) ps' hnd' p.2 u₂ → u₁ = u₂)) :
    CachesInv W s' := by
  have hse := hc.toStoreExtends
  cases s; cases s'
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at heval hconsts hinfer hcinfer hcty htypes hprops heq hInferSc hCInferSc hLevEqs
  subst heval hconsts hinfer hcinfer hcty htypes hprops heq
  refine {
    evalInv := fun i hi hne => (h.evalInv i hi hne).mono hse
    constsInv := fun i hi hne env' he => (h.constsInv i hi hne env' he).mono hse
    inferInv := fun i hi hne =>
      let ⟨hio, _, hif⟩ := h.inferInv i hi hne
      let ⟨hreg', hback⟩ := hInferSc i hi hne
      ⟨hio.mono hse, hreg', fun W' hW' hsc =>
        (hif W' hW' (by simpa only [ScopeMatches] using hback W' hW' (by simpa only [ScopeMatches] using hsc))).mono hse⟩
    constInferInv := fun i hi hne =>
      let ⟨cn, us, hnd, hlm, hct, _, hcc⟩ := h.constInferInv i hi hne
      let ⟨hreg', hback⟩ := hCInferSc i hi hne
      ⟨cn, us, hnd, ⟨hlm.1, fun W' s'' hW' hs'' => hlm.2 W' s'' hW' (hse.trans hs'')⟩,
        hct.mono hse, hreg', fun W' hW' hsc =>
          hcc W' hW' (by simpa only [ScopeMatches] using hback W' hW' (by simpa only [ScopeMatches] using hsc))⟩
    constTypesInv := fun k vt hmem => (h.constTypesInv k vt hmem).mono hse
    instsInv := fun i hi heq' k₀ k₁ hkey => (h.instsInv i hi heq' k₀ k₁ hkey).mono hse
    whnfOrDomainInv := fun v hv hne => by
      have h0 := h.whnfOrDomainInv v hv hne; dsimp only at h0 ⊢; split
      all_goals rename_i hm; try simp only [hm] at h0
      all_goals first | exact h0.mono hse | trivial
    redInv := fun v hv h1 h2 => (h.redInv v hv h1 h2).mono hse
    typesInv := fun v vt hmem => (h.typesInv v vt hmem).mono hse
    propsInv := fun ty bv hmem hb => (h.propsInv ty bv hmem hb).mono hse
    equalInv := fun idx i hi hne => (h.equalInv idx i hi hne).mono hse
    levelEqsInv := hLevEqs }

/-- Frame lemma: updating only `scopes` / `last_scope` when every old scope entry stays present
and no old stamp is reused by a different key. -/
private theorem SameCoreArenas.storeInv_updateScopes {W : EvalWorld} {env : Kernel.env.Environment}
    {s s' : Kernel.nbe.Store} (hc : SameCoreArenas s s')
    (hStore : StoreInv W s) (hSlice : SliceStore W env s) (hSc : ScopesInv s')
    (heval : s'.eval = s.eval) (hconsts : s'.consts = s.consts)
    (hinfer : s'.infer = s.infer) (hcinfer : s'.const_infer = s.const_infer)
    (hcty : s'.const_types = s.const_types) (htypes : s'.types = s.types)
    (hprops : s'.props = s.props) (heq : s'.equal = s.equal) (hlev : s'.level_eqs = s.level_eqs)
    (hExt : ∀ k st, (k, st) ∈ s.scopes.contents.entries → (k, st) ∈ s'.scopes.contents.entries)
    (hReflect : ∀ k st, (∃ k₀, (k₀, st) ∈ s.scopes.contents.entries) →
      (k, st) ∈ s'.scopes.contents.entries → (k, st) ∈ s.scopes.contents.entries) :
    StoreInv W s' ∧ SliceStore W env s' ∧ StoreExtends s s' := by
  have hCore' := hc.storeCore hStore.toStoreCore hSc
  have hCaches' := hc.cachesInv_sameCaches hStore.toCachesInv
    heval hconsts hinfer hcinfer hcty htypes hprops heq
    (fun i hi hne => ⟨fun h1 h2 =>
        let ⟨k, hk⟩ := (hStore.inferInv i hi hne).2.1 h1 h2; ⟨k, hExt k _ hk⟩,
      fun W' _ hsc => by
        rcases hsc with h | ⟨h1, h2, pv, hpv, hmem⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, pv, hpv, hReflect _ _ ((hStore.inferInv i hi hne).2.1 h1 h2) hmem⟩⟩)
    (fun i hi hne => ⟨fun h1 =>
        let ⟨_, _, _, _, _, hreg, _⟩ := hStore.constInferInv i hi hne
        let ⟨k, hk⟩ := hreg h1; ⟨k, hExt k _ hk⟩,
      fun W' _ ⟨h1, pv, hpv, hmem⟩ =>
        let ⟨_, _, _, _, _, hreg, _⟩ := hStore.constInferInv i hi hne
        ⟨h1, pv, hpv, hReflect _ _ (hreg h1) hmem⟩⟩)
    (by rw [hlev, hc.u]; exact hStore.levelEqsInv)
  exact ⟨⟨hCore', hCaches'⟩, hc.sliceStore hSlice, hc.toStoreExtends⟩

/-- Frame lemma: updating only `s.level_eqs`. -/
private theorem PreservesEngine.with_level_eqs {W : EvalWorld} {en : Kernel.nbe.Engine}
    {hm : std.collections.hash.map.HashMap (U32 × U32) Bool
      Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hen : SliceEngineWF W en)
    (hLev : HashMapInv hm fun p b =>
      p.1.val < arenaLen en.s.u.levels ∧ p.2.val < arenaLen en.s.u.levels ∧
      (b = true → ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
        UnivDenotes (arenaCell en.s.u.levels) ps' hnd' p.1 u₁ →
        UnivDenotes (arenaCell en.s.u.levels) ps' hnd' p.2 u₂ → u₁ = u₂)) :
    PreservesEngine W en { en with s := { en.s with level_eqs := hm } } := by
  have hSame : SameCoreArenas en.s { en.s with level_eqs := hm } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCore' := hSame.storeCore hen.1.store.toStoreCore hen.1.store.scopesInv
  have hCaches' := hSame.cachesInv_sameCaches hen.1.store.toCachesInv
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun i hi hne => ⟨(hen.1.store.inferInv i hi hne).2.1, fun _ _ h => h⟩)
    (fun i hi hne => let ⟨_, _, _, _, _, hreg, _⟩ := hen.1.store.constInferInv i hi hne; ⟨hreg, fun _ _ h => h⟩)
    hLev
  exact ⟨⟨{ hen.1 with store := ⟨hCore', hCaches'⟩ }, hSame.sliceStore hen.2.1, hen.2.2⟩,
    { EngineExtends.refl en with storeExt := hSame.toStoreExtends }⟩

/-- Frame lemma: updating only `s.infer`. -/
private theorem PreservesEngine.with_infer {W : EvalWorld} {en : Kernel.nbe.Engine}
    {tbl' : Kernel.table.Table (Kernel.nbe.V × U32)} (hen : SliceEngineWF W en)
    (hInfer : TableInv tbl' fun envId e p =>
      InferOnlyPost W en.s envId e p.1 ∧
      (p.2 ≠ 0#u32 → p.2 ≠ ANY_SCOPE → ∃ k, (k, p.2) ∈ en.s.scopes.contents.entries) ∧
      ∀ (W' : EvalWorld), WorldCompat W W' →
        ((p.2 = ANY_SCOPE ∧ W'.unsafe_ = false) ∨
         (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches en.s p.2 W'.ps W'.unsafe_ W'.partial_)) →
        InferFullPost W' en.s envId e p.1) :
    PreservesEngine W en { en with s := { en.s with infer := tbl' } } := by
  let s3 : Kernel.nbe.Store := { en.s with infer := tbl' }
  have hSame : SameCoreArenas en.s s3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hse := hSame.toStoreExtends
  have hCaches3 : CachesInv W s3 :=
    { evalInv := fun i hi hne => (hen.1.store.evalInv i hi hne).mono hse,
      constsInv := fun i hi hne env' he => (hen.1.store.constsInv i hi hne env' he).mono hse,
      inferInv := fun i hi hne =>
        let ⟨hio, hreg, hif⟩ := hInfer i hi hne
        ⟨hio.mono hse, hreg, fun W' hW' hsc => (hif W' hW' hsc).mono hse⟩,
      constInferInv := fun i hi hne =>
        let ⟨cn, us, hnd, hlm, hct, hreg, hcc⟩ := hen.1.store.constInferInv i hi hne
        ⟨cn, us, hnd, ⟨hlm.1, fun W' s' hW' hs' => hlm.2 W' s' hW' (hse.trans hs')⟩, hct.mono hse, hreg, hcc⟩,
      constTypesInv := fun k vt hmem => (hen.1.store.constTypesInv k vt hmem).mono hse,
      instsInv := fun i hi heq' k₀ k₁ hkey' => (hen.1.store.instsInv i hi heq' k₀ k₁ hkey').mono hse,
      whnfOrDomainInv := fun v hv hne => by
        have h0 := hen.1.store.whnfOrDomainInv v hv hne
        cases hval : (en.s.vals.val[v.val]'hv).val <;> simp only [s3, hval] at h0 ⊢ <;> exact h0.mono hse,
      redInv := fun v hv h1 h2 => (hen.1.store.redInv v hv h1 h2).mono hse,
      typesInv := fun v vt hmem => (hen.1.store.typesInv v vt hmem).mono hse,
      propsInv := fun ty' bv hmem hb => (hen.1.store.propsInv ty' bv hmem hb).mono hse,
      equalInv := fun idx i hi hne => (hen.1.store.equalInv idx i hi hne).mono hse,
      levelEqsInv := hen.1.store.levelEqsInv }
  exact ⟨⟨{ hen.1 with store := ⟨hSame.storeCore hen.1.store.toStoreCore hen.1.store.scopesInv, hCaches3⟩ },
    hSame.sliceStore hen.2.1, hen.2.2⟩, { EngineExtends.refl en with storeExt := hse }⟩

/-- Frame lemma: updating only `s.exact_vars` / `s.sparse_bytes` (leaves every constrained field unchanged). -/
private theorem PreservesEngine.with_exact_vars {W : EvalWorld} {en : Kernel.nbe.Engine}
    {s' : Kernel.nbe.Store} (hen : SliceEngineWF W en) (hSame : SameCoreArenas en.s s')
    (heval : s'.eval = en.s.eval) (hconsts : s'.consts = en.s.consts)
    (hinfer : s'.infer = en.s.infer) (hcinfer : s'.const_infer = en.s.const_infer)
    (hcty : s'.const_types = en.s.const_types) (htypes : s'.types = en.s.types)
    (hprops : s'.props = en.s.props) (heq : s'.equal = en.s.equal)
    (hlev : s'.level_eqs = en.s.level_eqs) (hscopes : s'.scopes = en.s.scopes)
    (hlast : s'.last_scope = en.s.last_scope) :
    PreservesEngine W en { en with s := s' } := by
  have hSc : ScopesInv s' := by
    obtain ⟨a, b, c⟩ := hen.1.store.scopesInv; rw [ScopesInv, hscopes, hlast]; exact ⟨a, b, c⟩
  obtain ⟨hStore', hSlice', hse⟩ := hSame.storeInv_updateScopes hen.1.store hen.2.1 hSc
    heval hconsts hinfer hcinfer hcty htypes hprops heq hlev
    (fun _ _ h => hscopes ▸ h) (fun _ _ _ h => hscopes ▸ h)
  have hScV : en.scope ≠ 0#u32 ∧ en.scope ≠ ANY_SCOPE ∧ ScopeMatches s' en.scope W.ps W.unsafe_ W.partial_ := by
    obtain ⟨a, b, pv, hpv, hm⟩ := hen.1.scopeValid
    exact ⟨a, b, pv, hpv, hscopes ▸ hm⟩
  exact ⟨⟨{ hen.1 with store := hStore', scopeValid := hScV }, hSlice', hen.2.2⟩,
    { EngineExtends.refl en with storeExt := hse }⟩

theorem SliceEngineWF.withTerms {W : EvalWorld} {en : Kernel.nbe.Engine} {t' : Kernel.term.Terms}
    (hen : SliceEngineWF W en) (ht : TermsPrefixStable en.t t')
    (hNodesWF : InMemoryArenaWF t'.scope.nodes) (hMetaWF_a : InMemoryArenaWF t'.scope.meta)
    (hNMLen : arenaLen t'.scope.nodes = arenaLen t'.scope.meta)
    (hLevWF : LevelArenaWF t'.u.levels) (hNodesLev : NodesLevelsWF t')
    (hMetaWF : MetaWF (W.withArenas t')) :
    SliceEngineWF (W.withArenas t') { en with t := t' } := by
  have hW : WorldCompat W (W.withArenas t') := WorldCompat.ofEngineTerms hen ht
  have hDecl' : EnvDeclSound (W.withArenas t') en.env := by
    intro n d occ hget hres huns hpar
    obtain ⟨rc, hnd, ty₀, u, hco, hden, hty, hinst⟩ := hen.1.declSound n d occ hget hres huns hpar
    exact ⟨rc, hnd, ty₀, u, hco,
      exprDenotes_mono_fn (fun i nd h => ht.1 i nd ((hen.1.arenaNodesAgree i).trans h))
        (fun i lv h => ht.2.2 i lv ((hen.1.srcLevelsAgree i).trans h)) hden, hty, hinst⟩
  have hDecls' : StepOneEnvDecls (W.withArenas t') en.env :=
    ⟨hen.2.2.1, fun n d occ hget hres =>
      let ⟨hp, hev, hk⟩ := hen.2.2.2 n d occ hget hres; ⟨hp, hev.monoWorld hW, hk⟩⟩
  refine ⟨{
    store := hen.1.store.transport hW, declSound := hDecl',
    nodesArenaWF := hNodesWF,
    nodesAgree := fun i hi => by
      have h0 := hen.1.nodesAgree i hi
      cases hval : en.nodes.val[i]? with
      | none => rw [List.getElem?_eq_getElem hi] at hval; cases hval
      | some nd => rw [hval] at h0; exact (hW.nodesExt i nd h0.symm).symm,
    arenaNodesAgree := fun _ => rfl, metaArenaWF := hMetaWF_a, nodesMetaLenEq := hNMLen,
    metaAgree := fun i hi => by
      have h0 := hen.1.metaAgree i hi
      cases hval : en.«meta».val[i]? with
      | none => rw [List.getElem?_eq_getElem hi] at hval; cases hval
      | some md => rw [hval] at h0; exact (hW.metaExt i md h0.symm).symm,
    arenaMetaAgree := fun _ => rfl, srcLevelsWF := hLevWF, srcLevelsAgree := fun _ => rfl,
    nodesLevelsWF := hNodesLev, metaWF := hMetaWF, paramsEq := hen.1.paramsEq,
    unsafeEq := hen.1.unsafeEq, scopeValid := hen.1.scopeValid,
    noTrial := hen.1.noTrial, noLocals := hen.1.noLocals },
    hen.2.1.transport hW, hDecls'⟩

private theorem SliceEngineWF.withDiagState {W : EvalWorld} {en : Kernel.nbe.Engine}
    {st : Kernel.nbe.diagnostic.DiagnosticState} (hen : SliceEngineWF W en) :
    SliceEngineWF W { en with eager := st.eager, d := st.d, depth := st.depth, probe := st.probe, aborted := st.aborted } :=
  ⟨{ hen.1 with }, hen.2.1, hen.2.2⟩

/-! ### 3. Unconditional Standalone Specs (`limit_recursion`, `level_eq`, `is_level_zero`,
`check_constant`, `subst_root`, `Engine.new`, `exact_vars`, `View.lookup`) -/

private theorem list_clone_u32_val : ∀ (l : List U32) (l' : { l' : List U32 // l'.length = l.length }),
    List.clone (liftFun1 core.clone.impls.CloneU32.clone) l = Result.ok l' → l'.val = l := by
  intro l; induction l with
  | nil => intro l' hl; mstep_ok hl; rfl
  | cons a tl ih =>
    intro l' hl; unfold List.clone at hl
    obtain ⟨tl', htl', hl1⟩ := bind_eq_ok hl; obtain ⟨x, hx, hl2⟩ := bind_eq_ok hl1; mstep_ok hl2
    exact congrArg₂ List.cons (Result.ok_injective hx).symm (ih tl' htl')

private theorem cloneVec_u32_val (v v' : alloc.vec.Vec U32)
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h; mstep h => s, hs; mstep_ok h
  unfold Slice.clone at hs; mstep hs => s', hs'; mstep_ok hs
  have h1 := list_clone_u32_val v.slice.val s' hs'
  change (Slice.from s'.val _).val = v.slice.val; rw [Slice.from_val]; exact h1

private theorem extend_from_slice_u32_val (v0 v' : alloc.vec.Vec U32) (params : alloc.vec.Vec U32)
    (hv0 : v0.val = [])
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v0 (alloc.vec.Vec.deref params) = Result.ok v') :
    v' = params := by
  unfold alloc.vec.Vec.extend_from_slice at h; split at h
  · mstep h => s', hs'; mstep_ok h
    apply alloc.vec.Vec.ext
    have h1 := list_clone_u32_val (alloc.vec.Vec.deref params).val s' hs'
    change (alloc.vec.Vec.from (v0.val ++ s'.val) _).val = params.val
    rw [alloc.vec.Vec.from_val, hv0, List.nil_append]; simpa [alloc.vec.Vec.deref] using h1
  · exact (Probe.Tactics.fail_not_ok h).elim

theorem limit_recursion_spec (W : EvalWorld) : LimitRecursionSpec W := by
  intro en maxRec en' hen hrun
  unfold Kernel.nbe.Engine.limit_recursion at hrun
  mstep_skip hrun; mstep_ok hrun
  exact ⟨⟨{ hen.1 with }, hen.2.1, hen.2.2⟩, StoreExtends.refl en.s, rfl, rfl, rfl⟩

private theorem eqSpec_pair_u32 :
    KernelModel.EqSpec (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq, bind_ok]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [core.cmp.impls.PartialEqU32.eq, liftFun2, h1, h2]

private theorem partialEqVec_u32_spec (v₁ v₂ : alloc.vec.Vec U32) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v₁ v₂ = Result.ok (decide (v₁ = v₂)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  have hall : ∀ (l₁ l₂ : List U32), l₁.length = l₂.length →
      List.allM (fun x : U32 × U32 => core.cmp.PartialEqU32.eq x.1 x.2) (l₁.zip l₂) = Result.ok (decide (l₁ = l₂)) := by
    intro l₁; induction l₁ with
    | nil => intro l₂ hl; cases l₂ with | nil => rfl | cons _ _ => simp at hl
    | cons a ta ih =>
      intro l₂ hl; cases l₂ with
      | nil => simp at hl
      | cons b tb =>
        rw [List.zip_cons_cons, List.allM]
        have heq : core.cmp.PartialEqU32.eq a b = Result.ok (decide (a = b)) := by simp [core.cmp.impls.PartialEqU32.eq, liftFun2]
        rw [heq]
        by_cases hab : a = b
        · simp [hab, ih tb (by simpa using hl)]
        · simp [hab]; rfl
  by_cases hlen : v₁.length = v₂.length
  · simp only [hlen, ↓reduceIte, hall v₁.val v₂.val hlen]
    congr 1; exact decide_eq_decide.mpr ⟨alloc.vec.Vec.ext v₁ v₂, congrArg alloc.vec.Vec.val⟩
  · simp only [hlen, ↓reduceIte]; symm; congr 1; exact decide_eq_false (fun h => hlen (congrArg alloc.vec.Vec.length h))

private theorem eqSpec_scope_key :
    KernelModel.EqSpec (Kernel.TupleVUT.Insts.CoreCmpEq
      (Kernel.alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU32)
      Kernel.Bool.Insts.CoreCmpEq Kernel.Bool.Insts.CoreCmpEq) := by
  intro ⟨v₁, u₁, p₁⟩ ⟨v₂, u₂, p₂⟩
  change TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq (core.cmp.PartialEqVec core.cmp.PartialEqU32)
      core.cmp.PartialEqBool core.cmp.PartialEqBool (v₁, u₁, p₁) (v₂, u₂, p₂) = _
  unfold TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  have hvEq : (core.cmp.PartialEqVec core.cmp.PartialEqU32).eq v₁ v₂ = Result.ok (decide (v₁ = v₂)) := partialEqVec_u32_spec v₁ v₂
  rw [hvEq, bind_ok]
  by_cases hv : v₁ = v₂
  · simp only [hv, decide_true, ↓reduceIte]
    by_cases hu : u₁ = u₂
    · simp only [hu, core.cmp.impls.PartialEqBool.eq, decide_true, bind_ok, ↓reduceIte]
      by_cases hp : p₁ = p₂ <;> simp [hp]
    · simp [core.cmp.impls.PartialEqBool.eq, hu]
  · simp [hv]

private theorem mem_entries_of_lookup {K V : Type} {m : KernelModel.FiniteMap K V} {k : K} {v : V}
    (h : m.lookup k = some v) : (k, v) ∈ m.entries := by
  classical
  unfold KernelModel.FiniteMap.lookup at h
  cases hf : m.entries.find? (fun p => decide (p.1 = k)) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h; rcases p with ⟨pk, pv⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hk : pk = k := by simpa using List.find?_some hf
    have hv : pv = v := Option.some.inj h
    subst hk hv; exact hmem

private theorem lookup_of_mem_entries {K V : Type} {m : KernelModel.FiniteMap K V} {k : K} {v : V}
    (h : (k, v) ∈ m.entries) : m.lookup k = some v := by
  classical
  have hrec : ∀ (xs : List (K × V)), (xs.map Prod.fst).Nodup → (k, v) ∈ xs →
      (xs.find? (fun p => decide (p.1 = k))).map Prod.snd = some v := by
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons p tl ih =>
      intro hnd hm; simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : p.1 ≠ k := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
        simp [hne, ih hnd.2 htl]
  exact hrec m.entries m.unique h

theorem level_eq_spec (W : EvalWorld) : LevelEqSpec W := by
  intro en a b hen ha hb res en' hrun
  unfold Kernel.nbe.Engine.level_eq at hrun
  msplit_if hrun as hab
  · subst hab; mstep_ok hrun
    exact ⟨PreservesEngine.refl hen, fun _ _ _ _ _ hu₁ hu₂ => UnivDenotes.functional hu₁ hu₂⟩
  · set lo := core.cmp.impls.OrdU32.min a b
    set hi := core.cmp.impls.OrdU32.max a b
    have hget := hashMap_get_spec (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Kernel.Pair.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash)
      Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_pair_u32 en.s.level_eqs (lo, hi)
    have hborrow : Kernel.core.borrow.Borrow.Blanket (U32 × U32) = ⟨fun x => Result.ok x⟩ := rfl
    rw [hborrow] at hrun; mstep hrun => o, ho; rw [hget] at ho; have hoeq := Result.ok_injective ho
    have hminmax : (lo = a ∧ hi = b) ∨ (lo = b ∧ hi = a) := by
      simp only [lo, hi, core.cmp.impls.OrdU32.min, core.cmp.impls.OrdU32.max]
      by_cases hlt : b < a <;> [right; left] <;> simp [hlt]
    cases o with
    | some r =>
      mstep_ok hrun
      refine ⟨PreservesEngine.refl hen, fun hr ps' hnd' u₁ u₂ hu₁ hu₂ => ?_⟩
      subst hr
      have hinv := (hen.1.store.levelEqsInv (lo, hi) true (mem_entries_of_lookup hoeq)).2.2 rfl ps' hnd'
      rcases hminmax with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact hinv u₁ u₂ (hlo.symm ▸ hu₁) (hhi.symm ▸ hu₂)
      · exact (hinv u₂ u₁ (hlo.symm ▸ hu₂) (hhi.symm ▸ hu₁)).symm
    | none =>
      mstep hrun => r, hr; mstep hrun => ⟨prev, hm⟩, hins; mstep_ok hrun
      obtain ⟨_, hlookSame, hlookOther⟩ := hashMap_insert_spec
        (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
        (Kernel.Pair.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash)
        Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_pair_u32 en.s.level_eqs hm (lo, hi) r prev hins
      have hrSound : r = true → ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
          UnivDenotes (arenaCell en.s.u.levels) ps' hnd' a u₁ →
          UnivDenotes (arenaCell en.s.u.levels) ps' hnd' b u₂ → u₁ = u₂ := fun hrt _ _ _ _ hu₁ hu₂ => by
        subst hrt; exact equivalent_sound hen.1.store.uLevelsWF.mem hu₁ hu₂ hr
      refine ⟨PreservesEngine.with_level_eqs hen fun p bv hmem => ?_, hrSound⟩
      have hlk := lookup_of_mem_entries hmem
      by_cases hp : p = (lo, hi)
      · subst hp; rw [hlookSame, Option.some.injEq] at hlk
        rcases hminmax with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · exact ⟨hlo ▸ ha, hhi ▸ hb, fun hbv ps' hnd' u₁ u₂ hu₁ hu₂ =>
            hrSound (hlk.trans hbv) ps' hnd' u₁ u₂ (hlo ▸ hu₁) (hhi ▸ hu₂)⟩
        · exact ⟨hlo ▸ hb, hhi ▸ ha, fun hbv ps' hnd' u₁ u₂ hu₁ hu₂ =>
            (hrSound (hlk.trans hbv) ps' hnd' u₂ u₁ (hhi ▸ hu₂) (hlo ▸ hu₁)).symm⟩
      · rw [hlookOther p hp] at hlk; exact hen.1.store.levelEqsInv p bv (mem_entries_of_lookup hlk)

theorem is_level_zero_spec {W : EvalWorld} (hLeq : LevelEqSpec W) : IsLevelZeroSpec W := by
  intro en l hen hl res en' hrun
  unfold Kernel.nbe.Engine.is_level_zero at hrun
  have h0 : (0#u32).val < arenaLen en.s.u.levels := by
    have hz := hen.1.store.uLevelsWF.zeroAt0; rw [arenaCell_eq_append hen.1.store.uLevelsWF.mem] at hz
    simpa [arenaLen, hen.1.store.uLevelsWF.mem.baseLen] using (List.getElem?_eq_some_iff.mp hz).1
  obtain ⟨hpres, heq⟩ := hLeq en l 0#u32 hen hl h0 res en' hrun
  exact ⟨hpres, fun htrue ps' hnd' u hu =>
    heq htrue ps' hnd' u .zero hu (hpres.1.1.store.uLevelsWF.zero_denotes hnd')⟩

theorem check_constant_spec (W : EvalWorld) : CheckConstantSpec W := by
  intro en cname lsIdx hen hls hres r en' hrun
  unfold Kernel.nbe.Engine.check_constant at hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  mstep hrun => rDecl, hdecl
  unfold Kernel.nbe.View.decl at hdecl; mstep hdecl => rGet, hget
  cases rGet with
  | Err e => mstep_skip hdecl; mstep_ok hdecl; mstep_ok hrun; pres_done
  | Ok val =>
    mstep_ok hdecl
    mstep hrun => sl, hsl
    unfold Kernel.nbe.View.levels at hsl; simp only [lift, bind_ok] at hsl
    have hslVal : sl = en.s.lists.val[lsIdx.val]'hls := by
      simpa [U32.cast_Usize_val_eq] using (vec_index_val hsl).2
    msplit_if hrun as harity
    · mstep_skip 3 hrun; mstep_ok hrun; pres_done
    · have hlenEq : val.params.val.length = sl.val.length := by
        have heq : alloc.vec.Vec.len val.params = Slice.len sl := by
          by_contra hne; exact harity (by simp [bne, hne])
        simpa [alloc.vec.Vec.len, Slice.len] using congrArg UScalar.val heq
      mstep hrun => s1, hs1
      have hG1 : match s1 with | Sum.inl () => val.unsafe_ = true → en.unsafe_ = true | Sum.inr p => p.1 ≠ .Ok () ∧ p.2 = en := by
        msplit_if hs1 as hu
        · msplit_if hs1 as heu
          · mstep_ok hs1; exact fun _ => heu
          · mstep_skip 6 hs1; mstep_ok hs1; exact ⟨(fun h => nomatch h), rfl⟩
        · mstep_ok hs1; exact fun h => absurd h hu
      cases s1 with
      | inr p => rcases p with ⟨pr, pen⟩; mstep_ok hrun; obtain ⟨hne, rfl⟩ := hG1; exact ⟨PreservesEngine.refl hen, fun h => (hne h).elim⟩
      | inl _ =>
        mstep hrun => s2, hs2
        have hG2 : match s2 with | Sum.inl () => val.partial = true → en.unsafe_ = true | Sum.inr p => p.1 ≠ .Ok () ∧ p.2 = en := by
          msplit_if hs2 as hp1
          · msplit_if hs2 as heu
            · mstep_ok hs2; exact fun _ => heu
            · mstep_skip 6 hs2; mstep_ok hs2; exact ⟨(fun h => nomatch h), rfl⟩
          · mstep_ok hs2; exact fun h => absurd h hp1
        cases s2 with
        | inr p => rcases p with ⟨pr, pen⟩; mstep_ok hrun; obtain ⟨hne, rfl⟩ := hG2; exact ⟨PreservesEngine.refl hen, fun h => (hne h).elim⟩
        | inl _ =>
          mstep_skip 2 hrun; mstep_anon hrun => ⟨b, _⟩
          cases b with
          | true => mstep_skip 6 hrun; mstep_ok hrun; pres_done
          | false =>
            mstep_ok hrun
            refine ⟨PreservesEngine.refl hen, fun _ => ?_⟩
            obtain ⟨occ, hocc⟩ := hres ⟨val, hget⟩
            obtain ⟨hvalP, _, _⟩ := hen.2.2.2 cname val occ hget hocc
            have hunsW : W.unsafe_ = false → val.unsafe_ = false := fun hw => by
              cases hv : val.unsafe_
              · rfl
              · have := hen.1.unsafeEq.symm.trans (hG1 hv); rw [hw] at this; cases this
            have hparW : W.unsafe_ = false → val.partial = false := fun hw => by
              cases hv : val.partial
              · rfl
              · have := hen.1.unsafeEq.symm.trans (hG2 hv); rw [hw] at this; cases this
            obtain ⟨rc, hnd, ty₀, u, hco, _, _, hinst⟩ := hen.1.declSound cname val occ hget hocc hunsW hparW
            obtain ⟨t, ht, _⟩ := hinst [] (by simp [hvalP])
            have hslNil : (en.s.lists.val[lsIdx.val]'hls).val = [] := by
              rw [← hslVal, List.eq_nil_iff_length_eq_zero, ← hlenEq, hvalP]; rfl
            exact ⟨occ, rc, [], t, hocc, hco, ⟨hls, by rw [hslNil]; exact .nil⟩, ht⟩

theorem subst_root_spec (W : EvalWorld) : SubstRootSpec W := by
  intro en cname lsIdx hen hls0 hres r en' hrun
  subst hls0; unfold Kernel.nbe.Engine.subst_root at hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  mstep hrun => rDecl, hdecl
  unfold Kernel.nbe.View.decl at hdecl; mstep hdecl => rGet, hget
  cases rGet with
  | Err _ => mstep_skip hdecl; mstep_ok hdecl; mstep_ok hrun; pres_done
  | Ok val =>
    mstep_ok hdecl
    obtain ⟨occ, hocc⟩ := hres ⟨val, hget⟩
    obtain ⟨hvalP, _, _⟩ := hen.2.2.2 cname val occ hget hocc
    mstep hrun => b, hb
    have htrue : b = true := by
      unfold Kernel.nbe.View.identity_levels at hb; mstep hb => sl, hsl
      unfold Kernel.nbe.View.levels at hsl; simp only [lift, bind_ok] at hsl
      obtain ⟨h0, hlist0⟩ := hen.1.store.listsNonEmpty
      have hslVal : sl.val = [] := by
        have heq : sl = en.s.lists.val[0]'h0 := by simpa [U32.cast_Usize_val_eq] using (vec_index_val hsl).2
        rw [heq]; exact hlist0
      have hlen1 : (Slice.len (alloc.vec.Vec.deref val.params)).val = 0 := by
        simpa [Slice.len, alloc.vec.Vec.deref] using congrArg List.length hvalP
      have heqLen : Slice.len (alloc.vec.Vec.deref val.params) = Slice.len sl :=
        UScalar.eq_of_val_eq (hlen1.trans (by simpa [Slice.len] using (congrArg List.length hslVal).symm))
      simp only [heqLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hb
      mstep hb => it1, hit1; mstep hb => zipIt, hzip; mstep hb => sRes, hsRes
      mstep_ok hit1
      rw [Kernel.nbe.View.identity_levels_loop.eq_def] at hsRes
      mstep hsRes => ⟨o, _⟩, hnext
      unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at hzip
      mstep hzip => it2, _; mstep_ok hzip
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
      mstep hnext => ⟨o1, _⟩, hn1
      unfold core.slice.iter.IteratorSliceIter.next at hn1
      simp only [hlen1, Nat.not_lt_zero, ↓reduceDIte] at hn1
      mstep_ok hn1; mstep_ok hnext; mstep_ok hsRes
      exact (Result.ok_injective hb).symm
    subst htrue; mstep_ok hrun
    exact ⟨PreservesEngine.refl hen, by unfold Kernel.nbe.ROOT ROOT_ENV; rfl⟩

/-- Unconditional proof of `EngineNewSpec W` using `msplit_if`, `mstep`, `mstep_ok`,
and `SameCoreArenas.storeInv_updateScopes`. -/
theorem engine_new_spec (W : EvalWorld) : EngineNewSpec W := by
  intro t nodes «meta» env context store params unsafe_ partial_
    hStore hSlice hDecl hDecls hNodesWF hMetaWF_a hNMLen hNodesB hMetaB
    hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF hParams hUnsafe hPartial en hrun
  unfold Kernel.nbe.Engine.new at hrun
  rcases hls : store.last_scope with ⟨lv, lb, lb1, lscope⟩; rw [hls] at hrun
  mstep hrun => s1, hs1; mstep hrun => ⟨nodes1, meta1, env2, ctx1, s2, scope1⟩, hscopeStep
  have hScopeRes :
      nodes1 = nodes ∧ meta1 = «meta» ∧ env2 = env ∧
      StoreInv W s2 ∧ SliceStore W env s2 ∧ StoreExtends store s2 ∧
      scope1 ≠ 0#u32 ∧ scope1 ≠ ANY_SCOPE ∧ ScopeMatches s2 scope1 W.ps W.unsafe_ W.partial_ := by
    cases s1 with
    | inr t1 =>
      mstep_ok hscopeStep
      msplit_if hs1 as hsc0; mstep hs1 => s2v, hs2v; cases s2v with | inl _ => mstep_contra hs1 | inr t1' =>
      mstep_ok hs1; msplit_if hs2v as hbu; mstep hs2v => s3v, hs3v; cases s3v with | inl _ => mstep_contra hs2v | inr t1'' =>
      mstep_ok hs2v; msplit_if hs3v as hbp; mstep hs3v => b2, hb2
      rw [partialEqVec_u32_spec] at hb2; have hb2Eq := Result.ok_injective hb2
      cases b2 with | false => mstep_contra hs3v | true =>
      have hlv : lv = params := of_decide_eq_true hb2Eq; mstep_ok hs3v
      have hne0 : lscope ≠ 0#u32 := fun h => by simp [h] at hsc0
      have hmem : ((lv, lb, lb1), lscope) ∈ store.scopes.contents.entries := by
        have h := hStore.scopesInv.2.2; rw [hls] at h; exact h hne0
      have hbd := hStore.scopesInv.1 _ _ hmem
      exact ⟨rfl, rfl, rfl, hStore, hSlice, StoreExtends.refl store, hbd.1, hbd.2.1,
        ⟨lv, hlv ▸ hParams, hUnsafe ▸ hPartial ▸ hbu ▸ hbp ▸ hmem⟩⟩
    | inl _ =>
      mstep hscopeStep => lenU, hlenU; mstep hscopeStep => i1, hi1; mstep hscopeStep => next, hnext
      mstep hscopeStep => v1, hv1; mstep hscopeStep => ⟨ent, entry_back⟩, hent
      mstep hscopeStep => ⟨scope2, or_insert_back⟩, hor; mstep hscopeStep => v2, hv2; mstep hscopeStep => v3, hv3
      mstep_ok hscopeStep
      have hv1Eq : v1 = params := alloc.vec.Vec.ext _ _ (cloneVec_u32_val params v1 hv1); rw [hv1Eq] at hent
      have hv3Eq : v3 = params := extend_from_slice_u32_val v2 v3 params (by mstep_ok hv2; rfl) hv3; rw [hv3Eq]
      have hlenVal : lenU.val = store.scopes.contents.entries.length := by
        unfold std.collections.hash.map.HashMap.len at hlenU; mstep_ok hlenU; rfl
      have hi1Val : i1.val = store.scopes.contents.entries.length ∧ i1.val < STUCK_U32.val := by
        unfold Kernel.nbe.id at hi1; mstep hi1 => rTry, hrTry
        cases rTry with
        | Err _ => mstep_contra hi1
        | Ok iTry =>
          mstep hi1 => iSt, hiSt; mstep hi1 => _, hassert; mstep_ok hi1
          have hst : iSt = STUCK_U32 := by unfold Kernel.nbe.STUCK at hiSt; mstep_ok hiSt; rfl
          have hlt : iTry.val < STUCK_U32.val := by
            unfold massert at hassert; split at hassert
            · next h => rw [hst] at h; exact h
            · mstep_contra hassert
          have htry : iTry.val = lenU.val := by
            unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at hrTry
            split at hrTry
            · next hle =>
              have hiEq := core.result.Result.Ok.inj (Result.ok_injective hrTry); subst hiEq
              rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
              simp only [UScalar.max, UScalarTy.numBits] at hle ⊢; omega
            · mstep_contra hrTry
          exact ⟨htry.trans hlenVal, hlt⟩
      have hnextVal : next.val = store.scopes.contents.entries.length + 1 := by
        have hstV : STUCK_U32.val = 4294967294 := rfl; have h1V : (1#u32).val = 1 := rfl
        have hmaxV : UScalar.max .U32 = 4294967295 := by simp [U32.max, U32.numBits, UScalarTy.numBits]
        have hsp := UScalar.add_spec (ty := .U32) (x := i1) (y := 1#u32) (by omega)
        rw [hnext] at hsp; simp only [WP.spec_ok] at hsp; omega
      have hnextNe0 : next ≠ 0#u32 := fun h => by have := congrArg UScalar.val h; change next.val = 0 at this; omega
      have hnextNeAny : next ≠ ANY_SCOPE := fun h => by
        have := congrArg UScalar.val h; have h1 : STUCK_U32.val = 4294967294 := rfl
        have h2 : ANY_SCOPE.val = 4294967295 := rfl; omega
      unfold std.collections.hash.map.HashMap.entry at hent
      rw [KernelModel.search_identity _ eqSpec_scope_key, bind_ok] at hent
      split at hent
      · next stored oldStamp hf =>
        mstep_ok hent; unfold std.collections.hash.map.Entry.or_insert at hor; mstep_ok hor
        have hmemOld : (stored, oldStamp) ∈ store.scopes.contents.entries := List.mem_of_find?_eq_some hf
        have hstEq : stored = (params, unsafe_, partial_) := by simpa using List.find?_some hf
        subst hstEq
        have hentriesEq : (KernelModel.updateValue store.scopes.contents (params, unsafe_, partial_) oldStamp).entries =
            store.scopes.contents.entries := by
          classical
          unfold KernelModel.updateValue; dsimp only
          have hmap : ∀ (xs : List _), (∀ p ∈ xs, p.1 = (params, unsafe_, partial_) → p.2 = oldStamp) →
              xs.map (fun p => (p.1, if p.1 = (params, unsafe_, partial_) then oldStamp else p.2)) = xs := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons a tl ih =>
              intro hall; rcases a with ⟨ak, av⟩; simp only [List.map_cons]
              rw [ih fun p hp => hall p (List.mem_cons_of_mem _ hp)]
              by_cases he : ak = (params, unsafe_, partial_)
              · have hEq := hall _ (List.mem_cons_self ..) he; dsimp only at hEq; simp only [he, ↓reduceIte, hEq]
              · simp [he]
          convert hmap _ fun p hp heq => by
            rcases p with ⟨pk, pv⟩; dsimp at heq ⊢; subst heq
            exact Option.some.inj ((lookup_of_mem_entries hp).symm.trans (lookup_of_mem_entries hmemOld))
        let s2' : Kernel.nbe.Store := { store with
          scopes := { contents := KernelModel.updateValue store.scopes.contents (params, unsafe_, partial_) oldStamp,
                      sizeBound := by simpa [KernelModel.updateValue] using store.scopes.sizeBound },
          last_scope := (params, unsafe_, partial_, oldStamp) }
        have hSame : SameCoreArenas store s2' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hScopes' : ScopesInv s2' :=
          ⟨fun k st hm => by dsimp only [s2'] at hm ⊢; rw [hentriesEq] at hm ⊢; exact hStore.scopesInv.1 k st hm,
           fun k₁ k₂ st h1 h2 => by dsimp only [s2'] at h1 h2; rw [hentriesEq] at h1 h2; exact hStore.scopesInv.2.1 k₁ k₂ st h1 h2,
           fun _ => by dsimp only [s2']; rw [hentriesEq]; exact hmemOld⟩
        obtain ⟨hS', hSl', hSe'⟩ := hSame.storeInv_updateScopes hStore hSlice hScopes'
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ _ hm => by dsimp only [s2']; rw [hentriesEq]; exact hm)
          (fun _ _ _ hm => by dsimp only [s2'] at hm; rw [hentriesEq] at hm; exact hm)
        have hbd := hStore.scopesInv.1 _ _ hmemOld
        exact ⟨rfl, rfl, rfl, hS', hSl', hSe', hbd.1, hbd.2.1,
          ⟨params, hParams, by dsimp only [s2']; rw [hentriesEq]; exact hUnsafe ▸ hPartial ▸ hmemOld⟩⟩
      · next hf =>
        split at hent
        · next hsz =>
          mstep_ok hent; unfold std.collections.hash.map.Entry.or_insert at hor; mstep_ok hor
          set newKey := (params, unsafe_, partial_)
          have hEntriesNew : (store.scopes.contents.put newKey next).entries =
              (newKey, next) :: store.scopes.contents.entries := by
            have hNotMem : ∀ p ∈ store.scopes.contents.entries, p.1 ≠ newKey := fun p hp heq =>
              List.find?_eq_none.mp hf p hp (by simp [heq])
            change (newKey, next) :: (store.scopes.contents.erase newKey).entries = _
            rw [show (store.scopes.contents.erase newKey).entries = store.scopes.contents.entries from
              List.filter_eq_self.mpr fun p hp => by simp [hNotMem p hp]]
          have hLenNew : (store.scopes.contents.put newKey next).entries.length =
              store.scopes.contents.entries.length + 1 := by rw [hEntriesNew, List.length_cons]
          have hOldNotNext : ∀ st, (∃ k, (k, st) ∈ store.scopes.contents.entries) → st ≠ next :=
            fun st ⟨k, hk⟩ heq => by have := (hStore.scopesInv.1 k st hk).2.2; rw [heq] at this; omega
          let s2' : Kernel.nbe.Store := { store with
            scopes := { contents := store.scopes.contents.put newKey next, sizeBound := by rw [hLenNew]; omega },
            last_scope := (params, unsafe_, partial_, next) }
          have hSame : SameCoreArenas store s2' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hScopes' : ScopesInv s2' := by
            refine ⟨fun k st hm => ?_, fun k₁ k₂ st h1 h2 => ?_, fun _ => by dsimp only [s2']; rw [hEntriesNew]; exact List.mem_cons_self ..⟩
            · dsimp only [s2'] at hm ⊢; rw [hEntriesNew] at hm; rw [hLenNew]
              rcases List.mem_cons.mp hm with hh | ht
              · rcases Prod.mk.inj hh with ⟨_, rfl⟩; exact ⟨hnextNe0, hnextNeAny, by omega⟩
              · obtain ⟨a, b, c⟩ := hStore.scopesInv.1 k st ht; exact ⟨a, b, by omega⟩
            · dsimp only [s2'] at h1 h2; rw [hEntriesNew] at h1 h2
              rcases List.mem_cons.mp h1 with h1h | h1t <;> rcases List.mem_cons.mp h2 with h2h | h2t
              · rcases Prod.mk.inj h1h with ⟨rfl, _⟩; rcases Prod.mk.inj h2h with ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl⟩
              · have := (hStore.scopesInv.1 k₂ st h2t).2.2; rw [(Prod.mk.inj h1h).2] at this; omega
              · have := (hStore.scopesInv.1 k₁ st h1t).2.2; rw [(Prod.mk.inj h2h).2] at this; omega
              · exact hStore.scopesInv.2.1 k₁ k₂ st h1t h2t
          obtain ⟨hS', hSl', hSe'⟩ := hSame.storeInv_updateScopes hStore hSlice hScopes'
            rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ _ hm => by dsimp only [s2']; rw [hEntriesNew]; exact List.mem_cons_of_mem _ hm)
            (fun _ _ hold hm => by
              dsimp only [s2'] at hm; rw [hEntriesNew] at hm
              rcases List.mem_cons.mp hm with hh | ht
              · exact (hOldNotNext _ hold (Prod.mk.inj hh).2).elim
              · exact ht)
          exact ⟨rfl, rfl, rfl, hS', hSl', hSe', hnextNe0, hnextNeAny,
            ⟨params, hParams, by dsimp only [s2']; rw [hEntriesNew]; exact hUnsafe ▸ hPartial ▸ List.mem_cons_self ..⟩⟩
        · mstep_contra hent
  obtain ⟨rfl, rfl, rfl, hStore2, hSlice2, hse2, hscNe0, hscNeAny, hscMatch⟩ := hScopeRes
  mstep_skip hrun; mstep hrun => s4, hs4; mstep hrun => s6, hs6
  mstep_skip 3 hrun; mstep_ok hrun
  have hNodesAgree : ∀ i, i < s4.val.length → s4.val[i]? = W.nodes i := by
    unfold core.option.Option.map_or at hs4
    cases nodes1 with
    | none => mstep_ok hs4; intro i hi; change i < 0 at hi; omega
    | some b =>
      unfold Kernel.nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BaseNodeShared2SliceNode
        Kernel.nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BaseNodeShared2SliceNode.call_once
        Kernel.storage.Base.contiguous at hs4
      mstep_ok hs4; simpa [alloc.vec.Vec.deref] using (hNodesB b rfl).2
  have hMetaAgree : ∀ i, i < s6.val.length → s6.val[i]? = W.meta i := by
    unfold core.option.Option.map_or at hs6
    cases meta1 with
    | none => mstep_ok hs6; intro i hi; change i < 0 at hi; omega
    | some b =>
      unfold Kernel.nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1BaseMetaShared2SliceMeta
        Kernel.nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1BaseMetaShared2SliceMeta.call_once
        Kernel.storage.Base.contiguous at hs6
      mstep_ok hs6; simpa [alloc.vec.Vec.deref] using (hMetaB b rfl).2
  exact ⟨⟨{
    store := hStore2, declSound := hDecl, nodesArenaWF := hNodesWF, nodesAgree := hNodesAgree,
    arenaNodesAgree := hNodes, metaArenaWF := hMetaWF_a, nodesMetaLenEq := hNMLen,
    metaAgree := hMetaAgree, arenaMetaAgree := hMeta, srcLevelsWF := hLevWF, srcLevelsAgree := hSrcLev,
    nodesLevelsWF := hNodesLev, metaWF := hMetaWF, paramsEq := hParams, unsafeEq := hUnsafe,
    scopeValid := ⟨hscNe0, hscNeAny, hscMatch⟩,
    noTrial := by unfold Kernel.nbe.NONE NONE_U32; rfl, noLocals := rfl }, hSlice2, hDecls⟩,
    hse2, rfl, rfl, rfl⟩

/-- Unconditional proof that `nbe.Engine.exact_vars` only modifies `s.exact_vars` / `s.sparse_bytes`
and therefore preserves `PreservesEngine W en en'`. -/
private theorem exact_vars_loop0_same (self : Kernel.nbe.Engine) :
    ∀ ret t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 e1 s',
      Kernel.nbe.Engine.exact_vars_loop0 self ret t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 e1 = Result.ok s' →
      SameCoreArenas s s' ∧
      s'.eval = s.eval ∧ s'.consts = s.consts ∧ s'.infer = s.infer ∧ s'.const_infer = s.const_infer ∧
      s'.const_types = s.const_types ∧ s'.types = s.types ∧ s'.props = s.props ∧ s'.equal = s.equal ∧
      s'.level_eqs = s.level_eqs ∧ s'.scopes = s.scopes ∧ s'.last_scope = s.last_scope := by
  loop_induct Kernel.nbe.Engine.exact_vars_loop0 [self]
  intro rec ih ret0 t0 e0 c0 s0 v0 v10 v20 t10 t20 v30 i0 b0 k0 o0 b10 i10 i20 i30 b20 a0 b30 i40 v40 o10 b40 e10 s1 hr
  mstep hr => ⟨o2, ret1⟩, _
  cases o2 with
  | none => mstep_ok hr; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    rcases p with ⟨e2, ready⟩
    mstep hr => b5, _; mstep hr => sStep, hsStep
    cases sStep with
    | inl todo => exact ih todo t0 e0 c0 s0 v0 v10 v20 t10 t20 v30 i0 b0 k0 o0 b10 i10 i20 i30 b20 a0 b30 i40 v40 o10 b40 e10 s1 hr
    | inr tup =>
      rcases tup with ⟨t', e', c', sMid, v', v1', v2', t1', t2', v3', i', b', k', o', b1', i1', i2', i3', b2', a', b3', i4', v4', o1', b4', e1', todo⟩
      have hMid : SameCoreArenas s0 sMid ∧
          sMid.eval = s0.eval ∧ sMid.consts = s0.consts ∧ sMid.infer = s0.infer ∧ sMid.const_infer = s0.const_infer ∧
          sMid.const_types = s0.const_types ∧ sMid.types = s0.types ∧ sMid.props = s0.props ∧ sMid.equal = s0.equal ∧
          sMid.level_eqs = s0.level_eqs ∧ sMid.scopes = s0.scopes ∧ sMid.last_scope = s0.last_scope := by
        msplit_if hsStep as hb5
        mstep_skip 2 hsStep; mstep hsStep => sInner, _
        cases sInner with
        | inr _ => mstep_contra hsStep
        | inl p1 =>
          mstep_skip 4 hsStep; mstep_ok hsStep
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨hRecSame, hRec⟩ := ih todo t' e' c' sMid v' v1' v2' t1' t2' v3' i' b' k' o' b1' i1' i2' i3' b2' a' b3' i4' v4' o1' b4' e1' s1 hr
      obtain ⟨hMSame, hM⟩ := hMid
      exact ⟨⟨hRecSame.u.trans hMSame.u, hRecSame.vals.trans hMSame.vals, hRecSame.envs.trans hMSame.envs,
        hRecSame.frame_values.trans hMSame.frame_values, hRecSame.spines.trans hMSame.spines,
        hRecSame.spine_args.trans hMSame.spine_args, hRecSame.lists.trans hMSame.lists,
        hRecSame.substs.trans hMSame.substs, hRecSame.nats.trans hMSame.nats, hRecSame.locals.trans hMSame.locals,
        hRecSame.imported.trans hMSame.imported, hRecSame.sorts.trans hMSame.sorts, hRecSame.vars.trans hMSame.vars,
        hRecSame.prop_val.trans hMSame.prop_val, hRecSame.extended.trans hMSame.extended,
        hRecSame.subst_ids.trans hMSame.subst_ids, hRecSame.insts.trans hMSame.insts⟩,
        hRec.1.trans hM.1, hRec.2.1.trans hM.2.1, hRec.2.2.1.trans hM.2.2.1, hRec.2.2.2.1.trans hM.2.2.2.1,
        hRec.2.2.2.2.1.trans hM.2.2.2.2.1, hRec.2.2.2.2.2.1.trans hM.2.2.2.2.2.1, hRec.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.1,
        hRec.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.2.1,
        hRec.2.2.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.2.2.trans hM.2.2.2.2.2.2.2.2.2.2⟩

private theorem exact_vars_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine} {e : U32}
    (hen : SliceEngineWF W en) (hrun : Kernel.nbe.Engine.exact_vars en e = Result.ok en') :
    PreservesEngine W en en' := by
  unfold Kernel.nbe.Engine.exact_vars at hrun
  mstep_skip hrun; msplit_if hrun as hb
  · mstep_ok hrun; exact PreservesEngine.refl hen
  · mstep hrun => s', hs'; mstep_ok hrun
    obtain ⟨hSame, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := exact_vars_loop0_same en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs'
    exact PreservesEngine.with_exact_vars hen hSame h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

private theorem failure_of_str_wf {W env s msg f}
    (h : core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromShared0Str msg = Result.ok f) :
    FailureWF W env s f := by
  unfold core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromShared0Str
    Kernel.nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  mstep_skip h; mstep_ok h; trivial

private theorem failure_of_err_wf {W env s err f}
    (h : core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromErrorDiagnostic err = Result.ok f) :
    FailureWF W env s f := by
  unfold core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
    Kernel.nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at h
  mstep_ok h; trivial

/-- Unconditional proof that `View.lookup` returns either an in-bounds `V` (via `StoreAcyclicWF`)
or a string `Failure.Error _` (trivially `FailureWF`). -/
private theorem view_lookup_spec {W : EvalWorld} {en : Kernel.nbe.Engine} {envId idx : U32}
    {r : core.result.Result Kernel.nbe.V Kernel.nbe.Failure}
    (hCore : StoreCore W en.s)
    (hrun : Kernel.nbe.View.lookup (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) envId idx = Result.ok r) :
    match r with | .Ok v => v.val < en.s.vals.val.length | .Err f => FailureWF W en.env en.s f := by
  have hLoop : ∀ (v : Kernel.nbe.View) (t0 : Kernel.term.Terms) (s0 : Kernel.nbe.Store)
      (e0 : Kernel.env.Environment) (c0 : Kernel.synthetic.Context) (k0 : Kernel.nbe.Known)
      (i0 i1 : U32) (nd : Kernel.nbe.EnvNode) (res : _root_.Sum (core.result.Result Kernel.nbe.V Kernel.nbe.Failure) Kernel.nbe.V),
      v.s = en.s → s0 = en.s → nd.value.val < en.s.vals.val.length →
      Kernel.nbe.View.lookup_loop v t0 s0 e0 c0 k0 i0 i1 nd = Result.ok res →
      match res with
      | Sum.inl (.Ok val) => val.val < en.s.vals.val.length
      | Sum.inl (.Err f) => FailureWF W en.env en.s f
      | Sum.inr val => val.val < en.s.vals.val.length := by
    intro v
    loop_induct Kernel.nbe.View.lookup_loop [v]
    intro rec ih t0 s0 e0 c0 k0 i0 i1 nd res hvs hs0 hndVal hr
    msplit_if hr as hfs
    · mstep_anon hr => bDense; mstep hr => s1, hs1
      let P1 : _root_.Sum (core.result.Result U32 Kernel.nbe.Failure)
          (Kernel.term.Terms × Kernel.nbe.Store × Kernel.env.Environment × Kernel.synthetic.Context ×
           Kernel.nbe.Known × U32 × U32 × Kernel.nbe.EnvNode) → Prop := fun s => match s with
        | Sum.inl (core.result.Result.Ok val) => val.val < en.s.vals.val.length
        | Sum.inl (core.result.Result.Err f) => FailureWF W en.env en.s f
        | Sum.inr tup => tup.2.1 = en.s ∧ tup.2.2.2.2.2.2.2.value.val < en.s.vals.val.length
      have hs1P : P1 s1 := by
        cases bDense with
        | true =>
          simp only [↓reduceIte] at hs1; mstep_skip 2 hs1; mstep hs1 => val, hval; mstep_ok hs1
          dsimp only [P1]; subst hs0; obtain ⟨hlt, heq⟩ := vec_index_val hval; rw [heq]; exact hCore.acyclic.2.2.2.1 _ hlt
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          msplit_if hs1 as h64
          · mstep_skip 2 hs1; msplit_if hs1 as hlt
            · mstep hs1 => f, hf; mstep_ok hs1; exact failure_of_str_wf hf
            · mstep_skip hs1; mstep hs1 => nd1, hnd1; mstep_ok hs1
              rw [hvs] at hnd1; obtain ⟨hlt1, heq1⟩ := vec_index_val hnd1
              exact ⟨hs0, heq1 ▸ hCore.acyclic.2.2.1 _ hlt1⟩
          · mstep_skip hs1; msplit_if hs1 as hz
            · mstep hs1 => f, hf; mstep_ok hs1; exact failure_of_str_wf hf
            · mstep_skip 3 hs1; mstep hs1 => val, hval; mstep_ok hs1
              dsimp only [P1]; subst hs0; obtain ⟨hlt, heq⟩ := vec_index_val hval; rw [heq]; exact hCore.acyclic.2.2.2.1 _ hlt
      cases s1 with
      | inl r1 => mstep_ok hr; cases r1 <;> exact hs1P
      | inr tup => rcases tup with ⟨t2, s2, e1, c1, k1, i2, i3, en1⟩; exact ih t2 s2 e1 c1 k1 i2 i3 en1 res hvs hs1P.1 hs1P.2 hr
    · msplit_if hr as hz
      · mstep_ok hr; exact hndVal
      · mstep_skip hr; mstep hr => nd1, hnd1
        rw [hvs] at hnd1; obtain ⟨hlt1, heq1⟩ := vec_index_val hnd1
        exact ih t0 s0 e0 c0 k0 i0 _ nd1 res hvs hs0 (heq1 ▸ hCore.acyclic.2.2.1 _ hlt1) hr
  unfold Kernel.nbe.View.lookup at hrun
  mstep hrun => nd, hnd
  obtain ⟨hndLt, hndEq⟩ := vec_index_val hnd
  have hndVal : nd.value.val < en.s.vals.val.length := hndEq ▸ hCore.acyclic.2.2.1 _ hndLt
  msplit_if hrun as hge
  · mstep hrun => f, hf; mstep_ok hrun; exact failure_of_str_wf hf
  · mstep hrun => s1, hs1
    cases s1 with
    | inr r1 =>
      mstep_ok hrun
      msplit_if hs1 as hz; msplit_if hs1 as hfs; mstep_ok hs1; exact hndVal
    | inl _ =>
      mstep hrun => ⟨i2, en1⟩, hbase
      have hen1Val : en1.value.val < en.s.vals.val.length := by
        msplit_if hbase as h4
        · msplit_if hbase as hfs
          · mstep hbase => base, hbi; mstep_skip hbase; msplit_if hbase as hrun'
            · mstep_skip hbase; mstep_ok hbase
              obtain ⟨hblt, hbeq⟩ := vec_index_val hbi; exact hbeq ▸ hCore.acyclic.2.2.1 _ hblt
            · mstep_ok hbase; exact hndVal
          · mstep_ok hbase; exact hndVal
        · mstep_ok hbase; exact hndVal
      mstep hrun => s2, hs2
      have hres := hLoop _ en.t en.s en.env en.context en.known envId i2 en1 s2 rfl rfl hen1Val hs2
      cases s2 with
      | inl r1 => mstep_ok hrun; cases r1 <;> exact hres
      | inr v1 => mstep_ok hrun; exact hres

/-! ### 4. `MutualContract` & The 8 Non-Mutual Leaf Helpers (`OutsideHelpers`) -/

abbrev MutualContract (W : EvalWorld) : Prop :=
  StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual

private theorem MutualContract.evalSpec {W} (h : MutualContract W) :
    EvalSpec W Kernel.nbe.Engine.eval := proj_eval_mutual ▸ h.eval
private theorem MutualContract.inferSpec {W} (h : MutualContract W) :
    InferSpec W Kernel.nbe.Engine.infer := proj_infer_mutual ▸ h.infer
private theorem MutualContract.sortLevelSpec {W} (h : MutualContract W) :
    SortLevelSpec W Kernel.nbe.Engine.sort_level := proj_sort_level_mutual ▸ h.sort_level
private theorem MutualContract.sourceSortLevelSpec {W} (h : MutualContract W) :
    SourceSortLevelSpec W Kernel.nbe.Engine.source_sort_level := proj_source_sort_level_mutual ▸ h.source_sort_level
private theorem MutualContract.convTypesSpec {W} (h : MutualContract W) :
    ConvTypesSpec W Kernel.nbe.Engine.conv_types := proj_conv_types_mutual ▸ h.conv_types
private theorem MutualContract.instantiateSpec {W} (h : MutualContract W) :
    InstantiateSpec W Kernel.nbe.Engine.instantiate := proj_instantiate_mutual ▸ h.instantiate
private theorem MutualContract.lamDomainSpec {W} (h : MutualContract W) :
    LamDomainSpec W Kernel.nbe.Engine.lam_domain := proj_lam_domain_mutual ▸ h.lam_domain
private theorem MutualContract.tyValueSpec {W} (h : MutualContract W) :
    TyValueSpec W Kernel.nbe.Engine.ty_value := proj_ty_value_mutual ▸ h.ty_value

/-- Physical well-formedness of a node being inserted into `t` by `Terms.node`. -/
def TermsNodeWF (t : Kernel.term.Terms) (nd : Kernel.expr_ast.Node) : Prop :=
  match nd with
  | .«Sort» l => ∃ u, arenaCell t.u.levels l.val = some u
  | .Const _ us => ∀ l ∈ UniverseArgs.toList us, ∃ u, arenaCell t.u.levels l.val = some u
  | _ => True

/-- The 8 non-mutual leaf helper specifications outside the 53-component mutual block.
(`diagEx` and `termsConst` are removed and derived below; `termsNode` and `termsSubstMany` require
and preserve `arenaLen t.scope.nodes = arenaLen t.scope.meta`.) -/
structure OutsideHelpers : Prop where
  termsNode : ∀ (W : EvalWorld) (t : Kernel.term.Terms) (nd : Kernel.expr_ast.Node) (id : U32) (t' : Kernel.term.Terms),
    InMemoryArenaWF t.scope.nodes → InMemoryArenaWF t.scope.meta →
    arenaLen t.scope.nodes = arenaLen t.scope.meta →
    LevelArenaWF t.u.levels → NodesLevelsWF t → MetaWF (W.withArenas t) →
    TermsNodeWF t nd →
    Kernel.term.Terms.node t nd = Result.ok (id, t') →
      TermsPrefixStable t t' ∧ InMemoryArenaWF t'.scope.nodes ∧ InMemoryArenaWF t'.scope.meta ∧
      arenaLen t'.scope.nodes = arenaLen t'.scope.meta ∧
      LevelArenaWF t'.u.levels ∧ NodesLevelsWF t' ∧ MetaWF (W.withArenas t')
  termsSubstMany : ∀ (W : EvalWorld) (t : Kernel.term.Terms) (e : U32) (vals : Slice U32) (id : U32) (t' : Kernel.term.Terms),
    InMemoryArenaWF t.scope.nodes → InMemoryArenaWF t.scope.meta →
    arenaLen t.scope.nodes = arenaLen t.scope.meta →
    LevelArenaWF t.u.levels → NodesLevelsWF t → MetaWF (W.withArenas t) →
    Kernel.term.Terms.subst_many t e vals = Result.ok (id, t') →
      TermsPrefixStable t t' ∧ InMemoryArenaWF t'.scope.nodes ∧ InMemoryArenaWF t'.scope.meta ∧
      arenaLen t'.scope.nodes = arenaLen t'.scope.meta ∧
      LevelArenaWF t'.u.levels ∧ NodesLevelsWF t' ∧ MetaWF (W.withArenas t')
  exportLevel : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (l l1 : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → l.val < arenaLen en.s.u.levels →
    Kernel.nbe.Engine.export_level en l = Result.ok (l1, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
      SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      ∃ u, arenaCell en'.t.u.levels l1.val = some u
  fresh : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (lvl ty x : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → ty.val < en.s.vals.val.length →
    Kernel.nbe.Engine.fresh en lvl ty = Result.ok (x, en') →
      PreservesEngine W en en' ∧ x.val < en'.s.vals.val.length ∧
      slotVal en'.s x = some (.Neutral (.Var lvl ty) 0#u32) ∧ ty.val < x.val
  extend : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (env v env' : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → env.val < en.s.envs.val.length → v.val < en.s.vals.val.length →
    Kernel.nbe.Engine.extend en env v = Result.ok (env', en') →
      PreservesEngine W en en' ∧ env'.val < en'.s.envs.val.length ∧
      ∀ k sub get, EnvDenotes en'.s env k sub get →
        EnvDenotes en'.s env' (k + 1) sub (extendGet get v)
  sort : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (l v : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → l.val < arenaLen en.s.u.levels →
    Kernel.nbe.Engine.sort en l = Result.ok (v, en') →
      PreservesEngine W en en' ∧ v.val < en'.s.vals.val.length ∧
      slotVal en'.s v = some (.«Sort» l)
  tableInferGet : ∀ (tbl : Kernel.table.Table (Kernel.nbe.V × U32)) (k0 k1 : U32) (key : U64)
      (res : Kernel.nbe.V × U32),
    Kernel.table.pack k0 k1 = Result.ok key →
    Kernel.table.Table.get (BuiltinCopy (Kernel.nbe.V × U32))
      (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault
        core.default.DefaultU32) tbl key = Result.ok (some res) →
      ∃ (i : Nat) (hi : i < tbl.slots.val.length),
        let sl := tbl.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY ∧ slotKey0 sl = k0 ∧ slotKey1 sl = k1 ∧ sl.value = res
  tableInferInsert : ∀ (tbl tbl' : Kernel.table.Table (Kernel.nbe.V × U32)) (k0 k1 : U32) (key : U64)
      (val : Kernel.nbe.V × U32),
    Kernel.table.pack k0 k1 = Result.ok key →
    Kernel.table.Table.insert (BuiltinCopy (Kernel.nbe.V × U32))
      (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault
        core.default.DefaultU32) tbl key val = Result.ok tbl' →
      ∀ (i : Nat) (hi : i < tbl'.slots.val.length),
        let sl := tbl'.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY →
          (slotKey0 sl = k0 ∧ slotKey1 sl = k1 ∧ sl.value = val) ∨
          ∃ (j : Nat) (hj : j < tbl.slots.val.length),
            let sl0 := tbl.slots.val[j]'hj
            sl0.key ≠ EMPTY_KEY ∧ slotKey0 sl0 = slotKey0 sl ∧
            slotKey1 sl0 = slotKey1 sl ∧ sl0.value = sl.value

/-- Derived specification of `Terms.constant` (monomorphic `ls.val = []`) directly from `termsNode`. -/
private theorem termsConst_spec (hH : OutsideHelpers) {W : EvalWorld} {t t' : Kernel.term.Terms}
    {n id : U32} {ls : Slice U32}
    (hN : InMemoryArenaWF t.scope.nodes) (hM : InMemoryArenaWF t.scope.meta)
    (hLen : arenaLen t.scope.nodes = arenaLen t.scope.meta)
    (hL : LevelArenaWF t.u.levels) (hNL : NodesLevelsWF t) (hMW : MetaWF (W.withArenas t))
    (hls : ls.val = []) (hrun : Kernel.term.Terms.constant t n ls = Result.ok (id, t')) :
    TermsPrefixStable t t' ∧ InMemoryArenaWF t'.scope.nodes ∧ InMemoryArenaWF t'.scope.meta ∧
    arenaLen t'.scope.nodes = arenaLen t'.scope.meta ∧
    LevelArenaWF t'.u.levels ∧ NodesLevelsWF t' ∧ MetaWF (W.withArenas t') := by
  unfold Kernel.term.Terms.constant at hrun
  mstep hrun => ua, hua
  unfold Kernel.term.universe_args Kernel.expr_ast.universe_args.UniverseArgs.from_slice at hua
  mstep hua => copied, hcp
  rw [Kernel.expr_ast.universe_args.UniverseArgs.from_slice_loop.eq_def] at hcp
  have hlen0 : Slice.len ls = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hls])
  simp only [hlen0, lt_irrefl, ↓reduceIte] at hcp; mstep_ok hcp
  have huaNone : ua = none := by
    unfold Kernel.expr_ast.universe_args.UniverseArgs.new at hua
    simp only [alloc.vec.Vec.is_empty] at hua
    mstep_ok hua; rfl
  subst huaNone
  exact hH.termsNode W t (.Const n none) id t' hN hM hLen hL hNL hMW (fun _ h => by cases h) hrun

/-- Helper: apply `hH.termsNode` to an engine `en`, producing `TermsPrefixStable` and `SliceEngineWF`. -/
private theorem engine_termsNode_step (hH : OutsideHelpers) {W : EvalWorld} {en : Kernel.nbe.Engine}
    {nd : Kernel.expr_ast.Node} {id : U32} {t' : Kernel.term.Terms}
    (hen : SliceEngineWF W en)
    (hnd : Kernel.term.Terms.node en.t nd = Result.ok (id, t'))
    (hndWF : TermsNodeWF en.t nd) :
    TermsPrefixStable en.t t' ∧ SliceEngineWF (W.withArenas t') { en with t := t' } := by
  have hWself := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
  obtain ⟨ht, hnWF, hmWF, hlen, hlWF, hnlWF, hMWF⟩ := hH.termsNode W en.t nd id t'
    hen.1.nodesArenaWF hen.1.metaArenaWF hen.1.nodesMetaLenEq hen.1.srcLevelsWF hen.1.nodesLevelsWF
    (hWself.symm ▸ hen.1.metaWF) hndWF hnd
  exact ⟨ht, hen.withTerms ht hnWF hmWF hlen hlWF hnlWF hMWF⟩

/-! ### 5. `QuoteSpec`, `QuoteBodySpec`, `ReadBackSpec` -/

private theorem range_next_empty (n : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := n, «end» := n } = Result.ok (none, { start := n, «end» := n }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  simp

private def QuotePost (W : EvalWorld) (en en' : Kernel.nbe.Engine)
    (r : core.result.Result U32 Kernel.nbe.Failure) : Prop :=
  let W' := W.withArenas en'.t
  TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
  SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
  (∀ f, r = .Err f → FailureWF W' en'.env en'.s f)

private theorem FailureWF.binder_failure {W : EvalWorld} {en : Kernel.nbe.Engine} {f f' dom : _}
    (hf : FailureWF W en.env en.s f) (hdom : dom.val < en.s.vals.val.length)
    (hrun : Kernel.nbe.diagnostic.Engine.binder_failure en f dom = Result.ok f') :
    FailureWF W en.env en.s f' := by
  unfold Kernel.nbe.diagnostic.Engine.binder_failure at hrun
  cases f with
  | Error e => mstep_ok hrun; trivial
  | Diagnostic d =>
    mstep_skip hrun; mstep hrun => v', hv'; mstep_ok hrun
    refine ⟨hf.1, fun entry hent => ?_⟩
    rw [vec_push_val hv'] at hent
    rcases List.mem_append.mp hent with h1 | h2
    · exact hf.2 entry h1
    · rw [List.mem_singleton.mp h2]; exact hdom

private theorem FailureWF.source_binder {W env s f f' b}
    (hf : FailureWF W env s f) (hrun : Kernel.nbe.diagnostic.source_binder f b = Result.ok f') :
    FailureWF W env s f' := by
  unfold Kernel.nbe.diagnostic.source_binder at hrun
  cases f with
  | Error e => mstep_ok hrun; trivial
  | Diagnostic d =>
    msplit_if hrun as hlen
    · mstep hrun => iSub, _; mstep hrun => ⟨⟨ds, v, o⟩, back⟩, hidx; mstep_ok hrun
      unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut at hidx
      mstep hidx => ⟨el, back'⟩, hidx'; mstep_ok hidx
      unfold Slice.index_mut_usize at hidx'
      mstep hidx' => x, hx; mstep_ok hidx'
      have hxMem : (ds, v, o) ∈ d.binders.val := by
        unfold Slice.index_usize at hx
        split at hx
        · exact (Probe.Tactics.fail_not_ok hx).elim
        · rename_i x hxEq; have heq := Result.ok_injective hx
          exact heq ▸ List.mem_of_getElem? hxEq
      have hvLt : v.val < s.vals.val.length := hf.2 (ds, v, o) hxMem
      refine ⟨hf.1, fun entry hent => ?_⟩
      dsimp only [alloc.vec.Vec.val] at hent
      rw [Slice.set_val_eq] at hent
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
      by_cases hjeq : j = iSub.val
      · subst hjeq; simp only [List.getElem_set_self]; exact hvLt
      · rw [List.getElem_set_ne (Ne.symm hjeq)]
        exact hf.2 _ (List.getElem_mem (by simpa [alloc.vec.Vec.val] using hj))
    · mstep_ok hrun; exact hf

private theorem QuotePost.refl {W : EvalWorld} {en : Kernel.nbe.Engine}
    {r : core.result.Result U32 Kernel.nbe.Failure}
    (hen : SliceEngineWF W en) (herr : ∀ f, r = .Err f → FailureWF W en.env en.s f) :
    QuotePost W en en r := by
  have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
  exact ⟨TermsPrefixStable.refl _, rfl, rfl, hW.symm ▸ hen, StoreExtends.refl _, fun f hf => hW.symm ▸ herr f hf⟩

private theorem quote_and_body_mutual (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    (∀ W en v r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      Kernel.nbe.Engine.quote en v = Result.ok (r, en') → QuotePost W en en' r) ∧
    (∀ W en v x r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      x.val < en.s.vals.val.length →
      ((∃ d e b, slotVal en.s v = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s v = some (.LamType d e b))) →
      (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
      Kernel.nbe.Engine.quote_body en v x = Result.ok (r, en') → QuotePost W en en' r) := by
  let P1 : (Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en v r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      f en v = Result.ok (r, en') → QuotePost W en en' r
  let P2 : (Kernel.nbe.Engine.quote.closure → Kernel.nbe.Engine →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en v r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      f v en = Result.ok (r, en') → QuotePost W en en' r
  let P3 : (Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en v x r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      x.val < en.s.vals.val.length →
      ((∃ d e b, slotVal en.s v = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s v = some (.LamType d e b))) →
      (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
      f en v x = Result.ok (r, en') → QuotePost W en en' r
  let P4 : (core.ops.range.Range Usize → Kernel.nbe.Engine → U32 → U32 →
      Result (_root_.Sum (Kernel.nbe.Engine × U32) ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine))) → Prop :=
    fun f => ∀ (iter : core.ops.range.Range Usize) en e1 start res,
      iter.start = iter.«end» → f iter en e1 start = Result.ok res → res = Sum.inl (en, e1)
  have hComb := fun s1 s2 s3 s4 => And.intro
    (Kernel.nbe.Engine.quote.fixpoint_induct P1 P2 P3 P4 (by admissible_spec) (by admissible_spec) (by admissible_spec) (by admissible_spec) s1 s2 s3 s4)
    (Kernel.nbe.Engine.quote_body.fixpoint_induct P1 P2 P3 P4 (by admissible_spec) (by admissible_spec) (by admissible_spec) (by admissible_spec) s1 s2 s3 s4)
  refine hComb ?_ ?_ ?_ ?_
  · -- Step 1: `quote` (unfold `guarded`)
    intro _ ih2 W en v r en' hen hv hrun
    unfold Kernel.nbe.Engine.guarded at hrun; mstep hrun => i, _
    msplit_if hrun as hgt
    · mstep_skip 2 hrun; mstep hrun => f1, hf1; mstep_ok hrun
      have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
      exact ⟨TermsPrefixStable.refl _, rfl, rfl, hW.symm ▸ hen.withDepth, StoreExtends.refl _,
        fun f hf => by cases core.result.Result.Err.inj hf; exact hW.symm ▸ failure_of_err_wf hf1⟩
    · mstep hrun => ⟨r1, en1⟩, hcall; mstep_skip hrun; mstep_ok hrun
      obtain ⟨ht, henv, hd, hen1, hse, herr⟩ := ih2 W { en with depth := i } v r1 en1 hen.withDepth hv hcall
      exact ⟨ht, henv, hd, hen1.withDepth, hse, herr⟩
  · -- Step 2: `quote...call_once`
    intro _ _ _ ihQ ihQB ihL1 W en c r en' hen hc hrun
    mview_val hrun => vl, hclt, hslot
    have hslice := hen.2.1.1 c.val hclt
    have hvlEq : (en.s.vals.val[c.val]'hclt).val = vl := by
      simp only [slotVal, List.getElem?_eq_getElem hclt, Option.map_some, Option.some.injEq] at hslot; exact hslot
    rw [hvlEq] at hslice
    cases vl with
    | Neutral hd sp =>
      mstep hrun => sRes, hsRes
      have hstep : match sRes with
          | Sum.inl (en1, _, sp1, _) =>
            TermsPrefixStable en.t en1.t ∧ en1.env = en.env ∧ en1.d = en.d ∧
            SliceEngineWF (W.withArenas en1.t) en1 ∧ StoreExtends en.s en1.s ∧ sp1 = 0#u32
          | Sum.inr (rE, enE) => enE = en ∧ ∀ f, rE = .Err f → FailureWF W en.env en.s f := by
        cases hd with
        | Var lvl ty =>
          msplit_if hsRes as hge
          · mstep hsRes => f, hf; mstep_ok hsRes
            exact ⟨rfl, fun _ h => by cases core.result.Result.Err.inj h; exact failure_of_str_wf hf⟩
          · mstep_skip 2 hsRes; mstep hsRes => ⟨e, t'⟩, hnode; mstep_ok hsRes
            obtain ⟨ht, hen1⟩ := engine_termsNode_step hH hen hnode trivial
            exact ⟨ht, rfl, rfl, hen1, StoreExtends.refl _, hslice⟩
        | Local _ | Proj _ _ _ => exact hslice.elim
        | Const cname lsIdx cls =>
          cases cls with
          | Opaque =>
            obtain ⟨hsp0, rfl, _⟩ := hslice
            mstep hsRes => sl, hsl; mstep hsRes => levels, hlev; mstep hsRes => ⟨en1, levels1⟩, hl0
            mstep hsRes => ⟨e1, t'⟩, hconst; mstep_ok hsRes
            have hslVal : sl.val = [] := by
              unfold Kernel.nbe.View.levels at hsl; simp only [lift, bind_ok] at hsl
              obtain ⟨h0, hlist0⟩ := hen.1.store.listsNonEmpty
              have heq : sl = en.s.lists.val[0]'h0 := by simpa [U32.cast_Usize_val_eq] using (vec_index_val hsl).2
              rw [heq]; exact hlist0
            have hlevVal : levels.val = [] := by
              unfold alloc.slice.Slice.to_vec at hlev; mstep hlev => s', hs'; mstep_ok hlev
              unfold Slice.clone at hs'; mstep hs' => s'', _; mstep_ok hs'
              change (Slice.from s''.val _).val = []; rw [Slice.from_val]
              exact List.eq_nil_of_length_eq_zero (s''.property.trans (congrArg List.length hslVal))
            have hlen0 : alloc.vec.Vec.len levels = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hlevVal])
            rw [hlen0, Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0.eq_def,
              range_next_empty, bind_ok] at hl0; mstep_ok hl0
            have hWself := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
            obtain ⟨ht, hnWF, hmWF, hlen, hlWF, hnlWF, hMWF⟩ := termsConst_spec hH
              hen.1.nodesArenaWF hen.1.metaArenaWF hen.1.nodesMetaLenEq hen.1.srcLevelsWF hen.1.nodesLevelsWF
              (hWself.symm ▸ hen.1.metaWF) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hlevVal) hconst
            exact ⟨ht, rfl, rfl, hen.withTerms ht hnWF hmWF hlen hlWF hnlWF hMWF, StoreExtends.refl _, hsp0⟩
          | _ => exact hslice.elim
      cases sRes with
      | inr p => rcases p with ⟨rE, enE⟩; mstep_ok hrun; obtain ⟨rfl, herr⟩ := hstep; exact QuotePost.refl hen herr
      | inl tup =>
        rcases tup with ⟨en1, hd1, sp1, e1⟩
        obtain ⟨ht1, henv1, hd1Eq, hen1, hse1, rfl⟩ := hstep
        mstep hrun => spRec, hspRec; mstep hrun => s2Res, hs2Res
        have hcast0 : UScalar.cast .Usize spRec.len = 0#usize := by
          obtain ⟨h0, hsp0Len⟩ := hen1.1.store.spinesNonEmpty
          have heq : spRec = en1.s.spines.val[0]'h0 := by simpa [U32.cast_Usize_val_eq] using (vec_index_val hspRec).2
          exact UScalar.eq_of_val_eq (by rw [heq]; simp [hsp0Len.2])
        have hs2Eq := ihL1 _ en1 e1 spRec.start s2Res hcast0.symm hs2Res; subst hs2Eq
        mstep_ok hrun; exact ⟨ht1, henv1, hd1Eq, hen1, hse1, fun _ h => by cases h⟩
    | «Sort» l =>
      have hlLt : l.val < arenaLen en.s.u.levels := by
        have ha := hen.1.store.acyclic.1 c.val hclt; rw [hvlEq] at ha; exact ha
      mstep hrun => ⟨l1, en1⟩, hexp; mstep hrun => ⟨id, t'⟩, hnode; mstep_ok hrun
      obtain ⟨ht1, henv1, hd1, hen1, hse1, hu1⟩ := hH.exportLevel W en l l1 en1 hen hlLt hexp
      obtain ⟨ht2, hen2⟩ := engine_termsNode_step hH hen1 hnode hu1
      exact ⟨ht1.trans ht2, henv1, hd1, hen2, hse1, fun _ h => by cases h⟩
    | Nat _ | Str _ | Lam _ _ _ => exact hslice.elim
    | Unused =>
      mstep hrun => f, hf; mstep_ok hrun
      exact QuotePost.refl hen (fun _ h => by cases core.result.Result.Err.inj h; exact failure_of_str_wf hf)
    | Pi dom env body | LamType dom env body =>
      have hPiOrLT : (∃ d e b, slotVal en.s c = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s c = some (.LamType d e b)) := by
        first | exact Or.inl ⟨dom, env, body, hslot⟩ | exact Or.inr ⟨dom, env, body, hslot⟩
      mstep hrun => ⟨rDom, en1⟩, hdom
      obtain ⟨⟨hen1, hext1⟩, hdomPost⟩ := (hC W).lamDomainSpec en c hen hclt hPiOrLT rDom en1 hdom
      cases rDom with
      | Err f =>
        mstep_ok hrun
        have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
        exact ⟨hext1.tEq ▸ TermsPrefixStable.refl _, hext1.envEq, hext1.dEq, (hext1.tEq ▸ hW).symm ▸ hen1,
          hext1.storeExt, fun _ h => by cases core.result.Result.Err.inj h; exact (hext1.tEq ▸ hW).symm ▸ hdomPost⟩
      | Ok domV =>
        mstep hrun => ⟨rQ, en2⟩, hq1
        obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ := ihQ W en1 domV rQ en2 hen1 hdomPost.1 hq1
        cases rQ with
        | Err f =>
          mstep_ok hrun
          exact ⟨hext1.tEq ▸ ht2, henv2.trans hext1.envEq, hd2.trans hext1.dEq, hen2,
            hext1.storeExt.trans hse2, fun _ h => by cases core.result.Result.Err.inj h; exact herr2 f rfl⟩
        | Ok val1 =>
          mstep hrun => ⟨x, en3⟩, hfr
          obtain ⟨hP3, hxLt, hxSlot, _⟩ := hH.fresh (W.withArenas en2.t) en2 en2.d domV x en3 hen2 (lt_of_lt_of_le hdomPost.1 hse2.valsLen) hfr
          mstep hrun => iD, hiD; mstep hrun => ⟨resB, en4⟩, hqb; mstep hrun => i1, hi1
          have hse13 : StoreExtends en.s en3.s := hext1.storeExt.trans (hse2.trans hP3.2.storeExt)
          have hPiOrLT3 : (∃ d e b, slotVal en3.s c = some (.Pi d e b)) ∨ (∃ d e b, slotVal en3.s c = some (.LamType d e b)) := by
            rcases hPiOrLT with ⟨d, e, b, hs⟩ | ⟨d, e, b, hs⟩
            · exact Or.inl ⟨d, e, b, slotVal_mono hse13 hs⟩
            · exact Or.inr ⟨d, e, b, slotVal_mono hse13 hs⟩
          obtain ⟨ht4, henv4, hd4, hen4, hse4, herr4⟩ := ihQB (W.withArenas en2.t) { en3 with d := iD } c x resB en4
            hP3.1.withD (lt_of_lt_of_le hclt hse13.valsLen) hxLt hPiOrLT3 ⟨en2.d, domV, hxSlot⟩ hqb
          have hi1Eq : i1 = en3.d := UScalar.eq_of_val_eq (by
            have h1 := u32_add_one_val hiD
            rw [hd4] at hi1
            have h2 := UScalar.sub_equiv iD 1#u32
            rw [hi1] at h2; simp only [Result.match.ok] at h2
            have h2v : iD.val = i1.val + 1 := h2.2.1; omega)
          have ht14 : TermsPrefixStable en.t en4.t := (hext1.tEq ▸ ht2).trans (hP3.2.tEq ▸ ht4)
          have henv14 : en4.env = en.env := henv4.trans (hP3.2.envEq.trans (henv2.trans hext1.envEq))
          have hd14 : i1 = en.d := hi1Eq.trans (hP3.2.dEq.trans (hd2.trans hext1.dEq))
          cases resB with
          | Err failure =>
            mstep hrun => f, hf; mstep_ok hrun
            refine ⟨ht14, henv14, hd14, hen4.withD, hse13.trans hse4, fun _ h => ?_⟩
            cases core.result.Result.Err.inj h
            exact FailureWF.binder_failure (en := { en4 with d := i1 }) (herr4 failure rfl)
              (lt_of_lt_of_le hdomPost.1 (hse2.trans (hP3.2.storeExt.trans hse4)).valsLen) hf
          | Ok body =>
            mstep_skip hrun; mstep_anon hrun => bLam
            cases bLam <;>
            · simp only [Bool.false_eq_true, ↓reduceIte] at hrun
              mstep hrun => ⟨i2, t'⟩, hnd; mstep_ok hrun
              obtain ⟨ht5, hen5⟩ := engine_termsNode_step hH hen4 hnd trivial
              exact ⟨ht14.trans ht5, henv14, hd14, hen5.withD, hse13.trans hse4, fun _ h => by cases h⟩
  · -- Step 3: `quote_body`
    intro _ ihQ W en v x r en' hen hv hx hvS hxV hrun
    mview_val hrun => vl, _, hslot; mstep hrun => bLam, hbLam
    have hbf : bLam = false := by
      rcases hvS with ⟨d, e, b, hs⟩ | ⟨d, e, b, hs⟩ <;>
      · cases Option.some.inj (hslot.symm.trans hs); exact (Result.ok_injective hbLam).symm
    subst hbf; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    have hvS' : (∃ dom env body, slotVal en.s v = some (.Pi dom env body)) ∨
        ∃ dv env body, slotVal en.s v = some (.LamType dv env body) ∧
          (x = UNUSED_V → ¬ LooseIn W.nodes body 0) ∧
          (x ≠ UNUSED_V → ∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) := by
      rcases hvS with hpi | ⟨dv, env, body, hlt⟩
      · exact Or.inl hpi
      · refine Or.inr ⟨dv, env, body, hlt, fun hxU => ?_, fun _ => hxV⟩
        obtain ⟨_, _, hxSl⟩ := hxV; obtain ⟨h0, hv0⟩ := hen.1.store.valsNonEmpty
        have hUn : slotVal en.s UNUSED_V = some .Unused := by simp [slotVal, UNUSED_V, h0, hv0]
        rw [hxU, hUn] at hxSl; cases hxSl
    mstep hrun => ⟨rInst, en1⟩, hinst
    obtain ⟨⟨hen1, hext1⟩, hinstPost⟩ := (hC W).instantiateSpec en v x hen hv hx hvS' rInst en1 hinst
    cases rInst with
    | Err f =>
      mstep_ok hrun
      have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
      exact ⟨hext1.tEq ▸ TermsPrefixStable.refl _, hext1.envEq, hext1.dEq, (hext1.tEq ▸ hW).symm ▸ hen1,
        hext1.storeExt, fun _ h => by cases core.result.Result.Err.inj h; exact (hext1.tEq ▸ hW).symm ▸ hinstPost⟩
    | Ok val =>
      obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ := ihQ W en1 val r en' hen1 hinstPost.1 hrun
      exact ⟨hext1.tEq ▸ ht2, henv2.trans hext1.envEq, hd2.trans hext1.dEq, hen2, hext1.storeExt.trans hse2, herr2⟩
  · -- Step 4: `quote...call_once_loop1` (0 iterations)
    intro _ _ _ _ iter en e1 start res heq hrun
    cases iter with | mk st ed =>
      simp only at heq; subst heq; dsimp only at hrun
      rw [range_next_empty, bind_ok] at hrun; exact (Result.ok_injective hrun).symm

theorem quote_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) : QuoteSpec W :=
  fun en v hen hv r en' hrun => (quote_and_body_mutual hC hH).1 W en v r en' hen hv hrun

theorem quote_body_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) : QuoteBodySpec W :=
  fun en v x hen hv hx hvS hxV r en' hrun => (quote_and_body_mutual hC hH).2 W en v x r en' hen hv hx hvS hxV hrun

/-! ### 6. Derived `DiagnosticExceptionSpec` and `verdict_spec` (Closes Objection 3) -/

/-- `diagnostic_expr` specification derived from `exact_vars_spec`, `view_lookup_spec`, `QuoteSpec`,
`termsNode`, and `termsSubstMany` (using `SliceStore.2` for `en.subst = NONE_U32`). -/
private theorem diagnostic_expr_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ W en envId e r en', SliceEngineWF W en → envId.val < en.s.envs.val.length →
      Kernel.nbe.diagnostic.diagnostic_expr en envId e = Result.ok (r, en') → QuotePost W en en' r := by
  have hLoop : ∀ (envId e1 len : U32) (vars : alloc.vec.Vec U32)
      (s0 : Slice Kernel.expr_ast.Node) (s1 : Slice Kernel.scope_backend.Meta)
      (e2 : Kernel.env.Environment) (c0 : Kernel.synthetic.Context)
      (W : EvalWorld) (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (en : Kernel.nbe.Engine) (mentioned : Usize) (vals : alloc.vec.Vec U32) (res : _),
      SliceEngineWF W en → envId.val < en.s.envs.val.length →
      Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e1 len vars mentioned vals s0 s1 e2 c0 = Result.ok res →
      match res with
      | Sum.inl (_, en') => QuotePost W en en' (.Ok 0#u32)
      | Sum.inr (rE, en') => QuotePost W en en' rE := by
    intro envId e1 len vars s0 s1 e2 c0
    loop_induct Kernel.nbe.diagnostic.diagnostic_expr_loop0 [envId, e1, len, vars, s0, s1, e2, c0]
    intro rec ih W iter en mentioned vals res hen henvLt hrun
    mstep hrun => ⟨o, iter1⟩, _
    cases o with
    | none =>
      mstep hrun => envNd, hnd; mstep hrun => ⟨e3, e4⟩, hsub; mstep hrun => ⟨i2, t'⟩, hsm; mstep_ok hrun
      obtain ⟨hlt, heq⟩ := vec_index_val hnd
      have hsubst : envNd.subst = Kernel.nbe.NONE := by
        rw [heq]; exact (hen.2.1.2 _ hlt).trans (UScalar.eq_of_val_eq (by unfold NONE_U32 Kernel.nbe.NONE core.num.U32.MAX; rfl))
      simp only [hsubst, ↓reduceIte] at hsub; mstep_ok hsub
      have hWself := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
      obtain ⟨ht, hnWF, hmWF, hlen, hlWF, hnlWF, hMWF⟩ := hH.termsSubstMany W en.t e1 _ i2 t'
        hen.1.nodesArenaWF hen.1.metaArenaWF hen.1.nodesMetaLenEq hen.1.srcLevelsWF hen.1.nodesLevelsWF
        (hWself.symm ▸ hen.1.metaWF) hsm
      exact ⟨ht, rfl, rfl, hen.withTerms ht hnWF hmWF hlen hlWF hnlWF hMWF, StoreExtends.refl _, fun _ h => by cases h⟩
    | some i1 =>
      mstep hrun => s2, hs2; mstep hrun => s3, hs3
      let P3 : _root_.Sum (Kernel.nbe.Engine × Usize × core.iter.adapters.rev.Rev (core.ops.range.Range U32) × U32)
          ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine) → Prop := fun s => match s with
        | Sum.inl (en1, _, _, _) =>
          TermsPrefixStable en.t en1.t ∧ en1.env = en.env ∧ en1.d = en.d ∧
          SliceEngineWF (W.withArenas en1.t) en1 ∧ StoreExtends en.s en1.s
        | Sum.inr (rE, en1) => QuotePost W en en1 rE
      have hs3P : P3 s3 := by
        let P2 : _root_.Sum (core.iter.adapters.rev.Rev (core.ops.range.Range U32)) _ → Prop := fun s => match s with
          | Sum.inl _ => True
          | Sum.inr s4 => P3 s4
        have hs2P : P2 s2 := by
          msplit_if hs2 as hm
          · mstep_skip 2 hs2; msplit_if hs2 as heq
            · simp only [Kernel.nbe.Engine.view, bind_ok] at hs2
              mstep hs2 => rLk, hlk; mstep hs2 => sInner, hsInner
              have hlkP := view_lookup_spec hen.1.store.toStoreCore hlk
              cases rLk with
              | Err f =>
                mstep_ok hsInner; mstep_ok hs2
                exact QuotePost.refl hen fun _ h => by cases core.result.Result.Err.inj h; exact hlkP
              | Ok val =>
                mstep hsInner => ⟨rQ, en1⟩, hq
                obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := quote_spec hC hH W en val hen hlkP rQ en1 hq
                cases rQ with
                | Ok _ => mstep_ok hsInner; mstep_ok hs2; exact ⟨ht1, henv1, hd1, hen1, hse1⟩
                | Err _ => mstep_ok hsInner; mstep_ok hs2; exact ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩
            · mstep_ok hs2; trivial
          · mstep_ok hs2; trivial
        cases s2 with
        | inl _ =>
          mstep hs3 => ⟨_, t'⟩, hnd; mstep_ok hs3
          have h0 : ∃ u, arenaCell en.t.u.levels (0#u32).val = some u :=
            ⟨.Zero, (hen.1.srcLevelsAgree 0).trans hen.1.store.srcZeroLevel⟩
          obtain ⟨ht, hen1⟩ := engine_termsNode_step hH hen hnd h0
          exact ⟨ht, rfl, rfl, hen1, StoreExtends.refl _⟩
        | inr s4 => mstep_ok hs3; exact hs2P
      cases s3 with
      | inr p => rcases p with ⟨rE, en1⟩; mstep_ok hrun; exact hs3P
      | inl tup =>
        rcases tup with ⟨en1, m1, it2, tm1⟩
        obtain ⟨ht1, henv1, hd1, hen1, hse1⟩ := hs3P
        mstep hrun => vals1, _
        have hrec := ih (W.withArenas en1.t) it2 en1 m1 vals1 res
          hen1 (lt_of_lt_of_le henvLt hse1.envsLen) hrun
        cases res with
        | inl p =>
          rcases p with ⟨_, en'⟩; obtain ⟨ht2, henv2, hd2, hen2, hse2, _⟩ := hrec
          exact ⟨ht1.trans ht2, henv2.trans henv1, hd2.trans hd1, hen2, hse1.trans hse2, fun _ h => by cases h⟩
        | inr p =>
          rcases p with ⟨rE, en'⟩; obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ := hrec
          exact ⟨ht1.trans ht2, henv2.trans henv1, hd2.trans hd1, hen2, hse1.trans hse2, herr2⟩
  intro W en envId e r en' hen henvLt hrun
  unfold Kernel.nbe.diagnostic.diagnostic_expr at hrun
  mstep_skip hrun; mstep hrun => en1, hex; have hP1 := exact_vars_spec hen hex
  mstep_skip 3 hrun; mstep_anon hrun => bLoose
  cases bLoose with
  | true =>
    simp only [↓reduceIte] at hrun; mstep hrun => f, hf; mstep_ok hrun
    have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
    exact ⟨hP1.2.tEq ▸ TermsPrefixStable.refl _, hP1.2.envEq, hP1.2.dEq, (hP1.2.tEq ▸ hW).symm ▸ hP1.1,
      hP1.2.storeExt, fun _ h => by cases core.result.Result.Err.inj h; exact failure_of_str_wf hf⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    mstep_skip hrun; mstep hrun => s1, hs1
    have hL := hLoop envId e _ _ _ _ _ _ W _ en1 _ _ s1 hP1.1 (lt_of_lt_of_le henvLt hP1.2.storeExt.envsLen) hs1
    cases s1 with
    | inl p =>
      rcases p with ⟨_, en2⟩; mstep_ok hrun
      obtain ⟨ht2, henv2, hd2, hen2, hse2, _⟩ := hL
      exact ⟨hP1.2.tEq ▸ ht2, henv2.trans hP1.2.envEq, hd2.trans hP1.2.dEq, hen2,
        hP1.2.storeExt.trans hse2, fun _ h => by cases h⟩
    | inr p =>
      rcases p with ⟨rE, en2⟩; mstep_ok hrun
      obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ := hL
      exact ⟨hP1.2.tEq ▸ ht2, henv2.trans hP1.2.envEq, hd2.trans hP1.2.dEq, hen2,
        hP1.2.storeExt.trans hse2, herr2⟩

private theorem diagnostic_term_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ W en expr r en', SliceEngineWF W en → DiagnosticExprWF en.s expr →
      Kernel.nbe.diagnostic.diagnostic_term en expr = Result.ok (r, en') → QuotePost W en en' r := by
  intro W en expr r en' hen hexpr hrun
  unfold Kernel.nbe.diagnostic.diagnostic_term at hrun
  cases expr with
  | Value v => exact quote_spec hC hH W en v hen hexpr r en' hrun
  | Source envId e => exact diagnostic_expr_spec hC hH W en envId e r en' hen hexpr hrun
  | Application f a =>
    mstep hrun => ⟨r1, en1⟩, hq1
    obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := quote_spec hC hH W en f hen hexpr.1 r1 en1 hq1
    cases r1 with
    | Err _ => mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩
    | Ok val1 =>
      mstep hrun => ⟨r2, en2⟩, hq2
      obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ :=
        quote_spec hC hH (W.withArenas en1.t) en1 a hen1 (lt_of_lt_of_le hexpr.2 hse1.valsLen) r2 en2 hq2
      cases r2 with
      | Err _ => mstep_ok hrun; exact ⟨ht1.trans ht2, henv2.trans henv1, hd2.trans hd1, hen2, hse1.trans hse2, herr2⟩
      | Ok val2 =>
        unfold Kernel.term.Terms.app at hrun; mstep hrun => ⟨_, t'⟩, hnd; mstep_ok hrun
        obtain ⟨ht3, hen3⟩ := engine_termsNode_step hH hen2 hnd trivial
        exact ⟨(ht1.trans ht2).trans ht3, henv2.trans henv1, hd2.trans hd1, hen3, hse1.trans hse2, fun _ h => by cases h⟩
  | Projection v _ _ =>
    mstep hrun => ⟨r1, en1⟩, hq1
    obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := quote_spec hC hH W en v hen hexpr r1 en1 hq1
    cases r1 with
    | Err _ => mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩
    | Ok val1 =>
      mstep hrun => ⟨_, t'⟩, hnd; mstep_ok hrun
      obtain ⟨ht2, hen2⟩ := engine_termsNode_step hH hen1 hnd trivial
      exact ⟨ht1.trans ht2, henv1, hd1, hen2, hse1, fun _ h => by cases h⟩

private theorem build_diagnostic_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ W en kind r en', SliceEngineWF W en → DiagnosticKindWF W en.env en.s kind →
      Kernel.nbe.diagnostic.build_diagnostic en kind = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
      SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      (∀ f, r = .Err f → FailureWF W' en'.env en'.s f) := by
  have hTyMono : ∀ {W : EvalWorld} {en en' : Kernel.nbe.Engine} {t : Kernel.nbe.Ty},
      SliceEngineWF W en → TermsPrefixStable en.t en'.t → en'.env = en.env → StoreExtends en.s en'.s →
      TyWF W en.env en.s t → TyWF (W.withArenas en'.t) en'.env en'.s t := fun {_ _ _ t} hen ht henv hse htWF => by
    have hW := WorldCompat.ofEngineTerms hen ht
    cases t with
    | Value v => exact lt_of_lt_of_le htWF hse.valsLen
    | Term envId e =>
      refine ⟨lt_of_lt_of_le htWF.1 hse.envsLen, henv.symm ▸ htWF.2.1.monoWorld hW,
        fun hf => htWF.2.2.1 (htWF.2.1.hasFree_reflect hW hf),
        fun c hc hg => htWF.2.2.2 c (htWF.2.1.constIn_reflect hW hc) (henv ▸ hg)⟩
  intro W en kind r en' hen hkind hrun
  unfold Kernel.nbe.diagnostic.build_diagnostic at hrun; mstep_skip hrun
  cases kind with
  | Mismatch m =>
    obtain ⟨hdom, hat, hfn, henvM⟩ := hkind
    mstep hrun => ⟨r0, en1⟩, h0; obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := quote_spec hC hH W en m.dom hen hdom r0 en1 h0
    cases r0 with | Err _ => mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, fun _ h => herr1 _ (by cases core.result.Result.Err.inj h; rfl)⟩ | Ok _ =>
    mstep hrun => ⟨r1, en2⟩, h1
    obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ := quote_spec hC hH _ en1 m.at hen1 (lt_of_lt_of_le hat hse1.valsLen) r1 en2 h1
    cases r1 with | Err _ => mstep_ok hrun; exact ⟨ht1.trans ht2, henv2.trans henv1, hd2.trans hd1, hen2, hse1.trans hse2, fun _ h => herr2 _ (by cases core.result.Result.Err.inj h; rfl)⟩ | Ok _ =>
    mstep hrun => ⟨r2, en3⟩, h2
    have hfn2 := hTyMono hen (ht1.trans ht2) (henv2.trans henv1) (hse1.trans hse2) hfn
    obtain ⟨⟨hen3, hext3⟩, htyP⟩ := (hC (W.withArenas en2.t)).tyValueSpec en2 m.fn_type hen2 hfn2 r2 en3 h2
    have ht13 : TermsPrefixStable en.t en3.t := hext3.tEq ▸ ht1.trans ht2
    have henv13 : en3.env = en.env := hext3.envEq.trans (henv2.trans henv1)
    have hd13 : en3.d = en.d := hext3.dEq.trans (hd2.trans hd1)
    have hse13 : StoreExtends en.s en3.s := (hse1.trans hse2).trans hext3.storeExt
    cases r2 with
    | Err f => mstep_ok hrun; exact ⟨ht13, henv13, hd13, hext3.tEq ▸ hen3, hse13, fun _ h => by cases core.result.Result.Err.inj h; exact hext3.tEq ▸ htyP⟩
    | Ok val2 =>
      mstep hrun => ⟨r3, en4⟩, h3
      obtain ⟨ht4, henv4, hd4, hen4, hse4, herr4⟩ := quote_spec hC hH _ en3 val2 (hext3.tEq ▸ hen3) htyP.1 r3 en4 h3
      cases r3 with
      | Err _ => mstep_ok hrun; exact ⟨ht13.trans ht4, henv4.trans henv13, hd4.trans hd13, hen4, hse13.trans hse4, fun _ h => herr4 _ (by cases core.result.Result.Err.inj h; rfl)⟩
      | Ok _ =>
        mstep_skip hrun; mstep hrun => ⟨r4, en5⟩, h4
        obtain ⟨ht5, henv5, hd5, hen5, hse5, herr5⟩ := diagnostic_expr_spec hC hH _ en4 m.env _ r4 en5 hen4
          (lt_of_lt_of_le henvM (hse13.trans hse4).envsLen) h4
        cases r4 with
        | Err _ => mstep_ok hrun; exact ⟨(ht13.trans ht4).trans ht5, (henv5.trans henv4).trans henv13,
            (hd5.trans hd4).trans hd13, hen5, (hse13.trans hse4).trans hse5, fun _ h => herr5 _ (by cases core.result.Result.Err.inj h; rfl)⟩
        | Ok _ =>
          mstep_skip hrun; mstep_ok hrun
          exact ⟨(ht13.trans ht4).trans ht5, (henv5.trans henv4).trans henv13,
            (hd5.trans hd4).trans hd13, hen5, (hse13.trans hse4).trans hse5, fun _ h => by cases h⟩
  | FunExpected expr _ | TypeExpected expr | InvalidProj expr _ =>
    mstep hrun => ⟨r0, en1⟩, h0; obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := diagnostic_term_spec hC hH W en expr r0 en1 hen hkind h0
    cases r0 with
    | Err _ => mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, fun _ h => herr1 _ (by cases core.result.Result.Err.inj h; rfl)⟩
    | Ok _ => mstep_skip hrun; mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, fun _ h => by cases h⟩
  | ExprTypeMismatch e1 e2 | LetTypeMismatch _ e1 e2 =>
    mstep hrun => ⟨r0, en1⟩, h0; obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := quote_spec hC hH W en e1 hen hkind.1 r0 en1 h0
    cases r0 with | Err _ => mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, fun _ h => herr1 _ (by cases core.result.Result.Err.inj h; rfl)⟩ | Ok _ =>
    mstep hrun => ⟨r1, en2⟩, h1
    obtain ⟨ht2, henv2, hd2, hen2, hse2, herr2⟩ := quote_spec hC hH _ en1 e2 hen1 (lt_of_lt_of_le hkind.2 hse1.valsLen) r1 en2 h1
    cases r1 with
    | Err _ => mstep_ok hrun; exact ⟨ht1.trans ht2, henv2.trans henv1, hd2.trans hd1, hen2, hse1.trans hse2, fun _ h => herr2 _ (by cases core.result.Result.Err.inj h; rfl)⟩
    | Ok _ => mstep_skip hrun; mstep_ok hrun; exact ⟨ht1.trans ht2, henv2.trans henv1, hd2.trans hd1, hen2, hse1.trans hse2, fun _ h => by cases h⟩
  | AppTypeMismatch app fn_type arg_type =>
    obtain ⟨happ, hfn, harg⟩ := hkind
    mstep hrun => ⟨r0, en1⟩, h0; obtain ⟨ht1, henv1, hd1, hen1, hse1, herr1⟩ := diagnostic_term_spec hC hH W en app r0 en1 hen happ h0
    cases r0 with | Err _ => mstep_ok hrun; exact ⟨ht1, henv1, hd1, hen1, hse1, fun _ h => herr1 _ (by cases core.result.Result.Err.inj h; rfl)⟩ | Ok _ =>
    mstep hrun => ⟨r1, en2⟩, h1
    obtain ⟨⟨hen2, hext2⟩, htyP⟩ := (hC (W.withArenas en1.t)).tyValueSpec en1 fn_type hen1 (hTyMono hen ht1 henv1 hse1 hfn) r1 en2 h1
    have ht12 : TermsPrefixStable en.t en2.t := hext2.tEq ▸ ht1
    have henv12 : en2.env = en.env := hext2.envEq.trans henv1
    have hd12 : en2.d = en.d := hext2.dEq.trans hd1
    have hse12 : StoreExtends en.s en2.s := hse1.trans hext2.storeExt
    cases r1 with
    | Err f => mstep_ok hrun; exact ⟨ht12, henv12, hd12, hext2.tEq ▸ hen2, hse12, fun _ h => by cases core.result.Result.Err.inj h; exact hext2.tEq ▸ htyP⟩
    | Ok val1 =>
      mstep hrun => ⟨r2, en3⟩, h2
      obtain ⟨ht3, henv3, hd3, hen3, hse3, herr3⟩ := quote_spec hC hH _ en2 val1 (hext2.tEq ▸ hen2) htyP.1 r2 en3 h2
      cases r2 with | Err _ => mstep_ok hrun; exact ⟨ht12.trans ht3, henv3.trans henv12, hd3.trans hd12, hen3, hse12.trans hse3, fun _ h => herr3 _ (by cases core.result.Result.Err.inj h; rfl)⟩ | Ok _ =>
      mstep hrun => ⟨r3, en4⟩, h3
      obtain ⟨ht4, henv4, hd4, hen4, hse4, herr4⟩ := quote_spec hC hH _ en3 arg_type hen3 (lt_of_lt_of_le harg (hse12.trans hse3).valsLen) r3 en4 h3
      cases r3 with
      | Err _ => mstep_ok hrun; exact ⟨(ht12.trans ht3).trans ht4, (henv4.trans henv3).trans henv12, (hd4.trans hd3).trans hd12, hen4, (hse12.trans hse3).trans hse4, fun _ h => herr4 _ (by cases core.result.Result.Err.inj h; rfl)⟩
      | Ok _ => mstep_skip hrun; mstep_ok hrun; exact ⟨(ht12.trans ht3).trans ht4, (henv4.trans henv3).trans henv12, (hd4.trans hd3).trans hd12, hen4, (hse12.trans hse3).trans hse4, fun _ h => by cases h⟩

/-- Derived specification of `nbe.diagnostic.exception` under `FailureWF` (replaces the removed
false helper `OutsideHelpers.diagEx`). -/
def DiagnosticExceptionSpec (W : EvalWorld) : Prop :=
  ∀ en failure err en',
    SliceEngineWF W en →
    FailureWF W en.env en.s failure →
    Kernel.nbe.diagnostic.exception en failure = Result.ok (err, en') →
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
      SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s

theorem diagnostic_exception_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ W, DiagnosticExceptionSpec W := by
  have hInner : ∀ ds saved e c s s1 e1 c1 s2 s3 e2 c2 W iter en res en' res',
      SliceEngineWF W en →
      (∀ entry ∈ iter.val, entry.2.1.val < en.s.vals.val.length) →
      (∀ f, res = .Err f → FailureWF W en.env en.s f) →
      Kernel.nbe.diagnostic.exception_loop0_loop0 iter en ds saved res e c s s1 e1 c1 s2 s3 e2 c2 = Result.ok (en', res') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
      SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      (∀ f, res' = .Err f → FailureWF W' en'.env en'.s f) := by
    intro ds saved e c s s1 e1 c1 s2 s3 e2 c2
    loop_induct Kernel.nbe.diagnostic.exception_loop0_loop0 [ds, saved, e, c, s, s1, e1, c1, s2, s3, e2, c2]
    intro rec ih W iter en res en' res' hen hBinds hRes hrun
    mstep hrun => ⟨o, iter1⟩, hnext
    cases o with
    | none =>
      mstep_ok hrun
      have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
      exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen, StoreExtends.refl _, fun f hf => hW.symm ▸ hRes f hf⟩
    | some t =>
      rcases t with ⟨st, dom, binder⟩
      have hMem : (st, dom, binder) ∈ iter.val ∧ ∀ x ∈ iter1.val, x ∈ iter.val := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
        split at hnext
        · mstep_contra hnext
        · rename_i hd tl hlv; have heq := Result.ok_injective hnext
          rcases Prod.mk.inj heq with ⟨h1, h2⟩; cases Option.some.inj h1; rw [hlv, ← h2]
          exact ⟨List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ (by simpa [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val] using hx)⟩
      have hDomLt : dom.val < en.s.vals.val.length := hBinds _ hMem.1
      mstep hrun => en1, hrest
      unfold Kernel.nbe.diagnostic.Engine.restore_diagnostic_state at hrest; mstep_ok hrest
      have hen1 := hen.withDiagState (st := st)
      mstep hrun => ⟨e3, iter2, res1⟩, hstep
      have hStepP : TermsPrefixStable en.t e3.t ∧ e3.env = en.env ∧ SliceEngineWF (W.withArenas e3.t) e3 ∧
          StoreExtends en.s e3.s ∧ iter2 = iter1 ∧ (∀ fl, res1 = .Err fl → FailureWF (W.withArenas e3.t) e3.env e3.s fl) := by
        cases res with
        | Ok err1 =>
          mstep hstep => ⟨o1, _⟩, _; mstep hstep => ⟨en2, rMid⟩, hbr; mstep_ok hstep
          msplit_if hbr as hb
          · mstep hbr => ⟨rQ, en3⟩, hq
            obtain ⟨ht3, henv3, _, hen3, hse3, herr3⟩ := quote_spec hC hH W _ dom hen1 hDomLt rQ en3 hq
            cases rQ with
            | Err f => mstep_ok hbr; exact ⟨ht3, henv3, hen3, hse3, rfl, fun _ h => by cases core.result.Result.Err.inj h; exact herr3 f rfl⟩
            | Ok _ => mstep_skip 3 hbr; mstep_ok hbr; exact ⟨ht3, henv3, hen3, hse3, rfl, fun _ h => by cases h⟩
          · mstep_ok hbr
            have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
            exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen1, StoreExtends.refl _, rfl, fun _ h => by cases h⟩
        | Err fl =>
          mstep hstep => fl1, hbf
          have hfl1 : FailureWF W en.env en.s fl1 :=
            FailureWF.binder_failure (en := { en with eager := st.eager, d := st.d, depth := st.depth, probe := st.probe, aborted := st.aborted })
              (hRes fl rfl) hDomLt hbf
          have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
          cases binder with
          | none =>
            mstep_ok hstep
            exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen1, StoreExtends.refl _, rfl,
              fun _ h => by cases core.result.Result.Err.inj h; exact hW.symm ▸ hfl1⟩
          | some b1 =>
            mstep hstep => fl2, hsb; mstep_ok hstep
            exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen1, StoreExtends.refl _, rfl,
              fun _ h => by cases core.result.Result.Err.inj h; exact hW.symm ▸ FailureWF.source_binder hfl1 hsb⟩
      obtain ⟨ht3, henv3, hen3, hse3, rfl, hres1⟩ := hStepP
      obtain ⟨ht4, henv4, hen4, hse4, hres'⟩ := ih (W.withArenas e3.t) iter2 e3 res1 en' res'
        hen3 (fun x hx => lt_of_lt_of_le (hBinds x (hMem.2 x hx)) hse3.valsLen) hres1 hrun
      exact ⟨ht3.trans ht4, henv4.trans henv3, hen4, hse3.trans hse4, hres'⟩
  have hOuter : ∀ W en failure e1 c1 err en', SliceEngineWF W en → FailureWF W en.env en.s failure →
      Kernel.nbe.diagnostic.exception_loop0 en failure e1 c1 = Result.ok (err, en') →
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
      SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s := by
    loop_induct Kernel.nbe.diagnostic.exception_loop0
    intro rec ih W en failure e1 c1 err en' hen hfail hrun
    mstep hrun => s1, hs1
    cases failure with
    | Error err0 =>
      mstep_ok hs1; mstep_ok hrun
      have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
      exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen, StoreExtends.refl _⟩
    | Diagnostic pending =>
      mstep_skip hs1; mstep hs1 => enP, hrestP
      unfold Kernel.nbe.diagnostic.Engine.restore_diagnostic_state at hrestP; mstep_ok hrestP
      mstep hs1 => ⟨res0, en1⟩, hbd
      obtain ⟨ht1, henv1, _, hen1, hse1, herr1⟩ := build_diagnostic_spec hC hH W _ pending.kind res0 en1 hen.withDiagState hfail.1 hbd
      mstep hs1 => iter, hiter
      have hIterEq : iter.val = pending.binders.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at hiter; mstep_ok hiter; rfl
      mstep hs1 => ⟨en2, res1⟩, hin
      obtain ⟨ht2, henv2, hen2, hse2, herr2⟩ := hInner pending.state _ e1 c1 _ _ _ _ _ _ _ _ (W.withArenas en1.t) iter en1 res0 en2 res1
        hen1 (fun x hx => lt_of_lt_of_le (hfail.2 x (hIterEq ▸ hx)) hse1.valsLen) herr1 hin
      mstep hs1 => en2r, hrest2
      unfold Kernel.nbe.diagnostic.Engine.restore_diagnostic_state at hrest2; mstep_ok hrest2
      cases res1 with
      | Ok err1 =>
        mstep_ok hs1; mstep_ok hrun
        exact ⟨ht1.trans ht2, henv2.trans henv1, hen2.withDiagState, hse1.trans hse2⟩
      | Err next =>
        mstep_ok hs1
        obtain ⟨ht3, henv3, hen3, hse3⟩ := ih (W.withArenas en2.t) _ next e1 c1 err en' hen2.withDiagState (herr2 next rfl) hrun
        exact ⟨(ht1.trans ht2).trans ht3, henv3.trans (henv2.trans henv1), hen3, (hse1.trans hse2).trans hse3⟩
  intro W en failure err en' hen hfail hrun
  exact hOuter W en failure en.env en.context err en' hen hfail hrun

/-- Specification of `nbe.diagnostic.verdict`: identity on `Ok`, preserves invariants on `Err`
(derived from `diagnostic_exception_spec` under `FailureWF`). -/
theorem verdict_spec {W : EvalWorld} {T : Type}
    (hExc : DiagnosticExceptionSpec W)
    {en : Kernel.nbe.Engine} {res : core.result.Result T Kernel.nbe.Failure}
    {r : core.result.Result T (Kernel.error_ast.Error Kernel.error.Diagnostic)} {en' : Kernel.nbe.Engine}
    (hen : SliceEngineWF W en) (hfail : ∀ f, res = .Err f → FailureWF W en.env en.s f)
    (hrun : Kernel.nbe.diagnostic.verdict en res = Result.ok (r, en')) :
    TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
    SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s ∧
    (∀ v, res = .Ok v → r = .Ok v ∧ en' = en) ∧
    (∀ v, r = .Ok v → res = .Ok v ∧ en' = en) := by
  unfold Kernel.nbe.diagnostic.verdict at hrun
  cases res with
  | Ok value =>
    mstep_ok hrun
    have hW := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
    exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen, StoreExtends.refl _,
      fun _ h => ⟨by cases h; rfl, rfl⟩, fun _ h => ⟨by cases h; rfl, rfl⟩⟩
  | Err failure =>
    mstep hrun => ⟨err1, en1⟩, hex
    obtain ⟨ht, henv, hwf, hse⟩ := hExc en failure err1 en1 hen (hfail failure rfl) hex
    mstep_anon hrun => ⟨o, _⟩
    cases o with
    | none => mstep_skip hrun; mstep_ok hrun; exact ⟨ht, henv, hwf, hse, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some _ => mstep_skip 2 hrun; mstep_ok hrun; exact ⟨ht, henv, hwf, hse, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-! ### 7. The Six `verdict` Wrappers, `check_typed`, and `check_declaration` -/

theorem eval_term_spec {W : EvalWorld} (hCon : MutualContract W) (hExc : DiagnosticExceptionSpec W) :
    EvalTermSpec W := by
  intro en e hen he hnf hnfr r en' hrun
  unfold Kernel.nbe.Engine.eval_term at hrun; mstep hrun => ⟨r0, en1⟩, hev
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hCon.evalSpec en ROOT_ENV e hen hen.1.store.envsNonEmpty.1 he hnf hnfr r0 en1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hev)
  obtain ⟨ht, henv, hwf, hse, hOk, hOkR⟩ := verdict_spec hExc hen1 (fun f hf => by rw [hf] at hpost; exact hpost) hrun
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok v => obtain ⟨rfl, rfl⟩ := hOkR v rfl; exact ⟨hext1.tEq, hpost⟩

theorem infer_term_spec {W : EvalWorld} (hCon : MutualContract W) (hExc : DiagnosticExceptionSpec W) :
    InferTermSpec W := by
  intro en check e hen hi hnf hnfr hcl r en' hrun
  unfold Kernel.nbe.Engine.infer_term at hrun; mstep hrun => ⟨r0, en1⟩, hinf
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hCon.inferSpec en check ROOT_ENV e hen hen.1.store.envsNonEmpty.1 hi hnf hnfr
    (root_env_entries hen.1.store.toStoreCore e) r0 en1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinf)
  obtain ⟨ht, henv, hwf, hse, _, hOkR⟩ := verdict_spec hExc hen1 (fun f hf => by rw [hf] at hpost; exact hpost) hrun
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok vt => obtain ⟨rfl, rfl⟩ := hOkR vt rfl; exact ⟨hext1.tEq, hpost⟩

theorem types_agree_spec {W : EvalWorld} (hCon : MutualContract W) (hExc : DiagnosticExceptionSpec W) :
    TypesAgreeSpec W := by
  intro en x y hen hx hy r en' hrun
  unfold Kernel.nbe.Engine.types_agree at hrun; mstep hrun => ⟨r0, en1⟩, hconv
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hCon.convTypesSpec en x y hen hx hy r0 en1 hconv
  obtain ⟨ht, henv, hwf, hse, _, hOkR⟩ := verdict_spec hExc hen1 (fun f hf => by rw [hf] at hpost; exact hpost) hrun
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok b => obtain ⟨rfl, rfl⟩ := hOkR b rfl; exact ⟨hext1.tEq, hpost⟩

theorem read_back_spec {W : EvalWorld} (hQ : QuoteSpec W) (hExc : ∀ W', DiagnosticExceptionSpec W') :
    ReadBackSpec W := by
  intro en v hen hv r en' hrun
  unfold Kernel.nbe.Engine.read_back at hrun; mstep hrun => ⟨r0, en1⟩, hq
  obtain ⟨ht1, henv1, _, hen1, hse1, herr1⟩ := hQ en v hen hv r0 en1 hq
  obtain ⟨ht2, henv2, hen2, hse2, _, _⟩ := verdict_spec (hExc (W.withArenas en1.t)) hen1 herr1 hrun
  exact ⟨ht1.trans ht2, henv2.trans henv1, hen2, hse1.trans hse2⟩

theorem check_decl_type_spec {W : EvalWorld} (hTel : CheckTelescopeSpec W) (hExc : DiagnosticExceptionSpec W) :
    CheckDeclTypeSpec W := by
  intro en ty hen he hi hnf hnfr hcl r en' hrun
  unfold Kernel.nbe.Engine.check_decl_type at hrun; mstep hrun => ⟨r0, en1⟩, hct
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hTel en ty hen he hi hnf hnfr hcl r0 en1 hct
  obtain ⟨ht, henv, hwf, hse, _, hOkR⟩ := verdict_spec hExc hen1 (fun f hf => by rw [hf] at hpost; exact hpost) hrun
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok l => obtain ⟨rfl, rfl⟩ := hOkR l rfl; exact ⟨hext1.tEq, hpost⟩

theorem check_decl_value_spec {W : EvalWorld} (hVal : CheckValueSpec W) (hExc : DiagnosticExceptionSpec W) :
    CheckDeclValueSpec W := by
  intro en value ty hen hi he hnfV hnfT hnfrV hnfrT hclV hclT r en' hrun
  unfold Kernel.nbe.Engine.check_decl_value at hrun; mstep hrun => ⟨r0, en1⟩, hcv
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hVal en value ty hen hi he hnfV hnfT hnfrV hnfrT hclV hclT r0 en1 hcv
  obtain ⟨ht, henv, hwf, hse, _, hOkR⟩ := verdict_spec hExc hen1 (fun f hf => by rw [hf] at hpost; exact hpost) hrun
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok b => obtain ⟨rfl, rfl⟩ := hOkR b rfl; exact ⟨hext1.tEq, hpost⟩


private theorem check_typed_mismatch_ok {W : EvalWorld}
    (hInf : InferTermSpec W) (hRB : ∀ W', ReadBackSpec W')
    {en : Kernel.nbe.Engine} {d : Kernel.env.Decl} {value1 : U32} {thm : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)} {en' : Kernel.nbe.Engine}
    (hen : SliceEngineWF W en) (hValI : StepOneInferExpr W en.env value1)
    (hValNF : ¬ HasFree W.nodes value1) (hValNFR : NoFutureRefs W en.env value1)
    (hValCl : ∀ i, ¬ LooseIn W.nodes value1 i)
    (hrun : (do
      let (r3, en5) ← Kernel.nbe.Engine.infer_term en true value1
      match r3 with
      | .Ok val1 =>
        let (r4, en6) ← Kernel.nbe.Engine.read_back en5 val1
        match r4 with
        | .Ok val2 =>
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
          let (en7, declaration1) ←
            if thm then Result.ok (en6, Kernel.declaration.Declaration.Theorem { «name» := d.name, params := v, ty := d.ty } value1)
            else
              match d.kind with
              | .Definition _ hints =>
                do
                let (e, s2) ←
                  if d.partial then Result.ok (en6, Kernel.declaration.Safety.Partial)
                  else do
                    let s3 ← if d.unsafe_ then Result.ok Kernel.declaration.Safety.Unsafe else Result.ok Kernel.declaration.Safety.Safe
                    Result.ok (en6, s3)
                Result.ok (e, Kernel.declaration.Declaration.Definition { «name» := d.name, params := v, ty := d.ty } value1 hints s2)
              | _ => Result.ok (en6, Kernel.declaration.Declaration.Opaque { «name» := d.name, params := v, ty := d.ty } value1 d.unsafe_)
          let e ← Kernel.error.ErrorDiagnostic.structured (core.convert.IntoFrom Kernel.alloc.string.String.Insts.CoreConvertFromShared0Str)
            (Kernel.error.KernelException.DeclTypeMismatch declaration1 val2) (toStr "value does not have the declared type")
          Result.ok (core.result.Result.Err e, en7)
        | .Err e => Result.ok (core.result.Result.Err e, en6)
      | .Err e => Result.ok (core.result.Result.Err e, en5)) = Result.ok (r, en')) :
    TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
    SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s ∧ r ≠ .Ok () := by
  mstep hrun => ⟨r3, en5⟩, h3
  obtain ⟨ht5, henv5, hwf5, hse5, hpost5⟩ := hInf en true value1 hen hValI hValNF hValNFR hValCl r3 en5 h3
  cases r3 with
  | Err _ => mstep_ok hrun; exact ⟨ht5, henv5, hwf5, hse5, by intro h; cases h⟩
  | Ok val1 =>
    mstep hrun => ⟨r4, en6⟩, h4
    obtain ⟨ht6, henv6, hwf6, hse6⟩ := hRB (W.withArenas en5.t) en5 val1 hwf5 hpost5.2.1.1 r4 en6 h4
    cases r4 with
    | Err _ => mstep_ok hrun; exact ⟨ht5.trans ht6, henv6.trans henv5, hwf6, hse5.trans hse6, by intro h; cases h⟩
    | Ok val2 =>
      mstep_skip hrun; mstep hrun => ⟨en7, decl1⟩, hbr; mstep_skip hrun; mstep_ok hrun
      have heq7 : en7 = en6 := by
        split at hbr
        · exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
        · cases hdk : d.kind <;> simp only [hdk] at hbr
          case Definition _ hints =>
            mstep hbr => ⟨e, s2⟩, hs2
            have he7 : en7 = e := (Prod.mk.inj (Result.ok_injective hbr)).1.symm
            split at hs2
            · exact he7.trans (Prod.mk.inj (Result.ok_injective hs2)).1.symm
            · mstep_skip hs2; exact he7.trans (Prod.mk.inj (Result.ok_injective hs2)).1.symm
          all_goals exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
      subst heq7
      exact ⟨ht5.trans ht6, henv6.trans henv5, hwf6, hse5.trans hse6, by intro h; cases h⟩

theorem check_typed_spec {W : EvalWorld}
    (hTy : CheckDeclTypeSpec W) (hZero : IsLevelZeroSpec W) (hVal : CheckDeclValueSpec W)
    (hInf : ∀ W', InferTermSpec W') (hEv : ∀ W', EvalTermSpec W')
    (hAgree : ∀ W', TypesAgreeSpec W') (hRB : ∀ W', ReadBackSpec W') : CheckTypedSpec W := by
  intro en d value thm hen hTyE hTyI hTyNF hTyNFR hTyCl hValG r en' hrun
  unfold Kernel.check.check_typed at hrun
  mstep hrun => ⟨r0, en1⟩, h1; mstep hrun => r1, hmap
  obtain ⟨ht1, henv1, hwf1, hse1, hpost1⟩ := hTy en d.ty hen hTyE hTyI hTyNF hTyNFR hTyCl r0 en1 h1
  unfold core.result.Result.map_err at hmap
  cases r0 with
  | Err _ => mstep_skip hmap; mstep_ok hmap; mstep_ok hrun; exact ⟨ht1, henv1, hwf1, hse1, fun h => by cases h⟩
  | Ok lTy =>
    mstep_ok hmap
    obtain ⟨htEq1, hlBound, ty', uTy, huDen, htrTy⟩ := hpost1
    have hWself := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
    have hen1 : SliceEngineWF W en1 := (htEq1 ▸ hWself) ▸ hwf1
    mstep hrun => sv, hsv
    have hThm : match sv with
        | Sum.inl en2 => en2.t = en.t ∧ en2.env = en.env ∧ SliceEngineWF W en2 ∧ StoreExtends en.s en2.s ∧ (thm = true → uTy = .zero)
        | Sum.inr (rErr, en2) => en2.t = en.t ∧ en2.env = en.env ∧ SliceEngineWF W en2 ∧ StoreExtends en.s en2.s ∧ rErr ≠ .Ok () := by
      msplit_if hsv as hthm
      · mstep hsv => ⟨b, en2⟩, hz
        obtain ⟨⟨hen2, hext2⟩, hzeq⟩ := hZero en1 lTy hen1 hlBound b en2 hz
        cases b with
        | true =>
          mstep_ok hsv
          exact ⟨hext2.tEq.trans htEq1, hext2.envEq.trans henv1, hen2, hse1.trans hext2.storeExt,
            fun _ => hzeq rfl W.ps W.hnodup uTy (univDenotes_mono_fn hext2.storeExt.uLevelsExt huDen)⟩
        | false =>
          mstep_skip hsv; mstep_ok hsv
          exact ⟨hext2.tEq.trans htEq1, hext2.envEq.trans henv1, hen2, hse1.trans hext2.storeExt, by intro h; cases h⟩
      · mstep_ok hsv; exact ⟨htEq1, henv1, hen1, hse1, fun h => (hthm h).elim⟩
    cases sv with
    | inr pErr =>
      rcases pErr with ⟨rErr, en2⟩; mstep_ok hrun; obtain ⟨ht2, henv2, hen2, hse2, hne⟩ := hThm
      exact ⟨ht2 ▸ TermsPrefixStable.refl _, henv2, (ht2 ▸ hWself).symm ▸ hen2, hse2, fun h => (hne h).elim⟩
    | inl en2 =>
      obtain ⟨ht2, henv2, hen2, hse2, hthmZero⟩ := hThm
      cases value with
      | none =>
        mstep_ok hrun
        exact ⟨ht2 ▸ TermsPrefixStable.refl _, henv2, (ht2 ▸ hWself).symm ▸ hen2, hse2,
          fun _ => ⟨ty', uTy, htrTy, hthmZero, fun _ h => by cases h⟩⟩
      | some value1 =>
        obtain ⟨hValI, hValNF, hValNFR, hValCl⟩ := hValG value1 rfl
        mstep hrun => ⟨r2, en3⟩, h2; mstep hrun => s1v, hs1
        obtain ⟨ht3, henv3, hwf3, hse3, hpost3⟩ :=
          hVal en2 value1 d.ty hen2 (henv2.symm ▸ hValI) (henv2.symm ▸ hTyE) hValNF hTyNF
            (henv2.symm ▸ hValNFR) (henv2.symm ▸ hTyNFR) hValCl hTyCl r2 en3 h2
        have ht03 : TermsPrefixStable en.t en3.t := ht2 ▸ ht3
        have henv03 : en3.env = en.env := henv3.trans henv2
        have hse03 : StoreExtends en.s en3.s := hse2.trans hse3
        cases r2 with
        | Ok b =>
          obtain ⟨htEq3, hcvPost⟩ := hpost3
          cases b with
          | true =>
            simp only [↓reduceIte] at hs1; mstep_ok hs1; mstep_ok hrun
            refine ⟨ht03, henv03, hwf3, hse03, fun _ => ⟨ty', uTy, htrTy, hthmZero, fun val hv => ?_⟩⟩
            cases Option.some.inj hv; exact hcvPost rfl ty' uTy htrTy
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1; mstep_ok hs1
            obtain ⟨htM, henvM, hwfM, hseM, hneM⟩ :=
              check_typed_mismatch_ok (hInf W) hRB (((htEq3.trans ht2) ▸ hWself) ▸ hwf3)
                (henv03.symm ▸ hValI) hValNF (henv03.symm ▸ hValNFR) hValCl hrun
            exact ⟨ht03.trans htM, henvM.trans henv03, hwfM, hse03.trans hseM, fun h => (hneM h).elim⟩
        | Err e2 =>
          cases e2 with
          | Unsupported _ => mstep_ok hs1; mstep_ok hrun; exact ⟨ht03, henv03, hwf3, hse03, fun h => by cases h⟩
          | Invalid _ =>
            set W₃ := W.withArenas en3.t
            have hW03 : WorldCompat W W₃ := WorldCompat.ofEngineTerms hen ht03
            have hValI3 : StepOneInferExpr W₃ en3.env value1 := henv03.symm ▸ hValI.monoWorld hW03
            have hValNF3 : ¬ HasFree W₃.nodes value1 := fun hf => hValNF (hValI.hasFree_reflect hW03 hf)
            have hValNFR3 : NoFutureRefs W₃ en3.env value1 := fun n hc hd => hValNFR n (hValI.constIn_reflect hW03 hc) (henv03 ▸ hd)
            have hValCl3 : ∀ i, ¬ LooseIn W₃.nodes value1 i := fun i hl => hValCl i (hValI.looseIn_reflect hW03 hl)
            have hTyE3 : StepOneEvalExpr W₃ en3.env d.ty := henv03.symm ▸ hTyE.monoWorld hW03
            have hTyNF3 : ¬ HasFree W₃.nodes d.ty := fun hf => hTyNF (hTyE.hasFree_reflect hW03 hf)
            have hTyNFR3 : NoFutureRefs W₃ en3.env d.ty := fun n hc hd => hTyNFR n (hTyE.constIn_reflect hW03 hc) (henv03 ▸ hd)
            have hW3self := EvalWorld.withArenas_self hwf3.1.arenaNodesAgree hwf3.1.arenaMetaAgree hwf3.1.srcLevelsAgree
            mstep hs1 => ⟨r3, en4⟩, h3
            obtain ⟨ht4, henv4, hwf4, hse4, hpost4⟩ := hInf W₃ en3 true value1 hwf3 hValI3 hValNF3 hValNFR3 hValCl3 r3 en4 h3
            cases r3 with
            | Err _ => mstep_ok hs1; mstep_ok hrun; exact ⟨ht03.trans ht4, henv4.trans henv03, hwf4, hse03.trans hse4, fun h => by cases h⟩
            | Ok val1 =>
              obtain ⟨htEq4, _, hif4⟩ := hpost4; have hif4' := hif4 rfl
              have hen4 : SliceEngineWF W₃ en4 := (htEq4 ▸ hW3self) ▸ hwf4
              mstep hs1 => ⟨r4, en5⟩, h4
              obtain ⟨ht5, henv5, hwf5, hse5, hpost5⟩ :=
                hEv W₃ en4 d.ty hen4 (henv4.symm ▸ hTyE3) hTyNF3 (henv4.symm ▸ hTyNFR3) r4 en5 h4
              cases r4 with
              | Err _ =>
                mstep_ok hs1; mstep_ok hrun
                exact ⟨(ht03.trans ht4).trans ht5, (henv5.trans henv4).trans henv03, hwf5, (hse03.trans hse4).trans hse5, fun h => by cases h⟩
              | Ok val2 =>
                obtain ⟨htEq5, hev5⟩ := hpost5
                have hen5 : SliceEngineWF W₃ en5 := ((htEq5.trans htEq4) ▸ hW3self) ▸ hwf5
                have hif5 := hif4'.mono hse5
                mstep hs1 => ⟨r5, en6⟩, h5
                obtain ⟨ht6, henv6, hwf6, hse6, hpost6⟩ := hAgree W₃ en5 val1 val2 hen5 hif5.1 hev5.1 r5 en6 h5
                cases r5 with
                | Err _ =>
                  mstep_ok hs1; mstep_ok hrun
                  exact ⟨((ht03.trans ht4).trans ht5).trans ht6, ((henv6.trans henv5).trans henv4).trans henv03,
                    hwf6, ((hse03.trans hse4).trans hse5).trans hse6, fun h => by cases h⟩
                | Ok ok1 =>
                  mstep_ok hs1; obtain ⟨htEq6, hconv6⟩ := hpost6
                  have hen6 : SliceEngineWF W₃ en6 := (((htEq6.trans htEq5).trans htEq4) ▸ hW3self) ▸ hwf6
                  cases ok1 with
                  | true =>
                    mstep_ok hrun
                    refine ⟨((ht03.trans ht4).trans ht5).trans ht6, ((henv6.trans henv5).trans henv4).trans henv03,
                      hwf6, ((hse03.trans hse4).trans hse5).trans hse6, fun _ => ?_⟩
                    have hcvW3 := checkValuePost_of_infer_eval_conv hen6.1.store.toStoreCore
                      (hif5.mono hse6) (hev5.mono hse6) (hconv6 rfl)
                    have htrTy3 : TypedRead W₃.E W₃.K W₃.B W₃.nodes W₃.srcLevels W₃.ps W₃.hnodup .nil (fun _ => none) d.ty ty' (.sort uTy) :=
                      ⟨ExprDenotes.mono_arenas hen.1.arenaNodesAgree hen.1.srcLevelsAgree ht03 htrTy.1, htrTy.2.1,
                       fun r' hr' => htrTy.2.2 r' (ExprDenotes.reflect_arenas_of_infer hen.1.arenaNodesAgree hen.1.srcLevelsAgree
                         hen.1.srcLevelsWF hen.1.nodesLevelsWF ht03 hTyI _ _ _ hr')⟩
                    obtain ⟨v', htrV3⟩ := hcvW3 ty' uTy htrTy3
                    refine ⟨ty', uTy, htrTy, hthmZero, fun val hv => ?_⟩
                    cases Option.some.inj hv
                    exact ⟨v', ExprDenotes.reflect_arenas_of_infer hen.1.arenaNodesAgree hen.1.srcLevelsAgree
                        hen.1.srcLevelsWF hen.1.nodesLevelsWF ht03 hValI _ _ _ htrV3.1,
                      htrV3.2.1, fun r' hr' => htrV3.2.2 r' (ExprDenotes.mono_arenas hen.1.arenaNodesAgree hen.1.srcLevelsAgree ht03 hr')⟩
                  | false =>
                    have henv63 : en6.env = en3.env := (henv6.trans henv5).trans henv4
                    obtain ⟨htM, henvM, hwfM, hseM, hneM⟩ :=
                      check_typed_mismatch_ok (hInf W₃) hRB hen6 (henv63.symm ▸ hValI3) hValNF3 (henv63.symm ▸ hValNFR3) hValCl3 hrun
                    exact ⟨(((ht03.trans ht4).trans ht5).trans ht6).trans htM, (henvM.trans henv63).trans henv03,
                      hwfM, (((hse03.trans hse4).trans hse5).trans hse6).trans hseM, fun h => (hneM h).elim⟩

theorem check_decl_spec {W : EvalWorld}
    (hNew : EngineNewSpec W) (hLim : LimitRecursionSpec W) (hTyped : CheckTypedSpec W) :
    CheckDeclSpec W := by
  intro t env context store d value thm limits hStore hSlice hDecl hDecls hNodesWF hMetaArenaWF hNMLen
    hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF hParams hUnsafe hPartial
    hTyE hTyI hTyNF hTyNFR hTyCl hValG t' store' r hrun
  unfold Kernel.check.check_declaration at hrun
  mstep_skip 2 hrun; mstep hrun => frozen, hfrz
  unfold Kernel.term.Terms.frozen at hfrz
  mstep hfrz => bn, hbn; mstep hfrz => bm, hbm; mstep_ok hfrz
  unfold Kernel.verified_arena.Arena.shared_base at hbn hbm
  mstep_skip hbn; mstep_skip hbm
  have hbnEq : bn = t.scope.nodes.base := by simpa [alloc.sync.Arc.clone] using (Result.ok_injective hbn).symm
  have hbmEq : bm = t.scope.meta.base := by simpa [alloc.sync.Arc.clone] using (Result.ok_injective hbm).symm
  subst hbnEq hbmEq
  simp only [Kernel.term.Frozen.impl.nodes, Kernel.term.Frozen.impl.meta, alloc.sync.Arc.deref, bind_ok] at hrun
  mstep hrun => v, hcl; mstep hrun => en, hnew
  simp only [Kernel.limits.Limits.impl.max_rec_depth, bind_ok] at hrun
  mstep hrun => en1, hlr
  simp only [Kernel.limits.Budget.from, bind_ok] at hrun
  have hBaseNodes : ∀ b, some t.scope.nodes.base = some b → b.flat = none ∧ ∀ i, i < b.values.val.length → b.values.val[i]? = W.nodes i := by
    intro b hb; cases Option.some.inj hb
    exact ⟨hNodesWF.unpacked, fun i hi => by rw [← hNodes i, arenaCell_eq_append hNodesWF, List.getElem?_append_left hi]⟩
  have hBaseMeta : ∀ b, some t.scope.meta.base = some b → b.flat = none ∧ ∀ i, i < b.values.val.length → b.values.val[i]? = W.meta i := by
    intro b hb; cases Option.some.inj hb
    exact ⟨hMetaArenaWF.unpacked, fun i hi => by rw [← hMeta i, arenaCell_eq_append hMetaArenaWF, List.getElem?_append_left hi]⟩
  obtain ⟨hen, hse0, htEq0, henv0, _⟩ :=
    hNew t (some t.scope.nodes.base) (some t.scope.meta.base) env context store v d.unsafe_ d.partial
      hStore hSlice hDecl hDecls hNodesWF hMetaArenaWF hNMLen hBaseNodes hBaseMeta
      hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF ((cloneVec_u32_val d.params v hcl).trans hParams) hUnsafe hPartial en hnew
  obtain ⟨hen1, hse1, htEq1, henv1, _⟩ := hLim en limits.max_rec_depth en1 hen hlr
  set en1b : Kernel.nbe.Engine := { en1 with budget := { left := limits.heartbeats, cancel := limits.cancel, reached := none } }
  have hen1b : SliceEngineWF W en1b := ⟨{ hen1.1 with }, hen1.2.1, hen1.2.2⟩
  have henv1b : en1b.env = env := henv1.trans henv0
  mstep hrun => ⟨r0, en2⟩, hct; mstep hrun => r1, hfin
  simp only [Kernel.nbe.Engine.into_parts, bind_ok] at hrun
  obtain ⟨ht2, henv2, hwf2, hse2, hpost2⟩ :=
    hTyped en1b d value thm hen1b (henv1b.symm ▸ hTyE) (henv1b.symm ▸ hTyI) hTyNF (henv1b.symm ▸ hTyNFR) hTyCl
      (fun val hv => let ⟨a, b, c, e⟩ := hValG val hv; ⟨henv1b.symm ▸ a, b, henv1b.symm ▸ c, e⟩) r0 en2 hct
  have ht02 : TermsPrefixStable t en2.t := (htEq1.trans htEq0) ▸ ht2
  have henv02 : en2.env = env := henv2.trans henv1b
  have hse02 : StoreExtends store en2.s := (hse0.trans hse1).trans hse2
  cases r1 with
  | Ok u1 =>
    mstep_ok hrun
    have hr0 : r0 = .Ok () := by
      unfold Kernel.limits.Budget.finish at hfin
      cases hre : en2.budget.reached <;> simp only [hre] at hfin
      · mstep_ok hfin; cases u1; rfl
      · mstep_skip hfin; mstep_contra hfin
    exact ⟨ht02, hwf2.1.nodesArenaWF, hwf2.1.metaArenaWF, hwf2.1.nodesMetaLenEq, hwf2.1.srcLevelsWF,
      hwf2.1.nodesLevelsWF, hwf2.1.metaWF, hse02, hwf2.1.store, henv02 ▸ hwf2.2.1, fun _ => hpost2 hr0⟩
  | Err _ =>
    mstep hrun => r2, hr2; mstep_skip 2 hr2; mstep_ok hr2; mstep_ok hrun
    exact ⟨ht02, hwf2.1.nodesArenaWF, hwf2.1.metaArenaWF, hwf2.1.nodesMetaLenEq, hwf2.1.srcLevelsWF,
      hwf2.1.nodesLevelsWF, hwf2.1.metaWF, hse02, hwf2.1.store, henv02 ▸ hwf2.2.1, fun h => by cases h⟩

/-! ### 8. Universe Arena Extension & `CheckTelescopeSpec` -/

private theorem EnvDenotes.with_u {s : Kernel.nbe.Store} {u' : Kernel.term.Universes}
    {id : U32} {k : Nat} {sub : U32} {get : Nat → Option U32}
    (h : EnvDenotes { s with u := u' } id k sub get) : EnvDenotes s id k sub get := by
  induction h with
  | @root _ h1 h2 h3 h4 h5 h6 => exact .root (s := s) h1 h2 h3 h4 h5 h6
  | @cons _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .cons (s := s) h1 h2 h3 h4 h5 h6 h7 h8 ih
  | @dense _ h1 h2 h3 h4 h5 h6 => exact .dense (s := s) h1 h2 h3 h4 h5 h6
  | @sparse _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .sparse (s := s) h1 h2 h3 h4 h5 h6 h7 h8 ih

private theorem arenaExtends_len_le {α : Type} {a a' : Kernel.verified_arena.Arena α}
    (hw : InMemoryArenaWF a) (hw' : InMemoryArenaWF a') (hext : ArenaExtends a a') :
    arenaLen a ≤ arenaLen a' := by
  by_cases h0 : arenaLen a = 0
  · omega
  · have hget : (arenaCell a (arenaLen a - 1)).isSome := by
      rw [arenaCell_eq_append hw]
      have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by simp [arenaLen, hw.baseLen]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    rcases Option.isSome_iff_exists.mp hget with ⟨x, hx⟩
    have := arenaCell_some_lt hw' (hext (arenaLen a - 1) x hx); omega

private theorem arenaCell_eq_of_lt_extends {α : Type} {a a' : Kernel.verified_arena.Arena α}
    (hw : InMemoryArenaWF a) (hext : ArenaExtends a a') {i : Nat} (hi : i < arenaLen a) :
    arenaCell a' i = arenaCell a i := by
  have hget : (arenaCell a i).isSome := by
    rw [arenaCell_eq_append hw]
    have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by simp [arenaLen, hw.baseLen]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  rcases Option.isSome_iff_exists.mp hget with ⟨x, hx⟩; rw [hext i x hx, hx]

private theorem rawUnivDenotes_reflect_of_lt {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : LevelArenaWF a) (hext : ArenaExtends a a') {ps : List U32} {hnd : ps.Nodup}
    {idx : U32} {r : RawLevel ps.length} (hlt : idx.val < arenaLen a)
    (h : RawUnivDenotes (arenaCell a') ps hnd idx r) : RawUnivDenotes (arenaCell a) ps hnd idx r := by
  induction h with
  | zero hi => rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi; exact .zero hi
  | param hi hp => rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi; exact .param hi hp
  | succ hi _ ih => rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi; exact .succ hi (ih (lt_trans (hw.earlier _ _ hi) hlt))
  | max hi _ _ i1 i2 =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi; have hch := hw.earlier _ _ hi
    exact .max hi (i1 (lt_trans hch.1 hlt)) (i2 (lt_trans hch.2 hlt))
  | imax hi _ _ i1 i2 =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi; have hch := hw.earlier _ _ hi
    exact .imax hi (i1 (lt_trans hch.1 hlt)) (i2 (lt_trans hch.2 hlt))

private theorem univDenotes_reflect_of_lt {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : LevelArenaWF a) (hext : ArenaExtends a a') {ps : List U32} {hnd : ps.Nodup}
    {idx : U32} {u : Level ps.length} (hlt : idx.val < arenaLen a)
    (h : UnivDenotes (arenaCell a') ps hnd idx u) : UnivDenotes (arenaCell a) ps hnd idx u :=
  let ⟨r, hr, heq⟩ := h; ⟨r, rawUnivDenotes_reflect_of_lt hw hext hlt hr, heq⟩

private theorem univDenotes_lt_arenaLen {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : InMemoryArenaWF a) {ps : List U32} {hnd : ps.Nodup} {idx : U32} {u : Level ps.length}
    (h : UnivDenotes (arenaCell a) ps hnd idx u) : idx.val < arenaLen a := by
  rcases h with ⟨r, hr, _⟩; cases hr <;> exact arenaCell_some_lt hw ‹_›

theorem storeInv_with_u_ext {W : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store} {u' : Kernel.term.Universes}
    (hStore : StoreInv W s) (hSlice : SliceStore W env s)
    (huWF : LevelArenaWF u'.levels) (huExt : ArenaExtends s.u.levels u'.levels) :
    StoreExtends s { s with u := u' } ∧ StoreInv W { s with u := u' } ∧ SliceStore W env { s with u := u' } := by
  let s' : Kernel.nbe.Store := { s with u := u' }
  have hLenLe := arenaExtends_len_le hStore.uLevelsWF.mem huWF.mem huExt
  have hse : StoreExtends s s' :=
    ⟨huExt, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
     le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
     le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl⟩
  have hCore' : StoreCore W s' :=
    { uLevelsWF := huWF, srcZeroLevel := hStore.srcZeroLevel, valsNonEmpty := hStore.valsNonEmpty,
      envsNonEmpty := hStore.envsNonEmpty, listsNonEmpty := hStore.listsNonEmpty, spinesNonEmpty := hStore.spinesNonEmpty,
      acyclic := ⟨fun i hi => by
          have ha := hStore.acyclic.1 i hi; dsimp only [s'] at ha ⊢
          cases hval : (s.vals.val[i]'hi).val with
          | Neutral hd _ => simp only [hval] at ha ⊢; cases hd <;> exact ha
          | Lam _ _ _ | Pi _ _ _ => simp only [hval] at ha ⊢; exact ⟨ha.1, fun k sub get hd => ha.2 k sub get hd.with_u⟩
          | LamType _ _ _ => simp only [hval] at ha ⊢; exact ⟨ha.1, ha.2.1, fun k sub get hd => ha.2.2 k sub get hd.with_u⟩
          | «Sort» _ => simp only [hval] at ha ⊢; exact lt_of_lt_of_le ha hLenLe
          | Nat _ | Str _ | Unused => simp only [hval] at ha ⊢; try exact ha,
        fun e he => let ⟨k, sub, get, hd⟩ := hStore.acyclic.2.1 e he; ⟨k, sub, get, hd.mono hse⟩,
        hStore.acyclic.2.2.1, hStore.acyclic.2.2.2.1, hStore.acyclic.2.2.2.2⟩,
      envIndexInv := fun i hi hne => by
        obtain ⟨he, h1, h2, hfs, hp, hlen, hsub, hden⟩ := hStore.envIndexInv i hi hne
        exact ⟨he, h1, h2, hfs, hp, hlen, hsub, fun k sub getP hd =>
          let ⟨getE, hdE, hg⟩ := hden k sub getP hd.with_u; ⟨getE, hdE.mono hse, hg⟩⟩,
      instsWF := hStore.instsWF, scopesInv := hStore.scopesInv,
      sortsInv := fun i hi hne => let ⟨hsv, hlt⟩ := hStore.sortsInv i hi hne; ⟨hsv, lt_of_lt_of_le hlt hLenLe⟩,
      varsInv := hStore.varsInv,
      importedInv := fun i hi hne =>
        let ⟨hdst, hsem⟩ := hStore.importedInv i hi hne
        ⟨lt_of_lt_of_le hdst hLenLe, fun W' hW' ps' hnd' r =>
          ⟨fun h => (hsem W' hW' ps' hnd' r).mp h |>.mono huExt,
           fun h => (hsem W' hW' ps' hnd' r).mpr (rawUnivDenotes_reflect_of_lt hStore.uLevelsWF huExt hdst h)⟩⟩,
      propValInv := hStore.propValInv, substIdsInv := hStore.substIdsInv }
  have hCaches' : CachesInv W s' :=
    { evalInv := fun i hi hne => (hStore.evalInv i hi hne).mono hse,
      constsInv := fun i hi hne env' he => (hStore.constsInv i hi hne env' he).mono hse,
      inferInv := fun i hi hne =>
        let ⟨hio, hreg, hif⟩ := hStore.inferInv i hi hne
        ⟨hio.mono hse, hreg, fun W' hW' hsc => (hif W' hW' hsc).mono hse⟩,
      constInferInv := fun i hi hne =>
        let ⟨cn, us, hnd, hlm, hct, hreg, hcc⟩ := hStore.constInferInv i hi hne
        ⟨cn, us, hnd, ⟨hlm.1, fun W' s'' hW' hs'' => hlm.2 W' s'' hW' (hse.trans hs'')⟩,
          hct.mono hse, hreg, fun W' hW' hsc =>
            let ⟨occ, rc, ls, t, hres, hco, hld, hdc⟩ := hcc W' hW' hsc; ⟨occ, rc, ls, t, hres, hco, hld.mono hse, hdc⟩⟩,
      constTypesInv := fun k vt hmem => (hStore.constTypesInv k vt hmem).mono hse,
      instsInv := fun i hi heq' k₀ k₁ hkey => (hStore.instsInv i hi heq' k₀ k₁ hkey).mono hse,
      whnfOrDomainInv := fun v hv hne => by
        have h0 := hStore.whnfOrDomainInv v hv hne; dsimp only [s'] at h0 ⊢
        cases hval : (s.vals.val[v.val]'hv).val <;> simp only [hval] at h0 ⊢ <;> exact h0.mono hse,
      redInv := fun v hv h1 h2 => (hStore.redInv v hv h1 h2).mono hse,
      typesInv := fun v vt hmem => (hStore.typesInv v vt hmem).mono hse,
      propsInv := fun ty bv hmem hb => (hStore.propsInv ty bv hmem hb).mono hse,
      equalInv := fun idx i hi hne => (hStore.equalInv idx i hi hne).mono hse,
      levelEqsInv := fun p b hmem =>
        let ⟨h1, h2, hsem⟩ := hStore.levelEqsInv p b hmem
        ⟨lt_of_lt_of_le h1 hLenLe, lt_of_lt_of_le h2 hLenLe, fun hb ps' hnd' u₁ u₂ hu₁ hu₂ =>
          hsem hb ps' hnd' u₁ u₂
            (univDenotes_reflect_of_lt hStore.uLevelsWF huExt h1 hu₁)
            (univDenotes_reflect_of_lt hStore.uLevelsWF huExt h2 hu₂)⟩ }
  have hSlice' : SliceStore W env s' := ⟨fun i hi => by
    have h0 := hSlice.1 i hi; dsimp only [s'] at h0 ⊢
    cases hval : (s.vals.val[i]'hi).val with
    | LamType _ _ _ => simp only [hval] at h0 ⊢; exact ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd => h0.2.2.2 k sub get hd.with_u⟩
    | Neutral hd _ => cases hd with | Const _ _ k => cases k <;> (simp only [hval] at h0 ⊢; try exact h0) | _ => simp only [hval] at h0 ⊢; try exact h0
    | Pi _ _ _ | Lam _ _ _ | Nat _ | «Sort» _ | Str _ | Unused => simp only [hval] at h0 ⊢; try exact h0, hSlice.2⟩
  exact ⟨hse, ⟨hCore', hCaches'⟩, hSlice'⟩

private theorem universes_imax_engine_spec {W : EvalWorld} {en : Kernel.nbe.Engine}
    {a b l' : U32} {u' : Kernel.term.Universes} {ua ub : Level W.ps.length}
    (hen : SliceEngineWF W en)
    (ha : UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup a ua)
    (hb : UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup b ub)
    (h : Kernel.term.Universes.imax en.s.u a b = Result.ok (l', u')) :
    PreservesEngine W en { en with s := { en.s with u := u' } } ∧
    l'.val < arenaLen u'.levels ∧
    UnivDenotes (arenaCell u'.levels) W.ps W.hnodup l' (ua.imax ub) ∧
    ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
      UnivDenotes (arenaCell en.s.u.levels) ps' hnd' a u₁ →
      UnivDenotes (arenaCell en.s.u.levels) ps' hnd' b u₂ →
      UnivDenotes (arenaCell u'.levels) ps' hnd' l' (u₁.imax u₂) := by
  unfold Kernel.term.Universes.imax at h; mstep h => ⟨o, lvls', map'⟩, hmk
  cases o with
  | none => mstep h => _, hexp; simp [core.option.Option.expect] at hexp
  | some idx =>
    mstep h => idx1, hidx1; mstep_ok hidx1; mstep_ok h
    obtain ⟨huWF, huExt, hdenW⟩ := make_imax_spec hen.1.store.uLevelsWF ha hb hmk
    obtain ⟨hse, hStore', hSlice'⟩ := storeInv_with_u_ext (u' := { levels := lvls', map := map' }) hen.1.store hen.2.1 huWF huExt
    exact ⟨⟨⟨{ hen.1 with store := hStore' }, hSlice', hen.2.2⟩, { EngineExtends.refl en with storeExt := hse }⟩,
      univDenotes_lt_arenaLen huWF.mem hdenW, hdenW,
      fun ps' hnd' u₁ u₂ hu₁ hu₂ => (make_imax_spec hen.1.store.uLevelsWF hu₁ hu₂ hmk).2.2⟩

private def ImaxLoopSpec
    (loop : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → Kernel.nbe.Engine → U32 →
      Result (Kernel.nbe.Engine × U32)) : Prop :=
  ∀ (W : EvalWorld) (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
    (en en' : Kernel.nbe.Engine) (l l' : U32)
    (us : List (Level W.ps.length)) (uAcc : Level W.ps.length),
    SliceEngineWF W en → iter.iter.i = 0 →
    List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup) iter.iter.slice.val us →
    UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup l uAcc →
    loop iter en l = Result.ok (en', l') →
      PreservesEngine W en en' ∧ l'.val < arenaLen en'.s.u.levels ∧
      UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l' (us.foldr Level.imax uAcc) ∧
      ∀ (ps' : List U32) (hnd' : ps'.Nodup) (us' : List (Level ps'.length)) (uAcc' : Level ps'.length),
        List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) ps' hnd') iter.iter.slice.val us' →
        UnivDenotes (arenaCell en.s.u.levels) ps' hnd' l uAcc' →
        UnivDenotes (arenaCell en'.s.u.levels) ps' hnd' l' (us'.foldr Level.imax uAcc')

private theorem forall₂_concat_inv {α β : Type} {R : α → β → Prop} {xs : List α} {x : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ ysInit yLast, ys = ysInit ++ [yLast] ∧ List.Forall₂ R xs ysInit ∧ R x yLast := by
  induction xs generalizing ys with
  | nil => cases h with | cons hL hN => cases hN; exact ⟨[], _, rfl, .nil, hL⟩
  | cons _ _ ih => cases h with | cons hh ht => obtain ⟨yi, yl, rfl, hi, hl⟩ := ih ht; exact ⟨_ :: yi, yl, rfl, .cons hh hi, hl⟩

private theorem imax_loop_step {loop} (ih : ImaxLoopSpec loop) :
    ImaxLoopSpec (fun iter self l => do
      let (o, iter1) ← core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (Kernel.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) iter
      match o with
      | none => Result.ok (self, l)
      | some l1 =>
        let (l2, u) ← Kernel.term.Universes.imax self.s.u l1 l
        loop iter1 { self with s := { self.s with u } } l2) := by
  intro W iter en en' l l' us uAcc hen hi0 hFor hAcc hrun
  mstep hrun => ⟨o, iter1⟩, hnb
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at hnb
  dsimp only [Kernel.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at hnb
  unfold core.slice.iter.IteratorSliceIter.next_back at hnb
  split at hnb
  · next hlt =>
    simp only [bind_ok] at hnb; rcases Prod.mk.inj (Result.ok_injective hnb) with ⟨rfl, hiter1⟩
    mstep hrun => ⟨l2, u'⟩, himax
    have hlast_eq : iter.iter.slice.val = iter.iter.slice.val.take (iter.iter.slice.val.length - 1) ++
        [iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega)] := by
      simpa [List.dropLast_eq_take, List.getLast_eq_getElem] using (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm
    obtain ⟨usInit, uLast, rfl, hForInit, hLastW⟩ := forall₂_concat_inv (hlast_eq ▸ hFor)
    obtain ⟨hP1, _, hden1, hdenAny⟩ := universes_imax_engine_spec hen hLastW hAcc himax
    have hForInit' : List.Forall₂ (UnivDenotes (arenaCell u'.levels) W.ps W.hnodup) iter1.iter.slice.val usInit := by
      rw [← hiter1]; simpa [Slice.from_val] using hForInit.imp fun _ _ hu => hu.mono hP1.2.storeExt.uLevelsExt
    obtain ⟨hP2, hl'Lt, hden2, hden2Any⟩ := ih W iter1 { en with s := { en.s with u := u' } } en' l2 l'
      usInit (uLast.imax uAcc) hP1.1 (by rw [← hiter1]; exact hi0) hForInit' hden1 hrun
    refine ⟨PreservesEngine.trans hP1 hP2, hl'Lt, by simpa [List.foldr_append] using hden2, fun ps' hnd' us' uAcc' hFor' hAcc' => ?_⟩
    obtain ⟨usInit', uLast', rfl, h1', hLast'⟩ := forall₂_concat_inv (hlast_eq ▸ hFor')
    rw [List.foldr_append]; dsimp only [List.foldr]
    exact hden2Any ps' hnd' usInit' (uLast'.imax uAcc')
      (by rw [← hiter1]; simpa [Slice.from_val] using h1'.imp fun _ _ hu => hu.mono hP1.2.storeExt.uLevelsExt)
      (hdenAny ps' hnd' uLast' uAcc' hLast' hAcc')
  · next hge =>
    simp only [bind_ok] at hnb; rcases Prod.mk.inj (Result.ok_injective hnb) with ⟨rfl, rfl⟩; mstep_ok hrun
    have hnil : iter.iter.slice.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hFor; cases hFor
    exact ⟨PreservesEngine.refl hen, univDenotes_lt_arenaLen hen.1.store.uLevelsWF.mem hAcc, hAcc,
      fun _ _ _ _ hFor' hAcc' => by rw [hnil] at hFor'; cases hFor'; exact hAcc'⟩

private theorem check_telescope_loop0_spec : ImaxLoopSpec Kernel.nbe.Engine.check_telescope_inner_loop0_loop0 :=
  Kernel.nbe.Engine.check_telescope_inner_loop0_loop0.fixpoint_induct ImaxLoopSpec (by admissible_spec) (fun _ ih => imax_loop_step ih)
private theorem check_telescope_loop2_spec : ImaxLoopSpec Kernel.nbe.Engine.check_telescope_inner_loop0_loop2 :=
  Kernel.nbe.Engine.check_telescope_inner_loop0_loop2.fixpoint_induct ImaxLoopSpec (by admissible_spec) (fun _ ih => imax_loop_step ih)
private theorem check_telescope_loop3_spec : ImaxLoopSpec Kernel.nbe.Engine.check_telescope_inner_loop0_loop3 :=
  Kernel.nbe.Engine.check_telescope_inner_loop0_loop3.fixpoint_induct ImaxLoopSpec (by admissible_spec) (fun _ ih => imax_loop_step ih)

/-- Postcondition for `check_telescope_inner_loop0`. -/
private def CheckTelescopeInnerPost (W : EvalWorld) (en en' : Kernel.nbe.Engine)
    (e env1 : U32) (sorts : smallvec.SmallVec (Array U32 8#usize) U32)
    {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (us : List (Level W.ps.length))
    (r : core.result.Result U32 Kernel.nbe.Failure) : Prop :=
  PreservesEngineAnyD W en en' ∧
  match r with
  | .Err f => FailureWF W en'.env en'.s f
  | .Ok l =>
    l.val < arenaLen en'.s.u.levels ∧
    (∃ (e' : Expr W.ζ W.ps.length k) (u : Level W.ps.length),
      UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l (us.foldr Level.imax u) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e' ∧
      (W.E[Γ] ⊢[W.K] e' : .sort u)) ∧
    (∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
      WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
      ∀ {n : Nat} (Γ' : Ctx W'.ζ W'.ps.length 0 n) (ρ' : Nat → Option (Var n))
        (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (ls : Param ps₀.length → Level W'.ps.length)
        (σ : Subst W'.ζ W'.ps.length k n) (e' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n)
        (us' : List (Level W'.ps.length)),
        CtxWFR W'.E W'.K Γ' → EnvRepOn W' s' Γ' ρ' env1 ps₀ hnd₀ k ls σ (fun _ => True) →
        List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W'.ps W'.hnodup) sorts.data.val us' →
        ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
        (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : T) →
        ∃ u' : Level W'.ps.length,
          UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l (us'.foldr Level.imax u') ∧
          (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : .sort u'))

private theorem check_telescope_inner_loop0_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers)
    (saved_d : U32) :
    ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (e env1 : U32)
      (sorts : smallvec.SmallVec (Array U32 8#usize) U32)
      {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k))
      (us : List (Level W.ps.length)),
      LoopEnv W en env1 Γ ρ →
      List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup) sorts.data.val us →
      EvalGuard W en.env e → InferGuard W en.env e → (∀ i, i ≥ k → ¬ LooseIn W.nodes e i) →
      ∀ r en', Kernel.nbe.Engine.check_telescope_inner_loop0 en e saved_d env1 sorts = Result.ok (r, en') →
        CheckTelescopeInnerPost W en en' e env1 sorts Γ us r := by
  loop_induct Kernel.nbe.Engine.check_telescope_inner_loop0 [saved_d]
  intro rec ih W en e env1 sorts k Γ ρ us hLE hSorts hEvalG hInferG hClosed r en' hrun
  have hen := hLE.wf; have hΓ := hLE.ctxWF; have henvLt := hLE.envLt; have hAllVars := hLE.allVars
  mview_node hrun => nd, hNode
  have hLeaf : ∀ lp, ImaxLoopSpec lp → ∀ rL enL,
      (do
        let (r0, self1) ← Kernel.nbe.Engine.infer en true env1 e
        match r0 with
        | .Ok val =>
          let (r1, self2) ← Kernel.nbe.Engine.source_sort_level self1 val env1 e
          match r1 with
          | .Ok val1 =>
            let s ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (Kernel.ArrayT8.Insts.SmallvecArray U32) sorts
            let i ← core.slice.Slice.iter s
            let iter ← core.iter.traits.iterator.Iterator.rev.trait_default (core.iter.traits.iterator.IteratorSliceIter U32)
              (Kernel.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) i
            let (e1, l) ← lp iter self2 val1; Result.ok (core.result.Result.Ok l, e1)
          | .Err _ => Result.ok (r1, self2)
        | .Err e1 => Result.ok (core.result.Result.Err e1, self1)) = Result.ok (rL, enL) →
      CheckTelescopeInnerPost W en enL e env1 sorts Γ us rL := by
    intro lp hlp rL enL hb
    mstep hb => ⟨r0, en1⟩, hinf
    obtain ⟨hP1, hIP⟩ := (hC W).inferSpec en true env1 e hen henvLt hInferG.infer hInferG.noFree hInferG.noFuture hAllVars.toStepOneEnvEntries r0 en1 hinf
    cases r0 with
    | Err f => mstep_ok hb; exact ⟨hP1.toAnyD, hIP⟩
    | Ok vt =>
      obtain ⟨hIO, hIF⟩ := hIP; have hIF' := hIF rfl
      mstep hb => ⟨r1, en2⟩, hssl
      obtain ⟨hP2, hSL⟩ := (hC W).sourceSortLevelSpec en1 vt env1 e hP1.1 hIO.1 (lt_of_lt_of_le henvLt hP1.2.storeExt.envsLen) r1 en2 hssl
      have hP12 := PreservesEngine.trans hP1 hP2
      cases r1 with
      | Err f => mstep_ok hb; exact ⟨hP12.toAnyD, hSL⟩
      | Ok l0 =>
        mstep hb => sl, hsl; mstep hb => it, hit; mstep hb => revIt, hrev; mstep hb => ⟨en3, lOut⟩, hfold; mstep_ok hb
        have hrevEq : revIt = ⟨{ slice := sorts.data.slice, i := 0 }⟩ := by
          have := (Result.ok_injective hsl).symm; have := (Result.ok_injective hit).symm; have := (Result.ok_injective hrev).symm; simp_all
        subst hrevEq
        obtain ⟨e', u0, hDenL0, hDenE, hTypSort⟩ :=
          inferFull_sortLevel_typed hP2.2.storeExt (StoreExtends.refl _) hP2.1.1.store.toStoreCore hΓ (hLE.mono hP12).rep hIF' hSL
        obtain ⟨hP3, hlOutLt, hDenOutW, hDenOutAny⟩ := hlp W _ en2 en3 l0 lOut us u0 hP2.1 rfl
          (hSorts.imp fun _ _ hu => hu.mono hP12.2.storeExt.uLevelsExt) hDenL0 hfold
        refine ⟨(PreservesEngine.trans hP12 hP3).toAnyD, hlOutLt, ⟨e', u0, hDenOutW, hDenE, hTypSort⟩, ?_⟩
        intro W' s' hW' hs' hCore' n Γ' ρ' ps₀ hnd₀ ls σ e'₁ T₁ us' hΓ' hEnv' hSorts' hDen' hTyp'
        obtain ⟨u₁, hDenL0', hTypSort'⟩ := inferOnly_sortLevel_typed hW'
          (hP2.2.storeExt.trans (hP3.2.storeExt.trans hs')) (hP3.2.storeExt.trans hs') hCore' hΓ' hEnv' hDen' hTyp' hIO hSL
        exact ⟨u₁, (hDenOutAny W'.ps W'.hnodup us' u₁ (hSorts'.imp fun _ _ hu => hu.mono hP12.2.storeExt.uLevelsExt)
          (univDenotes_reflect_of_lt hP2.1.1.store.uLevelsWF (hP3.2.storeExt.uLevelsExt.trans hs'.uLevelsExt) hSL.1 hDenL0')).mono hs'.uLevelsExt, hTypSort'⟩
  cases nd with
  | Bound _ => exact hLeaf _ check_telescope_loop0_spec r en' hrun
  | «Sort» _ => exact hLeaf _ check_telescope_loop2_spec r en' hrun
  | Const _ _ => exact hLeaf _ check_telescope_loop3_spec r en' hrun
  | Free _ | App _ _ | Lam _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
    cases hEvalG.eval with
    | bound hn' | sort hn' | constOpaque hn' _ | pi hn' _ _ _ => cases hNode.symm.trans hn'
  | Pi dom body =>
    have hEvalD := hEvalG.piDom hNode; have hEvalB := hEvalG.piBody hNode
    have hInferD := hInferG.piDom hNode; have hInferB := hInferG.piBody hNode
    have hClosedB : ∀ i, i ≥ k + 1 → ¬ LooseIn W.nodes body i := fun i hi hlb => by
      cases i with | zero => omega | succ j => exact hClosed j (by omega) (.piBody hNode hlb)
    mstep_skip 2 hrun; msplit_if hrun as hlim
    · mstep_skip hrun; mstep hrun => f, hf; mstep_ok hrun; exact ⟨PreservesEngineAnyD.refl hen, failure_of_err_wf hf⟩
    · mstep hrun => ⟨r0, en1⟩, hinf
      obtain ⟨hP1, hIP⟩ := (hC W).inferSpec en true env1 dom hen henvLt hInferD.infer hInferD.noFree hInferD.noFuture hAllVars.toStepOneEnvEntries r0 en1 hinf
      cases r0 with | Err f => mstep_ok hrun; exact ⟨hP1.toAnyD, hIP⟩ | Ok vt =>
      obtain ⟨hIO_D, hIF_D⟩ := hIP; have hIF_D' := hIF_D rfl
      mstep hrun => ⟨r1, en2⟩, hssl
      obtain ⟨hP2, hSL_D⟩ := (hC W).sourceSortLevelSpec en1 vt env1 dom hP1.1 hIO_D.1 (lt_of_lt_of_le henvLt hP1.2.storeExt.envsLen) r1 en2 hssl
      have hP12 := PreservesEngine.trans hP1 hP2
      cases r1 with | Err f => mstep_ok hrun; exact ⟨hP12.toAnyD, hSL_D⟩ | Ok lDom =>
      mstep hrun => sorts1, hsorts1; mstep hrun => ⟨r2, en3⟩, heval
      obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec en2 env1 dom hP2.1 (lt_of_lt_of_le henvLt hP12.2.storeExt.envsLen)
        (hP12.2.envEq.symm ▸ hEvalD.eval) hEvalD.noFree (hP12.2.envEq.symm ▸ hEvalD.noFuture) r2 en3 heval
      have hP13 := PreservesEngine.trans hP12 hP3
      cases r2 with | Err f => mstep_ok hrun; exact ⟨hP13.toAnyD, hEvP⟩ | Ok vDom =>
      mstep hrun => ⟨x, en4⟩, hfr; obtain ⟨hP4, hxLt, hxSlot, _⟩ := hH.fresh W en3 en3.d vDom x en4 hP3.1 hEvP.1 hfr
      have hP14 := PreservesEngine.trans hP13 hP4
      mstep hrun => i2, hi2; mstep hrun => ⟨env2, en5⟩, hextEnv
      obtain ⟨hP5, henv2Lt, henv2Den⟩ := hH.extend W { en4 with d := i2 } env1 x env2 en5 hP4.1.withD
        (lt_of_lt_of_le henvLt hP14.2.storeExt.envsLen) hxLt hextEnv
      have hP15 : PreservesEngineAnyD W en en5 := PreservesEngineAnyD.trans hP14.toAnyD ⟨hP5.1, hP5.2.toAnyD.withD_left⟩
      have hse15 := hP15.2.storeExt; have hse35 := hP4.2.storeExt.trans hP5.2.storeExt
      have hse25 := hP3.2.storeExt.trans hse35; have hse15_1 := hP2.2.storeExt.trans hse25
      have hEnv5 := envRepOn_mono hse15 hLE.rep
      obtain ⟨D', uDom, hDenLDom, hDenD, hTypD⟩ :=
        inferFull_sortLevel_typed hse15_1 hse25 hP5.1.1.store.toStoreCore hΓ hEnv5 hIF_D' hSL_D
      obtain ⟨D'', hRepD'', hD'EqD'', hTypD'', _⟩ :=
        eval_sort_eq (WorldCompat.refl W) hse35 hP5.1.1.store.toStoreCore hΓ hEnv5 hDenD
          (by simpa [Expr.instL_param, Expr.subst_id] using hTypD) hEvP
      have hD'EqD''_s : W.E[Γ] ⊢[W.K] D' ≡ D'' : .sort uDom := by simpa [Expr.instL_param, Expr.subst_id] using hD'EqD''
      have hxSlot5 : slotVal en5.s x = some (.Neutral (.Var en.d vDom) 0#u32) := by
        rw [← hP13.2.dEq]; exact slotVal_mono hP5.2.storeExt hxSlot
      have hLE2 := hLE.pushBinder hP15 hP5.2.dEq (by rw [u32_add_one_val hi2, hP14.2.dEq]) henv2Lt
        (hEvP.2.1 en5.s en.d.val hse35 (envRigidsBelow_mono hse15 hLE.rigids)) hRepD'' hTypD'' hxSlot5 henv2Den
      have hsorts1Val := smallvec_push_val hsorts1
      have hSorts1 : List.Forall₂ (UnivDenotes (arenaCell en5.s.u.levels) W.ps W.hnodup) sorts1.data.val (us ++ [uDom]) :=
        hsorts1Val ▸ forall₂_append (hSorts.imp fun _ _ hu => hu.mono hse15.uLevelsExt) (.cons hDenLDom .nil)
      obtain ⟨hPRec, hRecPost⟩ := ih W en5 body env2 sorts1 (Γ.snoc D'') (extendRigid ρ en.d.val) (us ++ [uDom]) hLE2 hSorts1
        (hEvalB.monoEnv hP15.2.envEq) (hInferB.monoEnv hP15.2.envEq) hClosedB r en' hrun
      refine ⟨PreservesEngineAnyD.trans hP15 hPRec, ?_⟩
      cases r with
      | Err f => exact hRecPost
      | Ok l =>
        obtain ⟨hlLt, ⟨B', uBody, hDenL, hDenB, hTypB⟩, hAny⟩ := hRecPost
        have hCtxC : CtxConv W.E (Γ.snoc D') (Γ.snoc D'') := by rw [W.hK] at hΓ hD'EqD''_s; exact .snoc (CtxConv.refl hΓ) (.ofDefEq hD'EqD''_s)
        have hTypB' : W.E[Γ.snoc D'] ⊢[W.K] B' : .sort uBody := by rw [W.hK] at hTypB ⊢; exact hCtxC.toLeft hTypB
        refine ⟨hlLt, ⟨.forallE D' B', uDom.imax uBody, by simpa [List.foldr_append] using hDenL,
          .pi hNode hDenD (ExprDenotes.retele_projFree hEvalB.eval.projFree (Ξ₂ := (varTele k).snocVar D') hDenB),
          by rw [W.hK] at hTypD hTypB' ⊢; exact .forallEDF hTypD hTypB' hTypB'⟩, ?_⟩
        intro W' s' hW' hs' hCore' n Γ₁ ρ₁ ps₀ hnd₀ ls σ e₁' T₁ us' hΓ₁ hEnv₁ hSorts' hDen₁ hTyp₁
        cases hDen₁ with
        | @pi _ _ _ _ _ _ _ d₁' b₁' hn₁ hDenD₁ hDenB₁ =>
          cases Option.some.inj ((hW'.nodesExt _ _ hNode).symm.trans hn₁)
          have hSe5 : StoreExtends en5.s s' := hPRec.2.storeExt.trans hs'
          have ⟨u₁D, u₁B, hTypD₁, hTypB₁⟩ :
              ∃ u₁D u₁B, (W'.E[Γ₁] ⊢[W'.K] (d₁'{ls}).subst σ : .sort u₁D) ∧
                (W'.E[Γ₁.snoc ((d₁'{ls}).subst σ)] ⊢[W'.K] (b₁'{ls}).subst σ.lift : .sort u₁B) := by
            have hPiTyp : W'.E[Γ₁] ⊢[W'.K] .forallE ((d₁'{ls}).subst σ) ((b₁'{ls}).subst σ.lift) : T₁ := by simpa [Expr.instL, Expr.subst] using hTyp₁
            rw [W'.hK] at hPiTyp ⊢; obtain ⟨⟨u₁D, h1⟩, ⟨u₁B, h2⟩⟩ := hPiTyp.forallE_inv; exact ⟨u₁D, u₁B, h1, h2⟩
          obtain ⟨u₁D', hDenLDom', hTypD₁Sort⟩ :=
            inferOnly_sortLevel_typed hW' (hse15_1.trans hSe5) (hse25.trans hSe5) hCore' hΓ₁ hEnv₁ hDenD₁ hTypD₁ hIO_D hSL_D
          obtain ⟨D₁'', hRepD₁'', hD₁Eq, _, hΓ₁'⟩ :=
            eval_sort_eq hW' (hse35.trans hSe5) hCore' hΓ₁ hEnv₁ hDenD₁ hTypD₁Sort hEvP
          have hCtxC₁ : CtxConv W'.E (Γ₁.snoc ((d₁'{ls}).subst σ)) (Γ₁.snoc D₁'') := by
            rw [W'.hK] at hΓ₁ hD₁Eq; exact .snoc (CtxConv.refl hΓ₁) (.ofDefEq hD₁Eq)
          have hRigE_s' := envRigidsBelow_mono (hse15.trans hSe5) hLE.rigids
          obtain ⟨hEnv2Rep', _⟩ := envRepOn_snoc_fresh hCore'.spinesNonEmpty hEnv₁ hRigE_s'
            (hEvP.2.1 s' en.d.val (hse35.trans hSe5) hRigE_s') hRepD₁'' (slotVal_mono hSe5 hxSlot5)
            (fun k' sub get hdenS' => by
              obtain ⟨k0, sub0, get0, hden5⟩ := hP5.1.1.store.acyclic.2.1 env1 (lt_of_lt_of_le henvLt hse15.envsLen)
              obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional (hden5.mono hSe5) hdenS'
              subst hgetEq; exact (henv2Den k0 sub0 get0 hden5).mono hSe5)
          have hDenLDom'_5 := univDenotes_reflect_of_lt hP5.1.1.store.uLevelsWF hSe5.uLevelsExt
            (lt_of_lt_of_le hSL_D.1 (arenaExtends_len_le hP2.1.1.store.uLevelsWF.mem hP5.1.1.store.uLevelsWF.mem hse25.uLevelsExt)) hDenLDom'
          obtain ⟨u₁B', hDenL', hTypB₁'⟩ := hAny W' s' hW' hs' hCore' (Γ₁.snoc D₁'') (extendRigid ρ₁ en.d.val) ps₀ hnd₀ ls σ.lift
            b₁' (.sort u₁B) (us' ++ [u₁D']) hΓ₁' hEnv2Rep'
            (hsorts1Val ▸ forall₂_append (hSorts'.imp fun _ _ hu => hu.mono hse15.uLevelsExt) (.cons hDenLDom'_5 .nil))
            (ExprDenotes.retele_projFree (hEvalB.eval.projFree.mono_nodes hW'.nodesExt) (Ξ₂ := varTele (k + 1)) hDenB₁)
            (by rw [W'.hK] at hTypB₁ ⊢; exact hCtxC₁.toRight hTypB₁)
          have hTypB₁_back : W'.E[Γ₁.snoc ((d₁'{ls}).subst σ)] ⊢[W'.K] (b₁'{ls}).subst σ.lift : .sort u₁B' := by
            rw [W'.hK] at hTypB₁' ⊢; exact hCtxC₁.toLeft hTypB₁'
          exact ⟨u₁D'.imax u₁B', by simpa [List.foldr_append] using hDenL',
            by simpa [Expr.instL, Expr.subst] using (by rw [W'.hK] at hTypD₁Sort hTypB₁_back ⊢; exact .forallEDF hTypD₁Sort hTypB₁_back hTypB₁_back)⟩
        | bound _ hn | free hn _ | sort hn _ | const hn _ _ _ _ | app hn _ _ | lam hn _ _
        | letE hn _ _ _ | natLit hn _ | strLit hn _ | proj hn _ _ _ _ _ _ _ _ _ =>
          cases (hW'.nodesExt _ _ hNode).symm.trans hn

private theorem noParam_factor_eval {W : EvalWorld} {env : Kernel.env.Environment}
    (hConstCoords : ∀ o rc, W.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    {e : U32} (hev : StepOneEvalExpr W env e) (hnp : NoLevelParam W.nodes W.srcLevels e)
    {k : Nat} {r : Expr W.ζ W.ps.length k}
    (hden : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e r) :
    ∃ r₀ : Expr W.ζ 0 k,
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels List.nil List.nodup_nil (varTele k) (fun _ => none) e r₀ ∧
      r = r₀{(Fin.elim0 : Param 0 → Level W.ps.length)} := by
  induction hev generalizing k r with
  | bound hn => cases hden with | bound hlt hn' => cases Option.some.inj (hn.symm.trans hn'); exact ⟨.var _, .bound hlt hn, rfl⟩ | _ => simp [hn] at *
  | @sort _ l hn =>
    cases hnp with
    | sort hn' hlnp =>
      cases Option.some.inj (hn.symm.trans hn')
      cases hden with
      | sort hn'' hu =>
        cases Option.some.inj (hn.symm.trans hn'')
        obtain ⟨u₀, rfl, hAll⟩ := levelNoParam_factor hlnp hu
        have hfn : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun x => x.elim0
        exact ⟨.sort u₀, .sort hn (by simpa [hfn] using hAll W.srcLevels (fun _ _ h => h) List.nil List.nodup_nil), rfl⟩
      | _ => simp [hn] at *
    | _ => simp [hn] at *
  | constOpaque hn _ =>
    cases hden with
    | const hn' hres hco hls hdc =>
      cases Option.some.inj (hn.symm.trans hn'); cases hls; obtain ⟨ck, nl, η, rfl⟩ := hConstCoords _ _ hco
      simp only [denoteCoord, listToFinFun, List.length_nil] at hdc
      by_cases hlen : (0 : Nat) = nl
      · simp only [hlen, ↓reduceDIte, Option.map_some, Option.some.injEq] at hdc; subst hdc; subst hlen
        refine ⟨(Expr.const η (fun i => ([] : List (Level 0))[i.val]'(by omega))).wkClosed,
          .const hn hres hco .nil (by simp [denoteCoord, listToFinFun]), ?_⟩
        simp only [Expr.wkClosed_const, InstLevel.inst, Expr.instL]; congr 1; funext i; exact Fin.elim0 i
      · simp only [hlen, ↓reduceDIte, Option.map_none] at hdc; cases hdc
    | _ => simp [hn] at *
  | pi hn _ hevD hevB ihd ihb =>
    cases hnp with
    | pi hn' hnpD hnpB =>
      cases Option.some.inj (hn.symm.trans hn')
      cases hden with
      | pi hn'' hd hb =>
        cases Option.some.inj (hn.symm.trans hn'')
        obtain ⟨d₀, hd₀, rfl⟩ := ihd hnpD hd
        obtain ⟨b₀, hb₀, rfl⟩ := ihb hnpB (ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := varTele (k + 1)) hb)
        exact ⟨.forallE d₀ b₀, .pi hn hd₀ (ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := (varTele k).snocVar d₀) hb₀), rfl⟩
      | _ => simp [hn] at *
    | _ => simp [hn] at *

private theorem exprDenotes_nil_mono_inst {W₁ W₂ : EvalWorld} {ext : W₁.E.as ⟶ W₂.E.as}
    {env : Kernel.env.Environment} (hEnv : EnvCompat W₁ W₂ ext)
    (hNodes : ∀ i nd, W₁.nodes i = some nd → W₂.nodes i = some nd)
    (hSrc : ∀ i lv, W₁.srcLevels i = some lv → W₂.srcLevels i = some lv)
    (hConstCoords : ∀ o rc, W₁.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    {e : U32} (hev : StepOneEvalExpr W₁ env e) {k : Nat} {r₀ : Expr W₁.ζ 0 k}
    (hden : ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil (varTele k) (fun _ => none) e r₀) :
    ExprDenotes W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels W₂.ps W₂.hnodup (varTele k) (fun _ => none) e
      ((r₀.map ext.sigs){(Fin.elim0 : Param 0 → Level W₂.ps.length)}) := by
  have hU : ∀ {idx : U32} {u₀ : Level 0}, UnivDenotes W₁.srcLevels List.nil List.nodup_nil idx u₀ →
      UnivDenotes W₂.srcLevels W₂.ps W₂.hnodup idx (u₀{(Fin.elim0 : Param 0 → Level W₂.ps.length)}) := by
    intro idx u₀ ⟨rl, hrl, heqU⟩; let fe : Param 0 → Level W₂.ps.length := Fin.elim0
    have hrec : ∀ {idx : U32} {rl : RawLevel ([] : List U32).length},
        RawUnivDenotes W₁.srcLevels List.nil List.nodup_nil idx rl →
        ∃ rl' : RawLevel W₂.ps.length, RawUnivDenotes W₂.srcLevels W₂.ps W₂.hnodup idx rl' ∧
          (⟦rl'⟧ : Level W₂.ps.length) = (⟦rl⟧ : Level 0){fe} := by
      intro idx rl hrl; induction hrl with
      | zero hi => exact ⟨.zero, .zero (hSrc _ _ hi), rfl⟩
      | param _ _ => exact Fin.elim0 ‹_›
      | succ hi _ ih => obtain ⟨r', h', e'⟩ := ih; exact ⟨.succ r', .succ (hSrc _ _ hi) h', by change Level.succ ⟦r'⟧ = (Level.succ ⟦_⟧){fe}; rw [e', Level.inst_succ]⟩
      | max hi _ _ i1 i2 => obtain ⟨r1, h1, e1⟩ := i1; obtain ⟨r2, h2, e2⟩ := i2; exact ⟨.max r1 r2, .max (hSrc _ _ hi) h1 h2, by change Level.max ⟦r1⟧ ⟦r2⟧ = (Level.max ⟦_⟧ ⟦_⟧){fe}; rw [e1, e2]; rfl⟩
      | imax hi _ _ i1 i2 => obtain ⟨r1, h1, e1⟩ := i1; obtain ⟨r2, h2, e2⟩ := i2; exact ⟨.imax r1 r2, .imax (hSrc _ _ hi) h1 h2, by change Level.imax ⟦r1⟧ ⟦r2⟧ = (Level.imax ⟦_⟧ ⟦_⟧){fe}; rw [e1, e2, Level.inst_imax]⟩
    obtain ⟨rl', hrl', heq⟩ := hrec hrl; exact ⟨rl', hrl', by rw [heq, heqU]; rfl⟩
  induction hev generalizing k r₀ with
  | bound hn => cases hden with | bound hlt hn' => cases Option.some.inj (hn.symm.trans hn'); exact .bound hlt (hNodes _ _ hn) | _ => simp [hn] at *
  | sort hn => cases hden with | sort hn' hu => cases Option.some.inj (hn.symm.trans hn'); exact .sort (hNodes _ _ hn) (hU hu) | _ => simp [hn] at *
  | constOpaque hn _ =>
    cases hden with
    | const hn' hres hco hls hdc =>
      cases Option.some.inj (hn.symm.trans hn'); cases hls; obtain ⟨ck, nl, η, rfl⟩ := hConstCoords _ _ hco
      simp only [denoteCoord, listToFinFun, List.length_nil] at hdc
      by_cases hlen : (0 : Nat) = nl
      · simp only [hlen, ↓reduceDIte, Option.map_some, Option.some.injEq] at hdc; subst hdc; subst hlen
        have h : (((Expr.const η (fun i => ([] : List (Level 0))[i.val]'(by omega))).wkClosed.map ext.sigs :
            Expr W₂.ζ 0 k){(Fin.elim0 : Param 0 → Level W₂.ps.length)}) =
            (Expr.const (η.map ext.sigs) (fun i => ([] : List (Level W₂.ps.length))[i.val]'(by omega))).wkClosed := by
          simp only [Expr.wkClosed_const, Expr.map, InstLevel.inst, Expr.instL]; congr 1; funext i; exact Fin.elim0 i
        rw [h]; exact .const (hNodes _ _ hn) (hEnv.resolveExt _ _ hres) (hEnv.coordExt _ _ hco) .nil (by simp [denoteCoord, listToFinFun, RoleCoord.map])
      · simp only [hlen, ↓reduceDIte, Option.map_none] at hdc; cases hdc
    | _ => simp [hn] at *
  | pi hn _ _ hevB ihd ihb =>
    cases hden with
    | pi hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      exact .pi (hNodes _ _ hn) (ihd hd) (ExprDenotes.retele_projFree (hevB.projFree.mono_nodes hNodes)
        (Ξ₂ := (varTele k).snocVar _) (ihb (ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := varTele (k + 1)) hb)))
    | _ => simp [hn] at *

/-- `CheckTelescopeSpec W` derived from `StepOneContract` and `OutsideHelpers` (including
`ANY_SCOPE` caching, `nbe.rs:5514` retry arm, and `FailureWF` on `Err`). -/
theorem check_telescope_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) :
    CheckTelescopeSpec W := by
  intro en ty hen hEval hInfer hNoFree hNoFut hClosed r en' hrun
  unfold Kernel.nbe.Engine.check_telescope at hrun
  mview_node hrun => nd, hNode; mstep hrun => bPi, hbPi; mstep hrun => sRes, hsRes
  have hFallback : ∀ (en0 : Kernel.nbe.Engine), SliceEngineWF W en0 → en0.env = en.env →
      ∀ rF enF, (do
        let (r0, self1) ← Kernel.nbe.Engine.infer en0 true Kernel.nbe.ROOT ty
        match r0 with
        | .Ok val => Kernel.nbe.Engine.sort_level self1 val
        | .Err e => Result.ok (.Err e, self1)) = Result.ok (rF, enF) →
      PreservesEngine W en0 enF ∧ match rF with | .Ok l => CheckTelescopePost W enF.s ty l | .Err f => FailureWF W enF.env enF.s f := by
    intro en0 hen0 henv0 rF enF hf
    mstep hf => ⟨r0, en1⟩, hinf
    obtain ⟨hP1, hIP⟩ := (hC W).inferSpec en0 true ROOT_ENV ty hen0 hen0.1.store.envsNonEmpty.1
      (henv0 ▸ hInfer) hNoFree (henv0 ▸ hNoFut) (root_env_entries hen0.1.store.toStoreCore ty) r0 en1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinf)
    cases r0 with
    | Err f => mstep_ok hf; exact ⟨hP1, hIP⟩
    | Ok vt =>
      obtain ⟨hP2, hSL⟩ := (hC W).sortLevelSpec en1 vt hP1.1 hIP.1.1 rF enF hf
      refine ⟨PreservesEngine.trans hP1 hP2, ?_⟩
      cases rF with
      | Err f => exact hSL
      | Ok l => exact checkTelescopePost_of_infer_sortLevel hP2.2.storeExt hP2.1.1.store.toStoreCore hEval.projFree (hIP.2 rfl) hSL
  cases sRes with
  | inl _ => exact hFallback en hen rfl r en' hrun
  | inr p =>
    mstep_ok hrun
    cases bPi with | false => mstep_contra hsRes | true =>
    simp only [↓reduceIte] at hsRes; mstep hsRes => bFree, _
    cases bFree with | true => mstep_contra hsRes | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hsRes
    mstep hsRes => scope, hscope; mstep hsRes => key, hkey; mstep hsRes => oGet, hoGet; mstep hsRes => s1Res, hs1Res
    have hScopeProp : scope = en.scope ∨ (scope = ANY_SCOPE ∧ W.unsafe_ = false ∧ NoLevelParam W.nodes W.srcLevels ty) := by
      msplit_if hscope as hu
      · mstep_ok hscope; exact Or.inl rfl
      · mstep hscope => m, hm; mstep hscope => sb, _; have hMeta := view_meta_spec hen.1 hm
        msplit_if hscope as hsb0
        · mstep hscope => bPoly, hbPoly
          msplit_if hscope as hp
          · mstep_ok hscope; exact Or.inl rfl
          · mstep_ok hscope; unfold Kernel.nbe.View.polymorphic at hbPoly; mstep hbPoly => m', hm'
            cases Option.some.inj (hMeta.symm.trans (view_meta_spec hen.1 hm'))
            have hmp : m.polymorphic = false := (Result.ok_injective hbPoly).trans (Bool.eq_false_iff.mpr hp)
            exact Or.inr ⟨by unfold ANY_SCOPE Kernel.nbe.ANY_SCOPE; rfl, by rw [← hen.1.unsafeEq]; exact Bool.eq_false_iff.mpr hu, hen.1.metaWF.noParamSound ty m hMeta hmp⟩
        · mstep_ok hscope; exact Or.inl rfl
    cases s1Res with
    | inr p1 =>
      mstep_ok hsRes
      cases oGet with | none => mstep_contra hs1Res | some pair =>
      rcases pair with ⟨tHit, scHit⟩
      msplit_if hs1Res as hscEq; mstep hs1Res => ⟨rSL, en1⟩, hsl; mstep_ok hs1Res; subst hscEq
      obtain ⟨idx, hidx, hne, hk0, hk1, hval⟩ := hH.tableInferGet en.s.infer ROOT_ENV ty key (tHit, scHit)
        (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hkey) hoGet
      obtain ⟨hIO, _, hIF⟩ := hen.1.store.inferInv idx hidx hne; rw [hk0, hk1, hval] at hIO hIF
      have hScCond : (scHit = ANY_SCOPE ∧ W.unsafe_ = false) ∨
          (scHit ≠ 0#u32 ∧ scHit ≠ ANY_SCOPE ∧ ScopeMatches en.s scHit W.ps W.unsafe_ W.partial_) :=
        hScopeProp.elim (fun h => Or.inr (h ▸ hen.1.scopeValid)) (fun h => Or.inl ⟨h.1, h.2.1⟩)
      obtain ⟨hP1, hSL⟩ := (hC W).sortLevelSpec en tHit hen hIO.1 rSL en1 hsl
      refine ⟨hP1, ?_⟩
      cases rSL with
      | Err f => exact hSL
      | Ok l => exact checkTelescopePost_of_infer_sortLevel hP1.2.storeExt hP1.1.1.store.toStoreCore hEval.projFree (hIF W (WorldCompat.refl W) hScCond) hSL
    | inl _ =>
      mstep hsRes => ⟨resIn, en1⟩, hin
      unfold Kernel.nbe.Engine.check_telescope_inner at hin; mstep hin => sv0, hsv0
      have hsv0Val : sv0.data.val = [] := by mstep_ok hsv0; rfl
      have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
      obtain ⟨hRootRep, hRootRig⟩ := root_env_rep hen.1.store.toStoreCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)
      have hRootRigD : EnvRigidsBelow en.s en.d.val ROOT_ENV := by
        cases hRootRig with | mk hd ha => exact .mk hd fun j u hu => valRigidsBelow_weaken (Nat.zero_le _) (ha j u hu)
      have hLE0 : LoopEnv W en ROOT_ENV (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none) :=
        ⟨hen, by rw [W.hK]; exact .nil, hen.1.store.envsNonEmpty.1, hRootRigD, EnvAllVars.root hen.1.store.toStoreCore, hSubId ▸ hRootRep⟩
      obtain ⟨hP1Any, hInPost⟩ := check_telescope_inner_loop0_spec hC hH en.d W en ty ROOT_ENV sv0 .nil (fun _ => none) List.nil hLE0
        (by rw [hsv0Val]; exact .nil) ⟨hEval, hNoFree, hNoFut⟩ ⟨hInfer, hNoFree, hNoFut⟩ (fun i _ => hClosed i) resIn en1
        (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hin)
      have hP1Rest : PreservesEngine W en { en1 with d := en.d } := hP1Any.withD_right_exact
      cases resIn with
      | Ok l =>
        obtain ⟨hlLt, ⟨ty', u, hDenL, hDenTy, hTypTy⟩, hAnyW⟩ := hInPost
        mstep hsRes => ⟨sortV, en2⟩, hsort; mstep hsRes => key2, hkey2; mstep hsRes => tbl', htbl'; mstep_ok hsRes
        obtain ⟨hP2, hsortLt, hsortSlot⟩ := hH.sort W { en1 with d := en.d } l sortV en2 hP1Rest.1 hlLt hsort
        have hP12 := PreservesEngine.trans hP1Rest hP2
        have hNewIO : InferOnlyPost W en2.s ROOT_ENV ty sortV := by
          refine ⟨hsortLt, fun s' _ hs' _ => .sort (slotVal_mono hs' hsortSlot), ?_⟩
          intro W' s' hW' hs' hCore' n Γ' ρ' ps₀ hnd₀ k ls σ e' T hΓ' hDen' hEnv' hTyp'
          obtain ⟨sub, get, hdenRoot, hsubRoot, _⟩ := hEnv'
          have hden0 := EnvDenotes.ofRoot hCore'; obtain ⟨rfl, rfl, _⟩ := EnvDenotes.functional hden0 hdenRoot
          obtain ⟨u', hDenL', hTyp'⟩ := hAnyW W' s' hW' (hP2.2.storeExt.trans hs') hCore' Γ' ρ' ps₀ hnd₀ ls σ e' T List.nil hΓ'
            ⟨NONE_U32, fun _ => none, hden0, hsubRoot, fun i hi => by omega⟩ (by rw [hsv0Val]; exact .nil) hDen' hTyp'
          exact ⟨.sort u', .sort (slotVal_mono hs' hsortSlot) hDenL', hTyp'⟩
        have hNewIF : ∀ W', WorldCompat W W' → ((scope = ANY_SCOPE ∧ W'.unsafe_ = false) ∨
            (scope ≠ 0#u32 ∧ scope ≠ ANY_SCOPE ∧ ScopeMatches en2.s scope W'.ps W'.unsafe_ W'.partial_)) →
            InferFullPost W' en2.s ROOT_ENV ty sortV := by
          intro W' hW' hScM
          refine ⟨hsortLt, fun s' _ hs' _ => .sort (slotVal_mono hs' hsortSlot), ?_⟩
          intro W'' s'' hW'' hps'' _ _ hs'' hCore'' n k Γ'' ρ'' σ hΓ'' hEnv'' _
          have hWW'' := hW'.trans hW''; obtain ⟨sub, get, hdenRoot, _, _⟩ := hEnv''
          have hden0 := EnvDenotes.ofRoot hCore''; obtain ⟨rfl, _, _⟩ := EnvDenotes.functional hden0 hdenRoot
          have hSubId'' : σ = (fun x => x.elim0) := funext fun x => x.elim0
          have hExistTyped : ∃ (e'' : Expr W''.ζ W''.ps.length 0) (T'' : Expr W''.ζ W''.ps.length n),
              ExprDenotes W''.E W''.K W''.B W''.nodes W''.srcLevels W''.ps W''.hnodup (varTele 0) (fun _ => none) ty e'' ∧
              (W''.E[Γ''] ⊢[W''.K] e''.subst σ : T'') := by
            obtain ⟨ext, hEnvC⟩ := hWW''.envExt
            rcases hScopeProp with rfl | ⟨rfl, _, hnp⟩
            · rcases hScM with ⟨habs, _⟩ | ⟨_, _, pv, hpv, hmem'⟩
              · exact absurd habs hen.1.scopeValid.2.1
              · obtain ⟨pv0, hpv0, hmem0⟩ := hP12.1.1.scopeValid.2.2
                have hpsEq : W''.ps = W.ps := hps''.trans (hpv.symm.trans ((hP12.1.1.store.scopesInv.2.1 _ _ en.scope hmem'
                  (by simpa [hP12.2.scopeEq] using hmem0)).1.trans hpv0))
                have hDenMap := ExprDenotes.mono_world_eval hEnvC hWW''.nodesExt hWW''.srcLevelsExt hen.2.2.1 hEval hDenTy
                have hTypMap : W''.E[.nil] ⊢[W''.K] ty'.map ext.sigs : .sort u := by
                  rw [W.hK] at hTypTy; rw [W''.hK]; exact DefeqR.map ext (fun _ _ _ => trivial) hTypTy
                have hCast : ∀ {ps₁ ps₂ : List U32} (hEq : ps₁ = ps₂) (hn₁ : ps₁.Nodup) (hn₂ : ps₂.Nodup)
                    (Γc : Ctx W''.ζ ps₁.length 0 n) (σc : Subst W''.ζ ps₁.length 0 n) (hΓc : CtxWFR W''.E W''.K Γc)
                    (eM : Expr W''.ζ ps₂.length 0) (uM : Level ps₂.length),
                    ExprDenotes W''.E W''.K W''.B W''.nodes W''.srcLevels ps₂ hn₂ (varTele 0) (fun _ => none) ty eM →
                    (W''.E[.nil] ⊢[W''.K] eM : .sort uM) →
                    ∃ (e'' : Expr W''.ζ ps₁.length 0) (T'' : Expr W''.ζ ps₁.length n),
                      ExprDenotes W''.E W''.K W''.B W''.nodes W''.srcLevels ps₁ hn₁ (varTele 0) (fun _ => none) ty e'' ∧
                      (W''.E[Γc] ⊢[W''.K] e''.subst σc : T'') := by
                  intro ps₁ ps₂ hEq hn₁ hn₂ Γc σc hΓc eM uM hdM htM; subst hEq
                  have hSubC : σc = (fun x => x.elim0) := funext fun x => x.elim0
                  refine ⟨eM, .sort uM, hdM, ?_⟩; rw [W''.hK] at htM hΓc ⊢
                  have hw : W''.E[Γc] ⊢ eM.wkClosed : (Expr.sort uM).wkClosed := htM.wkClosed
                  rw [Expr.wkClosed_eq_subst_elim0, Expr.wkClosed_sort] at hw; simpa [hSubC] using hw
                exact hCast hpsEq W''.hnodup W.hnodup Γ'' σ hΓ'' (ty'.map ext.sigs) u hDenMap hTypMap
            · obtain ⟨ty₀, hDen0, rfl⟩ := noParam_factor_eval hen.2.2.1 hEval hnp hDenTy
              have hTyp0 : W.E[.nil] ⊢[W.K] ty₀ : .sort (u{(fun _ => .zero : Param W.ps.length → Level 0)}) := by
                rw [W.hK] at hTypTy ⊢
                have hfn : ((Fin.elim0 : Param 0 → Level W.ps.length)){(fun _ => Level.zero : Param W.ps.length → Level 0)} = (Level.param : Param 0 → Level 0) :=
                  funext fun x => x.elim0
                simpa [hfn] using hTypTy.instLevel (fun _ => Level.zero : Param W.ps.length → Level 0)
              let fe0 : Param 0 → Level W''.ps.length := Fin.elim0
              have hTyp0Inst : W''.E[.nil] ⊢[W''.K] (ty₀.map ext.sigs){fe0} : .sort ((u{(fun _ => .zero : Param W.ps.length → Level 0)}){fe0}) := by
                rw [W.hK] at hTyp0; rw [W''.hK]; exact (DefeqR.map ext (fun _ _ _ => trivial) hTyp0).instLevel fe0
              refine ⟨(ty₀.map ext.sigs){fe0}, .sort ((u{(fun _ => .zero : Param W.ps.length → Level 0)}){fe0}),
                exprDenotes_nil_mono_inst hEnvC hWW''.nodesExt hWW''.srcLevelsExt hen.2.2.1 hEval hDen0, ?_⟩
              rw [W''.hK] at hTyp0Inst hΓ'' ⊢
              have hw : W''.E[Γ''] ⊢ ((ty₀.map ext.sigs){fe0}).wkClosed : (Expr.sort _).wkClosed := hTyp0Inst.wkClosed
              rw [Expr.wkClosed_eq_subst_elim0, Expr.wkClosed_sort] at hw; simpa [hSubId''] using hw
          obtain ⟨e'', T'', hDen'', hTyp''⟩ := hExistTyped
          obtain ⟨u'', hDenL'', hTypSort''⟩ := hAnyW W'' s'' hWW'' (hP2.2.storeExt.trans hs'') hCore'' Γ'' ρ'' W''.ps W''.hnodup
            Level.param σ e'' T'' List.nil hΓ'' ⟨NONE_U32, fun _ => none, hden0, Or.inl ⟨rfl, rfl, fun _ => rfl⟩, fun i hi => by omega⟩
            (by rw [hsv0Val]; exact .nil) hDen'' (by simpa [Expr.instL_param] using hTyp'')
          refine ⟨e'', .sort u'', hDen'', .sort (slotVal_mono hs'' hsortSlot) hDenL'', by simpa [Expr.instL_param] using hTypSort'',
            fun e₂ hDen₂ => by cases ExprDenotes.functional_projFree (hEval.projFree.mono_nodes hWW''.nodesExt) hDen'' hDen₂; simpa [Expr.instL_param] using hTypSort''⟩
        have hP3 := PreservesEngine.with_infer hP2.1 fun i hi hne => by
          rcases hH.tableInferInsert en2.s.infer tbl' ROOT_ENV ty key2 (sortV, scope) (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hkey2) htbl' i hi hne with
            ⟨hk0, hk1, hval⟩ | ⟨j, hj, hne0, hk0, hk1, hval⟩
          · rw [hk0, hk1, hval]
            exact ⟨hNewIO, fun _ h2 => hScopeProp.elim (fun h => let ⟨pv, _, hm⟩ := hP12.1.1.scopeValid.2.2; ⟨(pv, W.unsafe_, W.partial_), by simpa [h, hP12.2.scopeEq] using hm⟩) (fun h => absurd h.1 h2), hNewIF⟩
          · rw [← hk0, ← hk1, ← hval]; exact hP2.1.1.store.inferInv j hj hne0
        have hPAll := PreservesEngine.trans hP12 hP3
        refine ⟨hPAll, lt_of_lt_of_le hlLt (arenaExtends_len_le hP1Rest.1.1.store.uLevelsWF.mem hPAll.1.1.store.uLevelsWF.mem
          (hP2.2.storeExt.uLevelsExt.trans hP3.2.storeExt.uLevelsExt)), ty', u, hDenL.mono (hP2.2.storeExt.uLevelsExt.trans hP3.2.storeExt.uLevelsExt),
          ⟨hDenTy, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypTy,
           fun r' hr' => by cases ExprDenotes.functional_projFree hEval.projFree hDenTy hr'; simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypTy⟩⟩
      | Err f =>
        mstep hsRes => s2Res, hs2Res
        cases s2Res with
        | inr p2 =>
          have hP2 : p2 = (.Err f, { en1 with d := en.d }) := by
            cases f with
            | Diagnostic _ => mstep_contra hs2Res
            | Error e =>
              cases e with
              | Invalid _ => mstep_contra hs2Res
              | Unsupported _ => mstep_ok hs2Res; rfl
          subst hP2; mstep_ok hsRes; exact ⟨hP1Rest, hInPost⟩
        | inl err =>
          have herrEq : err = f := by
            cases f with
            | Diagnostic _ => mstep_ok hs2Res; rfl
            | Error e =>
              cases e with
              | Invalid _ => mstep_ok hs2Res; rfl
              | Unsupported _ => mstep_contra hs2Res
          subst herrEq
          mstep hsRes => ⟨rRetry, en2⟩, hinfR
          cases rRetry with
          | Err e =>
            mstep_ok hsRes
            obtain ⟨hP2, hIP2⟩ := (hC W).inferSpec { en1 with d := en.d } true ROOT_ENV ty hP1Rest.1 hP1Rest.1.1.store.envsNonEmpty.1
              (hP1Rest.2.envEq.symm ▸ hInfer) hNoFree (hP1Rest.2.envEq.symm ▸ hNoFut) (root_env_entries hP1Rest.1.1.store.toStoreCore ty)
              (.Err e) en2 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinfR)
            exact ⟨PreservesEngine.trans hP1Rest hP2, hIP2⟩
          | Ok vtR =>
            mstep hsRes => ⟨rSL, en3⟩, hslR; mstep hsRes => rOr, hrOr; mstep_ok hsRes
            obtain ⟨hP2, hPost2⟩ := hFallback { en1 with d := en.d } hP1Rest.1 hP1Rest.2.envEq rSL en3 (by simp [hinfR, hslR])
            refine ⟨PreservesEngine.trans hP1Rest hP2, ?_⟩
            rw [result_or_spec] at hrOr; mstep_ok hrOr
            cases rSL with
            | Ok l => exact hPost2
            | Err _ => exact hP2.2.envEq.symm ▸ hInPost.monoStore hP2.2.storeExt

/-! ### 9. `CheckValueSpec` (`call_mut_loop0_loop0`, `call_mut_loop0`, and `check_value`) -/

/-- Pure semantic prefix-chained domain obligation queue for `check_value`'s deferred domain checks. -/
private inductive CheckDomChain (W : EvalWorld) (s : Kernel.nbe.Store) :
    Prop → List (Kernel.nbe.V × Kernel.nbe.EnvId × U32) → Prop → Prop where
  | nil {acc : Prop} : CheckDomChain W s acc List.nil acc
  | cons {acc P final : Prop} {dv denv b1 : U32} {rest : List (Kernel.nbe.V × Kernel.nbe.EnvId × U32)} :
      (acc → ∃ (n : Nat) (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
        (A B : Expr W.ζ W.ps.length n) (uA uB : Level W.ps.length),
        CtxWFR W.E W.K Γ ∧ RepR W s Γ ρ dv A ∧ (W.E[Γ] ⊢[W.K] A : .sort uA) ∧
        EnvRepOn W s Γ ρ denv W.ps W.hnodup n Level.param Subst.id (fun _ => True) ∧
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele n) (fun _ => none) b1 B ∧
        (W.E[Γ] ⊢[W.K] B : .sort uB) ∧ ((W.E[Γ] ⊢[W.K] A ≡ B : .sort uA) → P)) →
      CheckDomChain W s (acc ∧ P) rest final →
      CheckDomChain W s acc ((dv, denv, b1) :: rest) final

private theorem CheckDomChain.mono {W s s'} (hse : StoreExtends s s') {acc final xs}
    (h : CheckDomChain W s acc xs final) : CheckDomChain W s' acc xs final := by
  induction h with
  | nil => exact .nil
  | cons hstep _ ih =>
    exact .cons (fun ha => let ⟨n, Γ, ρ, A, B, uA, uB, hΓ, hRA, hTA, hE, hDB, hTB, hI⟩ := hstep ha
      ⟨n, Γ, ρ, A, B, uA, uB, hΓ, hRA.mono hse, hTA, envRepOn_mono hse hE, hDB, hTB, hI⟩) ih

private theorem CheckDomChain.snoc {W s acc final P xs dv denv b1}
    (h : CheckDomChain W s acc xs final)
    (hstep : final → ∃ (n : Nat) (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
      (A B : Expr W.ζ W.ps.length n) (uA uB : Level W.ps.length),
      CtxWFR W.E W.K Γ ∧ RepR W s Γ ρ dv A ∧ (W.E[Γ] ⊢[W.K] A : .sort uA) ∧
      EnvRepOn W s Γ ρ denv W.ps W.hnodup n Level.param Subst.id (fun _ => True) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele n) (fun _ => none) b1 B ∧
      (W.E[Γ] ⊢[W.K] B : .sort uB) ∧ ((W.E[Γ] ⊢[W.K] A ≡ B : .sort uA) → P)) :
    CheckDomChain W s acc (xs ++ [(dv, denv, b1)]) (final ∧ P) := by
  induction h with | nil => exact .cons hstep .nil | cons hs _ ih => exact .cons hs (ih hstep)

/-- Semantic context for `call_mut_loop0_loop0` (placed under `rOut = .Ok true →` so a single
loop proof covers both preservation and soundness, eliminating `check_value_loop0_loop0_pres`). -/
private structure CheckValInnerSem (W : EvalWorld) (en : Kernel.nbe.Engine) (i1 vt ei : U32)
    (items : List (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
    {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k))
    (T_v TB : Expr W.ζ W.ps.length k) (uB : Level W.ps.length) (acc final : Prop) : Prop where
  ctxWF : CtxWFR W.E W.K Γ
  repTv : RepR W en.s Γ ρ vt T_v
  typTv : ∃ S, W.E[Γ] ⊢[W.K] T_v : S
  envRep : EnvRepOn W en.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (fun _ => True)
  denTB : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i1 TB
  typTB : final → W.E[Γ] ⊢[W.K] TB : .sort uB
  accHold : acc
  chain : CheckDomChain W en.s acc items final

private theorem check_value_loop0_loop0_spec (hC : ∀ W, MutualContract W) :
    ∀ (W : EvalWorld) (iter : core.slice.iter.Iter (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (en : Kernel.nbe.Engine) (i i1 i2 : U32) (b : Bool) (ei : Kernel.nbe.EnvId)
      (sv : smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (vt : Kernel.nbe.V) (e1 : Kernel.env.Environment) (c : Kernel.synthetic.Context)
      (s : Slice Kernel.expr_ast.Node) (s1 : Slice Kernel.scope_backend.Meta)
      (e2 : Kernel.env.Environment) (c1 : Kernel.synthetic.Context),
      SliceEngineWF W en → vt.val < en.s.vals.val.length → ei.val < en.s.envs.val.length →
      EvalGuard W en.env i1 →
      (∀ t ∈ iter.slice.val.drop iter.i,
        t.1.val < en.s.vals.val.length ∧ t.2.1.val < en.s.envs.val.length ∧ EvalGuard W en.env t.2.2) →
      ∀ res, Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0_loop0
        iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 = Result.ok res →
        let (rOut, enOut) := match res with | Sum.inl p => p | Sum.inr p => p
        PreservesEngine W en enOut ∧ (∀ f, rOut = .Err f → FailureWF W enOut.env enOut.s f) ∧
        (rOut = .Ok true → ∀ {k} Γ ρ T_v TB uB acc final,
          CheckValInnerSem W en i1 vt ei (iter.slice.val.drop iter.i) (k := k) Γ ρ T_v TB uB acc final →
          final ∧ (W.E[Γ] ⊢[W.K] T_v ≡ TB : .sort uB)) := by
  loop_induct Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0_loop0
  intro rec ih W iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 hen hvtLt heiLt hEv1 hItemsWF res hrun
  mstep hrun => ⟨o, iter1⟩, hnext; unfold core.slice.iter.IteratorSliceIter.next at hnext; split at hnext
  · next hlt =>
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    have hdrop := List.drop_eq_getElem_cons hlt
    rcases hEl : iter.slice.val[iter.i]'hlt with ⟨dv, denv, b1⟩
    have hSl : iter.slice[iter.i]'hlt = (dv, denv, b1) := hEl; rw [hSl] at hrun
    obtain ⟨hdvLt, hdenvLt, hEvB1⟩ := hItemsWF (dv, denv, b1) (by rw [hdrop, hEl]; exact List.mem_cons_self ..)
    mstep hrun => ⟨rEv, en3⟩, hev; mstep hrun => s2Res, hs2Res
    obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec en denv b1 hen hdenvLt hEvB1.eval hEvB1.noFree hEvB1.noFuture rEv en3 hev
    cases rEv with
    | Err f => mstep_ok hs2Res; mstep_ok hrun; exact ⟨hP3, fun _ h => by cases core.result.Result.Err.inj h; exact hEvP, fun h => by cases h⟩
    | Ok valB1 =>
      mstep hs2Res => ⟨rCv, en4⟩, hcv; mstep hs2Res => s3Res, hs3Res
      obtain ⟨hP4, hCvP⟩ := (hC W).convTypesSpec en3 dv valB1 hP3.1 (lt_of_lt_of_le hdvLt hP3.2.storeExt.valsLen) hEvP.1 rCv en4 hcv
      have hP34 := PreservesEngine.trans hP3 hP4
      have hs23 : s2Res = s3Res := by cases s3Res <;> exact (Result.ok_injective hs2Res).symm
      subst hs23
      cases rCv with
      | Err f => mstep_ok hs3Res; mstep_ok hrun; exact ⟨hP34, fun _ h => by cases core.result.Result.Err.inj h; exact hCvP, fun h => by cases h⟩
      | Ok okB =>
        cases okB with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3Res; mstep_ok hs3Res; mstep_ok hrun
          exact ⟨hP34, (fun _ h => nomatch h), (fun h => nomatch h)⟩
        | true =>
          simp only [↓reduceIte] at hs3Res; mstep_ok hs3Res
          obtain ⟨hPRec, hErrRec, hSemRec⟩ := ih W { iter with i := iter.i + 1 } en4 i i1 i2 b ei sv vt e1 c s s1 e2 c1 hP4.1
            (lt_of_lt_of_le hvtLt hP34.2.storeExt.valsLen) (lt_of_lt_of_le heiLt hP34.2.storeExt.envsLen) (hEv1.monoEnv hP34.2.envEq)
            (fun t ht => let ⟨a, b', g⟩ := hItemsWF t (by rw [hdrop]; exact List.mem_cons_of_mem _ ht)
              ⟨lt_of_lt_of_le a hP34.2.storeExt.valsLen, lt_of_lt_of_le b' hP34.2.storeExt.envsLen, g.monoEnv hP34.2.envEq⟩) res hrun
          refine ⟨PreservesEngine.trans hP34 hPRec, hErrRec, fun htrue k Γ ρ T_v TB uB acc final hSem => ?_⟩
          have hCh := hSem.chain; rw [hdrop, hEl] at hCh
          cases hCh with
          | @cons _ P _ _ _ _ _ hstep hRest =>
            have hP : P := by
              obtain ⟨n0, Γ0, ρ0, A0, B0, uA0, uB0, hΓ0, hRA0, hTA0, hE0, hDB0, hTB0, hImp0⟩ := hstep hSem.accHold
              obtain ⟨B0', hRB0', hB0Eq, hTB0', _⟩ := eval_sort_eq (WorldCompat.refl W) hP4.2.storeExt hP4.1.1.store.toStoreCore hΓ0
                (envRepOn_mono hP34.2.storeExt hE0) hDB0 (by simpa [Expr.instL_param, Expr.subst_id] using hTB0) hEvP
              have hB0Eq' : W.E[Γ0] ⊢[W.K] B0 ≡ B0' : .sort uB0 := by simpa [Expr.instL_param, Expr.subst_id] using hB0Eq
              have hAB' := hCvP rfl W en4.s (WorldCompat.refl W) (StoreExtends.refl _) hP4.1.1.store.toStoreCore
                Γ0 ρ0 A0 B0' (.sort uA0) (.sort uB0) hΓ0 (hRA0.mono hP34.2.storeExt) hRB0' hTA0 hTB0'
              rw [W.hK] at hΓ0 hAB' hB0Eq' hTB0'
              obtain rfl := TypeEq.sort_inj W.hE hΓ0 (Defeq.uniqTy W.hE hΓ0 hAB'.right hTB0')
              exact hImp0 (by rw [W.hK]; exact hAB'.trans hB0Eq'.symm)
            exact hSemRec htrue Γ ρ T_v TB uB (acc ∧ P) final
              ⟨hSem.ctxWF, hSem.repTv.mono hP34.2.storeExt, hSem.typTv, envRepOn_mono hP34.2.storeExt hSem.envRep,
                hSem.denTB, hSem.typTB, ⟨hSem.accHold, hP⟩, hRest.mono hP34.2.storeExt⟩
  · next hge =>
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    have hdrop : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using Nat.not_lt.mp hge)
    mstep hrun => ⟨rEv, en3⟩, hev
    obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec en ei i1 hen heiLt hEv1.eval hEv1.noFree hEv1.noFuture rEv en3 hev
    cases rEv with
    | Err f => mstep_ok hrun; exact ⟨hP3, fun _ h => by cases core.result.Result.Err.inj h; exact hEvP, fun h => by cases h⟩
    | Ok valTB =>
      mstep hrun => ⟨rCv, en4⟩, hcv; mstep_ok hrun
      obtain ⟨hP4, hCvP⟩ := (hC W).convTypesSpec en3 vt valTB hP3.1 (lt_of_lt_of_le hvtLt hP3.2.storeExt.valsLen) hEvP.1 rCv en4 hcv
      have hP34 := PreservesEngine.trans hP3 hP4
      cases rCv with
      | Err f => exact ⟨hP34, (fun _ h => by cases core.result.Result.Err.inj h; exact hCvP), (fun h => nomatch h)⟩
      | Ok okB =>
        refine ⟨hP34, (fun _ h => nomatch h), fun htrue k Γ ρ T_v TB uB acc final hSem => ?_⟩
        have hCh := hSem.chain; rw [hdrop] at hCh; cases hCh
        refine ⟨hSem.accHold, ?_⟩
        obtain ⟨TB', hRTB', hTBEq, hTTB', _⟩ := eval_sort_eq (WorldCompat.refl W) hP4.2.storeExt hP4.1.1.store.toStoreCore hSem.ctxWF
          (envRepOn_mono hP34.2.storeExt hSem.envRep) hSem.denTB (by simpa [Expr.instL_param, Expr.subst_id] using hSem.typTB hSem.accHold) hEvP
        have hTBEq' : W.E[Γ] ⊢[W.K] TB ≡ TB' : .sort uB := by simpa [Expr.instL_param, Expr.subst_id] using hTBEq
        obtain ⟨S_v, hTvS⟩ := hSem.typTv
        have hTvEqTB' := hCvP (core.result.Result.Ok.inj htrue) W en4.s (WorldCompat.refl W) (StoreExtends.refl _) hP4.1.1.store.toStoreCore
          Γ ρ T_v TB' S_v (.sort uB) hSem.ctxWF (hSem.repTv.mono hP34.2.storeExt) hRTB' hTvS hTTB'
        have hΓ := hSem.ctxWF; rw [W.hK] at hΓ hTvEqTB' hTBEq' hTTB' ⊢
        obtain ⟨_, hSvEq⟩ := (Defeq.uniqTy W.hE hΓ hTvEqTB'.right hTTB').sort_uniq W.hE hΓ
        exact (hSvEq.defeqDF hTvEqTB').trans hTBEq'.symm

/-- Semantic context for `call_mut_loop0` (placed under `r = .Ok true →` so one loop proof covers
both well-typed and ill-typed targets, eliminating `check_value_loop0_pres`). -/
private structure CheckValOuterSem (W : EvalWorld) (en : Kernel.nbe.Engine) (i1 : U32) (b : Bool)
    (ei : U32) (items : List (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
    {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k))
    (TB : Expr W.ζ W.ps.length k) (uB : Level W.ps.length) (final : Prop) : Prop where
  loopEnv : LoopEnv W en ei Γ ρ
  denTB : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i1 TB
  typTB : final → W.E[Γ] ⊢[W.K] TB : .sort uB
  bFinal : b = true → final
  chain : CheckDomChain W en.s True items final

private theorem check_value_loop0_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (i i1 i2 : U32) (b : Bool) (ei : Kernel.nbe.EnvId)
      (sv : smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (e1 : Kernel.env.Environment) (c : Kernel.synthetic.Context),
      SliceEngineWF W en → ei.val < en.s.envs.val.length → EnvAllVars en.s ei →
      InferGuard W en.env i → EvalGuard W en.env i1 →
      (∀ t ∈ sv.data.val, t.1.val < en.s.vals.val.length ∧ t.2.1.val < en.s.envs.val.length ∧ EvalGuard W en.env t.2.2) →
      ∀ r en' i' i1' b' ei' sv',
        Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0
          en i i1 i2 b ei sv e1 c = Result.ok (r, en', i', i1', b', ei', sv') →
        PreservesEngineAnyD W en en' ∧ (∀ f, r = .Err f → FailureWF W en'.env en'.s f) ∧
        (r = .Ok true → ∀ {k} Γ ρ TB uB final,
          CheckValOuterSem W en i1 b ei sv.data.val (k := k) Γ ρ TB uB final →
          final ∧ ∃ v' : Expr W.ζ W.ps.length k,
            ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i v' ∧
            (W.E[Γ] ⊢[W.K] v' : TB)) := by
  loop_induct Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0
  intro rec ih W en i i1 i2 b ei sv e1 c hen heiLt hAllVars hInfI hEvI1 hSvWF r en' i' i1' b' ei' sv' hrun
  mview_node hrun => nV, hNodeV; mview_node hrun => nT, hNodeT; mstep hrun => sRes, hsRes
  cases sRes with
  | inl _ =>
    mstep hrun => ⟨rInf, en2⟩, hinf
    obtain ⟨hP2, hIP2⟩ := (hC W).inferSpec en true ei i hen heiLt hInfI.infer hInfI.noFree hInfI.noFuture hAllVars.toStepOneEnvEntries rInf en2 hinf
    cases rInf with
    | Err f => mstep_ok hrun; exact ⟨hP2.toAnyD, fun _ h => by cases core.result.Result.Err.inj h; exact hIP2, fun h => by cases h⟩
    | Ok vt =>
      obtain ⟨hIO, hIF⟩ := hIP2; mstep hrun => iter, hiter; mstep hrun => s1Res, hs1Res
      have hiterEq : iter = { slice := sv.data.slice, i := 0 } := by
        unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter at hiter
        simpa [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, core.slice.Slice.iter] using (Result.ok_injective hiter).symm
      subst hiterEq
      obtain ⟨hPL, hErrL, hSemL⟩ := check_value_loop0_loop0_spec hC W { slice := sv.data.slice, i := 0 } en2 i i1 i2 b ei sv vt e1 c
        en.nodes en.meta en.env en.context hP2.1 hIO.1 (lt_of_lt_of_le heiLt hP2.2.storeExt.envsLen) (hEvI1.monoEnv hP2.2.envEq)
        (fun t ht => let ⟨a, b', g⟩ := hSvWF t (by rw [List.drop_zero] at ht; exact ht)
          ⟨lt_of_lt_of_le a hP2.2.storeExt.valsLen, lt_of_lt_of_le b' hP2.2.storeExt.envsLen, g.monoEnv hP2.2.envEq⟩) s1Res hs1Res
      have hCase : ∀ p : (core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine,
          (r, en') = p → s1Res = Sum.inl p ∨ s1Res = Sum.inr p →
          PreservesEngineAnyD W en en' ∧ (∀ f, r = .Err f → FailureWF W en'.env en'.s f) ∧
          (r = .Ok true → ∀ {k} Γ ρ TB uB final, CheckValOuterSem W en i1 b ei sv.data.val (k := k) Γ ρ TB uB final →
            final ∧ ∃ v' : Expr W.ζ W.ps.length k,
              ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i v' ∧ (W.E[Γ] ⊢[W.K] v' : TB)) := by
        intro ⟨r1, e3⟩ hp hs; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        have hP2L : PreservesEngine W en en' := by rcases hs with rfl | rfl <;> exact PreservesEngine.trans hP2 hPL
        have hErr : ∀ f, r = .Err f → FailureWF W en'.env en'.s f := by rcases hs with rfl | rfl <;> exact hErrL
        refine ⟨hP2L.toAnyD, hErr, fun htrue k Γ ρ TB uB final hSem => ?_⟩
        have hΓ := hSem.loopEnv.ctxWF
        obtain ⟨v', T_v, hDenV, hRepTv, hTypV, _⟩ := (hIF rfl).2.2 W en2.s (WorldCompat.refl W) rfl rfl rfl (StoreExtends.refl _)
          hP2.1.1.store.toStoreCore Γ ρ Subst.id hΓ (envRepOn_mono hP2.2.storeExt hSem.loopEnv.rep).weaken (envTypedOn_id hΓ _)
        rw [Expr.subst_id] at hTypV
        have hTypTv : ∃ S, W.E[Γ] ⊢[W.K] T_v : S := by rw [W.hK] at hTypV ⊢; obtain ⟨lS, hTS⟩ := hTypV.regular; exact ⟨.sort lS, hTS⟩
        have hISem : CheckValInnerSem W en2 i1 vt ei (sv.data.slice.val.drop 0) Γ ρ T_v TB uB True final :=
          ⟨hΓ, hRepTv, hTypTv, envRepOn_mono hP2.2.storeExt hSem.loopEnv.rep, hSem.denTB, hSem.typTB, trivial,
            by rw [List.drop_zero]; exact hSem.chain.mono hP2.2.storeExt⟩
        obtain ⟨hFin, hEqTv⟩ : final ∧ (W.E[Γ] ⊢[W.K] T_v ≡ TB : .sort uB) := by
          rcases hs with rfl | rfl <;> exact hSemL htrue Γ ρ T_v TB uB True final hISem
        exact ⟨hFin, v', hDenV, by rw [W.hK] at hTypV hEqTv ⊢; exact hEqTv.defeqDF hTypV⟩
      cases s1Res with
      | inl p => rcases p with ⟨r1, e3⟩; mstep_ok hrun; exact hCase (r1, e3) rfl (Or.inl rfl)
      | inr p => rcases p with ⟨r1, e3⟩; mstep_ok hrun; exact hCase (r1, e3) rfl (Or.inr rfl)
  | inr s1Res =>
    -- Single unified characterization of the `Lam a body` / `Pi b1 tb` arm (both error and recursive step)!
    cases nV with | Lam a body => _ | _ => mstep_contra hsRes
    cases nT with | Pi b1 tb => _ | _ => mstep_contra hsRes
    have hEvA := hInfI.lamDomEval hNodeV; have hInfA := hInfI.lamDom hNodeV; have hInfB := hInfI.lamBody hNodeV
    have hEvB1 := hEvI1.piDom hNodeT; have hEvTB := hEvI1.piBody hNodeT
    mstep_skip 2 hsRes; msplit_if hsRes as hlim
    · mstep_skip hsRes; mstep hsRes => f, hf; mstep_ok hsRes; mstep_ok hrun
      exact ⟨PreservesEngineAnyD.refl hen, fun _ h => by cases core.result.Result.Err.inj h; exact failure_of_err_wf hf, fun h => by cases h⟩
    · mstep hsRes => s1v, hs1v; mstep hsRes => s2v, hs2v
      have hs2P : match s2v with
          | Sum.inr tup => PreservesEngine W en tup.2.1 ∧ (∀ f, tup.1 = .Err f → FailureWF W tup.2.1.env tup.2.1.s f) ∧ tup.1 ≠ .Ok true
          | Sum.inl e2 => PreservesEngine W en e2 ∧
              ((b = true ∧ a = b1 ∧ e2 = en) ∨ ∃ vt0 lA, InferFullPost W e2.s ei a vt0 ∧ SortLevelPost W e2.s vt0 lA) := by
        cases s1v with
        | inr e2' =>
          mstep_ok hs2v
          msplit_if hs1v as hb; msplit_if hs1v as hne; mstep_ok hs1v
          exact ⟨PreservesEngine.refl hen, Or.inl ⟨hb, UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne), rfl⟩⟩
        | inl _ =>
          mstep hs2v => ⟨r0, e2'⟩, hinf
          obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ei a hen heiLt hInfA.infer hInfA.noFree hInfA.noFuture hAllVars.toStepOneEnvEntries r0 e2' hinf
          cases r0 with
          | Err f => mstep_ok hs2v; exact ⟨hP1, fun _ h => by cases core.result.Result.Err.inj h; exact hIP1, by intro h; cases h⟩
          | Ok vt0 =>
            mstep hs2v => ⟨r1, e3'⟩, hssl
            obtain ⟨hP2, hSL2⟩ := (hC W).sourceSortLevelSpec e2' vt0 ei a hP1.1 hIP1.1.1 (lt_of_lt_of_le heiLt hP1.2.storeExt.envsLen) r1 e3' hssl
            have hP12 := PreservesEngine.trans hP1 hP2
            cases r1 with
            | Err f => mstep_ok hs2v; exact ⟨hP12, fun _ h => by cases core.result.Result.Err.inj h; exact hSL2, by intro h; cases h⟩
            | Ok lA => mstep_ok hs2v; exact ⟨hP12, Or.inr ⟨vt0, lA, (hIP1.2 rfl).mono hP2.2.storeExt, hSL2⟩⟩
      cases s2v with
      | inr tup =>
        mstep_ok hsRes; rcases tup with ⟨rE, enE, _, _, _, _, _⟩; mstep_ok hrun
        exact ⟨hs2P.1.toAnyD, hs2P.2.1, fun h => (hs2P.2.2 h).elim⟩
      | inl e2 =>
        obtain ⟨hP2, hDomInfo⟩ := hs2P
        mstep hsRes => ⟨rEv, e3⟩, hev
        obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec e2 ei a hP2.1 (lt_of_lt_of_le heiLt hP2.2.storeExt.envsLen)
          (hP2.2.envEq.symm ▸ hEvA.eval) hEvA.noFree (hP2.2.envEq.symm ▸ hEvA.noFuture) rEv e3 hev
        have hP23 := PreservesEngine.trans hP2 hP3
        cases rEv with
        | Err f => mstep_ok hsRes; mstep_ok hrun; exact ⟨hP23.toAnyD, fun _ h => by cases core.result.Result.Err.inj h; exact hEvP, fun h => by cases h⟩
        | Ok vA =>
          mstep hsRes => ⟨b2, sv1⟩, hbsv; mstep hsRes => ⟨x, e4⟩, hfr; mstep hsRes => i5, hi5; mstep hsRes => ⟨ei1, e5⟩, hextEnv; mstep_ok hsRes
          obtain ⟨hP4, hxLt, hxSlot, _⟩ := hH.fresh W e3 e3.d vA x e4 hP3.1 hEvP.1 hfr
          have hP24 := PreservesEngine.trans hP23 hP4
          obtain ⟨hP5, hei1Lt, hei1Den⟩ := hH.extend W { e4 with d := i5 } ei x ei1 e5 hP4.1.withD
            (lt_of_lt_of_le heiLt hP24.2.storeExt.envsLen) hxLt hextEnv
          have hP25 : PreservesEngineAnyD W en e5 := PreservesEngineAnyD.trans hP24.toAnyD ⟨hP5.1, hP5.2.toAnyD.withD_left⟩
          have hse25 := hP25.2.storeExt; have hse35 := hP4.2.storeExt.trans hP5.2.storeExt
          have hxSlot5 : slotVal e5.s x = some (.Neutral (.Var en.d vA) 0#u32) := by rw [← hP23.2.dEq]; exact slotVal_mono hP5.2.storeExt hxSlot
          have hAllVars1 := EnvAllVars.snoc_var hP5.1.1.store.toStoreCore (lt_of_lt_of_le heiLt hse25.envsLen)
            (hAllVars.mono hen.1.store.toStoreCore hse25 heiLt) hxSlot5 hei1Den
          have hSv1Info : (a ≠ b1 ∧ b2 = false ∧ sv1.data.val = sv.data.val ++ [(vA, ei, b1)]) ∨ (a = b1 ∧ b2 = b ∧ sv1 = sv) := by
            msplit_if hbsv as hne
            · mstep hbsv => sv2, hsv2; mstep_ok hbsv
              exact Or.inl ⟨fun h => by simp [h] at hne, rfl, smallvec_push_val hsv2⟩
            · mstep_ok hbsv; exact Or.inr ⟨UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne), rfl, rfl⟩
          have hSvWF1 : ∀ t ∈ sv1.data.val, t.1.val < e5.s.vals.val.length ∧ t.2.1.val < e5.s.envs.val.length ∧ EvalGuard W e5.env t.2.2 := by
            intro t ht; rcases hSv1Info with ⟨_, _, heq⟩ | ⟨_, _, rfl⟩
            · rw [heq] at ht; rcases List.mem_append.mp ht with h1 | h2
              · obtain ⟨u1, u2, g⟩ := hSvWF t h1; exact ⟨lt_of_lt_of_le u1 hse25.valsLen, lt_of_lt_of_le u2 hse25.envsLen, g.monoEnv hP25.2.envEq⟩
              · rw [List.mem_singleton.mp h2]; exact ⟨lt_of_lt_of_le hEvP.1 hse35.valsLen, lt_of_lt_of_le heiLt hse25.envsLen, hEvB1.monoEnv hP25.2.envEq⟩
            · obtain ⟨u1, u2, g⟩ := hSvWF t ht; exact ⟨lt_of_lt_of_le u1 hse25.valsLen, lt_of_lt_of_le u2 hse25.envsLen, g.monoEnv hP25.2.envEq⟩
          obtain ⟨hPRec, hErrRec, hSemRec⟩ := ih W e5 body tb i2 b2 ei1 sv1 e1 c hP5.1 hei1Lt hAllVars1
            (hInfB.monoEnv hP25.2.envEq) (hEvTB.monoEnv hP25.2.envEq) hSvWF1 r en' i' i1' b' ei' sv' hrun
          refine ⟨PreservesEngineAnyD.trans hP25 hPRec, hErrRec, fun htrue k Γ ρ TB uB final hSem => ?_⟩
          cases hSem.denTB with
          | @pi _ _ _ _ _ _ _ B1' TB' hnT'' hDenB1 hDenTB' =>
            cases Option.some.inj (hNodeT.symm.trans hnT'')
            have hΓ := hSem.loopEnv.ctxWF; have hEnv5 := envRepOn_mono hse25 hSem.loopEnv.rep
            have ⟨A', uA, hDenA, hTypA⟩ : ∃ A' uA,
                ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) a A' ∧ (W.E[Γ] ⊢[W.K] A' : .sort uA) := by
              rcases hDomInfo with ⟨hb, rfl, _⟩ | ⟨vt0, lA, hIF0, hSL0⟩
              · have hPiTyp := hSem.typTB (hSem.bFinal hb); rw [W.hK] at hPiTyp; obtain ⟨⟨u1, h1⟩, _⟩ := hPiTyp.forallE_inv
                exact ⟨B1', u1, hDenB1, by rw [W.hK]; exact h1⟩
              · obtain ⟨A', uA, _, hDenA, hTypA⟩ := inferFull_sortLevel_typed (hP3.2.storeExt.trans hse35)
                  (hP3.2.storeExt.trans hse35) hP5.1.1.store.toStoreCore hΓ hEnv5 hIF0 hSL0
                exact ⟨A', uA, hDenA, hTypA⟩
            obtain ⟨A'', hRepA'', hA'EqA'', hTypA'', _⟩ := eval_sort_eq (WorldCompat.refl W) hse35 hP5.1.1.store.toStoreCore hΓ hEnv5 hDenA
              (by simpa [Expr.instL_param, Expr.subst_id] using hTypA) hEvP
            have hA'EqA''_s : W.E[Γ] ⊢[W.K] A' ≡ A'' : .sort uA := by simpa [Expr.instL_param, Expr.subst_id] using hA'EqA''
            have hLE1 := hSem.loopEnv.pushBinder hP25 hP5.2.dEq (by rw [u32_add_one_val hi5, hP24.2.dEq]) hei1Lt
              (hEvP.2.1 e5.s en.d.val hse35 (envRigidsBelow_mono hse25 hSem.loopEnv.rigids)) hRepA'' hTypA'' hxSlot5 hei1Den
            have ⟨final', hFinImp, hb2Fin, hChain1⟩ : ∃ final', (final' → final ∧ (W.E[Γ] ⊢[W.K] A'' ≡ B1' : .sort uA)) ∧
                (b2 = true → final') ∧ CheckDomChain W e5.s True sv1.data.val final' := by
              rcases hSv1Info with ⟨_, rfl, heq⟩ | ⟨rfl, rfl, rfl⟩
              · refine ⟨final ∧ (W.E[Γ] ⊢[W.K] A'' ≡ B1' : .sort uA), id, fun h => Bool.noConfusion h, heq ▸ (hSem.chain.mono hse25).snoc fun hFin => ?_⟩
                have hPiTyp := hSem.typTB hFin; rw [W.hK] at hPiTyp; obtain ⟨⟨u1, h1⟩, _⟩ := hPiTyp.forallE_inv
                exact ⟨k, Γ, ρ, A'', B1', uA, u1, hΓ, hRepA'', hTypA'', hEnv5, hDenB1, by rw [W.hK]; exact h1, id⟩
              · cases ExprDenotes.functional_projFree hEvB1.eval.projFree hDenA hDenB1
                exact ⟨final, fun h => ⟨h, by rw [W.hK] at hA'EqA''_s ⊢; exact hA'EqA''_s.symm⟩, hSem.bFinal, hSem.chain.mono hse25⟩
            have ⟨u2, hTypTB2⟩ : ∃ u2, final' → W.E[Γ.snoc A''] ⊢[W.K] TB' : .sort u2 := by
              by_cases hf : final'
              · obtain ⟨hFin, hA''B1⟩ := hFinImp hf; have hPiTyp := hSem.typTB hFin; rw [W.hK] at hPiTyp
                obtain ⟨_, ⟨u2, hTB'⟩⟩ := hPiTyp.forallE_inv
                refine ⟨u2, fun _ => ?_⟩; rw [W.hK] at hΓ hA''B1 ⊢; exact (CtxConv.snoc (CtxConv.refl hΓ) (.ofDefEq hA''B1)).toLeft hTB'
              · exact ⟨.zero, fun h => absurd h hf⟩
            obtain ⟨hFin', vb', hDenVb, hTypVb⟩ := hSemRec htrue (Γ.snoc A'') (extendRigid ρ en.d.val) TB' u2 final'
              ⟨hLE1, ExprDenotes.retele_projFree hEvTB.eval.projFree (Ξ₂ := varTele (k + 1)) hDenTB', hTypTB2, hb2Fin, hChain1⟩
            obtain ⟨hFin, hA''B1⟩ := hFinImp hFin'
            have hPiTyp := hSem.typTB hFin
            refine ⟨hFin, .lam A' vb', .lam hNodeV hDenA (ExprDenotes.retele_projFree hInfB.infer.projFree (Ξ₂ := (varTele k).snocVar A') hDenVb), ?_⟩
            rw [W.hK] at hΓ hTypA hA'EqA''_s hA''B1 hTypVb hPiTyp ⊢
            have hTypVbA := (CtxConv.snoc (CtxConv.refl hΓ) (.ofDefEq hA'EqA''_s)).toLeft hTypVb
            obtain ⟨_, hTB'S⟩ := hTypVbA.regular; have hLamA : W.E[Γ] ⊢ .lam A' vb' : .forallE A' TB' := .lamDF hTypA hTB'S hTB'S hTypVbA hTypVbA
            have hA'B1 := hA'EqA''_s.trans hA''B1
            obtain ⟨⟨u1, hB1⟩, ⟨u2', hTB'⟩⟩ := hPiTyp.forallE_inv
            obtain rfl := TypeEq.sort_inj W.hE hΓ (Defeq.uniqTy W.hE hΓ hA'B1.right hB1)
            obtain rfl := TypeEq.sort_inj W.hE hΓ (Defeq.uniqTy W.hE hΓ (Defeq.forallEDF hB1 hTB' hTB') hPiTyp)
            exact (Defeq.forallEDF hA'B1 ((CtxConv.snoc (CtxConv.refl hΓ) (.ofDefEq hA'B1)).toLeft hTB') hTB').defeqDF hLamA
          | bound _ hn | free hn _ | sort hn _ | const hn _ _ _ _ | app hn _ _ | lam hn _ _
          | letE hn _ _ _ | natLit hn _ | strLit hn _ | proj hn _ _ _ _ _ _ _ _ _ =>
            cases hNodeT.symm.trans hn

/-- `CheckValueSpec W` derived from `StepOneContract` and `OutsideHelpers` (with `FailureWF` on `Err`
and a single unified `check_value_loop0_spec`). -/
theorem check_value_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) :
    CheckValueSpec W := by
  intro en value ty hen hInfVal hEvTy hnfVal hnfTy hfutVal hfutTy hclVal hclTy r en' hrun
  unfold Kernel.nbe.Engine.check_value at hrun
  mview_node hrun => nV, _; mview_node hrun => nT, _; mstep hrun => bLP, _
  cases bLP with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; mstep hrun => ⟨r0, en1⟩, hinf
    obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ROOT_ENV value hen hen.1.store.envsNonEmpty.1 hInfVal hnfVal hfutVal
      (root_env_entries hen.1.store.toStoreCore value) r0 en1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinf)
    cases r0 with | Err f => mstep_ok hrun; exact ⟨hP1, hIP1⟩ | Ok vt =>
    mstep hrun => ⟨r1, en2⟩, hev
    obtain ⟨hP2, hEvP⟩ := (hC W).evalSpec en1 ROOT_ENV ty hP1.1 hP1.1.1.store.envsNonEmpty.1
      (hP1.2.envEq.symm ▸ hEvTy) hnfTy (hP1.2.envEq.symm ▸ hfutTy) r1 en2 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hev)
    have hP12 := PreservesEngine.trans hP1 hP2
    cases r1 with | Err f => mstep_ok hrun; exact ⟨hP12, hEvP⟩ | Ok vTy =>
    obtain ⟨hP3, hCvP⟩ := (hC W).convTypesSpec en2 vt vTy hP2.1 (lt_of_lt_of_le hIP1.1.1 hP2.2.storeExt.valsLen) hEvP.1 r en' hrun
    have hP13 := PreservesEngine.trans hP12 hP3
    refine ⟨hP13, ?_⟩
    cases r with
    | Err f => exact hCvP
    | Ok b =>
      exact fun htrue => checkValuePost_of_infer_eval_conv hP13.1.1.store.toStoreCore
        ((hIP1.2 rfl).mono (hP2.2.storeExt.trans hP3.2.storeExt)) (hEvP.mono hP3.2.storeExt) (hCvP htrue)
  | true =>
    simp only [↓reduceIte] at hrun; mstep hrun => doms, hdoms
    mstep hrun => ⟨resC, c1, backC, _, _, _, _, _⟩, hcall
    unfold Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut at hcall
    mstep hcall => ⟨r0, e1', i3, i4, b1, ei1, sv1⟩, hlp0; mstep_ok hcall; mstep_ok hrun
    have hdomsVal : doms.data.val = [] := by mstep_ok hdoms; rfl
    obtain ⟨hPAny, hErr, hSem⟩ := check_value_loop0_spec hC hH W en value ty en.d true ROOT_ENV doms en.env en.context
      hen hen.1.store.envsNonEmpty.1 (EnvAllVars.root hen.1.store.toStoreCore) ⟨hInfVal, hnfVal, hfutVal⟩ ⟨hEvTy, hnfTy, hfutTy⟩
      (fun t ht => by rw [hdomsVal] at ht; cases ht) r0 e1' i3 i4 b1 ei1 sv1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hlp0)
    refine ⟨hPAny.withD_right_exact, ?_⟩
    cases r0 with
    | Err f => exact hErr f rfl
    | Ok b =>
      intro htrue ty' u hTR
      have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
      obtain ⟨hRootRep, hRootRig⟩ := root_env_rep hen.1.store.toStoreCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)
      have hRootRigD : EnvRigidsBelow en.s en.d.val ROOT_ENV := by
        cases hRootRig with | mk hd ha => exact .mk hd fun j u hu => valRigidsBelow_weaken (Nat.zero_le _) (ha j u hu)
      have hLE0 : LoopEnv W en ROOT_ENV (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none) :=
        ⟨hen, by rw [W.hK]; exact .nil, hen.1.store.envsNonEmpty.1, hRootRigD, EnvAllVars.root hen.1.store.toStoreCore, hSubId ▸ hRootRep⟩
      have hTyp0 : W.E[.nil] ⊢[W.K] ty' : .sort u := by
        simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTR.2.1
      obtain ⟨_, v', hDenV, hTypV⟩ := hSem (congrArg core.result.Result.Ok htrue) .nil (fun _ => none) ty' u True
        ⟨hLE0, hTR.1, fun _ => hTyp0, fun _ => trivial, by rw [hdomsVal]; exact .nil⟩
      exact ⟨v', hDenV, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypV,
        fun r' hr' => by cases ExprDenotes.functional_projFree hInfVal.projFree hDenV hr'; simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypV⟩

/-! ### 10. Complete Middle Link & Three-Row Final Theorem (with Compile-Time Binder Audit) -/

/-- Derives the full 18-specification bundle `StepOneOutsideSpecs W` from the 53 mutual step
obligations (`∀ W, StepOneSteps W`) and the 8 non-mutual leaf helpers (`OutsideHelpers`). -/
theorem stepOneOutsideSpecs_of_steps
    (hSteps : ∀ W, StepOneSteps W) (hH : OutsideHelpers) (W : EvalWorld) :
    StepOneOutsideSpecs W := by
  have hC : ∀ W', MutualContract W' := fun W' => eval_mutual_sound W' (hSteps W')
  have hExc : ∀ W', DiagnosticExceptionSpec W' := diagnostic_exception_spec hC hH
  have hLevEq : LevelEqSpec W := level_eq_spec W
  have hIsZero : IsLevelZeroSpec W := is_level_zero_spec hLevEq
  have hEvalT : EvalTermSpec W := eval_term_spec (hC W) (hExc W)
  have hInfT : InferTermSpec W := infer_term_spec (hC W) (hExc W)
  have hTyAg : TypesAgreeSpec W := types_agree_spec (hC W) (hExc W)
  have hQuote : QuoteSpec W := quote_spec hC hH W
  have hQuoteB : QuoteBodySpec W := quote_body_spec hC hH W
  have hRB : ReadBackSpec W := read_back_spec hQuote hExc
  have hTele : CheckTelescopeSpec W := check_telescope_spec hC hH W
  have hDeclTy : CheckDeclTypeSpec W := check_decl_type_spec hTele (hExc W)
  have hVal : CheckValueSpec W := check_value_spec hC hH W
  have hDeclVal : CheckDeclValueSpec W := check_decl_value_spec hVal (hExc W)
  have hTyped : CheckTypedSpec W := check_typed_spec hDeclTy hIsZero hDeclVal
    (fun W' => infer_term_spec (hC W') (hExc W'))
    (fun W' => eval_term_spec (hC W') (hExc W'))
    (fun W' => types_agree_spec (hC W') (hExc W'))
    (fun W' => read_back_spec (quote_spec hC hH W') hExc)
  have hEngNew : EngineNewSpec W := engine_new_spec W
  have hLimRec : LimitRecursionSpec W := limit_recursion_spec W
  exact {
    engineNew := hEngNew, limitRecursion := hLimRec, checkConstant := check_constant_spec W,
    substRoot := subst_root_spec W, levelEq := hLevEq, isLevelZero := hIsZero,
    evalTerm := hEvalT, inferTerm := hInfT, typesAgree := hTyAg,
    quote := hQuote, quoteBody := hQuoteB, readBack := hRB,
    checkTelescope := hTele, checkDeclType := hDeclTy, checkValue := hVal,
    checkDeclValue := hDeclVal, checkTyped := hTyped,
    checkDecl := check_decl_spec hEngNew hLimRec hTyped
  }

/-- End-to-end three-row soundness theorem (`P`, `idProp`, `D`) directly from the 53 mutual step
obligations (`∀ W, StepOneSteps W`), the 8 non-mutual leaf helpers (`OutsideHelpers`), the initial
seed store invariant (`EvalWorld.seed t₀`), physical arena/AST/installation facts, and the three
returning `check_declaration` runs. All boundary worlds (`W₀`, `W₁`, `W₂`) and their `EnvWF`
derivations are constructed internally; zero `EvalWorld`, `EnvWF`, `EnvDeclSound`, `Defeq`,
`DefeqR`, `TypedRead`, `EntryWF`, or second `StoreInv` hypotheses appear in the binders. -/
theorem stepOne_threeRow_final
    {env : Kernel.env.Environment} {context : Kernel.synthetic.Context}
    {t₀ t₁ t₂ t₃ : Kernel.term.Terms}
    {store₀ store₁ store₂ store₃ : Kernel.nbe.Store}
    {dP dId dD : Kernel.env.Decl} {valId valD : U32}
    {lim₀ lim₁ lim₂ : Kernel.limits.Limits}
    {cP cId : U32} {occP occId : Occurrence}
    (hSteps : ∀ W, StepOneSteps W) (hH : OutsideHelpers)
    (hStore₀ : StoreInv (EvalWorld.seed t₀) store₀)
    (hSlice₀ : SliceStore (EvalWorld.seed t₀) env store₀)
    (hNodesWF₀ : InMemoryArenaWF t₀.scope.nodes)
    (hMetaArenaWF₀ : InMemoryArenaWF t₀.scope.meta)
    (hNodesMetaLen₀ : arenaLen t₀.scope.nodes = arenaLen t₀.scope.meta)
    (hLevWF₀ : LevelArenaWF t₀.u.levels)
    (hNodesLev₀ : NodesLevelsWF t₀)
    (hMetaWF₀ : MetaWF (EvalWorld.seed t₀))
    (hP_params : dP.params.val = []) (hP_unsafe : dP.unsafe_ = false)
    (hP_partial : dP.partial = false) (hP_kind : dP.kind = .Axiom)
    {lP : U32} (hP_ty : arenaCell t₀.scope.nodes dP.ty.val = some (.«Sort» lP))
    (hRunP : Kernel.check.check_declaration t₀ env context store₀ dP none false lim₀ = Result.ok (t₁, store₁, .Ok ()))
    (hEnvRowP : Kernel.env.Environment.get env cP = Result.ok (core.result.Result.Ok dP))
    (hId_params : dId.params.val = []) (hId_unsafe : dId.unsafe_ = false)
    (hId_partial : dId.partial = false) (hId_kind : ∃ v h, dId.kind = .Definition v h)
    {ePiDom ePiBody lPi₁ lPi₂ eLamDom eB0 lLam : U32}
    (hId_ty : arenaCell t₁.scope.nodes dId.ty.val = some (.Pi ePiDom ePiBody))
    (hId_tyDom : arenaCell t₁.scope.nodes ePiDom.val = some (.«Sort» lPi₁))
    (hId_tyBody : arenaCell t₁.scope.nodes ePiBody.val = some (.«Sort» lPi₂))
    (hId_val : arenaCell t₁.scope.nodes valId.val = some (.Lam eLamDom eB0))
    (hId_valDom : arenaCell t₁.scope.nodes eLamDom.val = some (.«Sort» lLam))
    (hId_valB0 : arenaCell t₁.scope.nodes eB0.val = some (.Bound 0#u32))
    (hRunId : Kernel.check.check_declaration t₁ env context store₁ dId (some valId) false lim₁ = Result.ok (t₂, store₂, .Ok ()))
    (hEnvRowId : Kernel.env.Environment.get env cId = Result.ok (core.result.Result.Ok dId))
    (hNeqC : cId ≠ cP) (hNeqOcc : occId ≠ occP)
    (hD_params : dD.params.val = []) (hD_unsafe : dD.unsafe_ = false) (hD_partial : dD.partial = false)
    {lD eIdC ePC : U32}
    (hD_ty : arenaCell t₂.scope.nodes dD.ty.val = some (.«Sort» lD))
    (hD_val : arenaCell t₂.scope.nodes valD.val = some (.App eIdC ePC))
    (hD_valF : arenaCell t₂.scope.nodes eIdC.val = some (.Const cId none))
    (hD_valA : arenaCell t₂.scope.nodes ePC.val = some (.Const cP none))
    (hRunD : Kernel.check.check_declaration t₂ env context store₂ dD (some valD) false lim₂ = Result.ok (t₃, store₃, .Ok ())) :
    let W₀ := EvalWorld.seed t₀
    ∃ (A_P : Expr W₀.ζ 0 0) (u_P : Level 0) (hA_P : W₀.E[.nil] ⊢ A_P : .sort u_P),
      let W₁ := W₀.snocConstWorld t₁ cP occP .axiom (.axiom A_P) (.axiom ⟨u_P, hA_P⟩) (fun _ => rfl)
      ∃ (A_Id : Expr W₁.ζ 0 0) (u_Id : Level 0) (v_Id : Expr W₁.ζ 0 0)
        (hA_Id : W₁.E[.nil] ⊢ A_Id : .sort u_Id) (hv_Id : W₁.E[.nil] ⊢ v_Id : A_Id),
        let W₂ := W₁.snocConstWorld t₂ cId occId .def (.def A_Id v_Id) (.def ⟨u_Id, hA_Id⟩ hv_Id) (fun _ => rfl)
        EnvWF W₁.E ∧ EnvWF W₂.E ∧ TermsPrefixStable t₀ t₃ ∧ StoreExtends store₀ store₃ ∧
        StoreInv (W₂.withArenas t₃) store₃ ∧ SliceStore (W₂.withArenas t₃) env store₃ ∧
        TypedRead W₀.E W₀.K W₀.B W₀.nodes W₀.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dP.ty A_P (.sort u_P) ∧
        TypedRead W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dId.ty A_Id (.sort u_Id) ∧
        TypedRead W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil .nil (fun _ => none) valId v_Id A_Id ∧
        (∃ (A_D : Expr W₂.ζ 0 0) (u_D : Level 0) (v_D : Expr W₂.ζ 0 0),
          TypedRead W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels List.nil List.nodup_nil .nil (fun _ => none) dD.ty A_D (.sort u_D) ∧
          TypedRead W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels List.nil List.nodup_nil .nil (fun _ => none) valD v_D A_D ∧
          (W₂.E[.nil] ⊢ A_D : .sort u_D) ∧ (W₂.E[.nil] ⊢ v_D : A_D)) :=
  stepOne_threeRow_assembly (stepOneOutsideSpecs_of_steps hSteps hH)
    hStore₀ hSlice₀ hNodesWF₀ hMetaArenaWF₀ hNodesMetaLen₀ hLevWF₀ hNodesLev₀ hMetaWF₀
    hP_params hP_unsafe hP_partial hP_kind hP_ty hRunP hEnvRowP
    hId_params hId_unsafe hId_partial hId_kind hId_ty hId_tyDom hId_tyBody hId_val hId_valDom hId_valB0 hRunId
    hEnvRowId hNeqC hNeqOcc hD_params hD_unsafe hD_partial hD_ty hD_val hD_valF hD_valA hRunD

private def auditBindersLoop (forbidden : List Lean.Name) :
    Lean.Expr → Nat → Lean.Elab.Command.CommandElabM Unit
  | Lean.Expr.forallE bname dom body _, storeInvCount => do
    if dom.isConstOf ``Probe.EvalWorld then
      throwError "Binder audit failed: binder `{bname}` has forbidden type `EvalWorld`"
    let consts := dom.getUsedConstants
    for bad in forbidden do
      if consts.contains bad then
        throwError "Binder audit failed: binder `{bname}` mentions forbidden constant `{bad}`"
    let nextCount := if consts.contains ``Probe.StoreInv then storeInvCount + 1 else storeInvCount
    auditBindersLoop forbidden body nextCount
  | _, storeInvCount => do
    if storeInvCount > 1 then
      throwError "Binder audit failed: `StoreInv` appears in {storeInvCount} binders (max 1 allowed)"

/-- Compile-time binder audit on `stepOne_threeRow_final`: fails the build if any binder has type
`EvalWorld`, if any binder mentions `EnvWF`, `EnvDeclSound`, `Defeq`, `DefeqR`, `TypedRead`,
`EntryWF`, or `ConstInstallFacts`, or if more than one binder mentions `StoreInv`. -/
elab "#audit_threeRow_final" : command => do
  let env ← Lean.getEnv
  let some ci := env.find? ``Probe.stepOne_threeRow_final
    | throwError "stepOne_threeRow_final not found"
  let forbidden : List Lean.Name := [
    ``Metalean.EnvWF, ``Probe.EnvDeclSound, ``Metalean.Defeq, ``Metalean.DefeqR,
    ``Leap.EndStatement.TypedRead, ``Metalean.EntryWF, ``Probe.ConstInstallFacts
  ]
  auditBindersLoop forbidden ci.type 0

set_option linter.hashCommand false in
#audit_threeRow_final

end Probe
