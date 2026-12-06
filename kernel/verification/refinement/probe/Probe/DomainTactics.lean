import Lean
import Probe.Assembly
import Probe.Tactics

/-!
# Probe Domain Tactics & Shared Engine/Store Lemmas

Reusable across `OutsideSpecs`, `OutsideHelpers`, `InitStore`, and all 53 step proofs:
1. Public engine/store preservation lemmas (`PreservesEngine`, `PreservesEngineAnyD`,
   `SliceEngineWF.withD`, `view_val_spec`, `view_node_spec`, `view_meta_spec`, `EnvAllVars`,
   `u32_add_one_val`, `smallvec_push_val`, `Expr.wkClosed_eq_subst_elim0`).
2. `store_ext` — BFS solver over `StoreExtends`, `ArenaExtends`, `TermsPrefixStable`,
   `PreservesEngine`, `PreservesEngineAnyD`, `EngineExtends`, `EngineExtendsAnyD`,
   engine field equalities (`.env`, `.d`, `.t`, `.scope`), length bounds, `slotVal_mono`,
   `EnvRigidsBelow`, `EnvRepOn`, `UnivDenotes`, `SliceEngineWF`, `StoreCore`,
   `StepOneEvalExpr`/`StepOneInferExpr`/`NoFutureRefs`, and `StepOneEnvEntries`.
3. `pres_done` — closes preservation and `Err`-branch goals in one step.
4. `mcall` / `mcall_ok` — peels a monadic bind, unifies a spec lemma against the call,
   auto-discharges side conditions with `assumption` / `store_ext`, and (for `mcall_ok`)
   splits `core.result.Result` and auto-closes the `Err` branch.
5. `mview_node` / `mview_val` / `mview_meta` — peels `Engine.view` + `View.{node,val,meta}`.
-/

open Lean Elab Tactic Meta
open Aeneas Aeneas.Std Aeneas.Std.Result
open Metalean KernelModel Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms
  Leap.Refinement.Models Probe Probe.Tactics

namespace Probe

/-! ### 1. Core Preservation, View, and Helper Lemmas -/

theorem TermsPrefixStable.refl (t : Kernel.term.Terms) : TermsPrefixStable t t :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem EngineExtends.toAnyD {e₁ e₂ : Kernel.nbe.Engine} (h : EngineExtends e₁ e₂) :
    EngineExtendsAnyD e₁ e₂ :=
  { tEq := h.tEq, nodesEq := h.nodesEq, metaEq := h.metaEq, envEq := h.envEq,
    paramsEq := h.paramsEq, unsafeEq := h.unsafeEq, scopeEq := h.scopeEq,
    depthEq := h.depthEq, depthLimitEq := h.depthLimitEq, firstTrialEq := h.firstTrialEq,
    localsEq := h.localsEq, storeExt := h.storeExt }

theorem EngineExtendsAnyD.refl (en : Kernel.nbe.Engine) : EngineExtendsAnyD en en :=
  (EngineExtends.refl en).toAnyD

theorem EngineExtendsAnyD.withD_right {e₁ e₂ : Kernel.nbe.Engine}
    (h : EngineExtendsAnyD e₁ e₂) : EngineExtends e₁ { e₂ with d := e₁.d } :=
  { tEq := h.tEq, nodesEq := h.nodesEq, metaEq := h.metaEq, envEq := h.envEq,
    paramsEq := h.paramsEq, unsafeEq := h.unsafeEq, scopeEq := h.scopeEq, dEq := rfl,
    depthEq := h.depthEq, depthLimitEq := h.depthLimitEq, firstTrialEq := h.firstTrialEq,
    localsEq := h.localsEq, storeExt := h.storeExt }

theorem EngineExtendsAnyD.withD_left {e₁ e₂ : Kernel.nbe.Engine} {d' : U32}
    (h : EngineExtendsAnyD { e₁ with d := d' } e₂) : EngineExtendsAnyD e₁ e₂ :=
  { tEq := h.tEq, nodesEq := h.nodesEq, metaEq := h.metaEq, envEq := h.envEq,
    paramsEq := h.paramsEq, unsafeEq := h.unsafeEq, scopeEq := h.scopeEq,
    depthEq := h.depthEq, depthLimitEq := h.depthLimitEq, firstTrialEq := h.firstTrialEq,
    localsEq := h.localsEq, storeExt := h.storeExt }

theorem EngineExtendsAnyD.trans {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁₂ : EngineExtendsAnyD e₁ e₂) (h₂₃ : EngineExtendsAnyD e₂ e₃) :
    EngineExtendsAnyD e₁ e₃ :=
  { tEq := h₂₃.tEq.trans h₁₂.tEq, nodesEq := h₂₃.nodesEq.trans h₁₂.nodesEq,
    metaEq := h₂₃.metaEq.trans h₁₂.metaEq, envEq := h₂₃.envEq.trans h₁₂.envEq,
    paramsEq := h₂₃.paramsEq.trans h₁₂.paramsEq, unsafeEq := h₂₃.unsafeEq.trans h₁₂.unsafeEq,
    scopeEq := h₂₃.scopeEq.trans h₁₂.scopeEq, depthEq := h₂₃.depthEq.trans h₁₂.depthEq,
    depthLimitEq := h₂₃.depthLimitEq.trans h₁₂.depthLimitEq,
    firstTrialEq := h₂₃.firstTrialEq.trans h₁₂.firstTrialEq,
    localsEq := h₂₃.localsEq.trans h₁₂.localsEq,
    storeExt := h₁₂.storeExt.trans h₂₃.storeExt }

theorem PreservesEngine.refl {W : EvalWorld} {en : Kernel.nbe.Engine} (h : SliceEngineWF W en) :
    PreservesEngine W en en :=
  ⟨h, EngineExtends.refl en⟩

theorem PreservesEngine.toAnyD {W : EvalWorld} {e₁ e₂ : Kernel.nbe.Engine}
    (h : PreservesEngine W e₁ e₂) : PreservesEngineAnyD W e₁ e₂ :=
  ⟨h.1, h.2.toAnyD⟩

theorem PreservesEngine.trans {W : EvalWorld} {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁₂ : PreservesEngine W e₁ e₂) (h₂₃ : PreservesEngine W e₂ e₃) :
    PreservesEngine W e₁ e₃ :=
  ⟨h₂₃.1, h₁₂.2.trans h₂₃.2⟩

theorem PreservesEngineAnyD.refl {W : EvalWorld} {en : Kernel.nbe.Engine} (h : SliceEngineWF W en) :
    PreservesEngineAnyD W en en :=
  ⟨h, EngineExtendsAnyD.refl en⟩

theorem PreservesEngineAnyD.trans {W : EvalWorld} {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁₂ : PreservesEngineAnyD W e₁ e₂) (h₂₃ : PreservesEngineAnyD W e₂ e₃) :
    PreservesEngineAnyD W e₁ e₃ :=
  ⟨h₂₃.1, h₁₂.2.trans h₂₃.2⟩

theorem SliceEngineWF.withD {W : EvalWorld} {en : Kernel.nbe.Engine} {d' : U32}
    (hen : SliceEngineWF W en) : SliceEngineWF W { en with d := d' } :=
  ⟨{ hen.1 with }, hen.2.1, hen.2.2⟩

theorem SliceEngineWF.withDepth {W : EvalWorld} {en : Kernel.nbe.Engine} {depth' : U32}
    (hen : SliceEngineWF W en) : SliceEngineWF W { en with depth := depth' } :=
  ⟨{ hen.1 with }, hen.2.1, hen.2.2⟩

theorem PreservesEngineAnyD.withD_left {W : EvalWorld} {e₁ e₂ : Kernel.nbe.Engine} {d' : U32}
    (h : PreservesEngineAnyD W { e₁ with d := d' } e₂) : PreservesEngineAnyD W e₁ e₂ :=
  ⟨h.1, h.2.withD_left⟩

theorem PreservesEngineAnyD.withD_right_exact {W : EvalWorld} {e₁ e₂ : Kernel.nbe.Engine}
    (h : PreservesEngineAnyD W e₁ e₂) : PreservesEngine W e₁ { e₂ with d := e₁.d } :=
  ⟨h.1.withD, h.2.withD_right⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hhd _ ih => exact .cons hhd ih

theorem EnvDenotes.ofRoot {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s) :
    EnvDenotes s ROOT_ENV 0 NONE_U32 (fun _ => none) := by
  obtain ⟨h0, hpar, _, hlen, hsub, hfs, hbase, hpr⟩ := hCore.envsNonEmpty
  have h1 := EnvDenotes.root (s := s) (id := ROOT_ENV) h0 hpar hlen hfs hbase hpr
  simpa [ROOT_ENV, hsub] using h1

/-- Every entry bound in `envId` is a fresh neutral variable with empty spine. -/
def EnvAllVars (s : Kernel.nbe.Store) (envId : U32) : Prop :=
  ∀ k sub get, EnvDenotes s envId k sub get →
    ∀ i u, get i = some u → ∃ lvl ty, slotVal s u = some (.Neutral (.Var lvl ty) 0#u32)

theorem EnvAllVars.root {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s) :
    EnvAllVars s ROOT_ENV := by
  intro k sub get hden i u hgu
  obtain ⟨_, _, hgetEq⟩ := EnvDenotes.functional hden (EnvDenotes.ofRoot hCore)
  rw [hgetEq] at hgu; cases hgu

theorem EnvAllVars.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} {envId : U32}
    (hCore : StoreCore W s) (hse : StoreExtends s s') (heLt : envId.val < s.envs.val.length)
    (h : EnvAllVars s envId) : EnvAllVars s' envId := by
  intro k sub get hden i u hgu
  obtain ⟨k0, sub0, get0, hden0⟩ := hCore.acyclic.2.1 envId heLt
  obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional (hden0.mono hse) hden
  obtain ⟨lvl, ty, hsl⟩ := h k0 sub0 get0 hden0 i u (by rw [hgetEq]; exact hgu)
  exact ⟨lvl, ty, slotVal_mono hse hsl⟩

theorem EnvAllVars.snoc_var {W : EvalWorld} {s : Kernel.nbe.Store}
    {envId envId' x lvl ty : U32} (hCore : StoreCore W s)
    (heLt : envId.val < s.envs.val.length)
    (h : EnvAllVars s envId)
    (hx : slotVal s x = some (.Neutral (.Var lvl ty) 0#u32))
    (hExt : ∀ k sub get, EnvDenotes s envId k sub get → EnvDenotes s envId' (k + 1) sub (extendGet get x)) :
    EnvAllVars s envId' := by
  intro k' sub' get' hden' i u hgu
  obtain ⟨k0, sub0, get0, hden0⟩ := hCore.acyclic.2.1 envId heLt
  obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional (hExt k0 sub0 get0 hden0) hden'
  rw [← hgetEq] at hgu
  cases i with
  | zero =>
    have : u = x := Option.some.inj hgu.symm; subst this
    exact ⟨lvl, ty, hx⟩
  | succ j =>
    exact h k0 sub0 get0 hden0 j u hgu

theorem EnvAllVars.toStepOneEnvEntries {W : EvalWorld} {s : Kernel.nbe.Store} {envId e : U32}
    (h : EnvAllVars s envId) : StepOneEnvEntries W s envId e :=
  fun k sub get hden i u _ hgu => h k sub get hden i u hgu

theorem root_env_entries {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s)
    (e : U32) : StepOneEnvEntries W s ROOT_ENV e :=
  (EnvAllVars.root hCore).toStepOneEnvEntries

theorem EnvRepOn.weaken {W : EvalWorld} {s : Kernel.nbe.Store} {n k : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)} {envId : U32}
    {ps₀ : List U32} {hnd₀ : ps₀.Nodup} {ls : Param ps₀.length → Level W.ps.length}
    {σ : Subst W.ζ W.ps.length k n} {P : Nat → Prop}
    (h : EnvRepOn W s Γ ρ envId ps₀ hnd₀ k ls σ (fun _ => True)) :
    EnvRepOn W s Γ ρ envId ps₀ hnd₀ k ls σ P := by
  obtain ⟨sub, get, hden, hsub, hget⟩ := h
  exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩

theorem envRepOn_mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hse : StoreExtends s s')
    {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    {env : U32} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level W.ps.length} {σ : Subst W.ζ W.ps.length k n}
    {supp : Nat → Prop}
    (h : EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ supp) :
    EnvRepOn W s' Γ ρ env ps₀ hnd₀ k ls σ supp := by
  obtain ⟨sub, get, hden, hsub, hget⟩ := h
  exact ⟨sub, get, hden.mono hse, hsub.mono hse, fun i hi hs =>
    let ⟨u, hu, hr⟩ := hget i hi hs; ⟨u, hu, hr.mono hse⟩⟩

theorem envRigidsBelow_mono {s s' : Kernel.nbe.Store} (hse : StoreExtends s s')
    {d : Nat} {env : U32} (h : EnvRigidsBelow s d env) : EnvRigidsBelow s' d env := by
  cases h with
  | mk hden hall => exact .mk (hden.mono hse) fun i u hu => (hall i u hu).mono hse

theorem valRigidsBelow_weaken {s : Kernel.nbe.Store} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {v : U32} (h : ValRigidsBelow s d₁ v) : ValRigidsBelow s d₂ v := by
  exact @ValRigidsBelow.rec s d₁
    (fun v _ => ValRigidsBelow s d₂ v)
    (fun env _ => EnvRigidsBelow s d₂ env)
    (fun hs => .unused hs) (fun hs => .sort hs) (fun hs => .nat hs) (fun hs => .str hs)
    (fun hs _ ih => .lam hs ih) (fun hs _ ih => .pi hs ih)
    (fun hs _ _ ih1 ih2 => .lamType hs ih1 ih2)
    (fun hs hlt _ hsp _ ihty ihargs => .neuVar hs (lt_of_lt_of_le hlt hle) ihty hsp ihargs)
    (fun hs hsp _ ihargs => .neuConst hs hsp ihargs)
    (fun hs hsp _ ihargs => .neuLocal hs hsp ihargs)
    (fun hs _ hsp _ ihmaj ihargs => .neuProj hs ihmaj hsp ihargs)
    (fun hden _ ih => .mk hden ih)
    v h

theorem envRepOn_snoc_fresh {W : EvalWorld} {s : Kernel.nbe.Store}
    {n k : Nat} {d : U32} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    {env env' dv x : U32} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level W.ps.length} {σ : Subst W.ζ W.ps.length k n}
    {D : Expr W.ζ W.ps.length n}
    (hSp0 : ∃ h0 : 0 < s.spines.val.length,
      (s.spines.val[0]'h0).start = 0#u32 ∧ (s.spines.val[0]'h0).len = 0#u32)
    (hEnv : EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ (fun _ => True))
    (hRigE : EnvRigidsBelow s d.val env)
    (hRigD : ValRigidsBelow s d.val dv)
    (hRepD : RepR W s Γ ρ dv D)
    (hxSlot : slotVal s x = some (.Neutral (.Var d dv) 0#u32))
    (hExt : ∀ k' sub get, EnvDenotes s env k' sub get → EnvDenotes s env' (k' + 1) sub (extendGet get x)) :
    EnvRepOn W s (Γ.snoc D) (extendRigid ρ d.val) env' ps₀ hnd₀ (k + 1) ls σ.lift (fun _ => True) ∧
    EnvRigidsBelow s (d.val + 1) env' := by
  obtain ⟨sub, get, hden, hsub, hget⟩ := hEnv
  have hden' := hExt k sub get hden
  have hspArgs0 : spineArgs s 0#u32 = some [] := by
    obtain ⟨h0, hst0, hlen0⟩ := hSp0
    unfold spineArgs; simp [h0, hst0, hlen0]
  have hxRig : ValRigidsBelow s (d.val + 1) x :=
    .neuVar hxSlot (by omega) (valRigidsBelow_weaken (by omega) hRigD) hspArgs0 (fun _ h => by cases h)
  have hxRep : RepR W s (Γ.snoc D) (extendRigid ρ d.val) x (.var (Fin.last n)) := by
    have hρx : extendRigid ρ d.val d.val = some (Fin.last n) := by simp [extendRigid]
    have hDwk : RepR W s (Γ.snoc D) (extendRigid ρ d.val) dv ((Γ.snoc D).get (Fin.last n)) := by
      simpa [Ctx.get] using RepR.wk_snoc D hRepD hRigD
    simpa [applySpineExpr] using
      RepR.neutral (argEs := List.nil) hxSlot (.var hρx hDwk) hspArgs0 rfl (fun i hi => by simp at hi)
  cases hRigE with
  | mk hdenR hallR =>
    obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional hden hdenR
    refine ⟨⟨sub, extendGet get x, hden', hsub, fun i hi _ => ?_⟩,
      .mk hden' fun i u hu => ?_⟩
    · cases i with
      | zero =>
        refine ⟨x, rfl, ?_⟩
        have hlast : (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k := Fin.ext (by simp)
        rw [hlast, Subst.lift_last]; exact hxRep
      | succ j =>
        obtain ⟨u, hgu, hru⟩ := hget j (by omega) trivial
        have hrigU : ValRigidsBelow s d.val u := hallR j u (hgetEq ▸ hgu)
        refine ⟨u, hgu, ?_⟩
        have hcs : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Var (k + 1)) = (⟨k - 1 - j, by omega⟩ : Var k).castSucc :=
          Fin.ext (by simp; omega)
        rw [hcs, Subst.lift_castSucc]
        exact RepR.wk_snoc D hru hrigU
    · cases i with
      | zero =>
        have : u = x := Option.some.inj hu.symm; subst this; exact hxRig
      | succ j =>
        exact valRigidsBelow_weaken (by omega) (hallR j u (hgetEq ▸ hu))

/-- Bundled loop-invariant environment context (`SliceEngineWF`, `CtxWFR`, bounds, `EnvRigidsBelow`,
`EnvAllVars`, `EnvRepOn` with `Subst.id`) with one-step `mono` and `pushBinder` combinators. -/
structure LoopEnv (W : EvalWorld) (en : Kernel.nbe.Engine) (envId : U32)
    {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k)) : Prop where
  wf : SliceEngineWF W en
  ctxWF : CtxWFR W.E W.K Γ
  envLt : envId.val < en.s.envs.val.length
  rigids : EnvRigidsBelow en.s en.d.val envId
  allVars : EnvAllVars en.s envId
  rep : EnvRepOn W en.s Γ ρ envId W.ps W.hnodup k Level.param Subst.id (fun _ => True)

theorem LoopEnv.mono {W en en' envId k Γ ρ} (h : LoopEnv W en envId (k := k) Γ ρ)
    (hP : PreservesEngine W en en') : LoopEnv W en' envId Γ ρ where
  wf := hP.1
  ctxWF := h.ctxWF
  envLt := lt_of_lt_of_le h.envLt hP.2.storeExt.envsLen
  rigids := hP.2.dEq ▸ envRigidsBelow_mono hP.2.storeExt h.rigids
  allVars := h.allVars.mono h.wf.1.store.toStoreCore hP.2.storeExt h.envLt
  rep := envRepOn_mono hP.2.storeExt h.rep

theorem LoopEnv.pushBinder {W en en' envId envId' dv x i2 k Γ ρ}
    {D : Expr W.ζ W.ps.length k} {uD : Level W.ps.length}
    (h : LoopEnv W en envId (k := k) Γ ρ)
    (hP : PreservesEngineAnyD W en en')
    (hd' : en'.d = i2) (hi2 : i2.val = en.d.val + 1)
    (henv'Lt : envId'.val < en'.s.envs.val.length)
    (hRigD : ValRigidsBelow en'.s en.d.val dv)
    (hRepD : RepR W en'.s Γ ρ dv D)
    (hTypD : W.E[Γ] ⊢[W.K] D : .sort uD)
    (hxSlot : slotVal en'.s x = some (.Neutral (.Var en.d dv) 0#u32))
    (hExt : ∀ k' sub get, EnvDenotes en'.s envId k' sub get →
      EnvDenotes en'.s envId' (k' + 1) sub (extendGet get x)) :
    LoopEnv W en' envId' (Γ.snoc D) (extendRigid ρ en.d.val) := by
  have hse := hP.2.storeExt
  have hΓ' : CtxWFR W.E W.K (Γ.snoc D) := by
    rw [W.hK] at hTypD ⊢; exact .snoc (W.hK ▸ h.ctxWF) ⟨uD, hTypD⟩
  obtain ⟨hRep', hRig'⟩ := envRepOn_snoc_fresh hP.1.1.store.spinesNonEmpty
    (envRepOn_mono hse h.rep) (envRigidsBelow_mono hse h.rigids) hRigD hRepD hxSlot hExt
  refine ⟨hP.1, hΓ', henv'Lt, ?_,
    EnvAllVars.snoc_var hP.1.1.store.toStoreCore (lt_of_lt_of_le h.envLt hse.envsLen)
      (h.allVars.mono h.wf.1.store.toStoreCore hse h.envLt) hxSlot hExt,
    by simpa [Subst.lift_id] using hRep'⟩
  rw [hd', hi2]; exact hRig'

theorem view_val_spec {en : Kernel.nbe.Engine} {v : Kernel.nbe.V} {vl : Kernel.nbe.Val}
    (h : Kernel.nbe.View.val (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) v = Result.ok vl) :
    v.val < en.s.vals.val.length ∧ slotVal en.s v = some vl := by
  unfold Kernel.nbe.View.val at h
  mstep h => sl, hsl; mstep_ok h
  have hidx := vec_index_val hsl
  simp only [U32.cast_Usize_val_eq] at hidx
  exact ⟨hidx.1, by simp [slotVal, hidx.1, hidx.2]⟩

theorem arena_index_val {α : Type} {a : Kernel.verified_arena.Arena α} {i : U32} {x : α}
    (hwf : InMemoryArenaWF a)
    (h : Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a (UScalar.cast .Usize i) = Result.ok x) :
    arenaCell a i.val = some x := by
  unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index at h
  simpa [U32.cast_Usize_val_eq] using arena_get h hwf

theorem view_node_spec {W : EvalWorld} {en : Kernel.nbe.Engine} (hen : EngineWF W en)
    {e : U32} {nd : Kernel.expr_ast.Node}
    (h : Kernel.nbe.View.node (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) e = Result.ok nd) :
    W.nodes e.val = some nd := by
  unfold Kernel.nbe.View.node at h
  mstep h => o, ho
  cases o with
  | some n =>
    mstep_ok h
    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at ho
    have hgetOpt : en.nodes.val[e.val]? = some n := by
      simpa [U32.cast_Usize_val_eq] using Result.ok_injective ho
    have hlt : e.val < en.nodes.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetOpt
      cases hgetOpt
    rw [← hen.nodesAgree e.val hlt, hgetOpt]
  | none =>
    mstep h => sc, hsc; mstep_ok hsc
    rw [← hen.arenaNodesAgree e.val]
    exact arena_index_val hen.nodesArenaWF h

theorem view_meta_spec {W : EvalWorld} {en : Kernel.nbe.Engine} (hen : EngineWF W en)
    {e : U32} {m : Kernel.scope_backend.Meta}
    (h : Kernel.nbe.View.impl.meta (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) e = Result.ok m) :
    W.meta e.val = some m := by
  unfold Kernel.nbe.View.impl.meta at h
  mstep h => o, ho
  cases o with
  | some n =>
    mstep_ok h
    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at ho
    have hgetOpt : en.3.val[e.val]? = some n := by
      simpa [U32.cast_Usize_val_eq] using Result.ok_injective ho
    have hlt : e.val < en.3.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetOpt
      cases hgetOpt
    rw [← hen.metaAgree e.val hlt, hgetOpt]
  | none =>
    mstep h => sc, hsc; mstep_ok hsc
    rw [← hen.arenaMetaAgree e.val]
    exact arena_index_val hen.metaArenaWF h

theorem u32_add_one_val {x y : U32} (h : x + 1#u32 = Result.ok y) : y.val = x.val + 1 := by
  have hs := UScalar.add_equiv x 1#u32
  rw [h] at hs; simp only [Result.match.ok] at hs; exact hs.2.1

theorem smallvec_push_val {α A : Type} {inst : Kernel.smallvec.Array A α}
    {sv sv' : smallvec.SmallVec A α} {x : α}
    (h : smallvec.SmallVec.push inst sv x = Result.ok sv') :
    sv'.data.val = sv.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  mstep h => v', hv'; mstep_ok h
  exact vec_push_val hv'

theorem Expr.wkClosed_eq_subst_elim0 {ζ : Sigs} {ℓ m : Nat} (e : Expr ζ ℓ 0) :
    e.wkClosed (n := m) = e.subst (fun x => x.elim0) := by
  have h1 := Expr.wkClosed_of_rename (f := fun _ => e.subst (fun x : Var 0 => x.elim0))
    (fun _ => by rw [Expr.subst_rename]; congr; funext x; exact x.elim0) m
  have h0 : e.subst (fun x : Var 0 => x.elim0) = e := by
    have hId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst ζ ℓ 0 0) := funext fun x => x.elim0
    rw [hId, Expr.subst_id]
  simpa [h0] using h1

/-! ### 2. BFS Graph Solvers for `StoreExtends`, `PreservesEngine`, Field Equalities, and Monotonicity -/

namespace DomainTactics

abbrev setEngineD (en : Kernel.nbe.Engine) (d' : U32) : Kernel.nbe.Engine := { en with d := d' }

/-- Fast expression equality: syntactic first, reducible `whnfR` + `isDefEq` fallback. -/
def fastEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a' ← whnfR a
  let b' ← whnfR b
  if a' == b' then return true
  isDefEq a' b'

/-- Detect `{ base with d := d' }` and return `some (base, d')`. -/
def baseEngineOfWithD? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if !e.isAppOfArity ``Kernel.nbe.Engine.mk 25 then return none
  let args := e.getAppArgs
  let base? :=
    match args[0]! with
    | .proj ``Kernel.nbe.Engine 0 b => some b
    | e0 => if e0.isAppOfArity ``Kernel.nbe.Engine.t 1 then some e0.appArg! else none
  let some b := base? | return none
  let d' := args[17]!
  let withD ← mkAppM ``setEngineD #[b, d']
  if ← isDefEq e withD then return some (b, d')
  else return none

/-- Normalize `.s` / `.env` / `.d` / `.t` / `.scope` projections through `{ en with d := _ }`. -/
def normProj (e : Expr) : MetaM Expr := whnfR e

/-- Generic BFS over a list of directed edges `(src, dst, proof)` with a combinator `trans`. -/
def bfsPath (edges : Array (Expr × Expr × Expr)) (src dst : Expr)
    (mkRefl : Expr → MetaM Expr)
    (mkTrans : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
  let src ← normProj src
  let dst ← normProj dst
  if ← fastEq src dst then
    return some (← mkRefl src)
  let mut visited : Array Expr := #[src]
  let mut queue : Array (Expr × Option Expr) := #[(src, none)]
  let mut head : Nat := 0
  while head < queue.size do
    let (cur, prfOpt) := queue[head]!
    head := head + 1
    for (u, v, ePrf) in edges do
      if ← fastEq cur u then
        let newPrf ← match prfOpt with
          | none => pure ePrf
          | some p => mkTrans p ePrf
        if ← fastEq v dst then
          return some newPrf
        let mut seen := false
        for x in visited do
          if ← fastEq x v then
            seen := true
            break
        if !seen then
          visited := visited.push v
          queue := queue.push (v, some newPrf)
  return none

/-- Collect all `StoreExtends` directed edges `(s₁, s₂, prf)` from the local context. -/
def collectStoreEdges : MetaM (Array (Expr × Expr × Expr)) := do
  let mut edges : Array (Expr × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let fvar := ldecl.toExpr
    if ty.isAppOfArity ``StoreExtends 2 then
      let args := ty.getAppArgs
      edges := edges.push (← normProj args[0]!, ← normProj args[1]!, fvar)
    else if ty.isAppOfArity ``EngineExtends 2 || ty.isAppOfArity ``EngineExtendsAnyD 2 then
      let args := ty.getAppArgs
      let s1 ← normProj (← mkProjection args[0]! `s)
      let s2 ← normProj (← mkProjection args[1]! `s)
      let prf ← mkProjection fvar `storeExt
      edges := edges.push (s1, s2, prf)
    else if ty.isAppOfArity ``PreservesEngine 3 || ty.isAppOfArity ``PreservesEngineAnyD 3 then
      let args := ty.getAppArgs
      let s1 ← normProj (← mkProjection args[1]! `s)
      let s2 ← normProj (← mkProjection args[2]! `s)
      let prf ← mkProjection (← mkProjection fvar `right) `storeExt
      edges := edges.push (s1, s2, prf)
  return edges

def proveStoreExt (s1 s2 : Expr) : MetaM (Option Expr) := do
  let edges ← collectStoreEdges
  bfsPath edges s1 s2
    (fun s => mkAppM ``StoreExtends.refl #[s])
    (fun p1 p2 => mkAppM ``StoreExtends.trans #[p1, p2])

/-- Collect undirected equality edges from `Eq` hypotheses and `EngineExtends` / `PreservesEngine`
    field projections (`.envEq`, `.dEq`, `.tEq`, `.scopeEq`). -/
def collectEqEdges : MetaM (Array (Expr × Expr × Expr)) := do
  let mut edges : Array (Expr × Expr × Expr) := #[]
  let addUndir := fun (arr : Array (Expr × Expr × Expr)) (a b prf : Expr) => do
    let a ← normProj a
    let b ← normProj b
    let sym ← mkAppM ``Eq.symm #[prf]
    return (arr.push (a, b, prf)).push (b, a, sym)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let fvar := ldecl.toExpr
    if let some (_, a, b) := ty.eq? then
      edges ← addUndir edges a b fvar
    else if ty.isAppOfArity ``EngineExtends 2 then
      let args := ty.getAppArgs
      let (e1, e2) := (args[0]!, args[1]!)
      for (fld, eqFld) in #[(`env, `envEq), (`d, `dEq), (`t, `tEq), (`scope, `scopeEq)] do
        let p ← mkProjection fvar eqFld
        edges ← addUndir edges (← mkProjection e2 fld) (← mkProjection e1 fld) p
    else if ty.isAppOfArity ``EngineExtendsAnyD 2 then
      let args := ty.getAppArgs
      let (e1, e2) := (args[0]!, args[1]!)
      for (fld, eqFld) in #[(`env, `envEq), (`t, `tEq), (`scope, `scopeEq)] do
        let p ← mkProjection fvar eqFld
        edges ← addUndir edges (← mkProjection e2 fld) (← mkProjection e1 fld) p
    else if ty.isAppOfArity ``PreservesEngine 3 then
      let args := ty.getAppArgs
      let (e1, e2) := (args[1]!, args[2]!)
      let ext ← mkProjection fvar `right
      for (fld, eqFld) in #[(`env, `envEq), (`d, `dEq), (`t, `tEq), (`scope, `scopeEq)] do
        let p ← mkProjection ext eqFld
        edges ← addUndir edges (← mkProjection e2 fld) (← mkProjection e1 fld) p
    else if ty.isAppOfArity ``PreservesEngineAnyD 3 then
      let args := ty.getAppArgs
      let (e1, e2) := (args[1]!, args[2]!)
      let ext ← mkProjection fvar `right
      for (fld, eqFld) in #[(`env, `envEq), (`t, `tEq), (`scope, `scopeEq)] do
        let p ← mkProjection ext eqFld
        edges ← addUndir edges (← mkProjection e2 fld) (← mkProjection e1 fld) p
  return edges

def proveEq (a b : Expr) : MetaM (Option Expr) := do
  let edges ← collectEqEdges
  bfsPath edges a b
    (fun x => mkAppM ``Eq.refl #[x])
    (fun p1 p2 => mkAppM ``Eq.trans #[p1, p2])

/-- Prove `TermsPrefixStable t1 t2` using `TermsPrefixStable` hyps and `tEq` equalities. -/
def proveTermsStable (t1 t2 : Expr) : MetaM (Option Expr) := do
  let mut edges : Array (Expr × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let fvar := ldecl.toExpr
    if ty.isAppOfArity ``TermsPrefixStable 2 then
      let args := ty.getAppArgs
      edges := edges.push (← normProj args[0]!, ← normProj args[1]!, fvar)
  -- Also turn `tEq` equalities into `TermsPrefixStable` edges in both directions
  let eqEdges ← collectEqEdges
  for (a, b, prf) in eqEdges do
    let aTy ← inferType a
    if aTy.isConstOf ``Kernel.term.Terms then
      let rflA ← mkAppM ``TermsPrefixStable.refl #[a]
      let pred ← withLocalDeclD `x aTy fun x => do
        mkLambdaFVars #[x] (← mkAppM ``TermsPrefixStable #[a, x])
      let p ← mkAppM ``Eq.mp #[← mkAppM ``congrArg #[pred, prf], rflA]
      edges := edges.push (a, b, p)
  bfsPath edges t1 t2
    (fun t => mkAppM ``TermsPrefixStable.refl #[t])
    (fun p1 p2 => mkAppM ``TermsPrefixStable.trans #[p1, p2])

/-- Find a proof of `SliceEngineWF W en` in the local context (directly, from `.1` of
    `PreservesEngine*`, or via `.withD`). -/
partial def proveSliceEngineWF (W en : Expr) : MetaM (Option Expr) := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let fvar := ldecl.toExpr
    if ty.isAppOfArity ``SliceEngineWF 2 then
      let args := ty.getAppArgs
      if (← fastEq args[0]! W) && (← fastEq args[1]! en) then
        return some fvar
    else if ty.isAppOfArity ``PreservesEngine 3 || ty.isAppOfArity ``PreservesEngineAnyD 3 then
      let args := ty.getAppArgs
      if (← fastEq args[0]! W) && (← fastEq args[2]! en) then
        return some (← mkProjection fvar `left)
  if let some (base, d') ← baseEngineOfWithD? en then
    if let some hBase ← proveSliceEngineWF W base then
      let p ← mkAppOptM ``SliceEngineWF.withD #[some W, some base, some d', some hBase]
      if ← isDefEq (← inferType p) (← mkAppM ``SliceEngineWF #[W, en]) then
        return some p
  return none

/-- Find a proof of `StoreCore W s` from context (`StoreCore`, `StoreInv`, `EngineWF`,
    `SliceEngineWF`, `PreservesEngine*`). -/
def proveStoreCore (W s : Expr) : MetaM (Option Expr) := do
  let s ← normProj s
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let fvar := ldecl.toExpr
    if ty.isAppOfArity ``StoreCore 2 then
      let args := ty.getAppArgs
      if (← fastEq args[0]! W) && (← fastEq args[1]! s) then return some fvar
    else if ty.isAppOfArity ``StoreInv 2 then
      let args := ty.getAppArgs
      if (← fastEq args[0]! W) && (← fastEq args[1]! s) then
        return some (← mkProjection fvar `toStoreCore)
    else if ty.isAppOfArity ``EngineWF 2 then
      let args := ty.getAppArgs
      let es ← normProj (← mkProjection args[1]! `s)
      if (← fastEq args[0]! W) && (← fastEq es s) then
        return some (← mkProjection (← mkProjection fvar `store) `toStoreCore)
    else if ty.isAppOfArity ``SliceEngineWF 2 then
      let args := ty.getAppArgs
      let es ← normProj (← mkProjection args[1]! `s)
      if (← fastEq args[0]! W) && (← fastEq es s) then
        return some (← mkProjection (← mkProjection (← mkProjection fvar `left) `store) `toStoreCore)
    else if ty.isAppOfArity ``PreservesEngine 3 || ty.isAppOfArity ``PreservesEngineAnyD 3 then
      let args := ty.getAppArgs
      let es ← normProj (← mkProjection args[2]! `s)
      if (← fastEq args[0]! W) && (← fastEq es s) then
        return some (← mkProjection (← mkProjection (← mkProjection (← mkProjection fvar `left) `left) `store) `toStoreCore)
  return none

/-- Prove `PreservesEngine W e1 e2` or `PreservesEngineAnyD W e1 e2` via BFS. -/
partial def provePresEngine (W e1 e2 : Expr) (wantAnyD : Bool) : MetaM (Option Expr) := do
  let mut edges : Array (Expr × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let fvar := ldecl.toExpr
    if ty.isAppOfArity ``PreservesEngine 3 then
      let args := ty.getAppArgs
      if ← fastEq args[0]! W then
        let (a, b) := (args[1]!, args[2]!)
        if wantAnyD then
          let pAny ← mkAppM ``PreservesEngine.toAnyD #[fvar]
          edges := edges.push (a, b, pAny)
          if let some (base, _) ← baseEngineOfWithD? a then
            let pBase ← mkAppM ``PreservesEngineAnyD.withD_left #[pAny]
            edges := edges.push (base, b, pBase)
        else
          edges := edges.push (a, b, fvar)
    else if ty.isAppOfArity ``PreservesEngineAnyD 3 then
      let args := ty.getAppArgs
      if ← fastEq args[0]! W then
        let (a, b) := (args[1]!, args[2]!)
        if wantAnyD then
          edges := edges.push (a, b, fvar)
          if let some (base, _) ← baseEngineOfWithD? a then
            let pBase ← mkAppM ``PreservesEngineAnyD.withD_left #[fvar]
            edges := edges.push (base, b, pBase)
        else
          -- Exact edge `a → { b with d := a.d }` via `withD_right_exact`
          let pEx ← mkAppM ``PreservesEngineAnyD.withD_right_exact #[fvar]
          let b' ← mkAppM ``setEngineD #[b, ← mkProjection a `d]
          edges := edges.push (a, b', pEx)
    else if ty.isAppOfArity ``EngineExtends 2 then
      let args := ty.getAppArgs
      let (a, b) := (args[0]!, args[1]!)
      if let some hwf ← proveSliceEngineWF W b then
        let p ← mkAppM ``Prod.mk #[hwf, fvar]
        if wantAnyD then
          edges := edges.push (a, b, ← mkAppM ``PreservesEngine.toAnyD #[p])
        else
          edges := edges.push (a, b, p)
    else if wantAnyD && ty.isAppOfArity ``EngineExtendsAnyD 2 then
      let args := ty.getAppArgs
      let (a, b) := (args[0]!, args[1]!)
      if let some hwf ← proveSliceEngineWF W b then
        edges := edges.push (a, b, ← mkAppM ``Prod.mk #[hwf, fvar])
  let mkTrans := fun p1 p2 =>
    if wantAnyD then mkAppM ``PreservesEngineAnyD.trans #[p1, p2]
    else mkAppM ``PreservesEngine.trans #[p1, p2]
  -- Handle `wantAnyD = false` with `e2 = { e2' with d := e1.d }` directly from `PreservesEngineAnyD W e1 e2'`
  if !wantAnyD then
    if let some (base2, d2) ← baseEngineOfWithD? e2 then
      if ← fastEq d2 (← mkProjection e1 `d) then
        if let some pAny ← provePresEngine W e1 base2 true then
          return some (← mkAppM ``PreservesEngineAnyD.withD_right_exact #[pAny])
  -- Handle reflexivity safely (don't throw inside bfsPath if e1 has no SliceEngineWF)
  if ← fastEq e1 e2 then
    if let some hwf ← proveSliceEngineWF W e1 then
      return some (← if wantAnyD then mkAppM ``PreservesEngineAnyD.refl #[hwf]
        else mkAppM ``PreservesEngine.refl #[hwf])
  -- Otherwise BFS without using mkRefl on non-equal
  let mut visited : Array Expr := #[e1]
  let mut queue : Array (Expr × Option Expr) := #[(e1, none)]
  let mut head : Nat := 0
  while head < queue.size do
    let (cur, prfOpt) := queue[head]!
    head := head + 1
    for (u, v, ePrf) in edges do
      if ← fastEq cur u then
        let newPrf ← match prfOpt with
          | none => pure ePrf
          | some p => mkTrans p ePrf
        if ← fastEq v e2 then
          return some newPrf
        let mut seen := false
        for x in visited do
          if ← fastEq x v then
            seen := true
            break
        if !seen then
          visited := visited.push v
          queue := queue.push (v, some newPrf)
  return none

/-- Try to close the current goal using the domain preservation/extension graph solver. -/
def solveStoreExt (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- 1. `StoreExtends s1 s2`
  if ty.isAppOfArity ``StoreExtends 2 then
    let args := ty.getAppArgs
    if let some p ← proveStoreExt args[0]! args[1]! then
      g.assign p; return true
  -- 2. `ArenaExtends s1.u.levels s2.u.levels`
  if ty.isAppOfArity ``ArenaExtends 3 then
    let args := ty.getAppArgs
    -- Check if `args[1]` and `args[2]` are `.levels` of `.u` of two stores
    let a1 ← normProj args[1]!
    let a2 ← normProj args[2]!
    if a1.isAppOfArity ``Kernel.term.Universes.levels 1 &&
       a2.isAppOfArity ``Kernel.term.Universes.levels 1 then
      let u1 ← normProj a1.appArg!
      let u2 ← normProj a2.appArg!
      if u1.isAppOfArity ``Kernel.nbe.Store.u 1 &&
         u2.isAppOfArity ``Kernel.nbe.Store.u 1 then
        if let some hse ← proveStoreExt u1.appArg! u2.appArg! then
          let p ← mkProjection hse `uLevelsExt
          if ← isDefEq (← inferType p) ty then g.assign p; return true
  -- 3. `TermsPrefixStable t1 t2`
  if ty.isAppOfArity ``TermsPrefixStable 2 then
    let args := ty.getAppArgs
    if let some p ← proveTermsStable args[0]! args[1]! then
      g.assign p; return true
  -- 4. `PreservesEngine W e1 e2` / `PreservesEngineAnyD W e1 e2`
  if ty.isAppOfArity ``PreservesEngine 3 then
    let args := ty.getAppArgs
    if let some p ← provePresEngine args[0]! args[1]! args[2]! false then
      g.assign p; return true
  if ty.isAppOfArity ``PreservesEngineAnyD 3 then
    let args := ty.getAppArgs
    if let some p ← provePresEngine args[0]! args[1]! args[2]! true then
      g.assign p; return true
  -- 5. `SliceEngineWF W en` / `EngineWF W en` / `StoreCore W s`
  if ty.isAppOfArity ``SliceEngineWF 2 then
    let args := ty.getAppArgs
    if let some p ← proveSliceEngineWF args[0]! args[1]! then
      g.assign p; return true
  if ty.isAppOfArity ``EngineWF 2 then
    let args := ty.getAppArgs
    if let some p ← proveSliceEngineWF args[0]! args[1]! then
      g.assign (← mkProjection p `left); return true
  if ty.isAppOfArity ``StoreCore 2 then
    let args := ty.getAppArgs
    if let some p ← proveStoreCore args[0]! args[1]! then
      g.assign p; return true
  -- 6. `StepOneEnvEntries W s envId e`
  if ty.isAppOfArity ``StepOneEnvEntries 4 then
    let args := ty.getAppArgs
    let (W, s, envId, e) := (args[0]!, args[1]!, args[2]!, args[3]!)
    -- Direct `EnvAllVars s envId` or `EnvAllVars s0 envId` + `StoreExtends`
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hty ← instantiateMVars ldecl.type
      if hty.isAppOfArity ``EnvAllVars 2 then
        let hargs := hty.getAppArgs
        if ← fastEq hargs[1]! envId then
          if ← fastEq hargs[0]! s then
            let p ← mkAppOptM ``EnvAllVars.toStepOneEnvEntries #[some W, some s, some envId, some e, some ldecl.toExpr]
            g.assign p; return true
          else if let some hse ← proveStoreExt hargs[0]! s then
            if let some hCore ← proveStoreCore W hargs[0]! then
              -- Look for `envId.val < s0.envs.val.length`
              for ld2 in ← getLCtx do
                if ld2.isImplementationDetail then continue
                let ltTy ← mkAppM ``LT.lt #[← mkProjection envId `val,
                  ← mkAppM ``List.length #[← mkProjection (← mkProjection hargs[0]! `envs) `val]]
                if ← isDefEq ld2.type ltTy then
                  let hMono ← mkAppM ``EnvAllVars.mono #[hCore, hse, ld2.toExpr, ldecl.toExpr]
                  let p ← mkAppOptM ``EnvAllVars.toStepOneEnvEntries #[some W, some s, some envId, some e, some hMono]
                  g.assign p; return true
    -- Root environment case
    if ← fastEq envId (mkConst ``ROOT_ENV) then
      if let some hCore ← proveStoreCore W s then
        let p ← mkAppM ``root_env_entries #[hCore, e]
        if ← isDefEq (← inferType p) ty then g.assign p; return true
  -- 7. `StepOneEvalExpr W env e` / `StepOneInferExpr W env e` / `NoFutureRefs W env e`
  if ty.isAppOfArity ``StepOneEvalExpr 3 || ty.isAppOfArity ``StepOneInferExpr 3 ||
     ty.isAppOfArity ``NoFutureRefs 3 then
    let fn := ty.getAppFn
    let args := ty.getAppArgs
    let (W, env, e) := (args[0]!, args[1]!, args[2]!)
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hty ← instantiateMVars ldecl.type
      if hty.getAppFn == fn && hty.getAppNumArgs == 3 then
        let hargs := hty.getAppArgs
        if (← fastEq hargs[0]! W) && (← fastEq hargs[2]! e) then
          if let some heq ← proveEq hargs[1]! env then
            let envTy ← inferType env
            let pred ← withLocalDeclD `x envTy fun x => mkLambdaFVars #[x] (mkAppN fn #[W, x, e])
            let p ← mkAppM ``Eq.mp #[← mkAppM ``congrArg #[pred, heq], ldecl.toExpr]
            g.assign p; return true
  -- 8. `slotVal s v = some x` (monotonicity + optional `dEq` rewrite inside `x`)
  if let some (_, lhs, rhs) := ty.eq? then
    if lhs.isAppOfArity ``slotVal 2 then
      let s2 := lhs.getAppArgs[0]!
      let v := lhs.getAppArgs[1]!
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hty ← instantiateMVars ldecl.type
        if let some (_, hlhs, hrhs) := hty.eq? then
          if hlhs.isAppOfArity ``slotVal 2 then
            let s1 := hlhs.getAppArgs[0]!
            let v1 := hlhs.getAppArgs[1]!
            if (← fastEq v1 v) && (← fastEq hrhs rhs) then
              if let some hse ← proveStoreExt s1 s2 then
                let p ← mkAppM ``slotVal_mono #[hse, ldecl.toExpr]
                if ← isDefEq (← inferType p) ty then g.assign p; return true
    -- General equality from `Eq` / `EngineExtends` / `PreservesEngine`
    if let some p ← proveEq lhs rhs then
      g.assign p; return true
  -- 9. Length monotonicity: `v.val < s2.vals.val.length` or `e.val < s2.envs.val.length`
  if ty.isAppOfArity ``LT.lt 4 then
    let lhs := ty.getAppArgs[2]!
    let rhs ← normProj ty.getAppArgs[3]!
    -- Check `rhs = List.length (Subtype.val (Kernel.nbe.Store.vals s2))` or `.envs`
    if rhs.isAppOfArity ``List.length 2 then
      let inner ← normProj rhs.getAppArgs[1]!
      let vecExpr? :=
        if inner.isAppOfArity ``Subtype.val 3 then some inner.getAppArgs[2]!
        else match inner with | .proj ``Subtype 0 v => some v | _ => none
      if let some vecExpr := vecExpr? then
        let vecExpr ← normProj vecExpr
        let storeAndProj? :=
          if vecExpr.isAppOfArity ``Kernel.nbe.Store.vals 1 then some (vecExpr.appArg!, `valsLen)
          else if vecExpr.isAppOfArity ``Kernel.nbe.Store.envs 1 then some (vecExpr.appArg!, `envsLen)
          else none
        if let some (s2, lenFld) := storeAndProj? then
          -- Special case: `ROOT_ENV.val < s2.envs.val.length`
          if lenFld == `envsLen && (← fastEq lhs (← mkProjection (mkConst ``ROOT_ENV) `val)) then
            for ldecl in ← getLCtx do
              if ldecl.isImplementationDetail then continue
              let hty ← instantiateMVars ldecl.type
              if hty.isAppOfArity ``SliceEngineWF 2 then
                let W := hty.getAppArgs[0]!
                if let some hCore ← proveStoreCore W s2 then
                  let p ← mkProjection (← mkProjection hCore `envsNonEmpty) `left
                  if ← isDefEq (← inferType p) ty then g.assign p; return true
          -- General scan for `lhs < s1.{vals,envs}.val.length` + `StoreExtends s1 s2`
          for ldecl in ← getLCtx do
            if ldecl.isImplementationDetail then continue
            let hty ← instantiateMVars ldecl.type
            if hty.isAppOfArity ``LT.lt 4 then
              let hlhs := hty.getAppArgs[2]!
              let hrhs ← normProj hty.getAppArgs[3]!
              if (← fastEq hlhs lhs) && hrhs.isAppOfArity ``List.length 2 then
                let hinner ← normProj hrhs.getAppArgs[1]!
                let hvec? :=
                  if hinner.isAppOfArity ``Subtype.val 3 then some hinner.getAppArgs[2]!
                  else match hinner with | .proj ``Subtype 0 v => some v | _ => none
                if let some hvec := hvec? then
                  let hvec ← normProj hvec
                  let s1? :=
                    if lenFld == `valsLen && hvec.isAppOfArity ``Kernel.nbe.Store.vals 1 then some hvec.appArg!
                    else if lenFld == `envsLen && hvec.isAppOfArity ``Kernel.nbe.Store.envs 1 then some hvec.appArg!
                    else none
                  if let some s1 := s1? then
                    if let some hse ← proveStoreExt s1 s2 then
                      let p ← mkAppM ``lt_of_lt_of_le #[ldecl.toExpr, ← mkProjection hse lenFld]
                      if ← isDefEq (← inferType p) ty then g.assign p; return true
  -- 10. `EnvRigidsBelow s2 d e`
  if ty.isAppOfArity ``EnvRigidsBelow 3 then
    let args := ty.getAppArgs
    let (s2, d, envId) := (args[0]!, args[1]!, args[2]!)
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hty ← instantiateMVars ldecl.type
      if hty.isAppOfArity ``EnvRigidsBelow 3 then
        let hargs := hty.getAppArgs
        if (← fastEq hargs[1]! d) && (← fastEq hargs[2]! envId) then
          if let some hse ← proveStoreExt hargs[0]! s2 then
            let p ← mkAppM ``envRigidsBelow_mono #[hse, ldecl.toExpr]
            if ← isDefEq (← inferType p) ty then g.assign p; return true
  -- 11. `EnvRepOn W s2 ... P` (monotonicity + optional weakening from `fun _ => True`)
  if ty.isAppOfArity ``EnvRepOn 12 then
    let args := ty.getAppArgs
    let (W, s2, envId) := (args[0]!, args[1]!, args[5]!)
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hty ← instantiateMVars ldecl.type
      if hty.isAppOfArity ``EnvRepOn 12 then
        let hargs := hty.getAppArgs
        if (← fastEq hargs[0]! W) && (← fastEq hargs[5]! envId) && (← fastEq hargs[3]! args[3]!) then
          if let some hse ← proveStoreExt hargs[1]! s2 then
            let pMono ← mkAppM ``envRepOn_mono #[hse, ldecl.toExpr]
            if ← isDefEq (← inferType pMono) ty then
              g.assign pMono; return true
            else
              try
                let pWeak ← mkAppM ``EnvRepOn.weaken #[pMono]
                if ← isDefEq (← inferType pWeak) ty then
                  g.assign pWeak; return true
              catch _ => pure ()
  -- 12. `UnivDenotes (arenaCell s2.u.levels) ...`
  if ty.isAppOfArity ``UnivDenotes 5 then
    let args := ty.getAppArgs
    let c2 ← normProj args[0]!
    if c2.isAppOfArity ``arenaCell 2 then
      let a2 ← normProj c2.getAppArgs[1]!
      if a2.isAppOfArity ``Kernel.term.Universes.levels 1 then
        let u2 ← normProj a2.appArg!
        if u2.isAppOfArity ``Kernel.nbe.Store.u 1 then
          let s2 := u2.appArg!
          for ldecl in ← getLCtx do
            if ldecl.isImplementationDetail then continue
            let hty ← instantiateMVars ldecl.type
            if hty.isAppOfArity ``UnivDenotes 5 then
              let hargs := hty.getAppArgs
              let c1 ← normProj hargs[0]!
              if c1.isAppOfArity ``arenaCell 2 && (← fastEq hargs[3]! args[3]!) && (← fastEq hargs[4]! args[4]!) then
                let a1 ← normProj c1.getAppArgs[1]!
                if a1.isAppOfArity ``Kernel.term.Universes.levels 1 then
                  let u1 ← normProj a1.appArg!
                  if u1.isAppOfArity ``Kernel.nbe.Store.u 1 then
                    if let some hse ← proveStoreExt u1.appArg! s2 then
                      let p ← mkAppM ``UnivDenotes.mono #[ldecl.toExpr, ← mkProjection hse `uLevelsExt]
                      if ← isDefEq (← inferType p) ty then g.assign p; return true
  -- 13. `FailureWF W env s f`
  if ty.isAppOfArity ``FailureWF 4 then
    let args := ty.getAppArgs
    let (W, env, s, f) := (args[0]!, args[1]!, args[2]!, args[3]!)
    let f' ← normProj f
    if f'.isAppOf ``Kernel.nbe.Failure.Error then
      let p := mkConst ``True.intro
      if ← isDefEq (← inferType p) ty then g.assign p; return true
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hty ← instantiateMVars ldecl.type
      if hty.isAppOfArity ``FailureWF 4 then
        let hargs := hty.getAppArgs
        if (← fastEq hargs[0]! W) && (← fastEq hargs[3]! f) then
          if let some heq ← proveEq hargs[1]! env then
            if let some hse ← proveStoreExt hargs[2]! s then
              let p0 ← mkAppM ``FailureWF.monoStore #[hse, ldecl.toExpr]
              if ← isDefEq (← inferType p0) ty then
                g.assign p0; return true
              else
                let envTy ← inferType env
                let pred ← withLocalDeclD `x envTy fun x => do
                  mkLambdaFVars #[x] (← mkAppM ``FailureWF #[W, x, s, f])
                let p ← mkAppM ``Eq.mp #[← mkAppM ``congrArg #[pred, heq], p0]
                if ← isDefEq (← inferType p) ty then g.assign p; return true
  return false

/-- `store_ext`: close preservation, store-extension, field-equality, and monotonicity goals
    by BFS over local hypotheses. -/
elab "store_ext" : tactic => do
  let g ← getMainGoal
  if ← solveStoreExt g then
    setGoals (← getGoals).tail!
  else
    throwError "store_ext: could not close goal:\n{← g.getType}"

/-- `pres_done`: close a preservation or `Err`-branch goal (`PreservesEngine*`,
    `PreservesEngine* ∧ (Err-trivial / FailureWF)`, or the `quote` postcondition). -/
elab "pres_done" : tactic => do
  evalTactic (← `(tactic|
    first
    | store_ext
    | exact ⟨by store_ext, trivial⟩
    | exact ⟨by store_ext, by store_ext⟩
    | exact ⟨by store_ext, fun h => by cases h⟩
    | exact ⟨by store_ext, fun _ h => by cases h⟩
    | exact ⟨by store_ext, fun h _ => by cases h⟩
    | exact ⟨by store_ext, by store_ext, by store_ext, by store_ext, by store_ext⟩))

/-- Instantiate `specExpr` against `hcall : lhs = Result.ok rhs` by unifying the final
    equality argument of `specExpr` with `hcall`, and auto-solving remaining preconditions
    via `assumption` / `store_ext` / `rfl`. -/
def instantiateSpecForCall (specTerm : Term) (hcallName : Name) : TacticM Expr := do
  let g ← getMainGoal
  g.withContext do
    let some ldecl := (← getLCtx).findFromUserName? hcallName
      | throwError "mcall: hypothesis `{hcallName}` not found"
    let callTy ← instantiateMVars ldecl.type
    let specExpr ← elabTerm specTerm none
    let specTy ← whnfForall (← inferType specExpr)
    let (mvars, _, _) ← forallMetaTelescope specTy
    if mvars.isEmpty then
      throwError "mcall: spec `{specTerm}` has no forall binders"
    -- Find the last mvar whose type is an equality (the `hrun` argument)
    let mut runIdx? : Option Nat := none
    for i in [:mvars.size] do
      let idx := mvars.size - 1 - i
      let mTy ← inferType mvars[idx]!
      if mTy.eq?.isSome then
        runIdx? := some idx
        break
    let some runIdx := runIdx?
      | throwError "mcall: spec `{specTerm}` has no equality precondition"
    let runMVar := mvars[runIdx]!
    let runMVarTy ← instantiateMVars (← inferType runMVar)
    if !(← isDefEq runMVarTy callTy) then
      throwError "mcall: call type\n  {callTy}\ndoes not match spec's run hypothesis\n  {runMVarTy}"
    runMVar.mvarId!.assign ldecl.toExpr
    -- Auto-solve all remaining unassigned mvars
    for mv in mvars do
      let mid := mv.mvarId!
      if !(← mid.isAssigned) then
        let mTy ← instantiateMVars (← mid.getType)
        if ← isProp mTy then
          -- 1. Try direct assumption
          let mut solved := false
          for ld in ← getLCtx do
            if ld.isImplementationDetail then continue
            if ← isDefEq ld.type mTy then
              mid.assign ld.toExpr
              solved := true
              break
          -- 2. Try `rfl`
          if !solved then
            if let some (_, a, b) := mTy.eq? then
              if ← isDefEq a b then
                mid.assign (← mkAppM ``Eq.refl #[a])
                solved := true
          -- 3. Try `store_ext`
          if !solved then
            solved ← solveStoreExt mid
          if !solved then
            throwError "mcall: could not auto-discharge precondition:\n  {← instantiateMVars mTy}"
    instantiateMVars (mkAppN specExpr mvars)

/-- `mcall h => pat, hPres, hPost with spec`: peel one bind from `h`, apply `spec` to the call
    (auto-discharging preconditions via `assumption`/`store_ext`), and destructure `⟨hPres, hPost⟩`. -/
syntax "mcall " ident " => " rcasesPat ", " ident ", " ident " with " term : tactic
elab_rules : tactic
  | `(tactic| mcall $h => $pat, $hPres, $hPost with $spec) => do
    let hcallName ← mkFreshUserName `hcall
    let hcallId := mkIdent hcallName
    evalTactic (← `(tactic| mstep $h => $pat, $hcallId:ident))
    let prf ← instantiateSpecForCall spec hcallName
    let hSpecName ← mkFreshUserName `hspec
    let hSpecId := mkIdent hSpecName
    let g ← getMainGoal
    let (_, g') ← (← g.assert hSpecName (← inferType prf) prf).intro1P
    setGoals [g']
    evalTactic (← `(tactic| obtain ⟨$hPres, $hPost⟩ := $hSpecId))
    evalTactic (← `(tactic| try clear $hcallId))

/-- `mcall_ok h => val, en', hPres, hPost with spec`: peel `⟨r, en'⟩` from `h`, apply `spec`
    (auto-discharging preconditions), split `r` into `Err`/`Ok`, auto-close the `Err` branch via
    `mstep_ok h; pres_done`, and continue in the `Ok val` branch with `hPres` and `hPost`. -/
syntax "mcall_ok " ident " => " ident ", " ident ", " ident ", " ident " with " term : tactic
elab_rules : tactic
  | `(tactic| mcall_ok $h => $val, $en', $hPres, $hPost with $spec) => do
    let rName ← mkFreshUserName `r_mcall
    let rId := mkIdent rName
    let hcallName ← mkFreshUserName `hcall
    let hcallId := mkIdent hcallName
    evalTactic (← `(tactic| mstep $h => ⟨$rId, $en'⟩, $hcallId:ident))
    let prf ← instantiateSpecForCall spec hcallName
    let hSpecName ← mkFreshUserName `hspec
    let hSpecId := mkIdent hSpecName
    let g ← getMainGoal
    let (_, g') ← (← g.assert hSpecName (← inferType prf) prf).intro1P
    setGoals [g']
    evalTactic (← `(tactic| obtain ⟨$hPres, $hPost⟩ := $hSpecId))
    evalTactic (← `(tactic| try clear $hcallId))
    evalTactic (← `(tactic| cases ($rId:ident) with
      | Err _ => (try mstep_ok $h); (try pres_done)
      | Ok $val => (try dsimp only at $hPost:ident)))

/-- `mview_node h => nd, hNode`: peel `Engine.view` + `View.node` from `h`, deriving `W.nodes e.val = some nd`. -/
syntax "mview_node " ident " => " ident ", " binderIdent : tactic
macro_rules
  | `(tactic| mview_node $h => $nd, $hNode:ident) =>
    `(tactic| (
      try simp only [Kernel.nbe.Engine.view, Aeneas.Std.bind_ok] at $h:ident
      mstep $h => $nd, hnd__
      have $hNode := Probe.view_node_spec (by store_ext) hnd__
      clear hnd__))
  | `(tactic| mview_node $h => $nd, _) =>
    `(tactic| (
      try simp only [Kernel.nbe.Engine.view, Aeneas.Std.bind_ok] at $h:ident
      mstep $h => $nd, _))

/-- `mview_val h => vl, hvLt, hslot`: peel `Engine.view` + `View.val` from `h`, deriving
    `v.val < en.s.vals.val.length` and `slotVal en.s v = some vl`. -/
syntax "mview_val " ident " => " ident ", " rcasesPat ", " rcasesPat : tactic
macro_rules
  | `(tactic| mview_val $h => $vl, $hvLt, $hslot) =>
    `(tactic| (
      try simp only [Kernel.nbe.Engine.view, Aeneas.Std.bind_ok] at $h:ident
      mstep $h => $vl, hvl__
      obtain ⟨$hvLt, $hslot⟩ := Probe.view_val_spec hvl__
      clear hvl__))

/-- `mview_meta h => m, hMeta`: peel `Engine.view` + `View.impl.meta` from `h`, deriving `W.meta e.val = some m`. -/
macro "mview_meta " h:ident " => " m:ident ", " hMeta:ident : tactic =>
  `(tactic| (
    try simp only [Kernel.nbe.Engine.view, Aeneas.Std.bind_ok] at $h:ident
    mstep $h => $m, hm__
    have $hMeta := Probe.view_meta_spec (by store_ext) hm__
    clear hm__))

end DomainTactics
end Probe
