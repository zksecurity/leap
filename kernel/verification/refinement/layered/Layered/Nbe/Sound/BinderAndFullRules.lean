import Layered.Nbe.Sound.MetaleanHelpers
import Layered.Nbe.Sound.BuiltinAndConvRules

/-!
# Item 4 Batch 2 Group A: Binders (`lam`, `pi`, `lamFull`), Full `inferSort`/`inferConst`, and `stringFull`

Proves per-rule `SoundnessMotive` preservation theorems against the signed-off `Judgments.lean`
and `Motives.lean` (D1, D2, M1–M3):
- `sound_lam` (`Derives.lam` → `MotiveEval`, pruned env under actual `Ξ`)
- `sound_pi` (`Derives.pi` → `MotiveEval`, pruned env under actual `Ξ`)
- `sound_lamFull` (`Derives.lamFull` → `MotiveInferFull`, both `.io` and `.full`, preserving
  `CtxEquiv` + `SubstEquiv` under `Ξ.snocVar d'`)
- `sound_inferSort_full` (`Derives.inferSort` `.full` → `MotiveInferFull`, both `.io` and `.full`,
  exercising D1's `σ.noSubst = true → W.LevelUsesOnly j Δ.params`)
- `sound_inferConst_full` (`Derives.inferConst` `.full` → `MotiveInferFull`, both `.io` and `.full`,
  exercising D1 + safety gate)
- `sound_stringFull` (`Derives.stringFull` → footprint closure, full unconditional `.full` half of
  `MotiveStringType .full`, and `.io` half when `Δ.unsafe_ = false`, exercising D2's
  `d_str.params = [] ∧ (Δ.unsafe_ = false → d_str.Safe)` gate under clean two-sided `MotiveConv`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

/-! ### Shared helpers for `CEnv.Restricts`, `Agree`, and `Avoids` on binders -/

theorem cEnvBelow_of_restricts {σ' σ : CEnv} {d : Nat}
    (hres : σ'.Restricts σ) (hσ : σ.Below d) : σ'.Below d := by
  cases σ' with
  | mk s' cs' =>
    refine .mk fun a ha => ?_
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    have hcell : (CEnv.mk s' cs').cell i = some a := by
      simp [CEnv.cell, CEnv.cells, hi, hget]
    have hcellσ := hres.2 i a hcell
    cases hσ with
    | @mk s cs hc =>
      simp only [CEnv.cell, CEnv.cells] at hcellσ
      cases hg : cs[i]? with
      | none => simp [hg] at hcellσ
      | some opt =>
        simp [hg] at hcellσ; subst hcellσ
        exact hc a (List.mem_of_getElem? hg)

theorem cEnvNames_of_restricts {W : World} {σ' σ : CEnv} {c : Std.U32}
    (hres : σ'.Restricts σ) (h : CEnvNames W.node σ' c) : CEnvNames W.node σ c := by
  cases σ' with
  | mk s' cs' =>
    cases h with
    | @cell _ _ a _ hmem hv =>
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have hcell : (CEnv.mk s' cs').cell i = some a := by
        simp [CEnv.cell, CEnv.cells, hi, hget]
      have hcellσ := hres.2 i a hcell
      cases σ with
      | mk s cs =>
        simp only [CEnv.cell, CEnv.cells] at hcellσ
        cases hg : cs[i]? with
        | none => simp [hg] at hcellσ
        | some opt =>
          simp [hg] at hcellσ; subst hcellσ
          exact .cell (List.mem_of_getElem? hg) hv

private theorem avoids_lam_iff {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) :
    (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) → ¬ Avoids W e i := by
  intro hor hav
  cases hav with
  | lam h1 hd hb =>
    rw [hnd] at h1; cases h1
    exact hor.elim (· hd) (· hb)
  | _ => simp_all

private theorem avoids_pi_iff {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Pi d b)) :
    (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) → ¬ Avoids W e i := by
  intro hor hav
  cases hav with
  | pi h1 hd hb =>
    rw [hnd] at h1; cases h1
    exact hor.elim (· hd) (· hb)
  | _ => simp_all

private theorem avoids_lam_dom {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W d i := by
  cases h with
  | lam h1 hd _ => rw [hnd] at h1; cases h1; exact hd
  | _ => simp_all

private theorem avoids_lam_body {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with
  | lam h1 _ hb => rw [hnd] at h1; cases h1; exact hb
  | _ => simp_all

/-! ### 1. `lam` (`Derives.lam` → `MotiveEval`, pruned env under actual `Ξ`) -/

theorem sound_lam {W : World} {g : GenContextC} {Δ : Ctx} {σ σ' : CEnv} {e d b : Std.U32}
    (hnd : W.node e = some (.Lam d b))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.eval σ e (.lam d σ' b)) := by
  have hfoot : ∀ c, CValNames W.node (.lam d σ' b) c →
      CFootprint W g (Form.inputNames W Δ (.eval σ e (.lam d σ' b))) c := by
    intro c hc
    cases hc with
    | lamDom hd => exact .ofKey (.inr (.inr (.lamDom hnd hd)))
    | lamEnv hσ => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres hσ)))
    | lamBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ hσB hfm hσ hden hpt _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @lam _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
    rw [hLnd] at hnd'; cases hnd'
    cases hpt with
    | lam hnd'' hdpt hbpt =>
      rw [hLnd] at hnd''; cases hnd''
      let vals : Fin k → CVal := fun i => (σ'.cell i.val).getD .unused
      have hsubst' : SubstDenotesC ps₀ L.ps σ'.subst ls := by
        rw [← hagree.1]; exact hσ.1
      have hcb' : ∀ j v, σ'.cell j = some v → j < k :=
        fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
      have hcell : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          σ'.cell i = some (vals ⟨i, hi⟩) := by
        intro i hi hor
        obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd hor)).symm.trans hv
        simp [vals, hv']
      have hreps : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩) := by
        intro i hi hor
        obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd hor)).symm.trans hv
        simpa [vals, hv'] using hrep
      refine ⟨.lam (cEnvBelow_of_restricts hres hσB), .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift),
        .lam vals hsubst' hσ.2.1 hfm hcb' hcell hreps hdDen hdpt hbDen hbpt, fun T hT => ?_⟩
      exact hT
    | _ => simp_all
  | _ => simp_all

/-! ### 2. `pi` (`Derives.pi` → `MotiveEval`, pruned env under actual `Ξ`) -/

theorem sound_pi {W : World} {g : GenContextC} {Δ : Ctx} {σ σ' : CEnv} {e d b : Std.U32}
    (hnd : W.node e = some (.Pi d b))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.eval σ e (.pi d σ' b)) := by
  have hfoot : ∀ c, CValNames W.node (.pi d σ' b) c →
      CFootprint W g (Form.inputNames W Δ (.eval σ e (.pi d σ' b))) c := by
    intro c hc
    cases hc with
    | piDom hd => exact .ofKey (.inr (.inr (.piDom hnd hd)))
    | piEnv hσ => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres hσ)))
    | piBody hb => exact .ofKey (.inr (.inr (.piBody hnd hb)))
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ hσB hfm hσ hden hpt _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @pi _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
    rw [hLnd] at hnd'; cases hnd'
    cases hpt with
    | pi hnd'' hdpt hbpt =>
      rw [hLnd] at hnd''; cases hnd''
      let vals : Fin k → CVal := fun i => (σ'.cell i.val).getD .unused
      have hsubst' : SubstDenotesC ps₀ L.ps σ'.subst ls := by
        rw [← hagree.1]; exact hσ.1
      have hcb' : ∀ j v, σ'.cell j = some v → j < k :=
        fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
      have hcell : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          σ'.cell i = some (vals ⟨i, hi⟩) := by
        intro i hi hor
        obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_pi_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_pi_iff hnd hor)).symm.trans hv
        simp [vals, hv']
      have hreps : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩) := by
        intro i hi hor
        obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_pi_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_pi_iff hnd hor)).symm.trans hv
        simpa [vals, hv'] using hrep
      refine ⟨.pi (cEnvBelow_of_restricts hres hσB), .forallE ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift),
        .pi vals hsubst' hσ.2.1 hfm hcb' hcell hreps hdDen hdpt hbDen hbpt, fun T hT => ?_⟩
      exact hT
    | _ => simp_all
  | _ => simp_all

/-! ### 3. `lamFull` (`Derives.lamFull` → `MotiveInferFull`, both `.io` and `.full`) -/

theorem sound_lamFull {W : World} {g : GenContextC} {Δ : Ctx} {σ σ' : CEnv}
    {e dom body : Std.U32} {dt : CVal} {u : Lvl} {d : CVal} {k : Nat} {bt : CVal}
    (hnd : W.node e = some (.Lam dom body))
    (ihDomInf : SoundnessMotive W g Δ (.infer .full σ dom dt))
    (ihDomW : SoundnessMotive W g Δ (.whnf dt (.sort u)))
    (ihDomEv : SoundnessMotive W g Δ (.eval σ dom d))
    (hσk : σ.Below k) (hdk : d.Below k)
    (ihBodyInf : SoundnessMotive W g Δ (.infer .full (σ.push (.rigidVar k d)) body bt))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.infer .full σ e (.lamType d σ' body)) := by
  have hfootD : ∀ c, CValNames W.node d c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.lamType d σ' body))) c := by
    intro c hc
    exact (ihDomEv.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hfoot : ∀ c, CValNames W.node (.lamType d σ' body) c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.lamType d σ' body))) c := by
    intro c hc
    cases hc with
    | lamTypeDom hd => exact hfootD c hd
    | lamTypeEnv hσ => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres hσ)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
  have hIO : MotiveInferIO W g Δ σ e (.lamType d σ' body) := by
    refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ len m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @lam _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
      rw [hLnd] at hnd'; cases hnd'
      cases hpt with
      | lam hnd'' hdpt hbpt =>
        rw [hLnd] at hnd''; cases hnd''
        obtain ⟨T₀, hT₀⟩ := hty
        simp only [InstLevel.inst] at hT₀
        obtain ⟨B₀, hbTy, hT₀Eq⟩ := Defeq.lam_inv hT₀ hΓ
        have ⟨_, hPiTy⟩ := hT₀Eq.right
        have ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
        have hLEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom d)) L :=
          hL.of_sub (fun y hy => by
            rcases hy with hy | hy | hy
            · exact .inl hy
            · exact .inr (.inl hy)
            · exact .inr (.inr (.lamDom hnd hy)))
        have hσD : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W dom i) :=
          hσ.mono (fun _ hi hav => hi (avoids_lam_dom hnd hav))
        obtain ⟨hdB, D', hDRep, hDEq⟩ :=
          ihDomEv.2 L hLEv dep Γ ρ ps₀ hnd₀ len Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨.sort uD, hDSort⟩
        have hDEq' := hDEq (.sort uD) hDSort
        have hbTy' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : B₀ :=
          Defeq.snocConv hDEq' hbTy
        have hBSort' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB :=
          Defeq.snocConv hDEq' hBSort
        let vals : Fin len → CVal := fun i => (σ'.cell i.val).getD .unused
        have hsubst' : SubstDenotesC ps₀ L.ps σ'.subst ls := by
          rw [← hagree.1]; exact hσ.1
        have hcb' : ∀ j v, σ'.cell j = some v → j < len :=
          fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
        have hcell : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
            σ'.cell i = some (vals ⟨i, hi⟩) := by
          intro i hi hb
          obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
          have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
          simp [vals, hv']
        have hreps : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
            RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨len - 1 - i, by omega⟩) := by
          intro i hi hb
          obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
          have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
          simpa [vals, hv'] using hrep
        have hlamTyRep : RepC W L Γ ρ (.lamType d σ' body) (.forallE D' B₀) :=
          .lamType vals hDRep hsubst' hσ.2.1 hfm hcb' hcell hreps hbDen hbpt hbTy'
        have hPiEq : L.E[Γ] ⊢ .forallE ((d'{ls}).subst sub) B₀ ≡ .forallE D' B₀ : .sort (uD.imax uB) :=
          Defeq.forallEDF hDEq' hBSort hBSort'
        have hlamTy : L.E[Γ] ⊢ .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) : .forallE D' B₀ :=
          Defeq.defeqDF hPiEq (hT₀Eq.conv hT₀)
        refine ⟨.lamType hdB (cEnvBelow_of_restricts hres hσB), .forallE D' B₀, hlamTyRep, ?_⟩
        simpa [InstLevel.inst, Expr.subst] using hlamTy
      | _ => simp_all
    | _ => simp_all
  refine ⟨hIO, fun hu L hL hps hLu dep n len Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
  have hLDomInf : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ dom dt)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hfootDt : ∀ c, CValNames W.node dt c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e (.lamType d σ' body))) c :=
    fun c hc => (ihDomInf.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hLDomW : WorldAgreesC W g (Form.inputNames W Δ (.whnf dt (.sort u))) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootDt c hc)
  have hLDomEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom d)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hLBody : WorldAgreesC W g (Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k d)) body bt)) L := by
    refine hL.mono ?_
    rintro c (hc | hc | hc)
    · exact .ofKey (.inl hc)
    · rcases CEnvNames.of_push hc with hv | hs
      · cases hv with
        | neuHead hh => cases hh with | rigid hr => exact hfootD c hr
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hs))
    · exact .ofKey (.inr (.inr (.lamBody hnd hc)))
  have hσD : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i) :=
    hσ.mono (fun _ hi hav => hi (avoids_lam_dom hnd hav))
  -- 1. Infer domain `dom` under `Ξ`
  obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, hdAlt⟩ :=
    ihDomInf.2 hu L hLDomInf hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
  have ⟨uDt, hdtSort⟩ := hdTy.regular
  obtain ⟨_, S', hSRep, hdtSEq⟩ :=
    ihDomW.2 L hLDomW dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
  cases hSRep with
  | @sort _ uD _ =>
    have hdSort : L.E[Γ] ⊢ d'.subst sub : .sort uD := Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) hdTy
    -- 2. Evaluate domain `dom` to `d`
    have hdSort_instL : L.E[Γ] ⊢ Expr.subst sub (d'{Level.param (ℓ := L.ps.length)}) : .sort uD := by
      simpa using hdSort
    obtain ⟨hdB, D', hDRep, hDEq_raw⟩ :=
      ihDomEv.2 L hLDomEv dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt
        ⟨.sort uD, hdSort_instL⟩
    have hDEq : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort uD := by
      simpa using hDEq_raw (.sort uD) hdSort_instL
    -- 3. Move to `Γ' := Γ.snoc D'`, `Ξ' := Ξ.snocVar d'`, `ρ' := (ρ.restrictRigid k).extendRigid k`
    let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid k
    have hρ₀ : RigidDomBelow ρ₀.rigid k := RigidDomBelow.restrict
    have hρ₀Eq : ∀ lvl < k, ρ.rigid lvl = ρ₀.rigid lvl := restrictRigid_agree ρ.rigid k
    have hDRep₀ : RepC W L Γ ρ₀ d D' := repC_frame L k Γ ρ ρ₀ d D' hdk rfl hρ₀Eq hDRep
    have hσRep₀ : CEnvRepOn W L Γ ρ₀ σ L.ps L.hnodup len Level.param sub
        (fun i => ¬ Avoids W body (i + 1)) := by
      refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun i hi hs => ?_⟩
      obtain ⟨v, hcell, hvRep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hs))
      have hvB : v.Below k := by
        cases hσk with
        | @mk s cs hc =>
          simp only [CEnv.cell, CEnv.cells] at hcell
          cases hg : cs[i]? with
          | none => simp [hg] at hcell
          | some opt => simp [hg] at hcell; subst hcell; exact hc v (List.mem_of_getElem? hg)
      exact ⟨v, hcell, repC_frame L k Γ ρ ρ₀ v _ hvB rfl hρ₀Eq hvRep⟩
    let Γ' := Γ.snoc D'
    let ρ' := ρ₀.extendRigid k
    have hΓ' : L.E[Γ'] ⊢ ok := hΓ.snoc ⟨uD, hDEq.right⟩
    have hρ' : RigidDomBelow ρ'.rigid (k + 1) := hρ₀.extend
    have hloc' : LocalsOK W L Γ' ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
    have hrvB : (CVal.rigidVar k d).Below (k + 1) := CVal.Below.rigidVar hdk
    have hσ'B : (σ.push (.rigidVar k d)).Below (k + 1) := (hσk.mono (Nat.le_succ k)).push hrvB
    have hσ'Rep : CEnvRepOn W L Γ' ρ' (σ.push (.rigidVar k d)) L.ps L.hnodup (len + 1)
        Level.param sub.lift (fun i => ¬ Avoids W body i) :=
      CEnvRepOn.wk_snoc_rigid hΓ' hσk hdk hDRep₀ hσRep₀
    -- Preserve `CtxEquiv` and `SubstEquiv` on `(Ξ.snocVar d', Γ.snoc D', sub.lift)`!
    have hdSubLet : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort uD :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdSort
    have hdLetD' : L.E[Γ] ⊢ d'.subst Ξ.letSubst ≡ D' : .sort uD := hdSubLet.symm.trans hDEq
    have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx Γ' :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx hdLetD'))
    have hsubEq' : SubstEquiv L.E Γ' sub.lift (Ξ.snocVar d').letSubst :=
      substEquiv_lift hsubEq
    -- 4. Infer body under `(Ξ.snocVar d', Γ', sub.lift)`
    obtain ⟨_, b', B₀, hbDen, hbpt, _, hbTy, hbAlt⟩ :=
      ihBodyInf.2 hu L hLBody hps hLu (k + 1) Γ' ρ' (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) sub.lift
        hΓ' hctx' hsubEq' hρ' hloc' hσ'B hσid hfm.lift hσ'Rep
    -- 5. Assemble `RepC (.lamType d σ' body) (.forallE D' B₀)` and typing
    have hbTy_instL : L.E[Γ'] ⊢ Expr.subst sub.lift (b'{Level.param (ℓ := L.ps.length)}) : B₀ := by
      simpa using hbTy
    let vals : Fin len → CVal := fun i => (σ'.cell i.val).getD .unused
    have hsubst' : SubstDenotesC L.ps L.ps σ'.subst Level.param := by
      rw [← hagree.1]; exact hσ.1
    have hcb' : ∀ j v, σ'.cell j = some v → j < len :=
      fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
    have hcell : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
        σ'.cell i = some (vals ⟨i, hi⟩) := by
      intro i hi hb
      obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
      have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
      simp [vals, hv']
    have hreps : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
        RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨len - 1 - i, by omega⟩) := by
      intro i hi hb
      obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
      have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
      simpa [vals, hv'] using hrep
    have hlamTyRep : RepC W L Γ ρ (.lamType d σ' body) (.forallE D' B₀) :=
      .lamType vals hDRep hsubst' hσ.2.1 hfm.1 hcb' hcell hreps hbDen hbpt hbTy_instL
    have ⟨uB, hB₀Sort⟩ := hbTy.regular
    have hbTy_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : B₀ :=
      Defeq.snocConv hDEq.symm hbTy
    have hB₀Sort_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ B₀ : .sort uB :=
      Defeq.snocConv hDEq.symm hB₀Sort
    have hlamTyped_d' : L.E[Γ] ⊢ (Expr.lam d' b').subst sub : .forallE (d'.subst sub) B₀ :=
      Defeq.lamDF hdSort hB₀Sort_d' hB₀Sort_d' hbTy_d' hbTy_d'
    have hPiEq : L.E[Γ] ⊢ .forallE (d'.subst sub) B₀ ≡ .forallE D' B₀ : .sort (uD.imax uB) :=
      Defeq.forallEDF hDEq hB₀Sort_d' hB₀Sort
    have hlamTyped : L.E[Γ] ⊢ (Expr.lam d' b').subst sub : .forallE D' B₀ :=
      Defeq.defeqDF hPiEq hlamTyped_d'
    refine ⟨.lamType hdB (cEnvBelow_of_restricts hres hσB), .lam d' b', .forallE D' B₀,
      .lam (hL.nodesAgree e _ hnd) hdDen hbDen,
      .lam (hL.nodesAgree e _ hnd) hdpt hbpt, hlamTyRep, hlamTyped, ?_⟩
    -- 6. Alternate-reading agreement for `ExprDenotes`
    intro e₂ he₂
    have hLnd := hL.nodesAgree e _ hnd
    cases he₂ with
    | @lam _ _ _ _ _ _ _ d₂ b₂ hnd' hd₂ hb₂ =>
      rw [hLnd] at hnd'; cases hnd'
      have hd₁₂ : L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort uD :=
        Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) (hdAlt d₂ hd₂)
      have hd₂SubLet : L.E[Γ] ⊢ d₂.subst sub ≡ d₂.subst Ξ.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hd₁₂.right
      have hd₂LetD' : L.E[Γ] ⊢ d₂.subst Ξ.letSubst ≡ D' : .sort uD :=
        hd₂SubLet.symm.trans (hd₁₂.symm.trans hDEq)
      have hctx₂_eq : L.E[Ξ.toCtx] ⊢ d₂.subst Ξ.letSubst ≡ d'.subst Ξ.letSubst : .sort uD :=
        ctxEquiv_toLeft hctx (hd₂LetD'.trans hdLetD'.symm)
      have hb₂' : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
          (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) body b₂ :=
        exprDenotes_snocVar_conv hctx₂_eq hb₂
      have hb₁₂_Γ' : L.E[Γ'] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : B₀ := hbAlt b₂ hb₂'
      have hb₁₂_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : B₀ :=
        Defeq.snocConv hDEq.symm hb₁₂_Γ'
      have hlamEq_d' : L.E[Γ] ⊢ (Expr.lam d' b').subst sub ≡ (Expr.lam d₂ b₂).subst sub :
          .forallE (d'.subst sub) B₀ :=
        Defeq.lamDF hd₁₂ hB₀Sort_d' (Defeq.snocConv hd₁₂ hB₀Sort_d') hb₁₂_d' (Defeq.snocConv hd₁₂ hb₁₂_d')
      exact Defeq.defeqDF hPiEq hlamEq_d'
    | _ => simp_all

/-! ### 4. `inferSort .full` (`Derives.inferSort` `.full` → `MotiveInferFull`, D1) -/

theorem sound_inferSort_full {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e j : Std.U32} {u : Lvl}
    (hnd : W.node e = some (.«Sort» j))
    (hlvl : W.level j = some u)
    (hgate : Δ.Allows (u.under σ) ∧ (σ.noSubst = true → W.LevelUsesOnly j Δ.params)) :
    SoundnessMotive W g Δ (.infer .full σ e (.sort (u.under σ).succ)) := by
  have hfoot : ∀ c, CValNames W.node (.sort (u.under σ).succ) c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.sort (u.under σ).succ))) c :=
    fun _ hc => by cases hc
  have hIO : MotiveInferIO W g Δ σ e (.sort (u.under σ).succ) := by
    refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ _ _ _ _ hσ hden _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @sort _ _ _ _ _ _ lv hnd' huden =>
      rw [hLnd] at hnd'; cases hnd'
      have hlv : LvlDenotes L.ps (u.under σ) (lv{ls}) :=
        LvlDenotes.inst (s := σ.subst) hσ.1 (UnivDenotes_lvlDenotes huden (hL.levelsAgree j u hlvl))
      have hlvSucc : LvlDenotes L.ps (u.under σ).succ (lv{ls}).succ := fun ν φ hm => by
        have h1 := hlv ν φ hm
        have h2 : ((lv{ls}).succ).eval ν = (lv{ls}).eval ν + 1 := by
          cases lv{ls} using Quotient.ind; rfl
        simp only [Lvl.succ, h1, h2]
      refine ⟨.sort, .sort (lv{ls}).succ, .sort hlvSucc, ?_⟩
      exact Defeq.sortDF
    | _ => simp_all
  refine ⟨hIO, fun _ L hL hps _ dep n k Γ ρ Ξ φ sub _ _ _ _ _ _ hσns _ _ => ?_⟩
  have huses : W.LevelUsesOnly j L.ps := hps ▸ hgate.2 hσns
  obtain ⟨r, hr⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup huses
  have hlv : LvlDenotes L.ps u (⟦r⟧ : Level L.ps.length) :=
    rawUnivDenotes_lvlDenotes hr (hL.levelsAgree j u hlvl)
  have hlvSucc : LvlDenotes L.ps (u.under σ).succ (Level.succ (⟦r⟧ : Level L.ps.length)) := by
    intro ν φ hm
    have hu : u.under σ = u := by funext ψ; simp [Lvl.under, CEnv.subst_of_noSubst hσns]
    rw [hu]
    have h1 := hlv ν φ hm
    have h2 : Level.eval ν (Level.succ (⟦r⟧ : Level L.ps.length)) =
        Level.eval ν (⟦r⟧ : Level L.ps.length) + 1 := rfl
    simp only [Lvl.succ, h1, h2]
  refine ⟨.sort, .sort ⟦r⟧, .sort (Level.succ (⟦r⟧ : Level L.ps.length)),
    .sort (hL.nodesAgree e _ hnd) ⟨r, hr, rfl⟩, .sort (hL.nodesAgree e _ hnd), .sort hlvSucc, Defeq.sortDF, ?_⟩
  intro e₂ he₂
  have hLnd := hL.nodesAgree e _ hnd
  cases he₂ with
  | @sort _ _ _ _ _ _ lv₂ hnd' huden₂ =>
    rw [hLnd] at hnd'; cases hnd'
    have heq : (⟦r⟧ : Level L.ps.length) = lv₂ := univDenotes_unique ⟨r, hr, rfl⟩ huden₂
    subst heq
    exact Defeq.sortDF
  | _ => simp_all

/-! ### 5. `inferConst .full` (`Derives.inferConst` `.full` → `MotiveInferFull`, D1) -/

theorem sound_inferConst_full {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e n : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl}
    {d : DeclInfo} {T : CVal}
    (hnd : W.node e = some (.Const n us))
    (hargs : W.args us = some ls)
    (hdecl : W.decl n = some d)
    (hlen : d.params.length = ls.length)
    (hgate : (Δ.unsafe_ = false → d.Safe) ∧
      (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
      (σ.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))
    (ihCT : SoundnessMotive W g Δ (.constType n (ls.map (·.under σ)) T)) :
    SoundnessMotive W g Δ (.infer .full σ e T) := by
  have hfoot : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e T)) c :=
    fun c hc => (ihCT.1 c hc).of_sub (fun x hx => by
      rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  have hIO : MotiveInferIO W g Δ σ e T := by
    refine ⟨hfoot, fun L hL dep m Γ ρ ps₀ hnd₀ k m' Ξ φ lsFun sub e' hΓ _ hloc _ _ hσ hden _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @const _ _ _ _ _ _ _ ls₀ occ rc t hnd' hres hcoord huden hdenCoord =>
      rw [hLnd] at hnd'; cases hnd'
      have hLCT : WorldAgreesC W g (Form.inputNames W Δ (.constType n (ls.map (·.under σ)) T)) L :=
        hL.of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
      have hmapDen : List.Forall₂ (LvlDenotes L.ps) (ls.map (·.under σ)) (ls₀.map (fun lv => lv{lsFun})) := by
        unfold World.args at hargs
        have aux : ∀ (xs : List Std.U32) (ys : List Lvl) (zs : List (Level ps₀.length)),
            xs.mapM W.level = some ys →
            List.Forall₂ (UnivDenotes L.srcLevels ps₀ hnd₀) xs zs →
            List.Forall₂ (LvlDenotes L.ps) (ys.map (·.under σ)) (zs.map (fun lv => lv{lsFun})) := by
          intro xs
          induction xs with
          | nil => intro ys zs h1 h2; simp at h1; subst h1; cases h2; exact .nil
          | cons a rest ih =>
            intro ys zs h1 h2
            simp only [List.mapM_cons] at h1
            cases ha : W.level a with
            | none => simp [ha] at h1
            | some ua =>
              simp only [ha, Bind.bind, Option.bind] at h1
              cases hrest : rest.mapM W.level with
              | none => simp [hrest] at h1
              | some urest =>
                simp only [hrest, Pure.pure] at h1
                cases h1
                cases h2 with
                | cons hb h2' =>
                  have hinst : LvlDenotes L.ps (ua.under σ) _ :=
                    LvlDenotes.inst (s := σ.subst) hσ.1 (UnivDenotes_lvlDenotes hb (hL.levelsAgree a ua ha))
                  exact .cons hinst (ih urest _ hrest h2')
        exact aux _ ls ls₀ hargs huden
      have hdenInst := denoteCoord_instL lsFun hdenCoord
      obtain ⟨hT0, T', hTRep, hty⟩ :=
        ihCT.2 L hLCT Γ ρ occ rc _ (t{lsFun}) hΓ hloc hres hcoord hmapDen hdenInst
      refine ⟨hT0.mono (Nat.zero_le dep), T', hTRep, ?_⟩
      rw [Expr.wkClosed_instL_subst]
      exact hty
    | _ => simp_all
  refine ⟨hIO, fun hu L hL hps _ dep m k Γ ρ Ξ φ sub hΓ _ _ _ hloc _ hσid _ _ => ?_⟩
  have hsafe : d.Safe := hgate.1 hu
  have huses : ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j L.ps :=
    hps ▸ hgate.2.2 hσid
  have hfootN : CFootprint W g (Form.inputNames W Δ (.infer .full σ e T)) n :=
    .ofKey (.inr (.inr (.const hnd)))
  obtain ⟨occ, hres⟩ := hL.resolvesSafeFoot n d hfootN hdecl hsafe
  obtain ⟨rc, _, _, _, hcoord, _, _, _, hdenAll, _, _, _, _, _⟩ := hL.declSound n d occ hdecl hres
  -- Build `lvList : List (Level L.ps.length)` from `huses` + `hargs`
  have hbuild : ∀ (xs : List Std.U32) (ys : List Lvl),
      xs.mapM W.level = some ys →
      (∀ j ∈ xs, W.LevelUsesOnly j L.ps) →
      ∃ lvList : List (Level L.ps.length),
        List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs lvList ∧
        List.Forall₂ (LvlDenotes L.ps) (ys.map (·.under σ)) lvList := by
    intro xs
    induction xs with
    | nil =>
      intro ys h1 _
      simp at h1; subst h1
      exact ⟨List.nil, .nil, .nil⟩
    | cons a rest ih =>
      intro ys h1 h2
      simp only [List.mapM_cons] at h1
      cases ha : W.level a with
      | none => simp [ha] at h1
      | some ua =>
        simp only [ha, Bind.bind, Option.bind] at h1
        cases hrest : rest.mapM W.level with
        | none => simp [hrest] at h1
        | some urest =>
          simp only [hrest, Pure.pure] at h1
          cases h1
          obtain ⟨ra, hra⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup (h2 a (by simp))
          have huaDen : LvlDenotes L.ps (ua.under σ) ⟦ra⟧ := by
            have heq : ua.under σ = ua := by funext ψ; simp [Lvl.under, CEnv.subst_of_noSubst hσid]
            rw [heq]
            exact rawUnivDenotes_lvlDenotes hra (hL.levelsAgree a ua ha)
          obtain ⟨lvRest, hURest, hLRest⟩ := ih urest hrest (fun j hj => h2 j (by simp [hj]))
          exact ⟨⟦ra⟧ :: lvRest, .cons ⟨ra, hra, rfl⟩ hURest, .cons huaDen hLRest⟩
  obtain ⟨lvList, hUList, hLList⟩ := hbuild (Leap.EndStatement.UniverseArgs.toList us) ls hargs huses
  have hlvLen : lvList.length = d.params.length := by
    have h1 := hLList.length_eq
    simp only [List.length_map] at h1
    omega
  obtain ⟨t, hdenCoord, _⟩ := hdenAll lvList hlvLen
  have hLCT : WorldAgreesC W g (Form.inputNames W Δ (.constType n (ls.map (·.under σ)) T)) L :=
    hL.of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  obtain ⟨hT0, T', hTRep, hty⟩ :=
    ihCT.2 L hLCT Γ ρ occ rc lvList t hΓ hloc.2 hres hcoord hLList hdenCoord
  have htySub : L.E[Γ] ⊢ (t.wkClosed (n := k)).subst sub : T' := by
    rw [Expr.wkClosed_subst]
    exact hty
  refine ⟨hT0.mono (Nat.zero_le dep), t.wkClosed, T',
    .const (hL.nodesAgree e _ hnd) hres hcoord hUList hdenCoord, .const (hL.nodesAgree e _ hnd), hTRep, htySub, ?_⟩
  intro e₂ he₂
  have hLnd := hL.nodesAgree e _ hnd
  cases he₂ with
  | @const _ _ _ _ _ _ _ lvList₂ occ₂ rc₂ t₂ hnd' hres₂ hcoord₂ hUList₂ hden₂ =>
    rw [hLnd] at hnd'; cases hnd'
    rw [hres] at hres₂; cases hres₂
    rw [hcoord] at hcoord₂; cases hcoord₂
    have hlvEq : lvList = lvList₂ := by
      have aux : ∀ {xs : List Std.U32} {l1 l2 : List (Level L.ps.length)},
          List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs l1 →
          List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs l2 →
          l1 = l2 := by
        intro xs l1 l2 h1 h2
        induction h1 generalizing l2 with
        | nil => cases h2; rfl
        | cons ha _ ih =>
          cases h2 with
          | cons hb h2' => exact congrArg₂ List.cons (univDenotes_unique ha hb) (ih h2')
      exact aux hUList hUList₂
    subst hlvEq
    rw [hdenCoord] at hden₂; cases hden₂
    exact htySub
  | bound _ hnd₂ | free hnd₂ _ | sort hnd₂ _ | app hnd₂ _ _ | lam hnd₂ _ _
  | pi hnd₂ _ _ | letE hnd₂ _ _ _ | natLit hnd₂ _ | strLit hnd₂ _
  | proj hnd₂ _ _ _ _ _ _ _ _ _ _ => rw [hLnd] at hnd₂; cases hnd₂

/-! ### 6. `stringFull` Fallback (`Derives.stringFull` → `MotiveStringType .full`, D2) -/

/-- Helper: every `strList` output is neutral (never `.nat`) and `ValScoped` in any logical world,
and its `RepC` reading is unique. -/
private theorem strList_neutral_scoped_unique {W : World} {Δ : Ctx} {check : Bool}
    {cs : List Char} {r : CVal} (h : Derives W Δ (.strList check cs r)) :
    (r.IsNeutral) ∧
    (∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
       (ρ : VarMap L.ζ L.ps.length n), ValScoped W L Γ ρ r) ∧
    (∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
       (ρ : VarMap L.ζ L.ps.length n) (e₁ e₂ : Expr L.ζ L.ps.length n),
       RepC W L Γ ρ r e₁ → RepC W L Γ ρ r e₂ → e₁ = e₂) := by
  have happly_neu : ∀ {n0 : Std.U32} {us0 : List Lvl} {cls0 : nbe.Class} {sp0 : List CVal}
      {a0 r0 : CVal},
      (∀ k, a0 = .nat k → sp0 ≠ List.nil ∨ W.known.nat_succ ≠ some n0 ∨ cls0 ≠ .Constructor) →
      Derives W Δ (.apply (.neutral (.const n0 us0 cls0) sp0) a0 r0) →
      r0 = .neutral (.const n0 us0 cls0) (sp0 ++ [a0]) := by
    intro n0 us0 cls0 sp0 a0 r0 hnot happ
    generalize hf : CVal.neutral (.const n0 us0 cls0) sp0 = fn at happ
    cases happ with
    | beta => cases hf
    | succLit hns =>
      cases hf
      rcases hnot _ rfl with h1 | h2 | h3
      · exact (h1 rfl).elim
      · exact (h2 hns).elim
      · exact (h3 rfl).elim
    | neutralApp =>
      cases hf; rfl
  have hconst_unique : ∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (ρ : VarMap L.ζ L.ps.length n) {cn : Std.U32} {us : List Lvl} {cls : nbe.Class}
      {h₁ h₂ : Expr L.ζ L.ps.length n},
      (∀ u ∈ us, u = Lvl.zero) →
      CHeadRep W L Γ ρ (.const cn us cls) h₁ →
      CHeadRep W L Γ ρ (.const cn us cls) h₂ →
      h₁ = h₂ := by
    intro L n Γ ρ cn us cls h₁ h₂ hus hr1 hr2
    cases hr1 with
    | const hres1 hco1 hls1 hden1 =>
      cases hr2 with
      | const hres2 hco2 hls2 hden2 =>
        rw [hres1] at hres2; cases hres2
        rw [hco1] at hco2; cases hco2
        have hlsEq : ∀ {us' : List Lvl} {l1 l2 : List (Level L.ps.length)},
            (∀ u ∈ us', u = Lvl.zero) →
            List.Forall₂ (LvlDenotes L.ps) us' l1 →
            List.Forall₂ (LvlDenotes L.ps) us' l2 →
            l1 = l2 := by
          intro us' l1 l2 hz h1 h2
          induction h1 generalizing l2 with
          | nil => cases h2; rfl
          | @cons a₀ _ _ _ ha _ ih =>
            cases h2 with
            | cons hb h2' =>
              have haz := hz a₀ (by simp)
              subst haz
              have hle : _ = _ := Level.ext fun ν => by
                have hφ : AssignMatches L.ps (fun p =>
                    if h : p ∈ L.ps then ν ⟨L.ps.idxOf p, List.idxOf_lt_length_of_mem h⟩ else 0) ν := by
                  intro i
                  have hmem : L.ps[i] ∈ L.ps := List.getElem_mem i.isLt
                  simp only [hmem, ↓reduceDIte]
                  congr 1
                  ext
                  exact List.Nodup.idxOf_getElem L.hnodup i.val i.isLt
                have h1' := ha ν _ hφ
                have h2' := hb ν _ hφ
                exact h1'.symm.trans h2'
              exact congrArg₂ List.cons hle (ih (fun u hu => hz u (by simp [hu])) h2')
        have heq := hlsEq hus hls1 hls2
        subst heq
        rw [hden1] at hden2; cases hden2; rfl
  have hzero_den : ∀ (L : LogicalWorld), LvlDenotes L.ps Lvl.zero Level.zero :=
    fun _ _ _ _ => rfl
  induction cs generalizing r with
  | nil =>
    cases h with
    | @strNil _ _ ch ni co cn ol chC niC _ T' _ _ _ _ _ hchN hniN happ _ =>
      obtain ⟨cCh, _, rfl⟩ := hchN
      obtain ⟨cNi, _, rfl⟩ := hniN
      have hrEq : r = .neutral (.const ni ([Lvl.zero]) cNi) ([.neutral (.const ch List.nil cCh) List.nil]) :=
        happly_neu (fun _ h => by cases h) happ
      subst hrEq
      refine ⟨trivial, fun L n Γ ρ => ?_, fun L n Γ ρ e₁ e₂ h1 h2 => ?_⟩
      · refine .neutral (.const fun u hu => ?_) (fun i hi => ?_)
        · simp at hu; subst hu; exact ⟨Level.zero, hzero_den L⟩
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact .neutral (.const fun _ h => by cases h) (fun _ h => by cases h)
      · cases h1 with
        | @neutral _ _ _ args1 hh1 hlen1 ha1 =>
          cases h2 with
          | @neutral _ _ _ args2 hh2 hlen2 ha2 =>
            have hhEq := hconst_unique L Γ ρ (fun u hu => by simp at hu; exact hu) hh1 hh2
            subst hhEq
            match args1, hlen1, args2, hlen2 with
            | [a₁], _, [a₂], _ =>
              have ha1' := ha1 0 (by simp)
              have ha2' := ha2 0 (by simp)
              cases ha1' with
              | @neutral _ _ _ cargs1 hch1 hcl1 _ =>
                cases ha2' with
                | @neutral _ _ _ cargs2 hch2 hcl2 _ =>
                  have hchEq := hconst_unique L Γ ρ (fun _ h => by cases h) hch1 hch2
                  subst hchEq
                  match cargs1, hcl1, cargs2, hcl2 with
                  | [], _, [], _ => rfl
  | cons c' cs' ihL =>
    cases h with
    | @strCons _ _ _ _ ch co cn chC coC cnC L' C1 Ch P _ T' hL _ _ _ hchN hcoN hcnN
        ha1 ha2 ha3 ha4 _ =>
      obtain ⟨cCh, _, rfl⟩ := hchN
      obtain ⟨cCo, _, rfl⟩ := hcoN
      obtain ⟨cCn, _, rfl⟩ := hcnN
      obtain ⟨hLNeu, hLSc, hLUniq⟩ := ihL hL
      have hC1 : C1 = .neutral (.const co ([Lvl.zero]) cCo) ([.neutral (.const ch List.nil cCh) List.nil]) :=
        happly_neu (fun _ h => by cases h) ha1
      subst hC1
      have hP : P = .neutral (.const co ([Lvl.zero]) cCo)
          ([.neutral (.const ch List.nil cCh) List.nil, Ch]) :=
        happly_neu (fun _ _ => .inl (by simp)) ha3
      subst hP
      have hrEq : r = .neutral (.const co ([Lvl.zero]) cCo)
          ([.neutral (.const ch List.nil cCh) List.nil, Ch, L']) :=
        happly_neu (fun _ _ => .inl (by simp)) ha4
      subst hrEq
      -- `Ch` comes from `apply (.neutral (.const cn [] cCn) []) (.nat c'.toNat) Ch` (either `succLit` or `neutralApp`)
      have hChSc : ∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
          (ρ : VarMap L.ζ L.ps.length n), ValScoped W L Γ ρ Ch := by
        intro L n Γ ρ
        generalize hfn : CVal.neutral (.const cn List.nil cCn) List.nil = fn at ha2
        cases ha2 with
        | beta => cases hfn
        | succLit => exact .nat
        | neutralApp =>
          cases hfn
          refine .neutral (.const fun _ h => by cases h) (fun i hi => ?_)
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact .nat
      have hChUniq : ∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
          (ρ : VarMap L.ζ L.ps.length n) (x y : Expr L.ζ L.ps.length n),
          RepC W L Γ ρ Ch x → RepC W L Γ ρ Ch y → x = y := by
        intro L n Γ ρ x y hx hy
        generalize hfn : CVal.neutral (.const cn List.nil cCn) List.nil = fn at ha2
        cases ha2 with
        | beta => cases hfn
        | succLit =>
          cases hx with | nat h1 => cases hy with | nat h2 => rw [h1] at h2; cases h2; rfl
        | neutralApp =>
          cases hfn
          cases hx with
          | @neutral _ _ _ xargs h1 hl1 ha1' =>
            cases hy with
            | @neutral _ _ _ yargs h2 hl2 ha2' =>
              have hEq := hconst_unique L Γ ρ (fun _ h => by cases h) h1 h2
              subst hEq
              match xargs, hl1, yargs, hl2 with
              | [a1], _, [a2], _ =>
                have hx0 := ha1' 0 (by simp)
                have hy0 := ha2' 0 (by simp)
                cases hx0 with | nat hn1 =>
                cases hy0 with | nat hn2 =>
                rw [hn1] at hn2; cases hn2; rfl
      refine ⟨trivial, fun L n Γ ρ => ?_, fun L n Γ ρ e₁ e₂ h1 h2 => ?_⟩
      · refine .neutral (.const fun u hu => ?_) (fun i hi => ?_)
        · simp at hu; subst hu; exact ⟨Level.zero, hzero_den L⟩
        · rcases show i = 0 ∨ i = 1 ∨ i = 2 by simp at hi; omega with rfl | rfl | rfl
          · exact .neutral (.const fun _ h => by cases h) (fun _ h => by cases h)
          · exact hChSc L Γ ρ
          · exact hLSc L Γ ρ
      · cases h1 with
        | @neutral _ _ _ args1 hh1 hlen1 ha1' =>
          cases h2 with
          | @neutral _ _ _ args2 hh2 hlen2 ha2' =>
            have hhEq := hconst_unique L Γ ρ (fun u hu => by simp at hu; exact hu) hh1 hh2
            subst hhEq
            match args1, hlen1, args2, hlen2 with
            | [x0, x1, x2], _, [y0, y1, y2], _ =>
              have hx0 : x0 = y0 := by
                have a := ha1' 0 (by simp)
                have b := ha2' 0 (by simp)
                cases a with | @neutral _ _ _ c1 hc1 hl1 _ =>
                cases b with | @neutral _ _ _ c2 hc2 hl2 _ =>
                have hce := hconst_unique L Γ ρ (fun _ h => by cases h) hc1 hc2
                subst hce
                match c1, hl1, c2, hl2 with | [], _, [], _ => rfl
              have hx1 : x1 = y1 := hChUniq L Γ ρ x1 y1 (ha1' 1 (by simp)) (ha2' 1 (by simp))
              have hx2 : x2 = y2 := hLUniq L Γ ρ x2 y2 (ha1' 2 (by simp)) (ha2' 2 (by simp))
              subst hx0; subst hx1; subst hx2; rfl

/-- Helper: inverting `Derives W Δ (.vtype .full (.neutral (.const ol [] cls) args) actual)`
extracts `(Δ.unsafe_ = false → d_ol.Safe)` from `headConst`. -/
private theorem vtype_full_const_safe {W : World} {Δ : Ctx} {ol : Std.U32} {cls : nbe.Class}
    {args : List CVal} {actual : CVal}
    (h : Derives W Δ (.vtype .full (.neutral (.const ol List.nil cls) args) actual)) :
    ∃ d_ol, W.decl ol = some d_ol ∧ (Δ.unsafe_ = false → d_ol.Safe) := by
  generalize hfm : Form.vtype .full (.neutral (.const ol List.nil cls) args) actual = fm at h
  induction h generalizing cls args <;> try cases hfm
  · rename_i hhead _ _ _
    cases hhead with
    | headConst hdecl _ hgate _ => exact ⟨_, hdecl, (hgate rfl).1⟩
  · rename_i htv _ ih
    cases htv with
    | neutral hh _ =>
      cases hh with
      | const _ _ => exact ih rfl

/-- Soundness of the `stringFull` fallback rule under D2 (`d_str.params = []` +
`Δ.unsafe_ = false → d_str.Safe`) and clean two-sided `MotiveConv`:
proves output footprint closure, the full unconditional `.full` half of `MotiveStringType .full`,
and the `.io` half whenever `Δ.unsafe_ = false`.
(Note: the `.io` half when `Δ.unsafe_ = true` is blocked by the same `unsafe String` reason as
`stringIO`, since `Δ.unsafe_ = false → d_str.Safe` is vacuous in an unsafe scope.) -/
theorem sound_stringFull {W : World} {g : GenContextC} {Δ : Ctx}
    {e : Std.U32} {s : String} {Lval : CVal} {ol : Std.U32}
    {n_str : Std.U32} {d_str : DeclInfo} {τ : CVal} {dir : Bool}
    {olCv ctorV actualV : CVal}
    (hkm : GenKnownMatch W g)
    (hnd : W.node e = some (.Str s))
    (hstrKn : W.Known W.known.string n_str)
    (hstrNam : W.Named n_str List.nil τ)
    (hstrDecl : W.decl n_str = some d_str)
    (hstrParams : d_str.params = List.nil)
    (hstrSafe : Δ.unsafe_ = false → d_str.Safe)
    (hLder : Derives W Δ (.strList true s.toList Lval))
    (ihL : SoundnessMotive W g Δ (.strList true s.toList Lval))
    (holKn : W.Known W.known.string_of_list ol)
    (holNam : W.Named ol List.nil olCv)
    (happDer : Derives W Δ (.apply olCv Lval ctorV))
    (hvtDer : Derives W Δ (.vtype .full ctorV actualV))
    (ihV : SoundnessMotive W g Δ (.vtype .full ctorV actualV))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv actualV τ))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv τ actualV)) :
    (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.stringType .full (.str e) τ)) c) ∧
    (Δ.unsafe_ = false →
     ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.stringType .full (.str e) τ)) L →
       ∀ (d : Nat) {m : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 m) (ρ : VarMap L.ζ L.ps.length m)
         (s' : Expr L.ζ L.ps.length m),
         (L.E[Γ] ⊢ ok) →
         RigidDomBelow ρ.rigid d →
         LocalsPartialOK W L Γ ρ Δ.locals →
         RepC W L Γ ρ (.str e) s' →
         (∃ T, L.E[Γ] ⊢ s' : T) →
         τ.Below 0 ∧
         ∃ T' : Expr L.ζ L.ps.length m, RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ s' : T')) ∧
    (Δ.unsafe_ = false →
     ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.stringType .full (.str e) τ)) L →
       L.ps = Δ.params → L.unsafe_ = false →
       ∀ {m : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 m) (ρ : VarMap L.ζ L.ps.length m),
         (L.E[Γ] ⊢ ok) →
         LocalsOK W L Γ ρ Δ.locals →
         τ.Below 0 ∧
         ∃ (s' T' : Expr L.ζ L.ps.length m),
           RepC W L Γ ρ (.str e) s' ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ s' : T')) := by
  obtain ⟨clsStr, _, rfl⟩ := hstrNam
  obtain ⟨clsOl, _, rfl⟩ := holNam
  have hstrMem : (`String : Lean.Name) ∈ fixedSpellings := by decide
  have holMem : (`String.ofList : Lean.Name) ∈ fixedSpellings := by decide
  have hfoot : ∀ c, CValNames W.node (.neutral (.const n_str List.nil clsStr) List.nil) c →
      CFootprint W g (Form.inputNames W Δ (.stringType .full (.str e)
        (.neutral (.const n_str List.nil clsStr) List.nil))) c := by
    intro c hc
    cases hc with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`String, hstrMem, hkm.string.symm.trans hstrKn.1⟩
    | neuSpine hv _ => cases hv
  -- `Lval` is neutral, `ValScoped`, and has unique `RepC`
  obtain ⟨hLNeu, hLSc, hLUniq⟩ := strList_neutral_scoped_unique hLder
  -- `happDer` MUST be `neutralApp`, so `ctorV = .neutral (.const ol [] clsOl) [Lval]`
  have hctorEq : ctorV = .neutral (.const ol List.nil clsOl) ([Lval]) := by
    generalize hfn : CVal.neutral (.const ol List.nil clsOl) List.nil = fn at happDer
    cases happDer with
    | beta => cases hfn
    | succLit => cases hLNeu
    | neutralApp => cases hfn; rfl
  subst hctorEq
  -- Footprint closure for `Lval`, `ctorV`, `actualV`
  have hfootL : ∀ c, CValNames W.node Lval c →
      CFootprint W g (Form.inputNames W Δ (.stringType .full (.str e)
        (.neutral (.const n_str List.nil clsStr) List.nil))) c :=
    fun c hc => (ihL.1 c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl hx; cases hx)
  have hfootCtor : ∀ c, CValNames W.node (.neutral (.const ol List.nil clsOl) ([Lval])) c →
      CFootprint W g (Form.inputNames W Δ (.stringType .full (.str e)
        (.neutral (.const n_str List.nil clsStr) List.nil))) c := by
    intro c hc
    cases hc with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`String.ofList, holMem, hkm.string_of_list.symm.trans holKn.1⟩
    | neuSpine hm hv =>
      simp only [List.mem_singleton] at hm
      subst hm
      exact hfootL c hv
  have hfootAct : ∀ c, CValNames W.node actualV c →
      CFootprint W g (Form.inputNames W Δ (.stringType .full (.str e)
        (.neutral (.const n_str List.nil clsStr) List.nil))) c :=
    fun c hc => (ihV.1.1 c hc).mono (fun x hx => by
      rcases hx with hx | hx; exact .ofKey (.inl hx); exact hfootCtor x hx)
  -- Helper: from `Δ.unsafe_ = false` and `WorldAgreesC`, construct `strT` with `RepC` and typing
  have mkStrT : ∀ (hu : Δ.unsafe_ = false) (L : LogicalWorld)
      (hL : WorldAgreesC W g (Form.inputNames W Δ (.stringType .full (.str e)
        (.neutral (.const n_str List.nil clsStr) List.nil))) L)
      {m : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 m) (ρ : VarMap L.ζ L.ps.length m),
      (L.E[Γ] ⊢ ok) →
      ∃ (strT : Expr L.ζ L.ps.length 0) (Tstr : Expr L.ζ L.ps.length m),
        RepC W L Γ ρ (.neutral (.const n_str List.nil clsStr) List.nil) strT.wkClosed ∧
        (L.E[Γ] ⊢ strT.wkClosed : Tstr) := by
    intro hu L hL m Γ ρ hΓ
    have hsp := hL.spellingsAgree `String hstrMem
    have hgn : g.resolve `String = some n_str := hkm.string.symm.trans hstrKn.1
    have hs := hstrSafe hu
    simp only [hgn, hstrDecl, hs.1, hs.2, and_self, ↓reduceIte] at hsp
    obtain ⟨occ, hres, _⟩ := hsp
    obtain ⟨rc, _, ty₀, _, hcoord, _, _, _, hdenAll, _, _, _, _, _⟩ := hL.declSound n_str d_str occ hstrDecl hres
    obtain ⟨strT, hden, hty⟩ := hdenAll List.nil (by simp [hstrParams])
    exact ⟨strT, _,
      RepC.neutral (args' := List.nil) (.const hres hcoord .nil hden) rfl (fun _ hi => by cases hi),
      Defeq.wkClosed_defeq hΓ hty⟩
  -- Shared conversion step from `RepC actualV actual'` + `L.E[Γ] ⊢ s' : actual'` + `strT`
  have convActualStr : ∀ (hu : Δ.unsafe_ = false) (L : LogicalWorld)
      (hL : WorldAgreesC W g (Form.inputNames W Δ (.stringType .full (.str e)
        (.neutral (.const n_str List.nil clsStr) List.nil))) L)
      (dep : Nat) {m : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 m) (ρ : VarMap L.ζ L.ps.length m)
      (s' actual' : Expr L.ζ L.ps.length m),
      (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid dep → LocalsPartialOK W L Γ ρ Δ.locals →
      actualV.Below dep →
      RepC W L Γ ρ actualV actual' → (L.E[Γ] ⊢ s' : actual') →
      ∃ T' : Expr L.ζ L.ps.length m,
        RepC W L Γ ρ (.neutral (.const n_str List.nil clsStr) List.nil) T' ∧
        (L.E[Γ] ⊢ s' : T') := by
    intro hu L hL dep m Γ ρ s' actual' hΓ hρ hloc hactB hactRep hsAct
    obtain ⟨strT, Tstr, hstrRep, hstrTy⟩ := mkStrT hu L hL Γ ρ hΓ
    have ⟨uAct, hactSort⟩ := hsAct.regular
    have hτB : (CVal.neutral (.const n_str List.nil clsStr) List.nil).Below dep :=
      .neutral .const (fun _ h => by cases h)
    have hEq : L.E[Γ] ⊢ actual' ≡ strT.wkClosed : .sort uAct := by
      cases hdir : dir with
      | true =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ
            (.conv actualV (.neutral (.const n_str List.nil clsStr) List.nil))) L :=
          hL.mono (fun c hc => by
            rcases hc with hc | hc | hc
            · exact .ofKey (.inl hc)
            · exact hfootAct c hc
            · exact hfoot c hc)
        exact ihC1 hdir L hLC dep Γ ρ actual' strT.wkClosed (.sort uAct) Tstr
          hΓ hρ hloc hactB hτB hactRep hstrRep hactSort hstrTy
      | false =>
        have hLC : WorldAgreesC W g (Form.inputNames W Δ
            (.conv (.neutral (.const n_str List.nil clsStr) List.nil) actualV)) L :=
          hL.mono (fun c hc => by
            rcases hc with hc | hc | hc
            · exact .ofKey (.inl hc)
            · exact hfoot c hc
            · exact hfootAct c hc)
        have hsym := ihC2 hdir L hLC dep Γ ρ strT.wkClosed actual' Tstr (.sort uAct)
          hΓ hρ hloc hτB hactB hstrRep hactRep hstrTy hactSort
        exact Defeq.retype L.hE hΓ hsym.symm hactSort
    exact ⟨strT.wkClosed, hstrRep, Defeq.defeqDF hEq hsAct⟩
  refine ⟨hfoot, ?_, ?_⟩
  · -- Half 1 (`.io` half under `Δ.unsafe_ = false`)
    intro hu L hL dep m Γ ρ s' hΓ hρ hloc hsRep hsTy
    cases hsRep with
    | @str _ s₀ t₀ hnd' hlitS =>
      rw [hnd] at hnd'; cases hnd'
      simp only [litS, Bind.bind, Option.bind, Pure.pure] at hlitS
      cases holC_eq : litC (ℓ := L.ps.length) L.E L.B `String.ofList List.nil with
      | none => simp only [holC_eq, reduceCtorEq] at hlitS
      | some ol₀ =>
        simp only [holC_eq] at hlitS
        cases hl_eq : litL (ℓ := L.ps.length) L.E L.B s.toList with
        | none => simp only [hl_eq, reduceCtorEq] at hlitS
        | some listT =>
          simp only [hl_eq, Option.some.injEq] at hlitS
          subst hlitS
          -- Extract `CHeadRep (.const ol [] clsOl) ol₀.wkClosed` from `holC_eq` + `spellingsAgree`
          obtain ⟨d_ol, hd_ol, holSafe⟩ := vtype_full_const_safe hvtDer
          have hspOl := hL.spellingsAgree `String.ofList holMem
          have hgol : g.resolve `String.ofList = some ol := hkm.string_of_list.symm.trans holKn.1
          have hsOl := holSafe hu
          simp only [hgol, hd_ol, hsOl.1, hsOl.2, and_self, ↓reduceIte] at hspOl
          obtain ⟨occOl, hresOl, hsupOl⟩ := hspOl
          unfold litC at holC_eq
          rw [hsupOl] at holC_eq
          simp only [Bind.bind, Option.bind] at holC_eq
          cases hcoOl : L.B.coord occOl with
          | none => simp [hcoOl] at holC_eq
          | some rcOl =>
            simp only [hcoOl] at holC_eq
            have hLL : WorldAgreesC W g (Form.inputNames W Δ (.strList true s.toList Lval)) L :=
              hL.of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; cases hx)
            obtain ⟨hLB0, _, hLRepFn⟩ := ihL.2 L hLL Γ ρ hΓ hloc
            have hLRep : RepC W L Γ ρ Lval listT.wkClosed := hLRepFn listT hl_eq
            have hctorRep : RepC W L Γ ρ (.neutral (.const ol List.nil clsOl) ([Lval]))
                (Expr.app ol₀ listT).wkClosed := by
              have h1 : RepC W L Γ ρ (.neutral (.const ol List.nil clsOl) ([Lval]))
                  (applyArgs ol₀.wkClosed ([listT.wkClosed])) :=
                RepC.neutral (.const hresOl hcoOl .nil holC_eq) rfl (fun i hi => by
                  have hi0 : i = 0 := by simp at hi; omega
                  subst hi0; exact hLRep)
              simpa [applyArgs, Expr.wkClosed_app] using h1
            have hLV : WorldAgreesC W g (Form.inputNames W Δ
                (.vtype .io (.neutral (.const ol List.nil clsOl) ([Lval])) actualV)) L :=
              hL.mono (fun c hc => by
                rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootCtor c hc)
            have hctorB : (CVal.neutral (.const ol List.nil clsOl) ([Lval])).Below dep :=
              .neutral .const (fun a ha => by
                simp at ha; subst ha; exact hLB0.mono (Nat.zero_le dep))
            obtain ⟨hactB, actual', hactRep, hsAct⟩ :=
              ihV.1.2 L hLV dep Γ ρ (Expr.app ol₀ listT).wkClosed hΓ hρ hloc hctorB hctorRep hsTy
            exact ⟨.neutral .const (fun _ h => by cases h),
              convActualStr hu L hL dep Γ ρ _ actual' hΓ hρ hloc hactB hactRep hsAct⟩
  · -- Half 2 (full unconditional `.full` half of `MotiveStringType .full`)
    intro hu L hL hps hLu m Γ ρ hΓ hloc
    have hLL : WorldAgreesC W g (Form.inputNames W Δ (.strList true s.toList Lval)) L :=
      hL.of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; cases hx)
    obtain ⟨hLB0, hLFull, _⟩ := ihL.2 L hLL Γ ρ hΓ hloc.2
    obtain ⟨listT, _, hl_eq, hLRep, _⟩ := hLFull rfl hu hps hLu hloc
    have hctorB : (CVal.neutral (.const ol List.nil clsOl) ([Lval])).Below 0 :=
      .neutral .const (fun a ha => by simp at ha; subst ha; exact hLB0)
    have hLV : WorldAgreesC W g (Form.inputNames W Δ
        (.vtype .full (.neutral (.const ol List.nil clsOl) ([Lval])) actualV)) L :=
      hL.mono (fun c hc => by
        rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootCtor c hc)
    -- `ρ.rigid` may have entries ≥ 0; restrict `ρ` to `ρ₀ := ρ.restrictRigid 0` (`RigidDomBelow ρ₀.rigid 0`)
    -- since `ctorV`, `actualV`, and `τ` all have `.Below 0`!
    let ρ₀ : VarMap L.ζ L.ps.length m := ρ.restrictRigid 0
    have hρ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => by simp [ρ₀, VarMap.restrictRigid, restrictRigid] at h
    have hloc₀ : LocalsOK W L Γ ρ₀ Δ.locals := hloc.restrictRigid (k := 0)
    have hctorSc₀ : ValScoped W L Γ ρ₀ (.neutral (.const ol List.nil clsOl) ([Lval])) :=
      .neutral (.const fun _ h => by cases h) (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hLSc L Γ ρ₀)
    obtain ⟨hactB, ctor', actual', hctorRep, hactRep, hctorTy⟩ :=
      ihV.2 hu L hLV hps hLu 0 Γ ρ₀ hΓ hρ₀ hloc₀ hctorB hctorSc₀
    -- Unpack `hctorRep` to recover `litS L.E L.B s = some (.app ol₀ listT)`
    cases hctorRep with
    | @neutral _ _ ol' args' holRep hlen hargsRep =>
      cases holRep with
      | @const _ _ _ occOl rcOl lvOl ol₀ hresOl hcoOl hlsOl hdenOl =>
        cases hlsOl with
        | nil =>
          match args', hlen with
          | [L'], _ =>
            have hLRep' := hargsRep 0 (by simp)
            have hLRep₀ : RepC W L Γ ρ₀ Lval listT.wkClosed :=
              repC_frame L 0 Γ ρ ρ₀ Lval listT.wkClosed hLB0 rfl (fun _ h => by omega) hLRep
            have hLEq : L' = listT.wkClosed := hLUniq L Γ ρ₀ L' listT.wkClosed hLRep' hLRep₀
            subst hLEq
            -- Connect `hresOl` to `L.B.support `String.ofList` via `vtype_full_const_safe` + `spellingsAgree`
            obtain ⟨d_ol, hd_ol, holSafe⟩ := vtype_full_const_safe hvtDer
            have hspOl := hL.spellingsAgree `String.ofList holMem
            have hgol : g.resolve `String.ofList = some ol := hkm.string_of_list.symm.trans holKn.1
            have hsOl := holSafe hu
            simp only [hgol, hd_ol, hsOl.1, hsOl.2, and_self, ↓reduceIte] at hspOl
            obtain ⟨occOl', hresOl', hsupOl⟩ := hspOl
            rw [hresOl] at hresOl'; cases hresOl'
            have hlitOl : litC L.E L.B `String.ofList List.nil = some ol₀ := by
              simp [litC, hsupOl, hcoOl, hdenOl]
            have hlitS : litS L.E L.B s = some (.app ol₀ listT) := by
              simp [litS, hlitOl, hl_eq]
            have hctorEqExpr : applyArgs (ol₀.wkClosed (n := m)) ([listT.wkClosed]) =
                (Expr.app ol₀ listT).wkClosed := by
              simp [applyArgs, Expr.wkClosed_app]
            rw [hctorEqExpr] at hctorTy
            obtain ⟨T', hTRep₀, hsTy⟩ :=
              convActualStr hu L hL 0 Γ ρ₀ _ actual' hΓ hρ₀ hloc₀.2 hactB hactRep hctorTy
            have hTRep : RepC W L Γ ρ (.neutral (.const n_str List.nil clsStr) List.nil) T' :=
              repC_frame L 0 Γ ρ₀ ρ _ T' (.neutral .const (fun _ h => by cases h))
                rfl (fun _ h => by omega) hTRep₀
            exact ⟨.neutral .const (fun _ h => by cases h),
              (Expr.app ol₀ listT).wkClosed, T', .str hnd hlitS, hTRep, hsTy⟩

end Layered.Nbe.Sound

