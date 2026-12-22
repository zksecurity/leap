import Layered.Nbe.Sound.PartialRecTheory
import Layered.Nbe.Sound.ConvAndCongRules

/-!
# Soundness Preservation — Partial Recursor Eta-Expansion + Iota Rules (3 Rules)

Proves `SoundnessMotive` preservation for the 3 partial-recursor eta-iota rules:
1. `sound_partialRecBase` (`Derives.partialRecBase` → `MotivePartialRec`)
2. `sound_partialRecStep` (`Derives.partialRecStep` → `MotivePartialRec`)
3. `sound_convPartialRec` (`Derives.convPartialRec` → `MotiveConv`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean

namespace Layered.Nbe.Sound

private abbrev cFootprint_mono := @CFootprint.of_sub
private abbrev cFootprint_bind := @CFootprint.mono

/-- Base case (`remaining == 0`): `s` reduces via `step` (iota) to `r`, and `other ≡ r` (or
`r ≡ other`). No separate `conv_types(o_ty, s_ty)` premise is needed; `Defeq.uniqTy` supplies
`T_o ≡ T_s typ`. -/
theorem sound_partialRecBase {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {other o_ty s s_ty r : CVal} {dirB : Bool}
    (ihStep : SoundnessMotiveP BInv W g Δ (.step s r))
    (ihConvF : dirB = true → SoundnessMotiveP BInv W g Δ (.conv other r))
    (ihConvR : dirB = false → SoundnessMotiveP BInv W g Δ (.conv r other)) :
    SoundnessMotiveP BInv W g Δ (.partialRec other o_ty s s_ty 0) := by
  have hfoot_step : ∀ x, Form.inputNames W Δ (.step s r) x →
      Form.inputNames W Δ (.partialRec other o_ty s s_ty 0) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr (.inl hx)))
  have hfoot_convF : ∀ x, Form.inputNames W Δ (.conv other r) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty 0)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact cFootprint_mono hfoot_step (ihStep.1 x hx)
  have hfoot_convR : ∀ x, Form.inputNames W Δ (.conv r other) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty 0)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_step (ihStep.1 x hx)
    · exact .ofKey (.inr (.inl hx))
  intro L hL d _ Γ ρ o' s' T_o T_s hΓ hρ hloc hoB _ hsB _ hoRep hsRep _ _ hoTy hsTy
  have hLstep := hL.of_sub hfoot_step
  obtain ⟨hrB, r', hrRep, hsStep⟩ :=
    ihStep.2 L hLstep d Γ ρ s' hΓ hρ hloc hsB hsRep ⟨T_s, hsTy⟩
  have hIota : L.E[Γ] ⊢ s' ≡ r' : T_s := hsStep T_s hsTy
  cases hdir : dirB with
  | true =>
    have hLconv := hL.mono hfoot_convF
    have hConv : L.E[Γ] ⊢ o' ≡ r' : T_o :=
      ihConvF hdir L hLconv d Γ ρ o' r' T_o T_s hΓ hρ hloc hoB hrB hoRep hrRep hoTy hIota.right
    exact partialRec_base_close_fwd L.hE hΓ hIota hConv
  | false =>
    have hLconv := hL.mono hfoot_convR
    have hConv : L.E[Γ] ⊢ r' ≡ o' : T_s :=
      ihConvR hdir L hLconv d Γ ρ r' o' T_s T_o hΓ hρ hloc hrB hoB hrRep hoRep hIota.right hoTy
    exact partialRec_base_close_rev L.hE hΓ hoTy hIota hConv

/-- Opening step (`remaining = rem + 1`): expose both Π types, compare domains, open both
operands and both dependent codomains at the shared fresh rigid variable `k : Ds`, recurse on
`rem`, and close back at both original types `T_o` and `T_s`. -/
theorem sound_partialRecStep {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {other o_ty s s_ty Ps Po Ds Do s' o' sTy0 sTy' oTy0 oTy' : CVal}
    {rem k : Nat} {dirD : Bool}
    (ihWhnfS : SoundnessMotiveP BInv W g Δ (.whnf s_ty Ps))
    (hPiS : IsPi Ps)
    (ihWhnfO : SoundnessMotiveP BInv W g Δ (.whnf o_ty Po))
    (hPiO : IsPi Po)
    (ihDomS : SoundnessMotiveP BInv W g Δ (.dom Ps Ds))
    (ihDomO : SoundnessMotiveP BInv W g Δ (.dom Po Do))
    (ihConvDF : dirD = true → SoundnessMotiveP BInv W g Δ (.conv Do Ds))
    (ihConvDR : dirD = false → SoundnessMotiveP BInv W g Δ (.conv Ds Do))
    (hoB_k : other.Below k) (_hotB_k : o_ty.Below k) (hsB_k : s.Below k) (_hstB_k : s_ty.Below k)
    (hPsB_k : Ps.Below k) (hPoB_k : Po.Below k) (hDsB_k : Ds.Below k) (_hDoB_k : Do.Below k)
    (ihAppS : SoundnessMotiveP BInv W g Δ (.apply s (.rigidVar k Ds) s'))
    (ihAppO : SoundnessMotiveP BInv W g Δ (.apply other (.rigidVar k Ds) o'))
    (ihInstS : SoundnessMotiveP BInv W g Δ (.inst Ps (.rigidVar k Ds) sTy0))
    (ihWhnfS' : SoundnessMotiveP BInv W g Δ (.whnf sTy0 sTy'))
    (ihInstO : SoundnessMotiveP BInv W g Δ (.inst Po (.rigidVar k Ds) oTy0))
    (ihWhnfO' : SoundnessMotiveP BInv W g Δ (.whnf oTy0 oTy'))
    (ihRec : SoundnessMotiveP BInv W g Δ (.partialRec o' oTy' s' sTy' rem)) :
    SoundnessMotiveP BInv W g Δ (.partialRec other o_ty s s_ty (rem + 1)) := by
  -- Footprint inclusions for all sub-derivations
  have hfoot_ws : ∀ x, Form.inputNames W Δ (.whnf s_ty Ps) x →
      Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr (.inr hx)))
  have hfoot_wo : ∀ x, Form.inputNames W Δ (.whnf o_ty Po) x →
      Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
  have hfoot_domS : ∀ x, Form.inputNames W Δ (.dom Ps Ds) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_ws (ihWhnfS.1 x hx)
  have hfoot_domO : ∀ x, Form.inputNames W Δ (.dom Po Do) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_wo (ihWhnfO.1 x hx)
  have hfoot_convDF : ∀ x, Form.inputNames W Δ (.conv Do Ds) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_domO (ihDomO.1 x hx)
    · exact cFootprint_bind hfoot_domS (ihDomS.1 x hx)
  have hfoot_convDR : ∀ x, Form.inputNames W Δ (.conv Ds Do) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_domS (ihDomS.1 x hx)
    · exact cFootprint_bind hfoot_domO (ihDomO.1 x hx)
  have hfoot_rigidDs : ∀ x, CValNames W.node (.rigidVar k Ds) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx
    cases hx with
    | neuHead hh =>
      cases hh with
      | rigid hD => exact cFootprint_bind hfoot_domS (ihDomS.1 x hD)
    | neuSpine hm _ => cases hm
  have hfoot_appS : ∀ x, Form.inputNames W Δ (.apply s (.rigidVar k Ds) s') x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inr (.inr (.inl hx))))
    · exact hfoot_rigidDs x hx
  have hfoot_appO : ∀ x, Form.inputNames W Δ (.apply other (.rigidVar k Ds) o') x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact hfoot_rigidDs x hx
  have hfoot_instS : ∀ x, Form.inputNames W Δ (.inst Ps (.rigidVar k Ds) sTy0) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_ws (ihWhnfS.1 x hx)
    · exact hfoot_rigidDs x hx
  have hfoot_ws' : ∀ x, Form.inputNames W Δ (.whnf sTy0 sTy') x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_instS (ihInstS.1 x hx)
  have hfoot_instO : ∀ x, Form.inputNames W Δ (.inst Po (.rigidVar k Ds) oTy0) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_wo (ihWhnfO.1 x hx)
    · exact hfoot_rigidDs x hx
  have hfoot_wo' : ∀ x, Form.inputNames W Δ (.whnf oTy0 oTy') x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_instO (ihInstO.1 x hx)
  have hfoot_rec : ∀ x, Form.inputNames W Δ (.partialRec o' oTy' s' sTy' rem) x →
      CFootprint W g (Form.inputNames W Δ (.partialRec other o_ty s s_ty (rem + 1))) x := by
    intro x hx; rcases hx with hx | hx | hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_appO (ihAppO.1 x hx)
    · exact cFootprint_bind hfoot_wo' (ihWhnfO'.1 x hx)
    · exact cFootprint_bind hfoot_appS (ihAppS.1 x hx)
    · exact cFootprint_bind hfoot_ws' (ihWhnfS'.1 x hx)
  intro L hL d n Γ ρ o0 s0 T_o T_s hΓ hρ hloc hoB hotB hsB hstB hoRep hsRep
    ⟨T_o', hTo'Rep, hToEq⟩ ⟨T_s', hTs'Rep, hTsEq⟩ hoTy hsTy
  have hLws := hL.of_sub hfoot_ws
  have hLwo := hL.of_sub hfoot_wo
  have hLdomS := hL.mono hfoot_domS
  have hLdomO := hL.mono hfoot_domO
  have hLappS := hL.mono hfoot_appS
  have hLappO := hL.mono hfoot_appO
  have hLinstS := hL.mono hfoot_instS
  have hLws' := hL.mono hfoot_ws'
  have hLinstO := hL.mono hfoot_instO
  have hLwo' := hL.mono hfoot_wo'
  have hLrec := hL.mono hfoot_rec
  -- 1. Normalize `s_ty` → `Ps` and `o_ty` → `Po`, both Π types
  have ⟨uTs', hTs'Sort⟩ := hTsEq.right
  obtain ⟨hPsB_d, Ps', hPsRep, hTsPs⟩ :=
    ihWhnfS.2 L hLws d Γ ρ T_s' hΓ hρ hloc hstB hTs'Rep ⟨.sort uTs', hTs'Sort⟩
  have hTsPs' := hTsPs (.sort uTs') hTs'Sort
  obtain ⟨Ds₀, Bs₀, rfl⟩ : ∃ Ds₀ Bs₀, Ps' = .forallE Ds₀ Bs₀ := by
    cases Ps with
    | pi _ _ _ | lamType _ _ _ => cases hPsRep; exact ⟨_, _, rfl⟩
    | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hPiS
  have ⟨uTo', hTo'Sort⟩ := hToEq.right
  obtain ⟨hPoB_d, Po', hPoRep, hToPo⟩ :=
    ihWhnfO.2 L hLwo d Γ ρ T_o' hΓ hρ hloc hotB hTo'Rep ⟨.sort uTo', hTo'Sort⟩
  have hToPo' := hToPo (.sort uTo') hTo'Sort
  obtain ⟨Do₀, Bo₀, rfl⟩ : ∃ Do₀ Bo₀, Po' = .forallE Do₀ Bo₀ := by
    cases Po with
    | pi _ _ _ | lamType _ _ _ => cases hPoRep; exact ⟨_, _, rfl⟩
    | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hPiO
  -- 2. Extract domain representations `Ds'` and `Do'` and compare them
  have ⟨⟨uDs, hDs₀Sort⟩, ⟨uBs, hBs₀Sort⟩⟩ := Defeq.forallE_inv hTsPs'.right
  have ⟨⟨uDo, hDo₀Sort⟩, ⟨uBo, hBo₀Sort⟩⟩ := Defeq.forallE_inv hToPo'.right
  obtain ⟨hDsB_d, Ds', hDsRep, hDsEq⟩ :=
    ihDomS.2.1 L hLdomS d Γ ρ Ds₀ Bs₀ hΓ hρ hloc hPsB_d (Or.inl hPsRep) ⟨uDs, hDs₀Sort⟩
  have hDsEq' := hDsEq uDs hDs₀Sort
  obtain ⟨hDoB_d, Do', hDoRep, hDoEq⟩ :=
    ihDomO.2.1 L hLdomO d Γ ρ Do₀ Bo₀ hΓ hρ hloc hPoB_d (Or.inl hPoRep) ⟨uDo, hDo₀Sort⟩
  have hDoEq' := hDoEq uDo hDo₀Sort
  have hDom'TEq : L.E[Γ] ⊢ Do' ≡ Ds' typ := by
    cases hdir : dirD with
    | true =>
      have hLconv := hL.mono hfoot_convDF
      have hEq := ihConvDF hdir L hLconv d Γ ρ Do' Ds' (.sort uDo) (.sort uDs)
        hΓ hρ hloc hDoB_d hDsB_d hDoRep hDsRep hDoEq'.right hDsEq'.right
      exact .ofDefEq hEq
    | false =>
      have hLconv := hL.mono hfoot_convDR
      have hEq := ihConvDR hdir L hLconv d Γ ρ Ds' Do' (.sort uDs) (.sort uDo)
        hΓ hρ hloc hDsB_d hDoB_d hDsRep hDoRep hDsEq'.right hDoEq'.right
      exact (TypeEq.ofDefEq hEq).symm
  have hDom₀TEq : L.E[Γ] ⊢ Do₀ ≡ Ds₀ typ :=
    (TypeEq.ofDefEq hDoEq').trans (hDom'TEq.trans (TypeEq.ofDefEq hDsEq'.symm))
  have hDom₀Ds'TEq : L.E[Γ] ⊢ Do₀ ≡ Ds' typ :=
    (TypeEq.ofDefEq hDoEq').trans hDom'TEq
  -- 3. Lift into `Γ.snoc Ds'` with fresh rigid variable `k` at `Fin.last n`
  have hΓDs' : L.E[Γ.snoc Ds'] ⊢ ok := hΓ.snoc ⟨uDs, hDsEq'.right⟩
  let ρ' := (ρ.restrictRigid k).extendRigid k
  have hρ' : RigidDomBelow ρ'.rigid (k + 1) :=
    RigidDomBelow.extend (RigidDomBelow.restrict (β := ρ.rigid) (k := k))
  have hloc' : LocalsPartialOK W L (Γ.snoc Ds') ρ' Δ.locals :=
    (hloc.restrictRigid (k := k)).extendRigid
  have hLift : ∀ {v : CVal} {e : Expr L.ζ L.ps.length n},
      v.Below k → RepC W L Γ ρ v e → RepC W L (Γ.snoc Ds') ρ' v e.wk := by
    intro v e hvk hr
    have hr_r := repC_frame L k Γ ρ (ρ.restrictRigid k) v e hvk rfl
      (fun lvl hlvl => restrictRigid_agree ρ.rigid k lvl hlvl) hr
    have hr_w := repC_wk L Γ Ds' (ρ.restrictRigid k) v e hr_r
    exact repC_frame L k (Γ.snoc Ds') (ρ.restrictRigid k).wk ρ' v e.wk hvk rfl
      (fun lvl hlvl => extendRigid_agree_map (restrictRigid ρ.rigid k) k lvl hlvl) hr_w
  have hoRep' : RepC W L (Γ.snoc Ds') ρ' other o0.wk := hLift hoB_k hoRep
  have hsRep' : RepC W L (Γ.snoc Ds') ρ' s s0.wk := hLift hsB_k hsRep
  have hPsRep' : RepC W L (Γ.snoc Ds') ρ' Ps (.forallE Ds₀.wk (Bs₀.wkFrom n)) := by
    simpa [Expr.wk] using hLift hPsB_k hPsRep
  have hPoRep' : RepC W L (Γ.snoc Ds') ρ' Po (.forallE Do₀.wk (Bo₀.wkFrom n)) := by
    simpa [Expr.wk] using hLift hPoB_k hPoRep
  have hDsRep' : RepC W L (Γ.snoc Ds') ρ' Ds Ds'.wk := hLift hDsB_k hDsRep
  have hRigidHead : CHeadRep W L (Γ.snoc Ds') ρ' (.rigid k Ds) (.var (Fin.last n)) :=
    .rigid (by simp [ρ', VarMap.extendRigid, extendRigid]) (by simpa [Ctx.get_last] using hDsRep')
  have hRigidRep : RepC W L (Γ.snoc Ds') ρ' (.rigidVar k Ds) (.var (Fin.last n)) :=
    .neutral (args' := List.nil) hRigidHead rfl (fun _ hi => by cases hi)
  -- 4. Open `s0` and `o0` in `Γ.snoc Ds'` at `Fin.last n`
  have hTsPi : L.E[Γ] ⊢ T_s ≡ .forallE Ds₀ Bs₀ typ := hTsEq.trans (.ofDefEq hTsPs')
  have hToPi : L.E[Γ] ⊢ T_o ≡ .forallE Do₀ Bo₀ typ := hToEq.trans (.ofDefEq hToPo')
  have hsPi : L.E[Γ] ⊢ s0 : .forallE Ds₀ Bs₀ := hTsPi.conv hsTy
  have hoPi : L.E[Γ] ⊢ o0 : .forallE Do₀ Bo₀ := hToPi.conv hoTy
  -- Also transport `Bs₀` and `Bo₀` into `Γ.snoc Ds'`
  have hBs₀Ds' : L.E[Γ.snoc Ds'] ⊢ Bs₀ : .sort uBs := Defeq.snocConv hDsEq' hBs₀Sort
  have hBo₀Ds' : L.E[Γ.snoc Ds'] ⊢ Bo₀ : .sort uBo := Defeq.snocConvTy hDom₀Ds'TEq hBo₀Sort
  have hVarDs' : L.E[Γ.snoc Ds'] ⊢ .var (Fin.last n) : Ds'.wk := by
    simpa [Ctx.get_last] using hΓDs'.var (Fin.last n)
  have hVarDs₀ : L.E[Γ.snoc Ds'] ⊢ .var (Fin.last n) : Ds₀.wk :=
    Defeq.defeqDF (hDsEq'.wk Ds').symm hVarDs'
  have hWkSubst : L.E[Γ.snoc Ds'] ⊢ Subst.wk ⊣ Γ := by
    intro v
    have hv := hΓDs'.var v.castSucc
    have hne : v.val ≠ n := Nat.ne_of_lt v.isLt
    simpa [Ctx.get, Subst.wk, Expr.subst_wk, hne] using hv
  have hVarDo₀ : L.E[Γ.snoc Ds'] ⊢ .var (Fin.last n) : Do₀.wk := by
    have hDomWk : L.E[Γ.snoc Ds'] ⊢ Do₀.wk ≡ Ds'.wk typ := by
      simpa [Expr.subst_wk] using hDom₀Ds'TEq.substitution hWkSubst
    exact hDomWk.symm.conv hVarDs'
  have hsAppTy : L.E[Γ.snoc Ds'] ⊢ .app s0.wk (.var (Fin.last n)) : Bs₀ := by
    have h1 := app_wk_last hΓ hDs₀Sort hBs₀Sort hsPi
    exact Defeq.snocConv hDsEq' h1
  have hoAppTy : L.E[Γ.snoc Ds'] ⊢ .app o0.wk (.var (Fin.last n)) : Bo₀ := by
    have h1 := app_wk_last hΓ hDo₀Sort hBo₀Sort hoPi
    exact Defeq.snocConvTy hDom₀Ds'TEq h1
  -- 5. Evaluate `apply s (#k)` → `s'` and `apply other (#k)` → `o'`
  obtain ⟨hs'B, s₁', hs₁'Rep, hsAppEq⟩ :=
    ihAppS.2 L hLappS (k + 1) (Γ.snoc Ds') ρ' s0.wk (.var (Fin.last n))
      hΓDs' hρ' hloc' (hsB_k.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDsB_k)
      hsRep' hRigidRep ⟨Bs₀, hsAppTy⟩
  have hsAppEq' : L.E[Γ.snoc Ds'] ⊢ .app s0.wk (.var (Fin.last n)) ≡ s₁' : Bs₀ :=
    hsAppEq Bs₀ hsAppTy
  obtain ⟨ho'B, o₁', ho₁'Rep, hoAppEq⟩ :=
    ihAppO.2 L hLappO (k + 1) (Γ.snoc Ds') ρ' o0.wk (.var (Fin.last n))
      hΓDs' hρ' hloc' (hoB_k.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDsB_k)
      hoRep' hRigidRep ⟨Bo₀, hoAppTy⟩
  have hoAppEq' : L.E[Γ.snoc Ds'] ⊢ .app o0.wk (.var (Fin.last n)) ≡ o₁' : Bo₀ :=
    hoAppEq Bo₀ hoAppTy
  -- 6. Instantiate & normalize both codomains `Ps(#k)` → `sTy'` and `Po(#k)` → `oTy'`
  have hwkInst : ∀ (H : Expr L.ζ L.ps.length (n + 1)),
      (H.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = H := fun H => by
    simpa [Expr.inst] using Expr.inst_wkFrom_last H
  have hPiSWk : L.E[Γ.snoc Ds'] ⊢ .forallE Ds₀.wk (Bs₀.wkFrom n) : .sort uTs' := by
    simpa only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_sort] using hTsPs'.right.wk Ds'
  obtain ⟨hsTy0B, sTy0', hsTy0'Rep, hBsInstEq⟩ :=
    (ihInstS.2 L hLinstS (k + 1) (Γ.snoc Ds') ρ' Ds₀.wk (Bs₀.wkFrom n) uTs'
      hΓDs' hρ' hloc' (hPsB_k.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDsB_k)
      hPsRep' hPiSWk).1 (.var (Fin.last n)) hVarDs₀ (Or.inl hRigidRep)
  have hBs₀sTy0 : L.E[Γ.snoc Ds'] ⊢ Bs₀ ≡ sTy0' : .sort uBs := by
    have h1 := hBsInstEq uBs (by rw [hwkInst]; exact hBs₀Ds')
    rwa [hwkInst] at h1
  obtain ⟨hsTy'B, sTy₁', hsTy₁'Rep, hsTy0Whnf⟩ :=
    ihWhnfS'.2 L hLws' (k + 1) (Γ.snoc Ds') ρ' sTy0'
      hΓDs' hρ' hloc' hsTy0B hsTy0'Rep ⟨.sort uBs, hBs₀sTy0.right⟩
  have hBs₀sTy' : L.E[Γ.snoc Ds'] ⊢ Bs₀ ≡ sTy₁' : .sort uBs :=
    hBs₀sTy0.trans (hsTy0Whnf (.sort uBs) hBs₀sTy0.right)
  have hPiOWk : L.E[Γ.snoc Ds'] ⊢ .forallE Do₀.wk (Bo₀.wkFrom n) : .sort uTo' := by
    simpa only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_sort] using hToPo'.right.wk Ds'
  obtain ⟨hoTy0B, oTy0', hoTy0'Rep, hBoInstEq⟩ :=
    (ihInstO.2 L hLinstO (k + 1) (Γ.snoc Ds') ρ' Do₀.wk (Bo₀.wkFrom n) uTo'
      hΓDs' hρ' hloc' (hPoB_k.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDsB_k)
      hPoRep' hPiOWk).1 (.var (Fin.last n)) hVarDo₀ (Or.inl hRigidRep)
  have hBo₀oTy0 : L.E[Γ.snoc Ds'] ⊢ Bo₀ ≡ oTy0' : .sort uBo := by
    have h1 := hBoInstEq uBo (by rw [hwkInst]; exact hBo₀Ds')
    rwa [hwkInst] at h1
  obtain ⟨hoTy'B, oTy₁', hoTy₁'Rep, hoTy0Whnf⟩ :=
    ihWhnfO'.2 L hLwo' (k + 1) (Γ.snoc Ds') ρ' oTy0'
      hΓDs' hρ' hloc' hoTy0B hoTy0'Rep ⟨.sort uBo, hBo₀oTy0.right⟩
  have hBo₀oTy' : L.E[Γ.snoc Ds'] ⊢ Bo₀ ≡ oTy₁' : .sort uBo :=
    hBo₀oTy0.trans (hoTy0Whnf (.sort uBo) hBo₀oTy0.right)
  -- 7. Invoke the recursive IH in `Γ.snoc Ds'`
  obtain ⟨hCodEqDs', ho₁s₁_Bs, _⟩ :=
    ihRec L hLrec (k + 1) (Γ.snoc Ds') ρ' o₁' s₁' Bo₀ Bs₀
      hΓDs' hρ' hloc' ho'B hoTy'B hs'B hsTy'B ho₁'Rep hs₁'Rep
      ⟨oTy₁', hoTy₁'Rep, .ofDefEq hBo₀oTy'⟩
      ⟨sTy₁', hsTy₁'Rep, .ofDefEq hBs₀sTy'⟩
      hoAppEq'.right hsAppEq'.right
  -- 8. Transport back to `Γ.snoc Ds₀` and close at BOTH original types `T_o` and `T_s`!
  have hAppEq_Ds' : L.E[Γ.snoc Ds'] ⊢
      .app o0.wk (.var (Fin.last n)) ≡ .app s0.wk (.var (Fin.last n)) : Bs₀ :=
    (hCodEqDs'.conv hoAppEq').trans (ho₁s₁_Bs.trans hsAppEq'.symm)
  have hCodEq_Ds₀ : L.E[Γ.snoc Ds₀] ⊢ Bo₀ ≡ Bs₀ typ :=
    TypeEq.snocConvTy (TypeEq.ofDefEq hDsEq'.symm) hCodEqDs'
  have hAppEq_Ds₀ : L.E[Γ.snoc Ds₀] ⊢
      .app o0.wk (.var (Fin.last n)) ≡ .app s0.wk (.var (Fin.last n)) : Bs₀ :=
    Defeq.snocConv hDsEq'.symm hAppEq_Ds'
  exact partialRec_step_close hToPi hTsPi hDs₀Sort hBs₀Sort hDom₀TEq hCodEq_Ds₀ hoTy hsTy hAppEq_Ds₀

/-- Top-level `convPartialRec` rule (`Derives.convPartialRec` → `MotiveConv`). -/
theorem sound_convPartialRec {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {x y tx ty : CVal} {d : Nat} {dirOuter : Bool}
    (ihVx : SoundnessMotiveP BInv W g Δ (.vtype .io x tx))
    (ihVy : SoundnessMotiveP BInv W g Δ (.vtype .io y ty))
    (ihFwd : dirOuter = true → SoundnessMotiveP BInv W g Δ (.partialRec x tx y ty d))
    (ihRev : dirOuter = false → SoundnessMotiveP BInv W g Δ (.partialRec y ty x tx d)) :
    SoundnessMotiveP BInv W g Δ (.conv x y) := by
  have hfoot_vx : ∀ c, Form.inputNames W Δ (.vtype .io x tx) c →
      Form.inputNames W Δ (.conv x y) c := by
    intro c hc; rcases hc with hc | hc
    · exact .inl hc
    · exact .inr (.inl hc)
  have hfoot_vy : ∀ c, Form.inputNames W Δ (.vtype .io y ty) c →
      Form.inputNames W Δ (.conv x y) c := by
    intro c hc; rcases hc with hc | hc
    · exact .inl hc
    · exact .inr (.inr hc)
  have hfoot_fwd : ∀ c, Form.inputNames W Δ (.partialRec x tx y ty d) c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := by
    intro c hc; rcases hc with hc | hc | hc | hc | hc
    · exact .ofKey (.inl hc)
    · exact .ofKey (.inr (.inl hc))
    · exact cFootprint_mono hfoot_vx (ihVx.1 c hc)
    · exact .ofKey (.inr (.inr hc))
    · exact cFootprint_mono hfoot_vy (ihVy.1 c hc)
  have hfoot_rev : ∀ c, Form.inputNames W Δ (.partialRec y ty x tx d) c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := by
    intro c hc; rcases hc with hc | hc | hc | hc | hc
    · exact .ofKey (.inl hc)
    · exact .ofKey (.inr (.inr hc))
    · exact cFootprint_mono hfoot_vy (ihVy.1 c hc)
    · exact .ofKey (.inr (.inl hc))
    · exact cFootprint_mono hfoot_vx (ihVx.1 c hc)
  intro L hL dep _ Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hRep₁ hRep₂ h₁ h₂
  have hLvx := hL.of_sub hfoot_vx
  have hLvy := hL.of_sub hfoot_vy
  obtain ⟨htxB, T₁', hTxRep, he₁T₁'⟩ :=
    ihVx.2 L hLvx dep Γ ρ e₁ hΓ hρ hloc hxB hRep₁ ⟨T₁, h₁⟩
  obtain ⟨htyB, T₂', hTyRep, he₂T₂'⟩ :=
    ihVy.2 L hLvy dep Γ ρ e₂ hΓ hρ hloc hyB hRep₂ ⟨T₂, h₂⟩
  have hT₁Eq : L.E[Γ] ⊢ T₁ ≡ T₁' typ := Defeq.uniqTy L.hE hΓ h₁ he₁T₁'
  have hT₂Eq : L.E[Γ] ⊢ T₂ ≡ T₂' typ := Defeq.uniqTy L.hE hΓ h₂ he₂T₂'
  cases hdir : dirOuter with
  | true =>
    have hLfwd := hL.mono hfoot_fwd
    exact (ihFwd hdir L hLfwd dep Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB htxB hyB htyB
      hRep₁ hRep₂ ⟨T₁', hTxRep, hT₁Eq⟩ ⟨T₂', hTyRep, hT₂Eq⟩ h₁ h₂).2.2
  | false =>
    have hLrev := hL.mono hfoot_rev
    exact (ihRev hdir L hLrev dep Γ ρ e₂ e₁ T₂ T₁ hΓ hρ hloc hyB htyB hxB htxB
      hRep₂ hRep₁ ⟨T₂', hTyRep, hT₂Eq⟩ ⟨T₁', hTxRep, hT₁Eq⟩ h₂ h₁).2.1.symm

end Layered.Nbe.Sound
