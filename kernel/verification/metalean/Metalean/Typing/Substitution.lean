/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Syntax.Substitution
public import Metalean.Syntax.Weakening
import Metalean.Syntax.Structure.Projection

@[expose] public section

namespace Metalean

variable {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {ℓ n m : Nat}
  (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m)

inductive SubstImage (v : Var n) : Prop where
  | typed (h : E[Γ₂] ⊢[K] σ v : (Γ₁.get v).subst σ)
  | renamed (w : Var m) (hσ : σ v = .var w)
      (htype : Γ₂.get w = (Γ₁.get v).subst σ)

def SubstRen : Prop :=
  ∀ v : Var n, SubstImage E K Γ₁ Γ₂ σ v

variable {E K Γ₁ Γ₂ σ} {σ₁ σ₂ : Subst ζ ℓ n m} {σ' σ₁' σ₂' : Subst ζ ℓ (n + 1) m}
  {Γ : Ctx ζ ℓ 0 m}

namespace DefeqR

private theorem substOf
    (P : ∀ {n m : Nat}, Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 m → Subst ζ ℓ n m → Prop)
    (image : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      P Γ₁ Γ₂ σ → SubstRen E K Γ₁ Γ₂ σ)
    (lift : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
      {t : Expr ζ ℓ n}, P Γ₁ Γ₂ σ → P (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift)
    {n : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {e₁ e₂ t : Expr ζ ℓ n}
    {σ : Subst ζ ℓ n m} (hσ : P Γ₁ Γ₂ σ) :
    E[Γ₁] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ₂] ⊢[K] e₁.subst σ ≡ e₂.subst σ : t.subst σ := by
  intro h
  induction h generalizing m Γ₂ with
  | var _ ih =>
    cases image hσ _ with
    | typed d => exact d
    | renamed w hw htype =>
      simpa [hw, ← htype] using .var
        (by simpa [htype] using ih hσ)
  | symm _ ih => exact .symm (ih hσ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hσ) (ih₂ hσ)
  | sortDF => exact .sortDF
  | constDF _ hr ihtype =>
    simpa [Expr.wkClosed_subst] using DefeqR.constDF (by simpa [Expr.wkClosed_subst] using ihtype hσ) hr
  | indDF _ _ hr ihps ihis =>
    exact .indDF (fun i => by simpa using ihps i hσ) (fun i => by simpa using ihis i hσ) hr
  | ctorDF _ _ _ _ _ _ hr ihps ihfields ihrecFields ihfieldTypes ihrecFieldTypes ihtype =>
    simpa using DefeqR.ctorDF (fun i => by simpa using ihps i hσ)
      (fun i => by simpa using ihfields i hσ)
      (fun i => by simpa using ihrecFields i hσ)
      (fun i => by simpa using ihfieldTypes i hσ)
      (fun i => by simpa using ihrecFieldTypes i hσ)
      (by simpa using ihtype hσ) hr
  | recrDF hallowed _ _ _ _ _ _ hr ihps ihms ihmins ihis ihmaj ihresult =>
    simpa using DefeqR.recrDF hallowed
      (fun i => by simpa using ihps i hσ)
      (fun i => by simpa using ihms i hσ)
      (fun s c => by simpa using ihmins s c hσ)
      (fun i => by simpa using ihis i hσ)
      (by simpa using ihmaj hσ)
      (by simpa using ihresult hσ) hr
  | appDF _ _ _ _ _ iht iht' ihf ihe ihres =>
    simpa [Expr.inst_subst] using DefeqR.appDF
      (iht hσ) (iht' (lift hσ)) (ihf hσ) (ihe hσ)
      (by simpa [Expr.inst_subst] using ihres hσ)
  | lamDF _ _ _ _ _ iht iht' iht₂' ihbody ihbody' =>
    exact .lamDF (iht hσ) (iht' (lift hσ)) (iht₂' (lift hσ))
      (ihbody (lift hσ)) (ihbody' (lift hσ))
  | forallEDF _ _ _ iht ihbody ihbody' =>
    exact .forallEDF (iht hσ) (ihbody (lift hσ)) (ihbody' (lift hσ))
  | defeqDF _ _ iht ihe => exact .defeqDF (iht hσ) (ihe hσ)
  | beta _ _ _ _ _ _ iht iht' ihbody ihe ihres ihresult =>
    simpa [Expr.inst_subst] using DefeqR.beta (iht hσ) (iht' (lift hσ)) (ihbody (lift hσ))
      (ihe hσ) (by simpa [Expr.inst_subst] using ihres hσ)
      (by simpa [Expr.inst_subst] using ihresult hσ)
  | zeta _ _ _ _ iht ihv ihr ihbody =>
    simpa [Expr.inst_subst] using DefeqR.zeta (iht hσ) (ihv hσ) (ihr hσ)
      (by simpa [Expr.inst_subst] using ihbody hσ)
  | @eta n Γ₁ l₁ l₂ e t t' _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    have hlift : ((fun w => σ.lift.lift (Ren.wkFrom n w)) :
        Subst ζ ℓ (n + 1) (m + 2)) = fun v => (σ.lift v).wkFrom m := by
      funext w
      cases w using Fin.lastCases with
      | last =>
        simp [Ren.wkFrom, Subst.lift, Expr.wkFrom]
      | cast w =>
        simp only [Ren.wkFrom, Subst.lift, Expr.wk, Expr.wkFrom, Fin.val_castSucc,
          show w.val < n from w.isLt, show w.val < n + 1 by omega, ↓reduceDIte, Expr.rename_rename]
        congr 1
        funext x
        ext
        simp [Ren.comp, Ren.wkFrom, show x.val < m from x.isLt, show x.val < m + 1 by omega]
    simpa [Expr.wk_subst_lift] using DefeqR.eta
      (iht hσ) (iht' (lift hσ))
      (by simpa [Expr.wk_subst_lift] using ihtwk (lift hσ))
      (by
        have dewk := ihewk (lift hσ)
        rw [Expr.subst_forallE, Expr.wk_subst_lift, Expr.wk_subst_lift,
          Expr.wkFrom_subst σ.lift.lift] at dewk
        rwa [hlift, ← Expr.subst_wkFrom σ.lift] at dewk)
      (ihe hσ)
  | etaStruct h _ _ _ hr ihps ihmaj ihrebuild =>
    simpa using DefeqR.etaStruct h
      (fun p => by simpa using ihps p hσ)
      (by simpa using ihmaj hσ)
      (by simpa using ihrebuild hσ)
      hr
  | proofIrrel _ _ _ ihp ihh ihh' =>
    exact .proofIrrel (ihp hσ) (ihh hσ) (ihh' hσ)
  | iota hallowed _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihfields ihrecFields ihtype ihlhs ihrhs =>
    simpa using DefeqR.iota hallowed
      (fun i => by simpa using ihps i hσ)
      (fun i => by simpa using ihms i hσ)
      (fun s c => by simpa using ihmins s c hσ)
      (fun i => by simpa using ihfields i hσ)
      (fun i => by simpa using ihrecFields i hσ)
      (by simpa using ihtype hσ)
      (by simpa using ihlhs hσ)
      (by simpa using ihrhs hσ) hr
  | auxIota hallowed _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihfields ihrecFields ihtype ihlhs ihrhs =>
    simpa using DefeqR.auxIota hallowed
      (fun i => by simpa using ihps i hσ)
      (fun i => by simpa using ihms i hσ)
      (fun s c => by simpa using ihmins s c hσ)
      (fun f => by simpa [Inductive.auxParams_subst, Fin.append_comp] using ihfields f hσ)
      (fun f => by simpa [Inductive.auxParams_subst, Fin.append_comp] using ihrecFields f hσ)
      (by simpa using ihtype hσ)
      (by simpa using ihlhs hσ)
      (by simpa using ihrhs hσ) hr
  | quotDF _ _ hr iht ihr =>
    exact .quotDF (iht hσ) (by simpa using ihr hσ) hr
  | quotMkDF _ _ _ hr ihα ihr iha =>
    exact .quotMkDF (ihα hσ) (by simpa using ihr hσ) (iha hσ) hr
  | quotLiftDF _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF (ihα hσ) (by simpa using ihr hσ) (by simpa using ihβ hσ)
      (by simpa using ihf hσ)
      (by simpa [Quot.compatType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one] using ihh hσ)
      (by simpa using iha hσ) hr
  | quotIndDF _ _ _ _ _ _ hr ihα ihr ihβ ihf iha ihresult =>
    simpa using DefeqR.quotIndDF (ihα hσ) (by simpa using ihr hσ) (by simpa using ihβ hσ)
      (by simpa using ihf hσ) (by simpa using iha hσ) (by simpa using ihresult hσ) hr
  | quotIota _ _ _ _ _ _ _ _ hr ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    simpa using DefeqR.quotIota (ihα hσ) (by simpa using ihr hσ) (by simpa using ihβ hσ)
      (by simpa using ihf hσ)
      (by simpa [Quot.compatType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one] using ihh hσ)
      (by simpa using iha hσ)
      (by simpa using ihlhs hσ) (by simpa using ihrhs hσ) hr
  | delta _ _ hr ihtype ihvalue =>
    simpa [Expr.wkClosed_subst] using DefeqR.delta
      (by simpa [Expr.wkClosed_subst] using ihtype hσ)
      (by simpa [Expr.wkClosed_subst] using ihvalue hσ) hr

theorem wkFrom {cut n : Nat} {e₁ e₂ t : Expr ζ ℓ n}
    (Γ₀ : Ctx ζ ℓ 0 cut) (Δ : Ctx ζ ℓ cut n) (t₁ : Expr ζ ℓ cut) :
    E[Γ₀ ++ Δ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ₀.insert t₁ Δ] ⊢[K] e₁.wkFrom cut ≡ e₂.wkFrom cut : t.wkFrom cut := by
  simpa [Expr.wkFrom_eq_subst] using
    substOf Subst.Renames
      (fun hσ v => have ⟨w, hw, htype⟩ := hσ v; .renamed w hw htype)
      Subst.Renames.lift (Subst.renames_wkFrom Γ₀ t₁ Δ)

theorem wk {e₁ e₂ t : Expr ζ ℓ m} (t₁ : Expr ζ ℓ m) :
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ.snoc t₁] ⊢[K] e₁.wk ≡ e₂.wk : t.wk :=
  wkFrom Γ #t[] t₁

end DefeqR

theorem SubstRen.lift {t : Expr ζ ℓ n} (h : SubstRen E K Γ₁ Γ₂ σ) :
    SubstRen E K (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift := fun v => by
  cases v using Fin.lastCases with
  | last =>
    exact .renamed (Fin.last m) (Subst.lift_last σ)
      (by simp)
  | cast v =>
    cases h v with
    | typed d =>
      refine .typed ?_
      simpa using d.wk (t.subst σ)
    | renamed w hw htype =>
      refine .renamed w.castSucc ?_ ?_
      · simp [hw, Expr.wk]
      · simp
        exact congrArg Expr.wk htype

private theorem SubstRen.liftN (h : SubstRen E K Γ₁ Γ₂ σ)
    (k : Nat) (Δ : Ctx ζ ℓ n (n + k)) :
    SubstRen E K (Γ₁ ++ Δ) (Γ₂ ++ Ctx.substN σ k Δ) (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ t ih => simpa! [Ctx.substN] using ih.lift

theorem SubstRen.inst
    {t e : Expr ζ ℓ m} (he : E[Γ] ⊢[K] e : t) :
    SubstRen E K (Γ.snoc t) Γ (Subst.id.extend e) := fun v => by
  cases v using Fin.lastCases with
  | last =>
    exact .typed (by simpa [Expr.wk_subst_extend] using he)
  | cast v =>
    refine .renamed v (Subst.extend_castSucc _ _ _) ?_
    simp
    change _ = (Γ.get v).wk.inst e
    simp

namespace DefeqR

theorem substRen {e₁ e₂ t : Expr ζ ℓ n} :
    SubstRen E K Γ₁ Γ₂ σ →
    E[Γ₁] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ₂] ⊢[K] e₁.subst σ ≡ e₂.subst σ : t.subst σ :=
  substOf (SubstRen E K) id SubstRen.lift

theorem substitution {e₁ e₂ t : Expr ζ ℓ n} :
    SubstWFR E K Γ₁ Γ₂ σ →
    E[Γ₁] ⊢[K] e₁ ≡ e₂ : t →
    E[Γ₂] ⊢[K] e₁.subst σ ≡ e₂.subst σ : t.subst σ :=
  fun hσ h => h.substRen fun v => .typed (hσ v)

theorem inst_congr {e₁ e₂ t : Expr ζ ℓ m} {e' t' : Expr ζ ℓ (m + 1)} :
    E[Γ.snoc t] ⊢[K] e' : t' →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    (hK : K.QuotRegular := by exact HeadRuleSet.all_quotRegular) →
    E[Γ] ⊢[K] e'.inst e₁ ≡ e'.inst e₂ : t'.inst e₁ := by
  intro he' he hK
  have ⟨u, ht⟩ := he.regular hK
  have ⟨v, ht'⟩ := he'.regular hK
  have he₁ := he.left
  have he₂ := he.right
  have hte₁' : E[Γ] ⊢[K] t'.inst e₁ : .sort v := ht'.substRen (SubstRen.inst he₁)
  have hte₂' : E[Γ] ⊢[K] t'.inst e₂ : .sort v := ht'.substRen (SubstRen.inst he₂)
  have hte' :=
    (DefeqR.beta ht .sortDF ht' he₁ .sortDF hte₁').symm.trans
      ((DefeqR.appDF ht .sortDF (.lamDF ht .sortDF .sortDF ht' ht') he .sortDF).trans
        (.beta ht .sortDF ht' he₂ .sortDF hte₂'))
  exact (DefeqR.beta ht ht' he' he₁ hte₁' (he'.substRen (SubstRen.inst he₁))).symm.trans
    ((DefeqR.appDF ht ht' (.lamDF ht ht' ht' he' he') he hte').trans
      (.defeqDF hte'.symm (.beta ht ht' he' he₂ hte₂'
        (he'.substRen (SubstRen.inst he₂)))))

theorem snocConv {t₁ t₂ : Expr ζ ℓ m} {l : Level ℓ}
    {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ] ⊢[K] t₁ ≡ t₂ : .sort l →
    E[Γ.snoc t₁] ⊢[K] e₁' ≡ e₂' : t' →
    E[Γ.snoc t₂] ⊢[K] e₁' ≡ e₂' : t' := by
  intro ht d
  have hσ : SubstRen E K (Γ.snoc t₁) (Γ.snoc t₂) Subst.id := fun v => by
    cases v using Fin.lastCases with
    | last =>
      refine .typed ?_
      rw [Ctx.get_last, Expr.subst_id]
      refine .defeqDF (l := l) (t₁ := t₂.wk) ?_ ?_
      · exact ht.symm.wk t₂
      · rw [← Ctx.get_last Γ t₂]
        refine .var (l := l) ?_
        rw [Ctx.get_last]
        exact (ht.right).wk t₂
    | cast v =>
      exact .renamed v.castSucc rfl <| by
        rw [Expr.subst_id, Γ.get_snoc t₂ v.castSucc (Nat.ne_of_lt v.isLt),
          Γ.get_snoc t₁ v.castSucc (Nat.ne_of_lt v.isLt)]
  simpa using d.substRen hσ

theorem inst_congr₂ {t e₁ e₂ : Expr ζ ℓ m} {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ.snoc t] ⊢[K] e₁' ≡ e₂' : t' →
    E[Γ] ⊢[K] e₁ ≡ e₂ : t →
    (hK : K.QuotRegular := by exact HeadRuleSet.all_quotRegular) →
    E[Γ] ⊢[K] e₁'.inst e₁ ≡ e₂'.inst e₂ : t'.inst e₁ :=
  fun he' h hK => (he'.substRen (SubstRen.inst h.left)).trans
    (he'.right.inst_congr h hK)

end DefeqR

namespace Defeq

theorem wkFrom {cut n : Nat} {e₁ e₂ t : Expr ζ ℓ n}
    (Γ₀ : Ctx ζ ℓ 0 cut) (Δ : Ctx ζ ℓ cut n) (t₁ : Expr ζ ℓ cut) :
    E[Γ₀ ++ Δ] ⊢ e₁ ≡ e₂ : t →
    E[Γ₀.insert t₁ Δ] ⊢ e₁.wkFrom cut ≡ e₂.wkFrom cut : t.wkFrom cut :=
  DefeqR.wkFrom Γ₀ Δ t₁

theorem wk {e₁ e₂ t : Expr ζ ℓ m} (t₁ : Expr ζ ℓ m) :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ.snoc t₁] ⊢ e₁.wk ≡ e₂.wk : t.wk :=
  DefeqR.wk t₁

theorem substitution {e₁ e₂ t : Expr ζ ℓ n} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ ≡ e₂.subst σ : t.subst σ :=
  DefeqR.substitution

theorem inst_congr {e₁ e₂ t : Expr ζ ℓ m} {e' t' : Expr ζ ℓ (m + 1)} :
    E[Γ.snoc t] ⊢ e' : t' →
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e'.inst e₁ ≡ e'.inst e₂ : t'.inst e₁ :=
  fun he' he => DefeqR.inst_congr he' he HeadRuleSet.all_quotRegular

theorem snocConv {t₁ t₂ : Expr ζ ℓ m} {l : Level ℓ}
    {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort l →
    E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t' →
    E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t' :=
  DefeqR.snocConv

theorem inst_congr₂ {t e₁ e₂ : Expr ζ ℓ m} {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ.snoc t] ⊢ e₁' ≡ e₂' : t' →
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁'.inst e₁ ≡ e₂'.inst e₂ : t'.inst e₁ :=
  fun he' he => DefeqR.inst_congr₂ he' he HeadRuleSet.all_quotRegular

end Defeq

theorem IsTypeR.substitution {t : Expr ζ ℓ n} :
    IsTypeR E K Γ₁ t →
    SubstWFR E K Γ₁ Γ₂ σ →
    IsTypeR E K Γ₂ (t.subst σ) :=
  fun ⟨u, ht⟩ hσ => ⟨u, ht.substitution hσ⟩

theorem IsType.substitution {t : Expr ζ ℓ n} :
    E[Γ₁] ⊢ t typ →
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂] ⊢ t.subst σ typ :=
  IsTypeR.substitution

theorem SubstEqR.nil {σ₁ σ₂ : Subst ζ ℓ 0 m} :
    SubstEqR E K #t[] Γ σ₁ σ₂ := nofun

theorem SubstEq.nil {σ₁ σ₂ : Subst ζ ℓ 0 m} :
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ #t[] := nofun

theorem SubstEqR.extend {t : Expr ζ ℓ n} {e₁ e₂ : Expr ζ ℓ m} :
    E[Γ₂] ⊢[K] e₁ ≡ e₂ : t.subst σ₁ →
    SubstEqR E K Γ₁ Γ₂ σ₁ σ₂ →
    SubstEqR E K (Γ₁.snoc t) Γ₂ (σ₁.extend e₁) (σ₂.extend e₂) := by
  intro he hσ v
  cases v using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend]
  | cast v => simpa [Expr.wk_subst_extend] using hσ v

theorem SubstEq.extend {t : Expr ζ ℓ n} {e₁ e₂ : Expr ζ ℓ m} :
    E[Γ₂] ⊢ e₁ ≡ e₂ : t.subst σ₁ →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₁.extend e₁ ≡ σ₂.extend e₂ ⊣ Γ₁.snoc t :=
  SubstEqR.extend

theorem SubstEqR.wk_comp {t : Expr ζ ℓ n} :
    SubstEqR E K (Γ₁.snoc t) Γ₂ σ₁' σ₂' →
    SubstEqR E K Γ₁ Γ₂ (Subst.wk.comp σ₁') (Subst.wk.comp σ₂') :=
  fun hσ v => by simpa [Expr.wk_subst] using hσ v.castSucc

theorem SubstEq.wk_comp {t : Expr ζ ℓ n} :
    E[Γ₂] ⊢ σ₁' ≡ σ₂' ⊣ Γ₁.snoc t →
    E[Γ₂] ⊢ Subst.wk.comp σ₁' ≡ Subst.wk.comp σ₂' ⊣ Γ₁ :=
  SubstEqR.wk_comp

theorem TeleWFR.substitution {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)} :
    SubstWFR E K Γ₁ Γ₂ σ →
    TeleWFR E K P Γ₁ Δ →
    TeleWFR E K P Γ₂ (Δ.substN σ k) := by
  intro hσ hΔ
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Δ t ih =>
    have hren : SubstRen E K Γ₁ Γ₂ σ := fun v => .typed (hσ v)
    have .snoc hΔ ⟨u, hu, ht⟩ := hΔ
    exact .snoc (ih hΔ) ⟨u, hu, ht.substRen (hren.liftN k Δ)⟩

theorem TeleWF.substitution {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    TeleWF E P Γ₁ Δ →
    TeleWF E P Γ₂ (Δ.substN σ k) :=
  TeleWFR.substitution

theorem SubstWFR.lift {t : Expr ζ ℓ n} :
    IsTypeR E K Γ₁ t →
    SubstWFR E K Γ₁ Γ₂ σ →
    SubstWFR E K (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift := by
  intro ⟨u, ht⟩ hσ v
  cases v using Fin.lastCases with
  | last =>
    simp
    rw [← Γ₂.get_last (t.subst σ)]
    exact .var <| by
      simpa [Expr.wk] using (ht.substitution hσ).wk (t.subst σ)
  | cast v => simpa using (hσ v).wk (t.subst σ)

theorem SubstWF.lift {t : Expr ζ ℓ n} :
    E[Γ₁] ⊢ t typ →
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂.snoc (t.subst σ)] ⊢ σ.lift ⊣ Γ₁.snoc t :=
  SubstWFR.lift

theorem SubstWFR.liftN {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWFR E K P Γ₁ Δ) :
    SubstWFR E K Γ₁ Γ₂ σ →
    SubstWFR E K (Γ₁ ++ Δ) (Γ₂ ++ Ctx.substN σ k Δ) (σ.liftN k) := by
  intro hσ
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Δ t ih =>
    have .snoc hΔ ⟨u, _, ht⟩ := hΔ
    exact (ih hΔ).lift ⟨u, ht⟩

theorem SubstWF.liftN {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E P Γ₁ Δ) :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ Γ₁ ++ Δ :=
  SubstWFR.liftN hΔ

end Metalean
