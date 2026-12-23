module

public import SessionTheory.Inductive.StageMeta

@[expose] public section

/-!
# Substitution Congruence at a Stage Rule Set (L7)

At a stage rule set of a block over a well formed predecessor, substituting a typed term by two
substitutions that agree up to equality or conversion gives convertible terms (`subst_congr_or_eq_at`),
the stage form of `Defeq.subst_congr_or_eq`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

local notation "E₁" => Env.snoc E₀ (Entry.inductive I)

section Allow

variable {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hK

theorem stage_allow_there {sig : Sig} (η₀ : Head ζ₀ sig) (k : HeadRuleKind) : K.allow (.there η₀) k := by
  rcases hK with rfl | rfl | rfl <;> trivial

theorem stage_allow_quot {qr : QuotRule} (η : Head (ζ₀.snoc (.inductive ι)) (.quot qr)) (k : HeadRuleKind) : K.allow η k := by
  cases η with
  | there η₀ => exact stage_allow_there hK η₀ k

theorem stage_quotAll : K.QuotAll := stage_allow_quot hK

theorem stage_allow_ind {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {s ls ps is A}
    (h : E₁[Γ] ⊢[K] .ind η s ls ps is : A) : K.allow η .indDF := by
  cases η with
  | here => exact (slotsIn_permitted h).1.1
  | there η₀ => exact stage_allow_there hK η₀ _

theorem stage_allow_ctor {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {s c ls ps fds recFds A}
    (h : E₁[Γ] ⊢[K] .ctor η s c ls ps fds recFds : A) : K.allow η .ctorDF := by
  cases η with
  | here => exact (slotsIn_permitted h).1.1
  | there η₀ => exact stage_allow_there hK η₀ _

theorem stage_allow_recr {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {s ls l ps ms mins is maj A}
    (h : E₁[Γ] ⊢[K] .recr η s ls l ps ms mins is maj : A) : K.allow η .recrDF := by
  cases η with
  | here => exact (slotsIn_permitted h).1.1.1
  | there η₀ => exact stage_allow_there hK η₀ _

end Allow

section Stage

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- Every inductive head of the extension is installed at a stage rule set. -/
theorem inductiveWF_stage {ι' : IndSig} (η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')) :
    InductiveWF E₁ η K := by
  cases η with
  | here => exact inductiveWF_here hE₀ hI (stage_noRec_le hK) (stage_quotRegular hK)
  | there η₀ =>
    exact InductiveWF.map (Env.Prefix.step .refl) (hE₀.inductiveWF η₀) (stage_mapsTo hK) (stage_quotRegular hK)

/-- L7: substitution congruence at a stage rule set. -/
theorem subst_congr_or_eq_at {m n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {σ₁ σ₂ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ m}
    {A : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (hΓ : E₁[Γ] ⊢[K] ok)
    (hσ : ∀ v : Var m, σ₁ v = σ₂ v ∨ ∃ T : Expr (ζ₀.snoc (.inductive ι)) ℓ n, E₁[Γ] ⊢[K] σ₁ v ≡ σ₂ v : T)
    (ht : E₁[Γ] ⊢[K] e.subst σ₁ : A) :
    E₁[Γ] ⊢[K] e.subst σ₁ ≡ e.subst σ₂ : A := by
  have hQ : K.QuotRegular := stage_quotRegular hK
  induction e generalizing n Γ A with
  | var v =>
    rcases hσ v with heq | ⟨T, h⟩
    · change E₁[Γ] ⊢[K] σ₁ v ≡ σ₂ v : A; rw [← heq]; exact ht
    · exact retype_at hE₀ hI hK hΓ h ht
  | sort u => exact ht
  | const η ls => exact ht
  | ind η s ls ps is ihps ihis =>
    have ⟨ps', is', hps, his, hA⟩ := DefeqR.ind_inv ht
    have hps₂ : ∀ p, E₁[Γ] ⊢[K] ps' p ≡ (ps p).subst σ₂ : ((E₀.snoc (.inductive I)).get η).block.paramType ls ps' p :=
      fun p => (hps p).trans (ihps p hΓ hσ (hps p).right)
    have his₂ : ∀ i, E₁[Γ] ⊢[K] is' i ≡ (is i).subst σ₂ : ((E₀.snoc (.inductive I)).get η).block.indexType ls s ps' is' i :=
      fun i => (his i).trans (ihis i hΓ hσ (his i).right)
    have hal := stage_allow_ind hK ht
    exact hA.symm.conv ((DefeqR.indDF hps his hal).symm.trans (DefeqR.indDF hps₂ his₂ hal))
  | ctor η s c ls ps fds recFds ihps ihfds ihrecFds =>
    have hB := inductiveWF_stage hE₀ hI hK η
    have ⟨ps', fds', recFds', hps, hfds, hrecFds, _, hA⟩ := DefeqR.ctor_inv ht
    have hps₂ : ∀ p, E₁[Γ] ⊢[K] ps' p ≡ (ps p).subst σ₂ : ((E₀.snoc (.inductive I)).get η).block.paramType ls ps' p :=
      fun p => (hps p).trans (ihps p hΓ hσ (hps p).right)
    have hfds₂ : ∀ f, E₁[Γ] ⊢[K] fds' f ≡ (fds f).subst σ₂ :
        ((((E₀.snoc (.inductive I)).get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps' fun previous : Fin f.val => fds' (previous.castLE f.isLt.le)) :=
      fun f => (hfds f).trans (ihfds f hΓ hσ (hfds f).right)
    have hrecFds₂ : ∀ f, E₁[Γ] ⊢[K] recFds' f ≡ (recFds f).subst σ₂ :
        ((((E₀.snoc (.inductive I)).get η).block.ctors s c).recursive f).instantiatedType
          ((E₀.snoc (.inductive I)).get η).block η ls ps' (Fin.append ps' fds') :=
      fun f => (hrecFds f).trans (ihrecFds f hΓ hσ (hrecFds f).right)
    have hc := stage_allow_ctor hK ht
    have hleft := DefeqR.ctorDF (hK := hc) hps hfds hrecFds
      (fun f => hB.ordinaryFieldExpr_congr s c f hps (fun g _ => hfds g))
      (fun f => (hB.recursiveFieldExpr_congr s c f hps hfds).choose_spec)
      (DefeqR.indDF (hK := hB.indDF_allow) hps fun i => hB.targetIndex_congr s c i hps hfds)
    have hright := DefeqR.ctorDF (hK := hc) hps₂ hfds₂ hrecFds₂
      (fun f => hB.ordinaryFieldExpr_congr s c f hps₂ (fun g _ => hfds₂ g))
      (fun f => (hB.recursiveFieldExpr_congr s c f hps₂ hfds₂).choose_spec)
      (DefeqR.indDF (hK := hB.indDF_allow) hps₂ fun i => hB.targetIndex_congr s c i hps₂ hfds₂)
    exact hA.symm.conv (hleft.symm.trans hright)
  | recr η s ls u ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    have hB := inductiveWF_stage hE₀ hI hK η
    have ⟨ps', ms', mins', is', maj', hallowed, hps, hms, hmins, his, hmaj, hresult, hA⟩ :=
      DefeqR.recr_inv ht
    have hps₂ := fun p => (hps p).trans (ihps p hΓ hσ (hps p).right)
    have hms₂ := fun t => (hms t).trans (ihms t hΓ hσ (hms t).right)
    have hmins₂ := fun t c => (hmins t c).trans (ihmins t c hΓ hσ (hmins t c).right)
    have his₂ := fun i => (his i).trans (ihis i hΓ hσ (his i).right)
    have hmaj₂ := hmaj.trans (ihmaj hΓ hσ hmaj.right)
    have hresult₂ := hB.motiveResult_congr s hΓ hps₂ (hms₂ s) his₂ hmaj₂
    have hr := stage_allow_recr hK ht
    exact hA.symm.conv
      ((DefeqR.recrDF (hK := hr) hallowed hps hms hmins his hmaj hresult).symm.trans
        (DefeqR.recrDF (hK := hr) hallowed hps₂ hms₂ hmins₂ his₂ hmaj₂ hresult₂))
  | quot η l α r ihα ihr =>
    have ⟨hα, hr⟩ := DefeqR.quot_formation_inv ht
    exact (DefeqR.quot_inv ht).symm.conv (.quotDF (ihα hΓ hσ hα) (ihr hΓ hσ hr) (stage_allow_quot hK η _))
  | quotMk η l α r a ihα ihr iha =>
    have ⟨α', r', a', hα, hr, ha, hA⟩ := DefeqR.quotMk_prem (stage_quotAll hK) ht
    have hα₂ := hα.trans (ihα hΓ hσ hα.right)
    have hr₂ := hr.trans (ihr hΓ hσ hr.right)
    have ha₂ := ha.trans (iha hΓ hσ ha.right)
    exact hA.symm.conv ((DefeqR.quotMkDF hα hr ha (stage_allow_quot hK η _)).symm.trans (DefeqR.quotMkDF hα₂ hr₂ ha₂ (stage_allow_quot hK η _)))
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    have ⟨α', r', β', f', h', a', hα, hr, hβ, hf, hh, ha, hA⟩ := DefeqR.quotLift_prem (stage_quotAll hK) ht
    have hα₂ := hα.trans (ihα hΓ hσ hα.right)
    have hr₂ := hr.trans (ihr hΓ hσ hr.right)
    have hβ₂ := hβ.trans (ihβ hΓ hσ hβ.right)
    have hf₂ := hf.trans (ihf hΓ hσ hf.right)
    have hh₂ := hh.trans (ihh hΓ hσ hh.right)
    have ha₂ := ha.trans (iha hΓ hσ ha.right)
    exact hA.symm.conv
      ((DefeqR.quotLiftDF hα hr hβ hf hh ha (stage_allow_quot hK η _)).symm.trans
        (DefeqR.quotLiftDF hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ (stage_allow_quot hK η _)))
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    have ⟨α', r', β', f', a', hα, hr, hβ, hf, ha, hres, hA⟩ := DefeqR.quotInd_prem ht
    have hα₂ := hα.trans (ihα hΓ hσ hα.right)
    have hr₂ := hr.trans (ihr hΓ hσ hr.right)
    have hβ₂ := hβ.trans (ihβ hΓ hσ hβ.right)
    have hf₂ := hf.trans (ihf hΓ hσ hf.right)
    have ha₂ := ha.trans (iha hΓ hσ ha.right)
    have ⟨_, hm⟩ := hβ.regular hQ
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres₂ : E₁[Γ] ⊢[K] .app β' a' ≡ .app (β.subst σ₂) (a.subst σ₂) : .prop :=
      .appDF hq hp hβ₂ ha₂ (DefeqR.inst_congr hp ha₂ hQ)
    exact hA.symm.conv
      ((DefeqR.quotIndDF hα hr hβ hf ha hres (stage_allow_quot hK η _)).symm.trans
        (DefeqR.quotIndDF hα₂ hr₂ hβ₂ hf₂ ha₂ hres₂ (stage_allow_quot hK η _)))
  | app f a ihf iha =>
    have ⟨t₁, t', hf, ha, hA⟩ := DefeqR.app_inv ht
    have ⟨_, hπ⟩ := hf.regular hQ
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := ihf hΓ hσ hf
    have ha' := iha hΓ hσ ha
    exact hA.symm.conv (.appDF ht₁ ht' hf' ha' (DefeqR.inst_congr ht' ha' hQ))
  | lam dom body ihdom ihbody =>
    have ⟨t', hbody, hA⟩ := DefeqR.lam_inv ht hΓ
    have ⟨_, hπ⟩ := hA.right
    have ⟨⟨_, hdom₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hdom := ihdom hΓ hσ hdom₁
    have hΓ' : E₁[Γ.snoc (dom.subst σ₁)] ⊢[K] ok := hΓ.snoc ⟨_, hdom₁⟩
    have hσ' : ∀ w : Var (_ + 1),
        σ₁.lift w = σ₂.lift w ∨ ∃ T, E₁[Γ.snoc (dom.subst σ₁)] ⊢[K] σ₁.lift w ≡ σ₂.lift w : T := by
      intro w
      cases w using Fin.lastCases with
      | last => exact .inl (by simp)
      | cast v =>
        rcases hσ v with heq | ⟨T, hv⟩
        · exact .inl (by simp [heq])
        · exact .inr ⟨T.wk, by simpa using hv.wk (dom.subst σ₁)⟩
    have hbody₁ := ihbody hΓ' hσ' hbody
    exact hA.symm.conv
      (.lamDF hdom ht' (DefeqR.snocConv hdom ht') hbody₁ (DefeqR.snocConv hdom hbody₁))
  | forallE dom cod ihdom ihcod =>
    have ⟨l₁, l₂, hdom₁, hcod₁, hA⟩ := DefeqR.forallE_ty_inv ht
    have hdom := ihdom hΓ hσ hdom₁
    have hΓ' : E₁[Γ.snoc (dom.subst σ₁)] ⊢[K] ok := hΓ.snoc ⟨_, hdom₁⟩
    have hσ' : ∀ w : Var (_ + 1),
        σ₁.lift w = σ₂.lift w ∨ ∃ T, E₁[Γ.snoc (dom.subst σ₁)] ⊢[K] σ₁.lift w ≡ σ₂.lift w : T := by
      intro w
      cases w using Fin.lastCases with
      | last => exact .inl (by simp)
      | cast v =>
        rcases hσ v with heq | ⟨T, hv⟩
        · exact .inl (by simp [heq])
        · exact .inr ⟨T.wk, by simpa using hv.wk (dom.subst σ₁)⟩
    have hcod := ihcod hΓ' hσ' hcod₁
    exact hA.symm.conv (.forallEDF hdom hcod (DefeqR.snocConv hdom hcod))
  | letE ty val body ihty ihval ihbody =>
    have ⟨r, ⟨l₁, hty₁⟩, hval₁, hinst₁, hA⟩ := DefeqR.letE_inv ht hΓ
    have hty := ihty hΓ hσ hty₁
    have hval := ihval hΓ hσ hval₁
    have hσ' : ∀ w : Var (_ + 1),
        (σ₁.extend (val.subst σ₁)) w = (σ₂.extend (val.subst σ₂)) w ∨
          ∃ T, E₁[Γ] ⊢[K] (σ₁.extend (val.subst σ₁)) w ≡ (σ₂.extend (val.subst σ₂)) w : T := by
      intro w
      cases w using Fin.lastCases with
      | last => exact .inr ⟨_, by simpa using hval⟩
      | cast v => simpa using hσ v
    have hinst₁' : E₁[Γ] ⊢[K] body.subst (σ₁.extend (val.subst σ₁)) : r := by
      rwa [← Expr.inst_subst_lift]
    have hbody' := ihbody hΓ hσ' hinst₁'
    rw [← Expr.inst_subst_lift, ← Expr.inst_subst_lift] at hbody'
    have ⟨l₂, hr⟩ := hinst₁.regular hQ
    have hzeta₁ := DefeqR.zeta hty₁ hval₁ hr hinst₁
    have hzeta₂ := DefeqR.zeta hty.right (.defeqDF hty hval.right) hr hbody'.right
    exact hA.symm.conv (hzeta₁.trans (hbody'.trans hzeta₂.symm))

end Stage

end Leap.SessionTheory
