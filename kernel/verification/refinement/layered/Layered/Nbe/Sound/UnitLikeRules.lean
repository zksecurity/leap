import Layered.Nbe.Sound.UnitLikeTheory
import Layered.Nbe.Sound.ProjTypeRules
import Layered.Nbe.Sound.ConvAndCongRules

/-!
# Soundness Preservation — Dependent Unit-Like Type Rules (6 Rules)

Proves `SoundnessMotive` preservation for the 6 generalized unit-like rules:
1. `sound_unitLikePi` (`Derives.unitLikePi` → `MotiveUnitLike`)
2. `sound_unitFieldsEnd` (`Derives.unitFieldsEnd` → `MotiveUnitFields`)
3. `sound_unitFieldsProp` (`Derives.unitFieldsProp` → `MotiveUnitFields`)
4. `sound_unitFieldsUnit` (`Derives.unitFieldsUnit` → `MotiveUnitFields`)
5. `sound_unitLikeStruct` (`Derives.unitLikeStruct` → `MotiveUnitLike`)
6. `sound_convUnitLike` (`Derives.convUnitLike` → `MotiveConv`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

private abbrev cFootprint_mono := @CFootprint.of_sub
private abbrev cFootprint_bind := @CFootprint.mono

/-! ### Local Helpers -/

open CoherentShape CodeAssignment Presheaf in
private theorem typeEq_sort_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {l : Level ℓ} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ .sort l ≡ .forallE D B typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht₁⟩, ⟨_, ht₁'⟩⟩ := hr.forallE_inv
  have hp : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as ht₁ ht₁') ∈
      ((rawInterpret (piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [rawInterpret_forallE _ ht₁ ht₁', RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΓ hE, rawInterpret_sort, RawFamily.sort_value] at hp
  have hle : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as ht₁ ht₁') :
      CoherentShape (⟨Γ, hΓ⟩ : CtxCat E ℓ)) ≤ sortAtom l := by
    simpa [principalIdeal] using hp
  cases hle with
  | collapse h => nomatch h

private theorem tele_snoc_of_succ_u {T : Nat → Type _} {a b : Nat}
    (Δ : Tele T a (b + 1)) (h : a ≤ b) :
    ∃ (Δ' : Tele T a b) (t : T b), Δ = Δ'.snoc t := by
  cases Δ with
  | nil => omega
  | snoc Δ' t => exact ⟨Δ', t, rfl⟩

private theorem tele_append_castEnd_u {T : Nat → Type _} {a b c₁ c₂ : Nat}
    (h : c₁ = c₂) (Δ₁ : Tele T a b) (Δ₂ : Tele T b c₁) :
    (Δ₁ ++ Δ₂).castEnd h = Δ₁ ++ Δ₂.castEnd h := by
  subst h; rfl

private theorem defeq_castEnd_sort_u {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} (h : a = b)
    {Δ : Metalean.Ctx ζ ℓ 0 a} {e : Expr ζ ℓ a} {u : Level ℓ}
    (he : E[Δ] ⊢ e : .sort u) : E[Δ.castEnd h] ⊢ (h ▸ e) : .sort u := by
  subst h; exact he

private theorem tele_append_inj {T : Nat → Type _} {a b k : Nat} (hle : a ≤ b)
    {A₁ A₂ : Tele T a b} {B₁ B₂ : Tele T b (b + k)}
    (h : A₁ ++ B₁ = A₂ ++ B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  have h1 := congrArg (Tele.split hle k) h
  rw [Tele.split_append, Tele.split_append] at h1
  exact Prod.mk.inj h1

private theorem tele_castEnd_castEnd {T : Nat → Type _} {a b c d : Nat}
    (t : Tele T a b) (h1 : b = c) (h2 : c = d) :
    (t.castEnd h1).castEnd h2 = t.castEnd (h1.trans h2) := by
  subst h1; subst h2; rfl

private theorem tele_eq_nil_of_eq {T : Nat → Type _} {a b : Nat} (h : a = b) (t : Tele T a b) :
    t = h ▸ Tele.nil := by
  subst h
  cases t with
  | nil => rfl
  | snoc t' _ => exact absurd t'.le (by omega)

private theorem ctx_substN_id_u {ζ : Sigs} {ℓ m k : Nat} (Δ : Metalean.Ctx ζ ℓ m (m + k)) :
    Ctx.substN (Subst.id : Subst ζ ℓ m m) k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k₀ Δ₀ t ih => simp only [Ctx.substN, ih, Subst.liftN_id, Expr.subst_id]

private theorem ctor_fieldTele_of_nrec_zero_u {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (I : Inductive ζ ι) (ctor : Ctor ζ ι s csig)
    {η : Head ζ (.inductive ι)} {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (hnr : csig.nrecFields = 0) :
    (ctor.fieldTele I η ls .var).castEnd (Nat.add_assoc ..) =
      (ctor.ordinaryTele{ls}).castEnd (by omega) := by
  have hord : ctor.ordinaryFieldTele η ls .var = ctor.ordinaryTele{ls} := ctx_substN_id_u _
  cases csig with
  | mk nf nr recs =>
    dsimp only at hnr
    subst hnr
    simp only [Ctor.fieldTele, Ctor.recursiveFieldTeleAux, hord]
    rfl

private theorem pi_wkClosed_apps_aux_u {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (Δ : Metalean.Ctx ζ ℓ 0 (0 + k)) (ret : Expr ζ ℓ (0 + k))
    {f : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) ⊣ Δ) :
    E[Γ] ⊢ f.apps xs : ret.subst (fun v : Var (0 + k) => xs ⟨v.val, by omega⟩) := by
  induction Δ using Tele.addInduction with
  | nil =>
    have hsub : (fun v : Var 0 => xs ⟨v.val, by omega⟩) = Fin.elim0 := funext fun v => v.elim0
    rw [hsub, Expr.subst_closed]
    simpa [Ctx.pi, Tele.foldr, Expr.apps] using hf
  | snoc m Δ₀ t ih =>
    rw [Expr.apps_last]
    have ⟨hΔ₀, ⟨u, ht⟩⟩ : E[Δ₀] ⊢ ok ∧ E[Δ₀] ⊢ t typ := by
      cases hTele with | snoc h1 h2 => exact ⟨h1, h2⟩
    have ⟨v, hret⟩ := hRet
    have hPiRet : E[Δ₀] ⊢ .forallE t ret typ := ⟨_, .forallEDF ht hret hret⟩
    have hxs0 : E[Γ] ⊢ (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) ⊣ Δ₀ := by
      intro w
      have hw := hxs w.castSucc
      have hget : Ctx.get w.castSucc (Δ₀.snoc t) = (Ctx.get w Δ₀).wk := by
        simp [Ctx.get]; omega
      rw [hget, Expr.wk_subst] at hw
      exact hw
    have hfn := ih (Expr.forallE t ret) (fun p : Fin m => xs p.castSucc) hΔ₀ hPiRet hf hxs0
    simp only [Expr.subst_forallE] at hfn
    have hlast : E[Γ] ⊢ xs (Fin.last m) :
        t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) := by
      have hw := hxs (Fin.last (0 + m))
      rw [Ctx.get_last, Expr.wk_subst] at hw
      dsimp only at hw
      have h1 : xs ⟨(Fin.last (0 + m)).val, by omega⟩ = xs (Fin.last m) :=
        congrArg xs (Fin.ext (by simp))
      rw [h1] at hw
      exact hw
    have ht_sub : E[Γ] ⊢ t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc) : .sort u :=
      ht.substitution hxs0
    have hret_sub : E[Γ.snoc (t.subst (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))] ⊢
        ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc)) : .sort v :=
      hret.substitution (hxs0.lift ⟨u, ht⟩)
    have happ := Defeq.appDF ht_sub hret_sub hfn hlast (hret_sub.inst_congr hlast)
    have hinst : (ret.subst (Subst.lift (fun w : Var (0 + m) => xs (⟨w.val, by omega⟩ : Fin m).castSucc))).inst
        (xs (Fin.last m)) = ret.subst (fun v : Var (0 + m + 1) => xs ⟨v.val, by omega⟩) := by
      rw [Expr.inst_subst_lift]
      congr 1; funext w
      cases w using Fin.lastCases with
      | last => simp only [Subst.extend_last]; congr 1; apply Fin.ext; simp
      | cast w => simp only [Subst.extend_castSucc]; congr 1
    rwa [hinst] at happ

private theorem pi_wkClosed_apps_hasType_u {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (Δ : Metalean.Ctx ζ ℓ 0 k) (ret : Expr ζ ℓ k)
    {f : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ xs ⊣ Δ) :
    E[Γ] ⊢ f.apps xs : ret.subst xs := by
  have hgen : ∀ (m : Nat) (hm : m = 0 + k) (Δ : Metalean.Ctx ζ ℓ 0 m) (ret : Expr ζ ℓ m),
      E[Δ] ⊢ ok → E[Δ] ⊢ ret typ → E[Γ] ⊢ f : (Δ.pi ret).wkClosed →
      E[Γ] ⊢ (fun v : Var m => xs ⟨v.val, by omega⟩) ⊣ Δ →
      E[Γ] ⊢ f.apps xs : ret.subst (fun v : Var m => xs ⟨v.val, by omega⟩) := by
    rintro _ rfl Δ ret hT hR hf' hxs'
    exact pi_wkClosed_apps_aux_u Δ ret xs hT hR hf' hxs'
  exact hgen k (Nat.zero_add k).symm Δ ret hTele hRet hf hxs

/-- Applying a closed function of type `(Δ.pi R).wkClosed` to `args` of length `k` yields a term
whose type is equal to `R.subst σ` for some `σ`. -/
private theorem applyArgs_pi_typeEq_subst {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {f : Expr ζ ℓ n} :
    ∀ {k : Nat} (Δ : Metalean.Ctx ζ ℓ 0 k) (R : Expr ζ ℓ k)
      (args : List (Expr ζ ℓ n)) (U : Expr ζ ℓ n),
      args.length = k →
      (E[Γ] ⊢ f : (Δ.pi R).wkClosed) →
      (E[Γ] ⊢ applyArgs f args : U) →
      ∃ σ : Subst ζ ℓ k n, E[Γ] ⊢ U ≡ R.subst σ typ := by
  intro k Δ R args U hlen hf happ
  induction Δ generalizing args U with
  | nil =>
    cases args with
    | nil =>
      refine ⟨Fin.elim0, ?_⟩
      rw [Expr.subst_closed]
      exact Defeq.uniqTy hE hΓ happ hf
    | cons _ _ => simp at hlen
  | snoc Δ' D ih =>
    rename_i k'
    cases args using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init a =>
      have hlen' : init.length = k' := by simpa using hlen
      rw [applyArgs_append] at happ
      change E[Γ] ⊢ .app (applyArgs f init) a : U at happ
      obtain ⟨D₁, B₁, hinit, ha, hB₁a⟩ := Defeq.app_inv happ
      obtain ⟨σ, hPiEq⟩ := ih (.forallE D R) init (.forallE D₁ B₁) hlen' hf hinit
      simp only [Expr.subst_forallE] at hPiEq
      have ⟨hDomEq, hCodEq⟩ := TypeEq.forallE_inj hE hΓ hPiEq
      have hSub : E[Γ] ⊢ B₁.inst a ≡ (R.subst σ.lift).inst a typ := by
        have h1 := hCodEq.substitution (SubstWF.inst hΓ ha)
        simpa [Expr.inst] using h1
      have hSub' : E[Γ] ⊢ B₁.inst a ≡ R.subst (σ.extend a) typ := by
        rwa [Expr.inst_subst_lift] at hSub
      have hUeq : E[Γ] ⊢ U ≡ B₁.inst a typ :=
        Defeq.uniqTy hE hΓ happ (by
          have ⟨_, hPi₁⟩ := hinit.regular
          have ⟨⟨_, hD₁⟩, ⟨_, hB₁s⟩⟩ := Defeq.forallE_inv hPi₁
          exact Defeq.appDF hD₁ hB₁s hinit ha (hB₁s.inst_congr ha))
      exact ⟨σ.extend a, hUeq.trans hSub'⟩

/-! ### 1. `unitLikePi` (`Derives.unitLikePi` → `MotiveUnitLike`) -/

theorem sound_unitLikePi {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D B : CVal} {k : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotiveP BInv W g Δ (.dom P D))
    (hPB : P.Below k) (hDB : D.Below k)
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P (.rigidVar k D) B))
    (ihUnit : SoundnessMotiveP BInv W g Δ (.unitLike B)) :
    SoundnessMotiveP BInv W g Δ (.unitLike T) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.unitLike T) x := fun _ hx => hx
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P D) x →
      CFootprint W g (Form.inputNames W Δ (.unitLike T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P (.rigidVar k D) B) x →
      CFootprint W g (Form.inputNames W Δ (.unitLike T)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · cases hx with
      | neuHead hh =>
        cases hh with
        | rigid hD => exact cFootprint_bind hfoot_dom (ihDom.1 x hD)
      | neuSpine hm _ => cases hm
  have hfoot_unit : ∀ x, Form.inputNames W Δ (.unitLike B) x →
      CFootprint W g (Form.inputNames W Δ (.unitLike T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
  intro L hL d n Γ ρ T' hΓ hρ hloc hTB hTRep hTTyp
  have hLw := hL.of_sub hfoot_w
  have hLdom := hL.mono hfoot_dom
  have hLinst := hL.mono hfoot_inst
  have hLunit := hL.mono hfoot_unit
  obtain ⟨uT, hTSort⟩ := hTTyp
  obtain ⟨hPBd, P', hPRep, hTP⟩ :=
    ihWhnf.2 L hLw d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
  have hTP' := hTP (.sort uT) hTSort
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P with
    | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
    | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
  have ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hDBd, D', hD'Rep, hDD'⟩ :=
    ihDom.2.1 L hLdom d Γ ρ D₀ B₀ hΓ hρ hloc hPBd (Or.inl hPRep) ⟨uD, hDSort⟩
  have hDD'' := hDD' uD hDSort
  -- Lift into `Γ.snoc D'` with fresh rigid variable `k`
  have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hDD''.right⟩
  let ρ' := (ρ.restrictRigid k).extendRigid k
  have hρ' : RigidDomBelow ρ'.rigid (k + 1) :=
    RigidDomBelow.extend (RigidDomBelow.restrict (β := ρ.rigid) (k := k))
  have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals :=
    (hloc.restrictRigid (k := k)).extendRigid
  have hPRep' : RepC W L (Γ.snoc D') ρ' P (.forallE D₀.wk (B₀.wkFrom n)) := by
    have h1 := repC_frame L k Γ ρ (ρ.restrictRigid k) P (.forallE D₀ B₀) hPB rfl
      (fun lvl hlvl => restrictRigid_agree ρ.rigid k lvl hlvl) hPRep
    have h2 : RepC W L (Γ.snoc D') (ρ.restrictRigid k).wk P (.forallE D₀.wk (B₀.wkFrom n)) := by
      simpa [Expr.wk] using repC_wk L Γ D' (ρ.restrictRigid k) P (.forallE D₀ B₀) h1
    exact repC_frame L k (Γ.snoc D') (ρ.restrictRigid k).wk ρ' P _ hPB rfl
      (fun lvl hlvl => extendRigid_agree_map (restrictRigid ρ.rigid k) k lvl hlvl) h2
  have hD'Rep' : RepC W L (Γ.snoc D') ρ' D D'.wk := by
    have h1 := repC_frame L k Γ ρ (ρ.restrictRigid k) D D' hDB rfl
      (fun lvl hlvl => restrictRigid_agree ρ.rigid k lvl hlvl) hD'Rep
    have h2 := repC_wk L Γ D' (ρ.restrictRigid k) D D' h1
    exact repC_frame L k (Γ.snoc D') (ρ.restrictRigid k).wk ρ' D D'.wk hDB rfl
      (fun lvl hlvl => extendRigid_agree_map (restrictRigid ρ.rigid k) k lvl hlvl) h2
  have hRigidHead : CHeadRep W L (Γ.snoc D') ρ' (.rigid k D) (.var (Fin.last n)) :=
    .rigid (by simp [ρ', VarMap.extendRigid, extendRigid]) (by simpa [Ctx.get_last] using hD'Rep')
  have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last n)) :=
    .neutral (args' := List.nil) hRigidHead rfl (fun _ hi => by cases hi)
  have hVarD' : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D'.wk := by
    simpa [Ctx.get_last] using hΓD'.var (Fin.last n)
  have hVarD₀ : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D₀.wk :=
    Defeq.defeqDF (hDD''.wk D').symm hVarD'
  have hPiWk : L.E[Γ.snoc D'] ⊢ .forallE D₀.wk (B₀.wkFrom n) : .sort uT := by
    simpa only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_sort] using hTP'.right.wk D'
  obtain ⟨hBB, B', hB'Rep, hB₀Eq⟩ :=
    (ihInst.2 L hLinst (k + 1) (Γ.snoc D') ρ' D₀.wk (B₀.wkFrom n) uT hΓD' hρ' hloc'
      (hPB.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDB) hPRep' hPiWk).1
      (.var (Fin.last n)) hVarD₀ (Or.inl hRigidRep)
  have hBSort' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB := Defeq.snocConv hDD'' hBSort
  have hwkInst : (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ := by
    simpa [Expr.inst] using Expr.inst_wkFrom_last B₀
  have hB₀Eq' : L.E[Γ.snoc D'] ⊢ B₀ ≡ B' : .sort uB := by
    have h1 := hB₀Eq uB (by rw [hwkInst]; exact hBSort')
    rwa [hwkInst] at h1
  have hB'UL : UnitLikeProp L.E (Γ.snoc D') B' :=
    ihUnit L hLunit (k + 1) (Γ.snoc D') ρ' B' hΓD' hρ' hloc' hBB hB'Rep ⟨uB, hB₀Eq'.right⟩
  have hB₀UL : UnitLikeProp L.E (Γ.snoc D') B₀ := hB'UL.of_defeq hB₀Eq'.symm
  have hPiD'UL : UnitLikeProp L.E Γ (.forallE D' B₀) :=
    UnitLikeProp.forallE hDD''.right hB₀UL
  have hPiEq : L.E[Γ] ⊢ .forallE D' B₀ ≡ .forallE D₀ B₀ typ :=
    TypeEq.forallE_dom (.ofDefEq hDD''.symm) hBSort'
  exact (hPiD'UL.of_typeEq hPiEq).of_defeq hTP'.symm

/-! ### 2. `unitFieldsEnd`, `unitFieldsProp`, `unitFieldsUnit` (`MotiveUnitFields`) -/

theorem sound_unitFieldsEnd {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T : CVal} {cn : Std.U32} {ls : List Lvl} {sp : List CVal}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T (.neutral (.const cn ls .Inductive) sp)))
    (hcls : W.ClassIs cn .Inductive) :
    SoundnessMotiveP BInv W g Δ (.unitFields T) := by
  intro L hL d n Γ ρ f' T' args' D B hΓ hρ hloc hTB hTRep hf happ
  have ⟨uT, hTSort⟩ := hf.regular
  obtain ⟨_, neu', hneuRep, hTneu⟩ :=
    ihWhnf.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
  have hTneu' := hTneu (.sort uT) hTSort
  have hfPi : ∃ D₁ B₁, L.E[Γ] ⊢ f' : .forallE D₁ B₁ := by
    cases args' with
    | nil => exact ⟨D, B, happ⟩
    | cons a' rest' =>
      have happ' : L.E[Γ] ⊢ applyArgs (.app f' a') rest' : .forallE D B := happ
      obtain ⟨⟨_, hfa⟩, _⟩ := applyArgs_typed_parts happ'
      obtain ⟨D₁, B₁, hf1, _, _⟩ := Defeq.app_inv hfa
      exact ⟨D₁, B₁, hf1⟩
  obtain ⟨D₁, B₁, hf1⟩ := hfPi
  have hTPi : L.E[Γ] ⊢ T' ≡ .forallE D₁ B₁ typ := Defeq.uniqTy L.hE hΓ hf hf1
  cases hneuRep with
  | @neutral _ _ hind' sp' hIndHead hlenSp hspRep =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI hlsI hdenI =>
      have hdeclInd : ∃ d_ind np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge,
          W.decl cn = some d_ind ∧
          d_ind.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge := by
        have hclsEq := hcls.1
        unfold World.cls classOf at hclsEq
        cases hd : W.decl cn with
        | none => rw [hd] at hclsEq; cases hclsEq
        | some d_ind =>
          rw [hd] at hclsEq
          cases hk : d_ind.kind with
          | Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge =>
            exact ⟨d_ind, np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, rfl, hk⟩
          | Quot q =>
            simp only [hk] at hclsEq
            split at hclsEq
            · cases hclsEq
            · split at hclsEq
              · cases hclsEq
              · split at hclsEq <;> cases hclsEq
          | _ => simp [hk] at hclsEq
      obtain ⟨d_ind, np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasEta, hasLarge, hdecl, hkind⟩ := hdeclInd
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound cn d_ind occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        hindInfo np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge hkind
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, _, rfl⟩ := hdenI
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      have hHI_wf := Metalean.Checker.Value.indHeadSpec_wf (η := η) (s := sSort) (ls := lsFun) L.hE
      have hspSort : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sp' : .sort uT := hTneu'.right
      have hspLen : sp'.length = HI.arity := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · let rem := HI.arity - sp'.length - 1
          have hSplit : HI.arity = (sp'.length + 1) + rem := by omega
          let tCast : Metalean.Ctx L.ζ L.ps.length 0 ((sp'.length + 1) + rem) := HI.tele.castEnd hSplit
          let spT := Tele.split (Nat.zero_le (sp'.length + 1)) rem tCast
          obtain ⟨pre, D0, hpreEq⟩ := tele_snoc_of_succ_u spT.1 (Nat.zero_le sp'.length)
          let tail := spT.2
          have hTeleSplit : tCast = (pre.snoc D0) ++ tail := by
            have h1 := Tele.append_split (Nat.zero_le (sp'.length + 1)) tCast
            change spT.1 ++ tail = tCast at h1
            rw [hpreEq] at h1
            exact h1.symm
          have hPiEq : HI.type = Ctx.pi (.forallE D0 (Ctx.pi (hSplit ▸ HI.ret) tail)) pre := by
            have hcastPi : ∀ {m₁ m₂ : Nat} (hEq : m₁ = m₂)
                (Θ : Metalean.Ctx L.ζ L.ps.length 0 m₁) (r : Expr L.ζ L.ps.length m₁),
                Ctx.pi r Θ = Ctx.pi (hEq ▸ r) (Θ.castEnd hEq) := by
              rintro _ _ rfl _ _; rfl
            calc HI.type
                = Ctx.pi HI.ret HI.tele := rfl
              _ = Ctx.pi (hSplit ▸ HI.ret) tCast := hcastPi hSplit HI.tele HI.ret
              _ = Ctx.pi (hSplit ▸ HI.ret) ((pre.snoc D0) ++ tail) := by rw [hTeleSplit]
              _ = Ctx.pi (Ctx.pi (hSplit ▸ HI.ret) tail) (pre.snoc D0) := by
                  simp [Ctx.pi, Tele.foldr_append]
              _ = Ctx.pi (.forallE D0 (Ctx.pi (hSplit ▸ HI.ret) tail)) pre := rfl
          have hHItype : L.E[Γ] ⊢ HI.term.wkClosed :
              (Ctx.pi (.forallE D0 (Ctx.pi (hSplit ▸ HI.ret) tail)) pre).wkClosed := by
            have h1 := HI.term_hasType (Γ := Γ) hHI_wf.1 hHI_wf.2
            rwa [hPiEq] at h1
          obtain ⟨σ, hSortPi⟩ :=
            applyArgs_pi_typeEq_subst L.hE hΓ pre (.forallE D0 (Ctx.pi (hSplit ▸ HI.ret) tail))
              sp' (.sort uT) rfl hHItype hspSort
          simp only [Expr.subst_forallE] at hSortPi
          exact typeEq_sort_ne_forallE L.hE hΓ hSortPi
        · let pre := sp'.take HI.arity
          let nxt := sp'[HI.arity]'hgt
          let post := sp'.drop (HI.arity + 1)
          have hsplit : sp' = pre ++ (nxt :: post) := by simp [pre, nxt, post]
          have htyPost : L.E[Γ] ⊢ applyArgs (.app (applyArgs HI.term.wkClosed pre) nxt) post : .sort uT := by
            have h1 := hspSort
            rw [hsplit, applyArgs_append] at h1
            exact h1
          obtain ⟨⟨_, hAppSort⟩, _⟩ := applyArgs_typed_parts htyPost
          obtain ⟨D₂, B₂, hPreTy, _, _⟩ := Defeq.app_inv hAppSort
          have hpreApps : applyArgs HI.term.wkClosed pre =
              HI.term.wkClosed.apps (fun p : Fin HI.arity => pre[p.val]'(by simp [pre]; omega)) :=
            applyArgs_eq_apps HI.term.wkClosed pre (by simp [pre]; omega)
          have hPreTy' : L.E[Γ] ⊢ HI.term.wkClosed.apps
              (fun p : Fin HI.arity => pre[p.val]'(by simp [pre]; omega)) : .forallE D₂ B₂ := by
            rwa [hpreApps] at hPreTy
          have hbeta := HI.term_saturate_defeq L.hE hΓ hPreTy'
          have hbodyTy : L.E[Γ] ⊢ .ind η sSort lsFun _ _ : .forallE D₂ B₂ := hbeta.right
          obtain ⟨_, _, _, _, hTEq⟩ := Defeq.ind_inv hbodyTy
          exact typeEq_sort_ne_forallE L.hE hΓ hTEq.symm
      let xs : Fin HI.arity → Expr L.ζ L.ps.length n := fun p => sp'[p.val]'(by omega)
      have hHIapps : applyArgs HI.term.wkClosed sp' = HI.term.wkClosed.apps xs :=
        applyArgs_eq_apps HI.term.wkClosed sp' hspLen
      have hspAppsSort : L.E[Γ] ⊢ HI.term.wkClosed.apps xs : .sort uT := by
        rwa [hHIapps] at hspSort
      have hbeta := HI.term_saturate_defeq L.hE hΓ hspAppsSort
      have hbodyEq : HI.body.subst xs =
          .ind η sSort lsFun
            (fun p => xs (Fin.castAdd (ι.nindices sSort) p))
            (fun q => xs (Fin.natAdd ι.nparams q)) := by
        simp only [HI, Metalean.Checker.Value.indHeadSpec]
        rfl
      rw [hbodyEq] at hbeta
      have hTneuSymm : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sp' ≡ T' : .sort uT := hTneu'.symm
      rw [hHIapps] at hTneuSymm
      have hIndEqPi : L.E[Γ] ⊢
          .ind η sSort lsFun
            (fun p => xs (Fin.castAdd (ι.nindices sSort) p))
            (fun q => xs (Fin.natAdd ι.nparams q)) ≡ .forallE D₁ B₁ typ :=
        (TypeEq.ofDefEq (hbeta.symm.trans hTneuSymm)).trans hTPi
      exact False.elim (TypeEq_ind_ne_forallE L.hE hΓ hIndEqPi)

/-- Shared field-step proof for `unitFieldsProp` and `unitFieldsUnit`. -/
private theorem sound_unitFieldsStep_core {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D B : CVal} {k : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotiveP BInv W g Δ (.dom P D))
    (hPB : P.Below k) (hDB : D.Below k)
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P (.rigidVar k D) B))
    (ihRest : SoundnessMotiveP BInv W g Δ (.unitFields B))
    (hDomUL : ∀ (L : LogicalWorld),
      WorldAgreesP BInv W g (Form.inputNames W Δ (.unitFields T)) L →
      ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
        (D' : Expr L.ζ L.ps.length n),
        (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid d → LocalsPartialOK W L Γ ρ Δ.locals →
        D.Below d → RepC W L Γ ρ D D' → (L.E[Γ] ⊢ D' typ) →
        UnitLikeProp L.E Γ D') :
    SoundnessMotiveP BInv W g Δ (.unitFields T) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.unitFields T) x := fun _ hx => hx
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P D) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P (.rigidVar k D) B) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · cases hx with
      | neuHead hh =>
        cases hh with
        | rigid hD => exact cFootprint_bind hfoot_dom (ihDom.1 x hD)
      | neuSpine hm _ => cases hm
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.unitFields B) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
  intro L hL d m Γ ρ f' T' args' D_out B_out hΓ hρ hloc hTB hTRep hf happ
  have hLw := hL.of_sub hfoot_w
  have hLdom := hL.mono hfoot_dom
  have hLinst := hL.mono hfoot_inst
  have hLrest := hL.mono hfoot_rest
  have ⟨uT, hTSort⟩ := hf.regular
  obtain ⟨hPBd, P', hPRep, hTP⟩ :=
    ihWhnf.2 L hLw d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
  have hTP' := hTP (.sort uT) hTSort
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P with
    | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
    | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
  have ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hDBd, D', hD'Rep, hDD'⟩ :=
    ihDom.2.1 L hLdom d Γ ρ D₀ B₀ hΓ hρ hloc hPBd (Or.inl hPRep) ⟨uD, hDSort⟩
  have hDD'' := hDD' uD hDSort
  have hD'UL : UnitLikeProp L.E Γ D' :=
    hDomUL L hL d Γ ρ D' hΓ hρ hloc hDBd hD'Rep ⟨uD, hDD''.right⟩
  have hD₀UL : UnitLikeProp L.E Γ D₀ := hD'UL.of_defeq hDD''.symm
  cases args' with
  | nil =>
    have hfDB : L.E[Γ] ⊢ f' : .forallE D₀ B₀ := Defeq.defeqDF hTP' hf
    have hPiTEq : L.E[Γ] ⊢ .forallE D₀ B₀ ≡ .forallE D_out B_out typ :=
      Defeq.uniqTy L.hE hΓ hfDB happ
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ hPiTEq
    exact hD₀UL.of_typeEq hDTEq
  | cons a' rest' =>
    have happ' : L.E[Γ] ⊢ applyArgs (.app f' a') rest' : .forallE D_out B_out := happ
    obtain ⟨⟨Tfa, hfa⟩, _⟩ := applyArgs_typed_parts happ'
    obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv hfa
    have hfDB : L.E[Γ] ⊢ f' : .forallE D₀ B₀ := Defeq.defeqDF hTP' hf
    have hPiTEq : L.E[Γ] ⊢ .forallE D₀ B₀ ≡ .forallE D₁ B₁ typ := Defeq.uniqTy L.hE hΓ hfDB hf1
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ hPiTEq
    have haD₀ : L.E[Γ] ⊢ a' : D₀ := hDTEq.symm.conv ha1
    have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hDD''.right⟩
    let ρ' := (ρ.restrictRigid k).extendRigid k
    have hρ' : RigidDomBelow ρ'.rigid (k + 1) :=
      RigidDomBelow.extend (RigidDomBelow.restrict (β := ρ.rigid) (k := k))
    have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals :=
      (hloc.restrictRigid (k := k)).extendRigid
    have hPRep' : RepC W L (Γ.snoc D') ρ' P (.forallE D₀.wk (B₀.wkFrom m)) := by
      have h1 := repC_frame L k Γ ρ (ρ.restrictRigid k) P (.forallE D₀ B₀) hPB rfl
        (fun lvl hlvl => restrictRigid_agree ρ.rigid k lvl hlvl) hPRep
      have h2 : RepC W L (Γ.snoc D') (ρ.restrictRigid k).wk P (.forallE D₀.wk (B₀.wkFrom m)) := by
        simpa [Expr.wk] using repC_wk L Γ D' (ρ.restrictRigid k) P (.forallE D₀ B₀) h1
      exact repC_frame L k (Γ.snoc D') (ρ.restrictRigid k).wk ρ' P _ hPB rfl
        (fun lvl hlvl => extendRigid_agree_map (restrictRigid ρ.rigid k) k lvl hlvl) h2
    have hD'Rep' : RepC W L (Γ.snoc D') ρ' D D'.wk := by
      have h1 := repC_frame L k Γ ρ (ρ.restrictRigid k) D D' hDB rfl
        (fun lvl hlvl => restrictRigid_agree ρ.rigid k lvl hlvl) hD'Rep
      have h2 := repC_wk L Γ D' (ρ.restrictRigid k) D D' h1
      exact repC_frame L k (Γ.snoc D') (ρ.restrictRigid k).wk ρ' D D'.wk hDB rfl
        (fun lvl hlvl => extendRigid_agree_map (restrictRigid ρ.rigid k) k lvl hlvl) h2
    have hRigidHead : CHeadRep W L (Γ.snoc D') ρ' (.rigid k D) (.var (Fin.last m)) :=
      .rigid (by simp [ρ', VarMap.extendRigid, extendRigid]) (by simpa [Ctx.get_last] using hD'Rep')
    have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last m)) :=
      .neutral (args' := List.nil) hRigidHead rfl (fun _ hi => by cases hi)
    have hVarD' : L.E[Γ.snoc D'] ⊢ .var (Fin.last m) : D'.wk := by
      simpa [Ctx.get_last] using hΓD'.var (Fin.last m)
    have hVarD₀ : L.E[Γ.snoc D'] ⊢ .var (Fin.last m) : D₀.wk :=
      Defeq.defeqDF (hDD''.wk D').symm hVarD'
    have hPiWk : L.E[Γ.snoc D'] ⊢ .forallE D₀.wk (B₀.wkFrom m) : .sort uT := by
      simpa only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl m), Expr.wkFrom_sort] using hTP'.right.wk D'
    obtain ⟨hBB, B', hB'Rep, hB₀Eq⟩ :=
      (ihInst.2 L hLinst (k + 1) (Γ.snoc D') ρ' D₀.wk (B₀.wkFrom m) uT hΓD' hρ' hloc'
        (hPB.mono (Nat.le_succ k)) (CVal.Below.rigidVar hDB) hPRep' hPiWk).1
        (.var (Fin.last m)) hVarD₀ (Or.inl hRigidRep)
    have hBSort' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB := Defeq.snocConv hDD'' hBSort
    have hwkInst : (B₀.wkFrom m).subst (Subst.id.extend (.var (Fin.last m))) = B₀ := by
      simpa [Expr.inst] using Expr.inst_wkFrom_last B₀
    have hB₀Eq' : L.E[Γ.snoc D'] ⊢ B₀ ≡ B' : .sort uB := by
      have h1 := hB₀Eq uB (by rw [hwkInst]; exact hBSort')
      rwa [hwkInst] at h1
    have hWkSubst : L.E[Γ.snoc D'] ⊢ Subst.wk ⊣ Γ := by
      intro v
      have hv := hΓD'.var v.castSucc
      have hne : v.val ≠ m := Nat.ne_of_lt v.isLt
      simpa [Ctx.get, Subst.wk, Expr.subst_wk, hne] using hv
    have haWk_var : L.E[Γ.snoc D'] ⊢ a'.wk ≡ .var (Fin.last m) : D₀.wk := by
      have hD₀Wk : D₀.subst Subst.wk = D₀.wk := Expr.subst_wk D₀
      exact hD₀Wk ▸ hD₀UL.2 hΓD' hWkSubst (hD₀Wk.symm ▸ haD₀.wk D') (hD₀Wk.symm ▸ hVarD₀)
    have hfWk : L.E[Γ.snoc D'] ⊢ f'.wk : .forallE D₀.wk (B₀.wkFrom m) := by
      simpa only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl m), Expr.wkFrom_sort] using hfDB.wk D'
    have hAppVarB' : L.E[Γ.snoc D'] ⊢ .app f'.wk (.var (Fin.last m)) : B' := by
      have h1 := Defeq.snocConv hDD'' (app_wk_last hΓ hDSort hBSort hfDB)
      exact Defeq.defeqDF hB₀Eq' h1
    have hAppEq : L.E[Γ.snoc D'] ⊢ .app f'.wk a'.wk ≡ .app f'.wk (.var (Fin.last m)) : Tfa.wk :=
      Defeq.retype L.hE hΓD' (Defeq.app_typed_congr hfWk haWk_var) (hfa.wk D')
    have hApplyWk : L.E[Γ.snoc D'] ⊢ applyArgs (.app f'.wk a'.wk) (rest'.map Expr.wk) :
        .forallE D_out.wk (B_out.wkFrom m) := by
      have hw := happ'.wk D'
      have hrew : ∀ (h : Expr L.ζ L.ps.length m) (xs : List (Expr L.ζ L.ps.length m)),
          (applyArgs h xs).wk = applyArgs h.wk (xs.map Expr.wk) := by
        intro h xs
        induction xs generalizing h with
        | nil => rfl
        | cons x rest ihx => exact ihx (.app h x)
      have hw' : L.E[Γ.snoc D'] ⊢ (applyArgs (.app f' a') rest').wk :
          .forallE D_out.wk (B_out.wkFrom m) := by
        simpa only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl m), Expr.wkFrom_sort] using hw
      rwa [hrew] at hw'
    have hApplyVar := (Defeq.applyArgs_head_congr L.hE hΓD' hAppEq hApplyWk).right
    have hDoutWkUL : UnitLikeProp L.E (Γ.snoc D') D_out.wk :=
      ihRest L hLrest (k + 1) (Γ.snoc D') ρ' (.app f'.wk (.var (Fin.last m))) B'
        (rest'.map Expr.wk) D_out.wk (B_out.wkFrom m) hΓD' hρ' hloc' hBB hB'Rep hAppVarB' hApplyVar
    have haD' : L.E[Γ] ⊢ a' : D' := Defeq.defeqDF hDD'' haD₀
    have hDoutUL : UnitLikeProp L.E Γ (D_out.wk.subst (Subst.id.extend a')) :=
      hDoutWkUL.subst (SubstWF.inst hΓ haD')
    simpa [Expr.wk_subst_extend, Expr.subst_id] using hDoutUL

theorem sound_unitFieldsProp {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D B : CVal} {k : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotiveP BInv W g Δ (.dom P D))
    (ihProp : SoundnessMotiveP BInv W g Δ (.isProp D true))
    (hPB : P.Below k) (hDB : D.Below k)
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P (.rigidVar k D) B))
    (ihRest : SoundnessMotiveP BInv W g Δ (.unitFields B)) :
    SoundnessMotiveP BInv W g Δ (.unitFields T) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.unitFields T) x := fun _ hx => hx
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P D) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
  have hfoot_prop : ∀ x, Form.inputNames W Δ (.isProp D true) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_dom (ihDom.1 x hx)
  exact sound_unitFieldsStep_core ihWhnf hIsPi ihDom hPB hDB ihInst ihRest
    (fun L hL d _ Γ ρ D' hΓ hρ hloc hDBd hD'Rep hD'Typ =>
      UnitLikeProp.of_prop (ihProp L (hL.mono hfoot_prop) d Γ ρ D' hΓ hρ hloc hDBd hD'Rep hD'Typ))

theorem sound_unitFieldsUnit {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D B : CVal} {k : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotiveP BInv W g Δ (.dom P D))
    (ihUnit : SoundnessMotiveP BInv W g Δ (.unitLike D))
    (hPB : P.Below k) (hDB : D.Below k)
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P (.rigidVar k D) B))
    (ihRest : SoundnessMotiveP BInv W g Δ (.unitFields B)) :
    SoundnessMotiveP BInv W g Δ (.unitFields T) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.unitFields T) x := fun _ hx => hx
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P D) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
  have hfoot_unit : ∀ x, Form.inputNames W Δ (.unitLike D) x →
      CFootprint W g (Form.inputNames W Δ (.unitFields T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_dom (ihDom.1 x hx)
  exact sound_unitFieldsStep_core ihWhnf hIsPi ihDom hPB hDB ihInst ihRest
    (fun L hL d _ Γ ρ D' hΓ hρ hloc hDBd hD'Rep hD'Typ =>
      ihUnit L (hL.mono hfoot_unit) d Γ ρ D' hΓ hρ hloc hDBd hD'Rep hD'Typ)

/-! ### 3. `unitLikeStruct` (`Derives.unitLikeStruct` → `MotiveUnitLike`) -/

private theorem extendFields_left_u {ζ : Sigs} {ℓ n m : Nat}
    (σ : Subst ζ ℓ n m) (k : Nat) (q : Fin k → Expr ζ ℓ m) (v : Var n) :
    extendFields σ k q ⟨v.val, by omega⟩ = σ v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((extendFields σ k (fun i => q i.castSucc)).extend (q (Fin.last k)))
      (Fin.castSucc ⟨v.val, by omega⟩) = σ v
    rw [Subst.extend_castSucc]
    exact ih (fun i => q i.castSucc)

private theorem extendFields_right_u {ζ : Sigs} {ℓ n m : Nat}
    (σ : Subst ζ ℓ n m) (k : Nat) (q : Fin k → Expr ζ ℓ m) (i : Fin k) :
    extendFields σ k q ⟨n + i.val, by omega⟩ = q i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      have hlast : (⟨n + (Fin.last k).val, by omega⟩ : Var (n + (k + 1))) = Fin.last (n + k) :=
        Fin.ext (by simp [Fin.last])
      rw [hlast]
      simp [extendFields]
    | cast i =>
      have hcast : (⟨n + i.castSucc.val, by omega⟩ : Var (n + (k + 1))) =
          Fin.castSucc ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩ :=
        Fin.ext (by simp [Fin.castSucc])
      rw [hcast]
      change ((extendFields σ k (fun j => q j.castSucc)).extend (q (Fin.last k)))
        (Fin.castSucc ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩) = q i.castSucc
      rw [Subst.extend_castSucc]
      exact ih (fun j => q j.castSucc) i

private theorem wkN_subst_extendFields_u {ζ : Sigs} {ℓ n m : Nat} (e : Expr ζ ℓ n)
    (σ : Subst ζ ℓ n m) (k : Nat) (q : Fin k → Expr ζ ℓ m) :
    (e.wkN k).subst (extendFields σ k q) = e.subst σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((e.wkN k).wk).subst ((extendFields σ k (fun i => q i.castSucc)).extend (q (Fin.last k))) =
      e.subst σ
    rw [Expr.wk_subst_extend]
    exact ih (fun i => q i.castSucc)

private theorem liftN_comp_extendFields {ζ : Sigs} {ℓ a n m : Nat}
    (ps : Fin a → Expr ζ ℓ n) (σ : Subst ζ ℓ n m) (k : Nat) (q : Fin k → Expr ζ ℓ m) :
    (Subst.liftN ps k).comp (extendFields σ k q) = Fin.append (fun i => (ps i).subst σ) q := by
  funext v
  simp only [Subst.comp]
  cases v using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Subst.liftN_castAdd]
    exact wkN_subst_extendFields_u (ps p) σ k q
  | right j =>
    rw [Fin.append_right, Subst.liftN_var, Expr.subst_var]
    exact extendFields_right_u σ k q j

private theorem ctx_get_append_snoc_tail {ζ : Sigs} {ℓ a c : Nat}
    (Δ : Metalean.Ctx ζ ℓ 0 a) (D : Expr ζ ℓ a) (Θ : Metalean.Ctx ζ ℓ (a + 1) ((a + 1) + c)) :
    ((Δ.snoc D) ++ Θ).get ⟨a, by omega⟩ = D.wk.wkN c := by
  induction Θ using Tele.addInduction with
  | nil =>
    change (Δ.snoc D).get (Fin.last a) = D.wk
    exact Ctx.get_last Δ D
  | snoc r Θ' t ih =>
    have ha_lt : a < (a + 1) + r := by omega
    have hfin : (⟨a, by dsimp [Nat.add_eq]; omega⟩ : Var ((a + 1).add (r + 1))) =
        Fin.castSucc ⟨a, ha_lt⟩ := Fin.ext rfl
    rw [Tele.append_snoc, hfin]
    have hne : (⟨a, ha_lt⟩ : Var ((a + 1) + r)).val ≠ (a + 1) + r := by dsimp; omega
    have hget : (((Δ.snoc D) ++ Θ').snoc t).get (Fin.castSucc ⟨a, ha_lt⟩) =
        (((Δ.snoc D) ++ Θ').get ⟨a, ha_lt⟩).wk := by
      simp [Ctx.get, hne]
    rw [hget, ih]
    rfl

private theorem wk_wkN_eq_rename {ζ : Sigs} {ℓ n r : Nat} (D : Expr ζ ℓ n) :
    D.wk.wkN r = D.rename (fun v : Var n => ⟨v.val, by omega⟩) := by
  induction r with
  | zero =>
    change D.wk = D.rename _
    simp only [Expr.wk, Expr.wkFrom]
    congr 1; funext v; apply Fin.ext
    simp [Ren.wkFrom, v.isLt]
  | succ r ih =>
    change (D.wk.wkN r).wk = _
    rw [ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext v; apply Fin.ext
    simp [Ren.comp, Ren.wkFrom, show v.val < n + 1 + r by omega]

private theorem subst_wk_wkN_eq {ζ : Sigs} {ℓ a k r m : Nat}
    (D : Expr ζ ℓ (a + k)) (τ : Subst ζ ℓ ((a + (k + 1)) + r) m)
    (p : Fin a → Expr ζ ℓ m) (q : Fin k → Expr ζ ℓ m)
    (hp : ∀ pi : Fin a, τ ⟨pi.val, by omega⟩ = p pi)
    (hq : ∀ j : Fin k, τ ⟨a + j.val, by omega⟩ = q j) :
    (D.wk.wkN r).subst τ = D.subst (Fin.append p q) := by
  have hwk : D.wk.wkN r = D.rename (fun v : Var (a + k) => ⟨v.val, by omega⟩) :=
    wk_wkN_eq_rename D
  rw [hwk, Expr.rename_subst]
  congr 1; funext v
  simp only [Subst.precomp]
  cases v using Fin.addCases with
  | left pi =>
    rw [Fin.append_left]
    exact hp pi
  | right j =>
    rw [Fin.append_right]
    exact hq j

/-- Source-order telescope induction: given `UnitLikeProp` for every source field `k` in its
source prefix context `Γ_k = Γ ++ Ctx.substN ps_raw k fPre`, proves `UnitLikeProp` for the
structure type `.ind η sSort lsFun ps_raw hst.indices` under an arbitrary field permutation `perm`. -/
private theorem unitLikeProp_of_srcFields {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {dec : IndBlockDecor E η} {lsFun : Fin ι.nlevels → Level ℓ}
    {ps_raw : Fin ι.nparams → Expr ζ ℓ n}
    (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok)
    (hst : (E.get η).block.IsStructure sSort c)
    (hnrec0 : (ι.ctors sSort c).nrecFields = 0)
    (hEx : Leap.SessionTheory.RowFieldExchange E η dec (.inl sSort) c)
    (hps_raw : ∀ p, E[Γ] ⊢ ps_raw p : (E.get η).block.paramType lsFun ps_raw p)
    (hHC_wf :
      (E[(Metalean.Checker.Value.ctorHeadSpec E η sSort c lsFun
          (dec.ctorPerm (.inl sSort) c) (dec.srcFields (.inl sSort) c){lsFun}).tele] ⊢ ok) ∧
      (E[(Metalean.Checker.Value.ctorHeadSpec E η sSort c lsFun
          (dec.ctorPerm (.inl sSort) c) (dec.srcFields (.inl sSort) c){lsFun}).tele] ⊢
        (Metalean.Checker.Value.ctorHeadSpec E η sSort c lsFun
          (dec.ctorPerm (.inl sSort) c) (dec.srcFields (.inl sSort) c){lsFun}).body :
        (Metalean.Checker.Value.ctorHeadSpec E η sSort c lsFun
          (dec.ctorPerm (.inl sSort) c) (dec.srcFields (.inl sSort) c){lsFun}).ret))
    (hSrcUL : ∀ (k : Fin (ι.ctors sSort c).nfields),
      let kAll := (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields
      let rem := kAll - k.val - 1
      let hkSplit : ι.nparams + kAll = (ι.nparams + k.val + 1) + rem := by omega
      let srcF : Metalean.Ctx ζ ℓ ι.nparams ((ι.nparams + k.val + 1) + rem) :=
        ((dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit
      let sp := Tele.split (Nat.le_add_right ι.nparams (k.val + 1)) rem srcF
      ∀ (fPre : Metalean.Ctx ζ ℓ ι.nparams (ι.nparams + k.val))
        (D0 : Expr ζ ℓ (ι.nparams + k.val)),
        sp.1 = fPre.snoc D0 →
        UnitLikeProp E (Γ ++ Ctx.substN ps_raw k.val fPre)
          (D0.subst (Subst.liftN ps_raw k.val))) :
    UnitLikeProp E Γ (.ind η sSort lsFun ps_raw hst.indices) := by
  have hB := hE.inductiveWF η
  set kAll := (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields
  have hkAll : kAll = (ι.ctors sSort c).nfields := by simp [kAll, hnrec0]
  have hArity : ι.allCtorArity (.inl sSort) c = kAll := rfl
  set perm := dec.ctorPerm (.inl sSort) c
  set HC := Metalean.Checker.Value.ctorHeadSpec E η sSort c lsFun perm
    (dec.srcFields (.inl sSort) c){lsFun}
  have hinvWf := Layered.Nbe.exchange_invSubst hEx lsFun
  refine ⟨⟨(E.get η).block.level{lsFun}, hst.indType hps_raw⟩, ?_⟩
  intro m Δ σ x y hΔ hσ hx hy
  have hpsσ : ∀ p, E[Δ] ⊢ (ps_raw p).subst σ :
      (E.get η).block.paramType lsFun (fun p => (ps_raw p).subst σ) p := fun p => by
    simpa [Inductive.paramType_subst] using (hps_raw p).substitution hσ
  have hIndSub : (.ind η sSort lsFun ps_raw hst.indices : Expr ζ ℓ n).subst σ =
      .ind η sSort lsFun (fun p => (ps_raw p).subst σ) hst.indices := by
    rw [Expr.subst_ind, hst.indices_eq fun i => Expr.subst σ (hst.indices i)]
  rw [hIndSub] at hx hy ⊢
  let p : Fin ι.nparams → Expr ζ ℓ m := fun i => (ps_raw i).subst σ
  let X : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m := fun f => hst.projTerm η lsFun p f x
  let Y : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m := fun f => hst.projTerm η lsFun p f y
  have hXty : ∀ f, E[Δ] ⊢ X f :
      Inductive.IsStructure.projTypeWith (E.get η).block lsFun p f
        (fun prior => X (prior.castLE f.isLt.le)) := fun f => by
    have ht := hst.projTerm_hasType hB f hΔ hpsσ hx
    rw [Inductive.IsStructure.projType_eq_projTypeWith] at ht
    exact ht
  have hYty : ∀ f, E[Δ] ⊢ Y f :
      Inductive.IsStructure.projTypeWith (E.get η).block lsFun p f
        (fun prior => Y (prior.castLE f.isLt.le)) := fun f => by
    have ht := hst.projTerm_hasType hB f hΔ hpsσ hy
    rw [Inductive.IsStructure.projType_eq_projTypeWith] at ht
    exact ht
  -- Any well-typed canonical field vector `Z` yields a well-formed substitution into `HC.tele`!
  have hSrcSubWF : ∀ (Z : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m),
      (∀ f, E[Δ] ⊢ Z f : Inductive.IsStructure.projTypeWith (E.get η).block lsFun p f
        (fun prior => Z (prior.castLE f.isLt.le))) →
      E[Δ] ⊢ Fin.append p (fun j : Fin kAll => Z ⟨(perm.toMeta j).val, by
          have := (perm.toMeta j).isLt; omega⟩) ⊣ HC.tele := by
    intro Z hZty
    have hord := Ctor.forall_ordinarySubst (Nat.le_refl (ι.ctors sSort c).nfields) hpsσ fun f => by
      simpa [Inductive.IsStructure.projTypeWith] using hZty f
    have hcf : ((((E.get η).block.ctors sSort c).fieldTele (E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..)) =
        (((E.get η).block.ctors sSort c).ordinaryTele{lsFun}).castEnd (by omega) :=
      ctor_fieldTele_of_nrec_zero_u (E.get η).block ((E.get η).block.ctors sSort c) lsFun hnrec0
    have hcanon : E[Δ] ⊢
        Fin.append p (fun o : Fin kAll => Z ⟨o.val, by omega⟩) ⊣
        ((E.get η).block.params{lsFun} ++
          ((((E.get η).block.ctors sSort c).fieldTele (E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))) := by
      rw [hcf, ← tele_append_castEnd_u (by omega : ι.nparams + (ι.ctors sSort c).nfields = ι.nparams + kAll)]
      intro v
      have hcastV : ∀ {a b : Nat} (hEq : a = b) (Δ₀ : Metalean.Ctx ζ ℓ 0 a)
          (τ : Fin a → Expr ζ ℓ m) (hτ : E[Δ] ⊢ τ ⊣ Δ₀) (w : Var b),
          E[Δ] ⊢ τ ⟨w.val, hEq ▸ w.isLt⟩ : (Ctx.get w (Δ₀.castEnd hEq)).subst (fun u => τ ⟨u.val, hEq ▸ u.isLt⟩) := by
        rintro _ _ rfl _ _ hτ w; exact hτ w
      have hord' : E[Δ] ⊢ Fin.append p Z ⊣
          ((E.get η).block.params{lsFun} ++ ((E.get η).block.ctors sSort c).ordinaryTele{lsFun}) := fun w => by
        simpa [Ctx.instL_append] using hord w
      have h1 := hcastV (by omega : ι.nparams + (ι.ctors sSort c).nfields = ι.nparams + kAll)
        ((E.get η).block.params{lsFun} ++ ((E.get η).block.ctors sSort c).ordinaryTele{lsFun})
        (Fin.append p Z) hord' v
      have hfun : (fun u : Var (ι.nparams + kAll) => Fin.append p Z ⟨u.val, by omega⟩) =
          Fin.append p (fun o : Fin kAll => Z ⟨o.val, by omega⟩) := by
        funext u
        cases u using Fin.addCases with
        | left q =>
          have hu1 : (⟨(Fin.castAdd kAll q).val, by omega⟩ : Fin (ι.nparams + (ι.ctors sSort c).nfields)) =
              Fin.castAdd _ q := Fin.ext rfl
          rw [hu1, Fin.append_left, Fin.append_left]
        | right q =>
          have hu1 : (⟨(Fin.natAdd ι.nparams q).val, by omega⟩ : Fin (ι.nparams + (ι.ctors sSort c).nfields)) =
              Fin.natAdd ι.nparams ⟨q.val, by omega⟩ := Fin.ext rfl
          rw [hu1, Fin.append_right, Fin.append_right]
      have h1' : E[Δ] ⊢ (Fin.append p (fun o : Fin kAll => Z ⟨o.val, by omega⟩)) v :
          (Ctx.get v (((E.get η).block.params{lsFun} ++ ((E.get η).block.ctors sSort c).ordinaryTele{lsFun}).castEnd
            (by omega : ι.nparams + (ι.ctors sSort c).nfields = ι.nparams + kAll))).subst
            (Fin.append p (fun o : Fin kAll => Z ⟨o.val, by omega⟩)) := by
        rw [← hfun]; exact h1
      exact h1'
    let subComp : Subst ζ ℓ HC.arity m :=
      Subst.comp perm.invSubst (Fin.append p (fun o : Fin kAll => Z ⟨o.val, by omega⟩))
    have hcomp : E[Δ] ⊢ subComp ⊣ HC.tele := fun v => by
      simpa [subComp, HC, Metalean.Checker.Value.ctorHeadSpec, Subst.comp, Expr.subst_subst] using
        (hinvWf v).substitution hcanon
    have hEqSub : subComp =
        Fin.append p (fun j : Fin kAll => Z ⟨(perm.toMeta j).val, by
          have := (perm.toMeta j).isLt; omega⟩) := by
      funext v
      simp only [subComp, Subst.comp, Metalean.Checker.Value.Perm.invSubst, Expr.subst_var]
      cases v using Fin.addCases with
      | left q =>
        rw [Fin.append_left]
        dsimp only [Metalean.Checker.Value.Perm.invRen]
        have hlt : (Fin.castAdd kAll q).val < ι.nparams := q.isLt
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have hq : (⟨(Fin.castAdd kAll q).val, by omega⟩ : Var (ι.nparams + kAll)) = Fin.castAdd kAll q :=
          Fin.ext rfl
        rw [hq, Fin.append_left]
      | right j =>
        rw [Fin.append_right]
        dsimp only [Metalean.Checker.Value.Perm.invRen]
        have hlt : ¬ (Fin.natAdd ι.nparams j).val < ι.nparams := by
          change ¬ (ι.nparams + j.val) < ι.nparams; omega
        rw [dite_eq_right_of_eq_false (eq_false hlt)]
        have hj : (⟨ι.nparams + (perm.toMeta ⟨(Fin.natAdd ι.nparams j).val - ι.nparams, by omega⟩).val,
            by have := (perm.toMeta ⟨(Fin.natAdd ι.nparams j).val - ι.nparams, by omega⟩).isLt; omega⟩ :
            Var (ι.nparams + kAll)) = Fin.natAdd ι.nparams (perm.toMeta j) := by
          apply Fin.ext
          change ι.nparams + (perm.toMeta ⟨(ι.nparams + j.val) - ι.nparams, _⟩).val =
            ι.nparams + (perm.toMeta j).val
          congr 3; apply Fin.ext; exact Nat.add_sub_cancel_left ι.nparams j.val
        rw [hj, Fin.append_right]
    exact hEqSub ▸ hcomp
  let X_src : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m := fun j =>
    X ⟨(perm.toMeta ⟨j.val, by omega⟩).val, by have := (perm.toMeta ⟨j.val, by omega⟩).isLt; omega⟩
  let Y_src : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m := fun j =>
    Y ⟨(perm.toMeta ⟨j.val, by omega⟩).val, by have := (perm.toMeta ⟨j.val, by omega⟩).isLt; omega⟩
  have hSubX := hSrcSubWF X hXty
  have hSubY := hSrcSubWF Y hYty
  -- Source-order induction: `extendFields σ k X_src_{<k} ≡ extendFields σ k Y_src_{<k}` in `Γ ++ Ctx.substN ps_raw k fPre`!
  have hSrcEq : ∀ (k : Nat) (hk : k ≤ (ι.ctors sSort c).nfields),
      let hkSplit : ι.nparams + kAll = (ι.nparams + k) + (kAll - k) := by omega
      let srcF : Metalean.Ctx ζ ℓ ι.nparams ((ι.nparams + k) + (kAll - k)) :=
        ((dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit
      let fPre := (Tele.split (Nat.le_add_right ι.nparams k) (kAll - k) srcF).1
      (E[Δ] ⊢ extendFields σ k (fun i => X_src (i.castLE hk)) ≡
              extendFields σ k (fun i => Y_src (i.castLE hk)) ⊣
              (Γ ++ Ctx.substN ps_raw k fPre)) ∧
      (∀ j : Fin k, ∃ T_j, E[Δ] ⊢ X_src (j.castLE hk) ≡ Y_src (j.castLE hk) : T_j) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun j => j.elim0⟩
      set fPre0 := (Tele.split (Nat.le_add_right ι.nparams 0) (kAll - 0)
        (((dec.srcFields (.inl sSort) c){lsFun}).castEnd (by omega))).1
      have hnil : fPre0 = Tele.nil := tele_eq_nil_of_eq rfl fPre0
      rw [hnil]
      exact hσ
    | succ k ih =>
      obtain ⟨hEq_k, hPairs_k⟩ := ih (Nat.le_of_succ_le hk)
      -- Split `srcFields` at `k + 1` into `(fPre'.snoc D0) ++ tail`
      let rem := kAll - k - 1
      have hkSplit1 : ι.nparams + kAll = (ι.nparams + (k + 1)) + rem := by omega
      let srcF1 : Metalean.Ctx ζ ℓ ι.nparams ((ι.nparams + (k + 1)) + rem) :=
        ((dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit1
      let sp1 := Tele.split (Nat.le_add_right ι.nparams (k + 1)) rem srcF1
      obtain ⟨fPre', D0, hsp1Eq⟩ := tele_snoc_of_succ_u sp1.1 (Nat.le_add_right ι.nparams k)
      have hSplit1 : srcF1 = (fPre'.snoc D0) ++ sp1.2 := by
        have h1 := Tele.append_split (Nat.le_add_right ι.nparams (k + 1)) srcF1
        change sp1.1 ++ sp1.2 = srcF1 at h1
        rw [hsp1Eq] at h1
        exact h1.symm
      -- Show `fPre'` equals the `k`-prefix `fPre_k` from IH!
      have hkSplit0 : ι.nparams + kAll = (ι.nparams + k) + (kAll - k) := by omega
      let srcF0 : Metalean.Ctx ζ ℓ ι.nparams ((ι.nparams + k) + (kAll - k)) :=
        ((dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit0
      let sp0 := Tele.split (Nat.le_add_right ι.nparams k) (kAll - k) srcF0
      have hfPreEq : fPre' = sp0.1 := by
        have hEqCast : ((fPre'.snoc D0) ++ sp1.2).castEnd (by omega : (ι.nparams + (k + 1)) + rem = (ι.nparams + k) + (kAll - k)) =
            sp0.1 ++ sp0.2 := by
          have h0 := Tele.append_split (Nat.le_add_right ι.nparams k) srcF0
          change sp0.1 ++ sp0.2 = srcF0 at h0
          rw [h0, ← hSplit1]
          exact tele_castEnd_castEnd _ hkSplit1 _
        have h1 : fPre' ++ ((Tele.nil.snoc D0 ++ sp1.2).castEnd (by omega : (ι.nparams + (k + 1)) + rem = (ι.nparams + k) + (kAll - k))) =
            sp0.1 ++ sp0.2 := by
          rw [← tele_append_castEnd_u, ← Tele.append_assoc]
          exact hEqCast
        exact (tele_append_inj (Nat.le_add_right ι.nparams k) h1).1
      -- Obtain `UnitLikeProp` for `D_k := D0.subst (Subst.liftN ps_raw k)` in `Γ_k`!
      have hUL_k : UnitLikeProp E (Γ ++ Ctx.substN ps_raw k fPre') (D0.subst (Subst.liftN ps_raw k)) :=
        hSrcUL ⟨k, hk⟩ fPre' D0 hsp1Eq
      have hEq_k' : E[Δ] ⊢ extendFields σ k (fun i => X_src (i.castLE (Nat.le_of_succ_le hk))) ≡
          extendFields σ k (fun i => Y_src (i.castLE (Nat.le_of_succ_le hk))) ⊣
          (Γ ++ Ctx.substN ps_raw k fPre') := hfPreEq ▸ hEq_k
      -- Extract typing of `X_src ⟨k, hk⟩` and `Y_src ⟨k, hk⟩` at `D_k[σ, X_{<k}]` / `D_k[σ, Y_{<k}]` from `hSubX` / `hSubY`!
      have hTeleEq : HC.tele.castEnd hkSplit1 =
          (((E.get η).block.params{lsFun} ++ fPre').snoc D0) ++ sp1.2 := by
        change ((E.get η).block.params{lsFun} ++ (dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit1 = _
        rw [tele_append_castEnd_u hkSplit1,
          show ((dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit1 = srcF1 from rfl,
          hSplit1, ← Tele.append_assoc, Tele.append_snoc]
      have hGetTy : ∀ (Z : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m),
          let Z_src : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m := fun j =>
            Z ⟨(perm.toMeta ⟨j.val, by omega⟩).val, by have := (perm.toMeta ⟨j.val, by omega⟩).isLt; omega⟩
          (E[Δ] ⊢ Fin.append p (fun j : Fin kAll => Z ⟨(perm.toMeta j).val, by
              have := (perm.toMeta j).isLt; omega⟩) ⊣ HC.tele) →
          E[Δ] ⊢ Z_src ⟨k, hk⟩ :
            (D0.subst (Subst.liftN ps_raw k)).subst
              (extendFields σ k (fun i => Z_src (i.castLE (Nat.le_of_succ_le hk)))) := by
        intro Z Z_src hSubZ
        have hcastSub : ∀ {a b : Nat} (hEq : a = b) (Δ₀ : Metalean.Ctx ζ ℓ 0 a)
            (τ : Fin a → Expr ζ ℓ m) (hτ : E[Δ] ⊢ τ ⊣ Δ₀) (w : Var b),
            E[Δ] ⊢ τ ⟨w.val, hEq ▸ w.isLt⟩ : (Ctx.get w (Δ₀.castEnd hEq)).subst (fun u => τ ⟨u.val, hEq ▸ u.isLt⟩) := by
          rintro _ _ rfl _ _ hτ w; exact hτ w
        let τ : Fin (ι.nparams + kAll) → Expr ζ ℓ m :=
          Fin.append p (fun j : Fin kAll => Z ⟨(perm.toMeta j).val, by
            have := (perm.toMeta j).isLt; omega⟩)
        have h1 := hcastSub hkSplit1 HC.tele τ hSubZ ⟨ι.nparams + k, by omega⟩
        rw [hTeleEq, ctx_get_append_snoc_tail] at h1
        have hτAt : τ ⟨ι.nparams + k, by omega⟩ = Z_src ⟨k, hk⟩ := by
          have hv : (⟨ι.nparams + k, by omega⟩ : Var (ι.nparams + kAll)) =
              Fin.natAdd ι.nparams ⟨k, by omega⟩ := Fin.ext rfl
          dsimp only [τ, Z_src]
          rw [hv, Fin.append_right]
        have hτSubst : (D0.wk.wkN rem).subst (fun u : Var ((ι.nparams + (k + 1)) + rem) => τ ⟨u.val, by omega⟩) =
            (D0.subst (Subst.liftN ps_raw k)).subst
              (extendFields σ k (fun i => Z_src (i.castLE (Nat.le_of_succ_le hk)))) := by
          rw [Expr.subst_subst, liftN_comp_extendFields]
          exact subst_wk_wkN_eq D0 (fun u => τ ⟨u.val, by omega⟩) p
            (fun i => Z_src (i.castLE (Nat.le_of_succ_le hk)))
            (fun pi => by
              have hv : (⟨pi.val, by omega⟩ : Var (ι.nparams + kAll)) = Fin.castAdd kAll pi := Fin.ext rfl
              rw [hv]; exact Fin.append_left p _ pi)
            (fun j => by
              have hv : (⟨ι.nparams + j.val, by omega⟩ : Var (ι.nparams + kAll)) =
                  Fin.natAdd ι.nparams ⟨j.val, by omega⟩ := Fin.ext rfl
              dsimp only [τ, Z_src]
              rw [hv, Fin.append_right]
              rfl)
        rw [hτAt, hτSubst] at h1
        exact h1
      have hXk := hGetTy X hSubX
      have hYk := hGetTy Y hSubY
      have hΓ_k : E[Γ ++ Ctx.substN ps_raw k fPre'] ⊢ ok := by
        have hsrcWF : TeleWF E (fun _ => True) ((E.get η).block.params{lsFun})
            ((dec.srcFields (.inl sSort) c){lsFun}) := by
          have h1 : TeleWF E (fun _ => True) (Ctx.nil ++ (E.get η).block.params{lsFun})
              ((dec.srcFields (.inl sSort) c){lsFun}) := (hHC_wf.1.teleWF.of_append).2
          simpa using h1
        have hspWF : TeleWF E (fun _ => True) ((E.get η).block.params{lsFun})
            ((fPre'.snoc D0) ++ sp1.2) := hSplit1 ▸ hsrcWF.castEnd hkSplit1
        exact (TeleWF.substitution (Inductive.paramSubstEq hps_raw).left hspWF.of_append.1.init).appendCtxWF hΓ
      obtain ⟨u_k, hDkSort⟩ := hUL_k.1
      have hDkTEq : E[Δ] ⊢
          (D0.subst (Subst.liftN ps_raw k)).subst (extendFields σ k (fun i => X_src (i.castLE (Nat.le_of_succ_le hk)))) ≡
          (D0.subst (Subst.liftN ps_raw k)).subst (extendFields σ k (fun i => Y_src (i.castLE (Nat.le_of_succ_le hk)))) typ :=
        TypeEq.substitution_congr hΓ_k hEq_k' (TypeEq.ofDefEq hDkSort)
      have hYk' := hDkTEq.symm.conv hYk
      have hXYk : E[Δ] ⊢ X_src ⟨k, hk⟩ ≡ Y_src ⟨k, hk⟩ :
          (D0.subst (Subst.liftN ps_raw k)).subst (extendFields σ k (fun i => X_src (i.castLE (Nat.le_of_succ_le hk)))) :=
        hUL_k.2 hΔ hEq_k'.left hXk hYk'
      refine ⟨?_, fun j => ?_⟩
      · have hsnoc : Γ ++ Ctx.substN ps_raw (k + 1) sp1.1 =
            (Γ ++ Ctx.substN ps_raw k fPre').snoc (D0.subst (Subst.liftN ps_raw k)) := by
          rw [hsp1Eq]; rfl
        have hsnoc' : Γ ++ Ctx.substN ps_raw (k + 1)
            (Tele.split (Nat.le_add_right ι.nparams (k + 1)) (kAll - (k + 1))
              (((dec.srcFields (.inl sSort) c){lsFun}).castEnd (by omega))).1 =
            (Γ ++ Ctx.substN ps_raw k fPre').snoc (D0.subst (Subst.liftN ps_raw k)) := by
          exact hsnoc
        rw [hsnoc']
        exact SubstEq.extend hXYk hEq_k'
      · cases j using Fin.lastCases with
        | cast j => exact hPairs_k j
        | last => exact ⟨_, hXYk⟩
  -- Unpack `X f ≡ Y f` at every canonical field `f : Fin nfields` via `perm.toLean` + `Defeq.retype`!
  have hAllSrc := (hSrcEq (ι.ctors sSort c).nfields (Nat.le_refl _)).2
  have hCanonEq : ∀ f : Fin (ι.ctors sSort c).nfields,
      E[Δ] ⊢ X f ≡ Y f :
        Inductive.IsStructure.projTypeWith (E.get η).block lsFun p f
          (fun prior => X (prior.castLE f.isLt.le)) := fun f => by
    let jLean : Fin kAll := perm.toLean (f.castAdd (ι.ctors sSort c).nrecFields)
    have hj_lt : jLean.val < (ι.ctors sSort c).nfields := by have := jLean.isLt; omega
    obtain ⟨T_j, hXYj⟩ := hAllSrc ⟨jLean.val, hj_lt⟩
    have hrm : perm.toMeta ⟨jLean.val, by omega⟩ = f.castAdd (ι.ctors sSort c).nrecFields := by
      have h1 : (⟨jLean.val, by omega⟩ : Fin kAll) = jLean := Fin.ext rfl
      rw [h1]; exact perm.right_inv _
    have hXeq : X_src ⟨jLean.val, hj_lt⟩ = X f := by
      simp only [X_src]
      congr 1; apply Fin.ext
      have hval := congrArg Fin.val hrm
      simpa using hval
    have hYeq : Y_src ⟨jLean.val, hj_lt⟩ = Y f := by
      simp only [Y_src]
      congr 1; apply Fin.ext
      have hval := congrArg Fin.val hrm
      simpa using hval
    have hXYj' : E[Δ] ⊢ X f ≡ Y f : T_j := by
      simpa [hXeq, hYeq] using hXYj
    exact Defeq.retype hE hΔ hXYj' (hXty f)
  -- Close with `Defeq.ctorDF` + `Defeq.etaStruct` (exact mirror of `UnitLikeProp.structure`)!
  have hRebuildXTy : E[Δ] ⊢ hst.rebuildTerm η lsFun p x : .ind η sSort lsFun p hst.indices :=
    hst.rebuildTerm_hasType hB hst.indices hΔ hpsσ hx
  have hRebuildYTy : E[Δ] ⊢ hst.rebuildTerm η lsFun p y : .ind η sSort lsFun p hst.indices :=
    hst.rebuildTerm_hasType hB hst.indices hΔ hpsσ hy
  have hetaX : E[Δ] ⊢ x ≡ hst.rebuildTerm η lsFun p x : .ind η sSort lsFun p hst.indices :=
    (Defeq.etaStruct hst hpsσ hx hRebuildXTy).symm
  have hetaY : E[Δ] ⊢ hst.rebuildTerm η lsFun p y ≡ y : .ind η sSort lsFun p hst.indices :=
    Defeq.etaStruct hst hpsσ hy hRebuildYTy
  have hIdxEq : ∀ Z : Fin (ι.ctors sSort c).nfields → Expr ζ ℓ m,
      ((E.get η).block.ctors sSort c).targetIndex lsFun p Z = hst.indices :=
    fun _ => funext fun i => hst.no_indices.elim i
  have hCtorEq : E[Δ] ⊢ hst.rebuildTerm η lsFun p x ≡ hst.rebuildTerm η lsFun p y :
      .ind η sSort lsFun p hst.indices := by
    have h1 := Defeq.ctorDF
      (recFds₁ := hst.recursive) (recFds₂ := hst.recursive)
      (recFieldLevels := (hst.no_recursive sSort c).elim)
      hpsσ hCanonEq (hst.no_recursive sSort c).elim
      (fun f => hB.ordinaryFieldExpr_congr sSort c f hpsσ (fun g _ => hCanonEq g))
      (hst.no_recursive sSort c).elim
      (by rw [hIdxEq, hIdxEq]; exact Defeq.indDF (is₁ := hst.indices) (is₂ := hst.indices) hpsσ (fun i => hst.no_indices.elim i))
    rwa [hIdxEq] at h1
  exact hetaX.trans (hCtorEq.trans hetaY)

theorem sound_unitLikeStruct {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {T cty T0 : CVal} {induct ctor : Std.U32} {ls : List Lvl} {cls : nbe.Class}
    {sp : List CVal} {params : Nat}
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T (.neutral (.const induct ls cls) sp)))
    (hst : UnitLikeStructure W induct params ctor)
    (hlen : sp.length = params)
    (ihCT : SoundnessMotiveP BInv W g Δ (.constType ctor ls cty))
    (ihIM : SoundnessMotiveP BInv W g Δ (.instMany cty sp T0))
    (ihUF : SoundnessMotiveP BInv W g Δ (.unitFields T0)) :
    SoundnessMotiveP BInv W g Δ (.unitLike T) := by
  obtain ⟨hnonrec, d, np, ni, ctors, rec, nst, all, res, idx, isImp, isK, hasProj, hasLarge, hdecl, hkind, hnp, hctors⟩ := hst
  have hmemCtor : ctor ∈ ctors.val := by rw [hctors]; exact List.mem_cons_self
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T (.neutral (.const induct ls cls) sp)) x →
      Form.inputNames W Δ (.unitLike T) x := fun _ hx => hx
  have hfoot_ct : ∀ x, Form.inputNames W Δ (.constType ctor ls cty) x →
      CFootprint W g (Form.inputNames W Δ (.unitLike T)) x := by
    intro x hx; rcases hx with hx | rfl
    · exact .ofKey (.inl hx)
    · exact .step (cFootprint_mono hfoot_w (ihWhnf.1 induct (.neuHead .const)))
        (.indCtor hdecl hkind hmemCtor)
  have hfoot_im : ∀ x, Form.inputNames W Δ (.instMany cty sp T0) x →
      CFootprint W g (Form.inputNames W Δ (.unitLike T)) x := by
    intro x hx; rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_ct (ihCT.1 x hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x (.neuSpine hv hvn))
  have hfoot_uf : ∀ x, Form.inputNames W Δ (.unitFields T0) x →
      CFootprint W g (Form.inputNames W Δ (.unitLike T)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_im (ihIM.1 x hx)
  intro L hL dep n Γ ρ T' hΓ hρ hloc hTB hTRep hTTyp
  have hLw := hL.of_sub hfoot_w
  have hLct := hL.mono hfoot_ct
  have hLim := hL.mono hfoot_im
  have hLuf := hL.mono hfoot_uf
  obtain ⟨uT, hTSort⟩ := hTTyp
  obtain ⟨hneuB, neu', hneuRep, hTneu⟩ :=
    ihWhnf.2 L hLw dep Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
  have hTneu' := hTneu (.sort uT) hTSort
  cases hneuRep with
  | @neutral _ _ hind' sp' hIndHead hlenSp hspRep =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI hlsI hdenI =>
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound induct d occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, hdec, hnpEq, hniEq, _, ⟨hctLen, hctRes⟩, _, hExch0, hLevelLe, _, hHasEta, _⟩ :=
        hindInfo np ni ctors rec nst all res idx isImp isK hasProj true hasLarge hkind
      obtain ⟨_, hisImp, hctors1, hni0, hnnested0, hnoRec⟩ := hHasEta rfl
      have hi : IsEmpty (Fin (ι.nindices sSort)) := ⟨fun x => by have := x.isLt; omega⟩
      let c : Fin (ι.nctors sSort) := ⟨0, by omega⟩
      have hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c := fun c' => Fin.ext (by omega)
      have hnrec0 : (ι.ctors sSort c).nrecFields = 0 := hnoRec sSort c
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, hlsFun, rfl⟩ := hdenI
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      have hHIarity : HI.arity = ι.nparams := by
        change ι.nparams + ι.nindices sSort = ι.nparams; omega
      have hsp'Len : sp'.length = ι.nparams := by omega
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length n := fun q => sp'[q.val]'(by omega)
      have hHIapps : applyArgs HI.term.wkClosed sp' =
          HI.term.wkClosed.apps (fun i : Fin HI.arity => ps_raw ⟨i.val, by omega⟩) :=
        applyArgs_eq_apps HI.term.wkClosed sp' (by omega)
      have hneuBeta : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sp' ≡
          .ind η sSort lsFun ps_raw hi.elim : .sort uT := by
        have htyHI : L.E[Γ] ⊢ HI.term.wkClosed.apps (fun i : Fin HI.arity => ps_raw ⟨i.val, by omega⟩) : .sort uT := by
          have h1 := hTneu'.right
          rwa [hHIapps] at h1
        have h1 := HI.term_saturate_defeq L.hE hΓ htyHI
        have hbody : HI.body.subst (fun i : Fin HI.arity => ps_raw ⟨i.val, by omega⟩) =
            .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HI, Metalean.Checker.Value.indHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1; funext i; exact hi.elim i
        rw [hbody] at h1
        rwa [← hHIapps] at h1
      have hTeqInd : L.E[Γ] ⊢ T' ≡ .ind η sSort lsFun ps_raw hi.elim : .sort uT :=
        hTneu'.trans hneuBeta
      obtain ⟨ps_raw0, _, hps_raw0, _, _⟩ := Defeq.ind_inv hneuBeta.right
      have hps_raw : ∀ q, L.E[Γ] ⊢ ps_raw q : (L.E.get η).block.paramType lsFun ps_raw q := fun q =>
        ((L.hE.inductiveWF η).paramType_congr q hps_raw0).conv (hps_raw0 q).right
      -- Branch on `(L.E.get η).block.level = .zero`:
      -- If `Prop`, `UnitLikeProp.of_prop` closes immediately; otherwise `IsStructure` holds!
      by_cases hblv0 : (L.E.get η).block.level = .zero
      · have hIndProp : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
          have h1 := Defeq.indDF (is₁ := hi.elim) (is₂ := hi.elim) hps_raw (fun idx => hi.elim idx)
          have hz : (Level.zero : Level ι.nlevels){lsFun} = Level.zero := by
            ext ν; rw [Level.eval_inst]; rfl
          rw [hblv0, hz] at h1
          exact h1
        exact (UnitLikeProp.of_prop hIndProp).of_defeq hTeqInd.symm
      · have hIsStruct : (L.E.get η).block.IsStructure sSort c := {
          ctor_unique := hc_uniq
          no_nested := hnnested0
          no_indices := hi
          no_recursive := fun s' c' => ⟨fun x => by have := hnoRec s' c'; have := x.isLt; omega⟩
          projectable := fun f ν => by
            have hle : (((L.E.get η).block.ctors sSort c).ordinary f).level.eval ν ≤
                (L.E.get η).block.level.eval ν := (hLevelLe hisImp).1 sSort c f ν
            simp only [Level.eval_imax, Nat.imax]
            split
            · omega
            · exact Nat.le_max_left _ _
        }
        have hidxEq : (hIsStruct.indices : Fin (ι.nindices sSort) → Expr L.ζ L.ps.length n) = hi.elim := by
          funext i; exact hi.elim i
        -- Resolve `ctor`, build `HC`, and feed every source field `k` through `ihUF`!
        obtain ⟨occC, hresC, hcoC⟩ := hctRes 0 (by rw [hctors]; exact Nat.zero_lt_one)
        have hctor0 : ctors.val[0]'(by rw [hctors]; exact Nat.zero_lt_one) = ctor := by simp [hctors]
        rw [hctor0] at hresC
        have hcoC' : L.B.coord occC = some (.ctor η sSort c) := by simpa [c] using hcoC
        have hEx := hExch0 c
        set perm := dec.ctorPerm (.inl sSort) c
        set HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm
          (dec.srcFields (.inl sSort) c){lsFun}
        have hdenC : denoteCoord L.E L.B (.ctor η sSort c) lvList = some HC.term := by
          simp [denoteCoord, hdec, hlsFun, HC, perm]
        have hHC_wf : L.E[HC.tele] ⊢ ok ∧ L.E[HC.tele] ⊢ HC.body : HC.ret :=
          Layered.Nbe.ctorHeadSpec_wf_of_exchange L.hE hEx lsFun
        have hsrcTeleWF : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun})
            ((dec.srcFields (.inl sSort) c){lsFun}) := by
          have h1 : TeleWF L.E (fun _ => True) (Ctx.nil ++ (L.E.get η).block.params{lsFun})
              ((dec.srcFields (.inl sSort) c){lsFun}) :=
            (hHC_wf.1.teleWF.of_append).2
          simpa using h1
        have hpsSubstWF : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun} :=
          (Inductive.paramSubstEq hps_raw).left
        have hUL_ind : UnitLikeProp L.E Γ (.ind η sSort lsFun ps_raw hIsStruct.indices) :=
          unitLikeProp_of_srcFields L.hE hΓ hIsStruct hnrec0 hEx hps_raw hHC_wf (by
            intro k kAll rem hkSplit srcF spT fPre D0 hspEq
            have hFieldsSplit : srcF = (fPre.snoc D0) ++ spT.2 := by
              have h1 := Tele.append_split (Nat.le_add_right ι.nparams (k.val + 1)) srcF
              change spT.1 ++ spT.2 = srcF at h1
              rw [hspEq] at h1
              exact h1.symm
            have hSplitWF : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun})
                ((fPre.snoc D0) ++ spT.2) :=
              hFieldsSplit ▸ hsrcTeleWF.castEnd hkSplit
            have ⟨hPreSnocWF, hTailWF⟩ := hSplitWF.of_append
            have hPreWF : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun}) fPre :=
              hPreSnocWF.init
            let srcPre : Metalean.Ctx L.ζ L.ps.length n (n + k.val) := Ctx.substN ps_raw k.val fPre
            have hsrcPreWF : TeleWF L.E (fun _ => True) Γ srcPre := hPreWF.substitution hpsSubstWF
            let Γ_k : Metalean.Ctx L.ζ L.ps.length 0 (n + k.val) := Γ ++ srcPre
            have hΓ_k : L.E[Γ_k] ⊢ ok := hsrcPreWF.appendCtxWF hΓ
            let D_k : Expr L.ζ L.ps.length (n + k.val) := D0.subst (Subst.liftN ps_raw k.val)
            let ρ_k : VarMap L.ζ L.ps.length (n + k.val) :=
              { rigid := fun lvl => (ρ.rigid lvl).map (fun v => ⟨v.val, by omega⟩)
                loc := fun idx => (ρ.loc idx).map (fun e => e.wkN k.val) }
            have hρ_k : RigidDomBelow ρ_k.rigid dep := fun lvl hne => by
              apply hρ lvl
              intro hnone; apply hne; simp [ρ_k, hnone]
            have hWkN_both : ∀ {k0 : Nat} (Θ : Metalean.Ctx L.ζ L.ps.length n (n + k0)),
                let ρk : VarMap L.ζ L.ps.length (n + k0) :=
                  { rigid := fun lvl => (ρ.rigid lvl).map (fun x => ⟨x.val, by omega⟩)
                    loc := fun idx => (ρ.loc idx).map (fun e => e.wkN k0) }
                LocalsPartialOK W L (Γ ++ Θ) ρk Δ.locals ∧
                ∀ {v : CVal} {e : Expr L.ζ L.ps.length n},
                  RepC W L Γ ρ v e → RepC W L (Γ ++ Θ) ρk v (e.wkN k0) := by
              intro k0 Θ
              induction Θ using Tele.addInduction with
              | nil =>
                have hρeq : ({ rigid := fun lvl => (ρ.rigid lvl).map (fun x : Var n => (⟨x.val, by omega⟩ : Var (n + 0)))
                               loc := fun idx => (ρ.loc idx).map (fun e => e.wkN 0) } : VarMap L.ζ L.ps.length (n + 0)) = ρ := by
                  cases ρ with
                  | mk r l =>
                    congr 1
                    · funext lvl; dsimp only; cases r lvl <;> rfl
                    · funext idx; dsimp only; cases l idx <;> simp [Expr.wkN]
                refine ⟨hρeq.symm ▸ hloc, fun {v e} hr => ?_⟩
                have hwk0 : e.wkN 0 = e := by simp [Expr.wkN]
                rw [hρeq, hwk0]; exact hr
              | snoc k1 Θ1 t1 ihΘ =>
                obtain ⟨hloc1, hrep1⟩ := ihΘ
                let ρ1 : VarMap L.ζ L.ps.length (n + k1) :=
                  { rigid := fun lvl => (ρ.rigid lvl).map (fun x => ⟨x.val, by omega⟩)
                    loc := fun idx => (ρ.loc idx).map (fun e => e.wkN k1) }
                have hρeq : ρ1.wk =
                    ({ rigid := fun lvl => (ρ.rigid lvl).map (fun x : Var n => (⟨x.val, by omega⟩ : Var (n + (k1 + 1))))
                       loc := fun idx => (ρ.loc idx).map (fun e => e.wkN (k1 + 1)) } : VarMap L.ζ L.ps.length (n + (k1 + 1))) := by
                  simp only [VarMap.wk, ρ1]; congr 1
                  · funext lvl; cases ρ.rigid lvl <;> rfl
                  · funext idx; cases ρ.loc idx <;> rfl
                have hloc1' : LocalsPartialOK W L ((Γ ++ Θ1).snoc t1) ρ1.wk Δ.locals := hloc1.wk (D := t1)
                rw [hρeq] at hloc1'
                refine ⟨by simpa [Tele.append_snoc] using hloc1', fun {v e} hr => ?_⟩
                have h1 := repC_wk L (Γ ++ Θ1) t1 ρ1 v _ (hrep1 hr)
                have hwk1 : (e.wkN k1).wk = e.wkN (k1 + 1) := rfl
                rw [hρeq, hwk1] at h1
                simpa [Tele.append_snoc] using h1
            have hloc_k : LocalsPartialOK W L Γ_k ρ_k Δ.locals := (hWkN_both srcPre).1
            have hRepWkN : ∀ {v : CVal} {e : Expr L.ζ L.ps.length n},
                RepC W L Γ ρ v e → RepC W L Γ_k ρ_k v (e.wkN k.val) := (hWkN_both srcPre).2
            let pargs_k : List (Expr L.ζ L.ps.length (n + k.val)) := sp'.map (fun e => e.wkN k.val)
            let fargs_k : List (Expr L.ζ L.ps.length (n + k.val)) :=
              List.ofFn (fun q : Fin k.val => .var ⟨n + q.val, by omega⟩)
            have hpargsRep_k : List.Forall₂ (RepC W L Γ_k ρ_k) sp pargs_k := by
              rw [List.forall₂_iff_get]
              refine ⟨by simp [pargs_k, hlenSp], fun q hq1 _ => ?_⟩
              simp only [pargs_k, List.get_eq_getElem, List.getElem_map]
              exact hRepWkN (hspRep q hq1)
            have htel : HC.tele.castEnd hkSplit =
                ((L.E.get η).block.params{lsFun} ++ fPre).snoc D0 ++ spT.2 := by
              change ((L.E.get η).block.params{lsFun} ++ (dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit = _
              rw [tele_append_castEnd_u hkSplit,
                show ((dec.srcFields (.inl sSort) c){lsFun}).castEnd hkSplit = srcF from rfl,
                hFieldsSplit, ← Tele.append_assoc, Tele.append_snoc]
            have hHC_apply : ∃ B_k : Expr L.ζ L.ps.length (n + k.val + 1),
                L.E[Γ_k] ⊢ applyArgs (applyArgs HC.term.wkClosed pargs_k) fargs_k :
                  .forallE D_k B_k := by
              have hHC_ty : L.E[Γ_k] ⊢ HC.term.wkClosed : HC.type.wkClosed :=
                HC.term_hasType hHC_wf.1 hHC_wf.2
              let retCast : Expr L.ζ L.ps.length ((ι.nparams + k.val + 1) + rem) := hkSplit ▸ HC.ret
              have hPiEq : HC.type =
                  Ctx.pi (.forallE D0 (Ctx.pi retCast spT.2)) ((L.E.get η).block.params{lsFun} ++ fPre) := by
                have hcastPi : ∀ {m₁ m₂ : Nat} (hEq : m₁ = m₂)
                    (Θ : Metalean.Ctx L.ζ L.ps.length 0 m₁) (r : Expr L.ζ L.ps.length m₁),
                    Ctx.pi r Θ = Ctx.pi (hEq ▸ r) (Θ.castEnd hEq) := by
                  rintro _ _ rfl _ _; rfl
                calc HC.type
                    = Ctx.pi HC.ret HC.tele := rfl
                  _ = Ctx.pi retCast (HC.tele.castEnd hkSplit) := hcastPi hkSplit HC.tele HC.ret
                  _ = Ctx.pi retCast (((L.E.get η).block.params{lsFun} ++ fPre).snoc D0 ++ spT.2) := by
                      rw [htel]
                  _ = Ctx.pi (Ctx.pi retCast spT.2) (((L.E.get η).block.params{lsFun} ++ fPre).snoc D0) := by
                      simp [Ctx.pi, Tele.foldr_append]
                  _ = Ctx.pi (.forallE D0 (Ctx.pi retCast spT.2)) ((L.E.get η).block.params{lsFun} ++ fPre) := rfl
              have hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok := by
                simpa using hHC_wf.1.teleWF.of_append.1.appendCtxWF .nil
              have hPreOk : L.E[(L.E.get η).block.params{lsFun} ++ fPre] ⊢ ok := hPreWF.appendCtxWF hΓpOk
              have hRetCastTy : L.E[((L.E.get η).block.params{lsFun} ++ fPre).snoc D0 ++ spT.2] ⊢ retCast typ := by
                have ⟨uR, hreg⟩ := hHC_wf.2.regular
                have hcast : L.E[HC.tele.castEnd hkSplit] ⊢ retCast : .sort uR :=
                  defeq_castEnd_sort_u hkSplit hreg
                exact ⟨uR, htel ▸ hcast⟩
              have hPiRetTy : L.E[(L.E.get η).block.params{lsFun} ++ fPre] ⊢
                  .forallE D0 (Ctx.pi retCast spT.2) typ := by
                have hsnocOk : L.E[((L.E.get η).block.params{lsFun} ++ fPre).snoc D0] ⊢ ok :=
                  hPreSnocWF.appendCtxWF hΓpOk
                have ⟨uD0, hD0Ty⟩ : L.E[(L.E.get η).block.params{lsFun} ++ fPre] ⊢ D0 typ := by
                  cases hsnocOk with | snoc _ h => exact h
                have hTailPi : ∀ {a b : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 a)
                    (Θ : Metalean.Ctx L.ζ L.ps.length a b) (r : Expr L.ζ L.ps.length b),
                    TeleWF L.E (fun _ => True) Δ₀ Θ → (L.E[Δ₀ ++ Θ] ⊢ r typ) → L.E[Δ₀] ⊢ Ctx.pi r Θ typ := by
                  intro a b Δ₀ Θ
                  induction Θ with
                  | nil => intro r _ hr; exact hr
                  | snoc Θ' t' ihΘ =>
                    intro r hwf hr
                    have ⟨u1, _, ht'⟩ := hwf.last
                    have ⟨u2, hr'⟩ := hr
                    exact ihΘ (.forallE t' r) hwf.init ⟨_, Defeq.forallEDF ht' hr' hr'⟩
                have ⟨uB0, hB0Ty⟩ := hTailPi ((L.E.get η).block.params{lsFun} ++ fPre |>.snoc D0) spT.2 retCast
                  (by simpa [Tele.append_snoc] using hTailWF) hRetCastTy
                exact ⟨_, Defeq.forallEDF hD0Ty hB0Ty hB0Ty⟩
              have hxs_wf : L.E[Γ_k] ⊢ Subst.liftN ps_raw k.val ⊣ (L.E.get η).block.params{lsFun} ++ fPre :=
                SubstWF.liftN hPreWF hpsSubstWF
              have hAppTy := pi_wkClosed_apps_hasType_u ((L.E.get η).block.params{lsFun} ++ fPre)
                (.forallE D0 (Ctx.pi retCast spT.2)) (Subst.liftN ps_raw k.val) hPreOk hPiRetTy
                (by rw [← hPiEq]; exact hHC_ty) hxs_wf
              have hpargs_len : pargs_k.length = ι.nparams := by simp [pargs_k, hsp'Len]
              have hfargs_len : fargs_k.length = k.val := by simp [fargs_k]
              have happEq : applyArgs (applyArgs HC.term.wkClosed pargs_k) fargs_k =
                  HC.term.wkClosed.apps (Subst.liftN ps_raw k.val) := by
                rw [applyArgs_append_eq_apps HC.term.wkClosed pargs_k fargs_k hpargs_len hfargs_len]
                congr 1; funext v
                cases v using Fin.addCases with
                | left q => simp [Fin.append_left, pargs_k, ps_raw]
                | right q => simp [Fin.append_right, fargs_k]; rfl
              rw [← happEq] at hAppTy
              exact ⟨_, hAppTy⟩
            obtain ⟨B_k, hApp_k⟩ := hHC_apply
            obtain ⟨hctyB, cty', hcty'Rep, hcTy⟩ :=
              ihCT.2 L hLct Γ_k ρ_k occC (.ctor η sSort c) lvList HC.term hΓ_k hloc_k hresC hcoC' hlsI hdenC
            obtain ⟨⟨_, hcp⟩, _⟩ := applyArgs_typed_parts hApp_k
            obtain ⟨hT0B, T0', hT0'Rep, hcpTy⟩ :=
              ihIM.2 L hLim dep Γ_k ρ_k HC.term.wkClosed cty' pargs_k hΓ_k hρ_k hloc_k
                (hctyB.mono (Nat.zero_le dep))
                (by cases hneuB with | neutral _ h => exact h)
                hcty'Rep hpargsRep_k hcTy ⟨_, hcp⟩
            exact ihUF L hLuf dep Γ_k ρ_k (applyArgs HC.term.wkClosed pargs_k) T0' fargs_k D_k B_k
              hΓ_k hρ_k hloc_k hT0B hT0'Rep hcpTy hApp_k)
        rw [hidxEq] at hUL_ind
        exact hUL_ind.of_defeq hTeqInd.symm

/-! ### 4. `convUnitLike` (`Derives.convUnitLike` → `MotiveConv`) -/

theorem sound_convUnitLike {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {x y tx ty : CVal} {dir : Bool}
    (ihVx : SoundnessMotiveP BInv W g Δ (.vtype .io x tx))
    (ihUL : SoundnessMotiveP BInv W g Δ (.unitLike tx))
    (ihVy : SoundnessMotiveP BInv W g Δ (.vtype .io y ty))
    (ihConvF : dir = true → SoundnessMotiveP BInv W g Δ (.conv tx ty))
    (ihConvR : dir = false → SoundnessMotiveP BInv W g Δ (.conv ty tx)) :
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
  have hfoot_ul : ∀ c, Form.inputNames W Δ (.unitLike tx) c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := by
    intro c hc; rcases hc with hc | hc
    · exact .ofKey (.inl hc)
    · exact cFootprint_mono hfoot_vx (ihVx.1 c hc)
  have hfoot_convF : ∀ c, Form.inputNames W Δ (.conv tx ty) c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := by
    intro c hc; rcases hc with hc | hc | hc
    · exact .ofKey (.inl hc)
    · exact cFootprint_mono hfoot_vx (ihVx.1 c hc)
    · exact cFootprint_mono hfoot_vy (ihVy.1 c hc)
  have hfoot_convR : ∀ c, Form.inputNames W Δ (.conv ty tx) c →
      CFootprint W g (Form.inputNames W Δ (.conv x y)) c := by
    intro c hc; rcases hc with hc | hc | hc
    · exact .ofKey (.inl hc)
    · exact cFootprint_mono hfoot_vy (ihVy.1 c hc)
    · exact cFootprint_mono hfoot_vx (ihVx.1 c hc)
  intro L hL dep _ Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc hxB hyB hRep₁ hRep₂ h₁ h₂
  have hLvx := hL.of_sub hfoot_vx
  have hLvy := hL.of_sub hfoot_vy
  have hLul := hL.mono hfoot_ul
  obtain ⟨htxB, T₁', hTxRep, he₁T₁'⟩ :=
    ihVx.2 L hLvx dep Γ ρ e₁ hΓ hρ hloc hxB hRep₁ ⟨T₁, h₁⟩
  obtain ⟨htyB, T₂', hTyRep, he₂T₂'⟩ :=
    ihVy.2 L hLvy dep Γ ρ e₂ hΓ hρ hloc hyB hRep₂ ⟨T₂, h₂⟩
  have ⟨u₁, hT₁'Sort⟩ := he₁T₁'.regular
  have ⟨u₂, hT₂'Sort⟩ := he₂T₂'.regular
  have hUL : UnitLikeProp L.E Γ T₁' :=
    ihUL L hLul dep Γ ρ T₁' hΓ hρ hloc htxB hTxRep ⟨u₁, hT₁'Sort⟩
  have hT₁'T₂' : L.E[Γ] ⊢ T₁' ≡ T₂' typ := by
    cases hdir : dir with
    | true =>
      have hLconv := hL.mono hfoot_convF
      exact TypeEq.ofDefEq (ihConvF hdir L hLconv dep Γ ρ T₁' T₂' (.sort u₁) (.sort u₂)
        hΓ hρ hloc htxB htyB hTxRep hTyRep hT₁'Sort hT₂'Sort)
    | false =>
      have hLconv := hL.mono hfoot_convR
      exact (TypeEq.ofDefEq (ihConvR hdir L hLconv dep Γ ρ T₂' T₁' (.sort u₂) (.sort u₁)
        hΓ hρ hloc htyB htxB hTyRep hTxRep hT₂'Sort hT₁'Sort)).symm
  have he₂T₁' : L.E[Γ] ⊢ e₂ : T₁' := hT₁'T₂'.symm.conv he₂T₂'
  have he₁e₂T₁' : L.E[Γ] ⊢ e₁ ≡ e₂ : T₁' := hUL.eq_at_id hΓ he₁T₁' he₂T₁'
  exact Defeq.retype L.hE hΓ he₁e₂T₁' h₁

end Layered.Nbe.Sound
