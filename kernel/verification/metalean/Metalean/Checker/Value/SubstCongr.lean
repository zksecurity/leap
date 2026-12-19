/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Conversion
import Metalean.Typing.Inversion
import Metalean.Typing.Env
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Syntax.Structure.Projection

@[expose] public section

namespace Metalean.Checker.Value

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p k : Nat}

/-! ### Weakening helpers for `wkLE` and context extensions -/

/-- Monotone weakening of an expression from scope `n` to any larger scope `p` (`n ≤ p`). -/
def Expr.wkLE (h : n ≤ p) (e : Expr ζ ℓ n) : Expr ζ ℓ p :=
  e.rename fun v => v.castLE h

@[simp] theorem Expr.wkLE_refl (e : Expr ζ ℓ n) :
    Expr.wkLE (Nat.le_refl n) e = e := by
  change e.rename Ren.id = e
  exact Expr.rename_id e

@[simp] theorem Expr.wkLE_wk (h : n + 1 ≤ p) (e : Expr ζ ℓ n) :
    Expr.wkLE h e.wk = Expr.wkLE (Nat.le_of_succ_le h) e := by
  simp only [Expr.wkLE, Expr.wk, Expr.wkFrom, Expr.rename_rename]
  congr 1
  funext v
  ext
  simp [Ren.comp, Ren.wkFrom, v.isLt]

@[simp] theorem Expr.wk_wkLE (h : n ≤ p) (e : Expr ζ ℓ n) :
    (Expr.wkLE h e).wk = Expr.wkLE (Nat.le_succ_of_le h) e := by
  simp only [Expr.wkLE, Expr.wk, Expr.wkFrom, Expr.rename_rename]
  congr 1
  funext v
  ext
  simp [Ren.comp, Ren.wkFrom, show v.val < p by omega]

@[simp] theorem Expr.wkLE_wkLE (h₁ : n ≤ m) (h₂ : m ≤ p) (e : Expr ζ ℓ n) :
    Expr.wkLE h₂ (Expr.wkLE h₁ e) = Expr.wkLE (h₁.trans h₂) e := by
  simp only [Expr.wkLE, Expr.rename_rename]
  rfl

@[simp] theorem Expr.wkLE_var (h : n ≤ p) (v : Var n) :
    Expr.wkLE h (.var v : Expr ζ ℓ n) = .var (v.castLE h) := rfl

@[simp] theorem Expr.wkLE_sort (h : n ≤ p) (u : Level ℓ) :
    Expr.wkLE h (.sort u : Expr ζ ℓ n) = .sort u := rfl

@[simp] theorem Expr.wkLE_const {kind : ConstKind} {nl : Nat}
    (h : n ≤ p) (η : Head ζ (.const kind nl)) (ls : Fin nl → Level ℓ) :
    Expr.wkLE h (.const η ls : Expr ζ ℓ n) = .const η ls := rfl

@[simp] theorem Expr.wkLE_app (h : n ≤ p) (f a : Expr ζ ℓ n) :
    Expr.wkLE h (.app f a) = .app (Expr.wkLE h f) (Expr.wkLE h a) := rfl

@[simp] theorem Expr.wkLE_lam (h : n ≤ p) (d : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    Expr.wkLE h (.lam d b) = .lam (Expr.wkLE h d) (b.rename (Ren.lift fun v => v.castLE h)) := rfl

@[simp] theorem Expr.wkLE_forallE (h : n ≤ p) (d : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    Expr.wkLE h (.forallE d b) =
      .forallE (Expr.wkLE h d) (b.rename (Ren.lift fun v => v.castLE h)) := rfl

theorem Expr.wkLE_subst (h : n ≤ p) (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) :
    Expr.wkLE h (e.subst σ) = e.subst (fun v => Expr.wkLE h (σ v)) := by
  simp [Expr.wkLE]
  rfl

theorem Expr.wkLE_lift_subst (h : n ≤ p) (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ (m + 1)) :
    (e.subst σ.lift).rename (Ren.lift fun v => v.castLE h) =
      e.subst (Subst.lift fun v => Expr.wkLE h (σ v)) := by
  rw [Expr.subst_rename]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.rename, Ren.lift]
  | cast v =>
    simp only [Subst.rename, Subst.lift_castSucc]
    rw [Expr.wk, Expr.wkFrom, Expr.rename_rename]
    rw [Expr.wk_wkLE]
    simp only [Expr.wkLE]
    congr 1
    funext w
    ext
    simp [Ren.comp, Ren.lift, Ren.wkFrom, w.isLt]

theorem Defeq.wkLE {Γ : Ctx ζ ℓ 0 n} (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p)
    {e₁ e₂ t : Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ ++ Δ] ⊢ Expr.wkLE hnp e₁ ≡ Expr.wkLE hnp e₂ : Expr.wkLE hnp t := by
  intro h
  induction Δ with
  | nil => simpa using h
  | @snoc k Δ t₁ ih =>
    have hle : n ≤ k := Δ.le
    have h' := (ih hle).wk t₁
    simpa [Tele.append_snoc, Expr.wk_wkLE] using h'

theorem TypeEq.wkLE {Γ : Ctx ζ ℓ 0 n} (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p)
    {t₁ t₂ : Expr ζ ℓ n} :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ ++ Δ] ⊢ Expr.wkLE hnp t₁ ≡ Expr.wkLE hnp t₂ typ := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨u, h⟩ := h
    exact .ofDefEq (by simpa [Expr.wkLE_sort] using Defeq.wkLE hnp Δ h)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Ctx.get_append_wkLE {Γ : Ctx ζ ℓ 0 n} (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) (v : Var n) :
    (Γ ++ Δ).get (v.castLE hnp) = Expr.wkLE hnp (Γ.get v) := by
  induction Δ with
  | nil => simp
  | @snoc k Δ t ih =>
    have hle : n ≤ k := Δ.le
    have hne : (v.castLE (Nat.le_succ_of_le hle)).val ≠ k := by
      have := v.isLt; simp; omega
    have hcast : (v.castLE (Nat.le_succ_of_le hle)).castLT (by have := v.isLt; simp; omega) =
        v.castLE hle := by ext; simp
    rw [Tele.append_snoc, Ctx.get_snoc _ _ _ hne, hcast, ih hle, Expr.wk_wkLE]

theorem Expr.wkLE_projTerm {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {I : Inductive ζ ι} (hs : I.IsStructure s c) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) (hnp : n ≤ p) :
    Expr.wkLE hnp (hs.projTerm η ls ps f maj) =
      hs.projTerm η ls (fun i => Expr.wkLE hnp (ps i)) f (Expr.wkLE hnp maj) := by
  rw [Expr.wkLE, ← Expr.subst_vars, hs.projTerm_subst]
  congr 1
  · funext i; exact Expr.subst_vars _ _
  · exact Expr.subst_vars _ _

/-! ### Spine application helpers (snoc-order list, matching `Val.neutral`) -/

/-- Apply a snoc-order spine `a :: sp` (`(applySpine h sp).app a`). -/
def applySpine (h : Expr ζ ℓ n) : List (Expr ζ ℓ n) → Expr ζ ℓ n
  | [] => h
  | a :: sp => .app (applySpine h sp) a

@[simp] theorem applySpine_nil (h : Expr ζ ℓ n) : applySpine h [] = h := rfl

@[simp] theorem applySpine_cons (h a : Expr ζ ℓ n) (sp : List (Expr ζ ℓ n)) :
    applySpine h (a :: sp) = .app (applySpine h sp) a := rfl

@[simp] theorem applySpine_wk (h : Expr ζ ℓ n) (sp : List (Expr ζ ℓ n)) :
    (applySpine h sp).wk = applySpine h.wk (sp.map Expr.wk) := by
  induction sp with
  | nil => rfl
  | cons a sp ih =>
    change Expr.app (applySpine h sp).wk a.wk = Expr.app (applySpine h.wk (sp.map Expr.wk)) a.wk
    rw [ih]

@[simp] theorem applySpine_wkLE (hnp : n ≤ p) (h : Expr ζ ℓ n) (sp : List (Expr ζ ℓ n)) :
    Expr.wkLE hnp (applySpine h sp) = applySpine (Expr.wkLE hnp h) (sp.map (Expr.wkLE hnp)) := by
  induction sp with
  | nil => rfl
  | cons a sp ih => simp [applySpine, ih]

theorem Expr.wkClosed_wkLE (hnp : n ≤ p) (e : Expr ζ ℓ 0) :
    Expr.wkLE hnp (e.wkClosed (n := n)) = e.wkClosed (n := p) := by
  induction p with
  | zero => cases Nat.le_zero.mp hnp; exact Expr.wkLE_refl _
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hnp with rfl | hlt
    · exact Expr.wkLE_refl _
    · rw [← Expr.wk_wkLE (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]; rfl

theorem applySpine_append (h : Expr ζ ℓ n) (sp₁ sp₂ : List (Expr ζ ℓ n)) :
    applySpine h (sp₁ ++ sp₂) = applySpine (applySpine h sp₂) sp₁ := by
  induction sp₁ with
  | nil => rfl
  | cons a sp₁ ih => simp [applySpine, ih]

theorem applySpine_ofFn_reverse (h : Expr ζ ℓ n) {m : Nat} (xs : Fin m → Expr ζ ℓ n) :
    applySpine h (List.ofFn xs).reverse = h.apps xs := by
  induction m with
  | zero => simp [Expr.apps]
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat, applySpine_cons,
      Expr.apps_last, ih]

theorem applySpine_split (h : Expr ζ ℓ n) (sp : List (Expr ζ ℓ n)) {m : Nat} (hm : m ≤ sp.length) :
    applySpine h sp =
      applySpine (h.apps fun i : Fin m => sp[sp.length - 1 - i.val]'(by omega))
        (sp.take (sp.length - m)) := by
  have hsp : sp = sp.take (sp.length - m) ++ sp.drop (sp.length - m) :=
    (List.take_append_drop _ sp).symm
  conv_lhs => rw [hsp]
  rw [applySpine_append]
  congr 1
  have hdrop : sp.drop (sp.length - m) =
      (List.ofFn fun i : Fin m => sp[sp.length - 1 - i.val]'(by omega)).reverse := by
    apply List.ext_getElem (by simp; omega)
    intro j hj₁ hj₂
    simp only [List.length_drop, List.length_reverse, List.length_ofFn] at hj₁ hj₂
    simp only [List.getElem_drop, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    congr 1; omega
  rw [hdrop, applySpine_ofFn_reverse]

theorem applySpine_head_defeq {Γ : Ctx ζ ℓ 0 n} {h₁ h₂ t : Expr ζ ℓ n}
    {sp : List (Expr ζ ℓ n)} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hh : ∀ {T}, E[Γ] ⊢ h₁ : T → E[Γ] ⊢ h₁ ≡ h₂ : T)
    (ht : E[Γ] ⊢ applySpine h₁ sp : t) :
    E[Γ] ⊢ applySpine h₁ sp ≡ applySpine h₂ sp : t := by
  induction sp generalizing t with
  | nil => exact hh ht
  | cons a sp ih =>
    exact (Frame.app a).plug_defeq hE hΓ (fun h => ih h) ht

theorem applySpine_congr {Γ : Ctx ζ ℓ 0 n} {h₁ h₂ t₁ t₂ : Expr ζ ℓ n}
    {sp₁ sp₂ : List (Expr ζ ℓ n)} (_hE : EnvWF E) (_hΓ : E[Γ] ⊢ ok)
    (hlen : sp₁.length = sp₂.length)
    (hh : ∀ {T₁ T₂}, E[Γ] ⊢ h₁ : T₁ → E[Γ] ⊢ h₂ : T₂ → E[Γ] ⊢ h₁ ≡ h₂ : T₁)
    (hsp : ∀ (i : Nat) (hi₁ : i < sp₁.length) (hi₂ : i < sp₂.length) {T₁ T₂},
      E[Γ] ⊢ sp₁[i] : T₁ → E[Γ] ⊢ sp₂[i] : T₂ → E[Γ] ⊢ sp₁[i] ≡ sp₂[i] : T₁)
    (ht₁ : E[Γ] ⊢ applySpine h₁ sp₁ : t₁)
    (ht₂ : E[Γ] ⊢ applySpine h₂ sp₂ : t₂) :
    E[Γ] ⊢ applySpine h₁ sp₁ ≡ applySpine h₂ sp₂ : t₁ := by
  induction sp₁ generalizing sp₂ t₁ t₂ with
  | nil =>
    cases sp₂ with
    | nil => exact hh ht₁ ht₂
    | cons _ _ => simp at hlen
  | cons a₁ sp₁ ih =>
    cases sp₂ with
    | nil => simp at hlen
    | cons a₂ sp₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ⟨_, _, hf₁, ha₁, hres₁⟩ := Defeq.app_inv ht₁
      have ⟨_, _, hf₂, ha₂, _⟩ := Defeq.app_inv ht₂
      have hf := ih hlen
        (fun i hi₁ hi₂ {_ _} h₁ h₂ => hsp (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) h₁ h₂)
        hf₁ hf₂
      have ha := hsp 0 (by simp) (by simp) ha₁ ha₂
      have ⟨_, hπ⟩ := hf₁.regular
      have ⟨⟨_, hd₁⟩, ⟨_, hc₁⟩⟩ := hπ.forallE_inv
      exact hres₁.symm.conv (.appDF hd₁ hc₁ hf ha (hc₁.inst_congr ha))

/-! ### Substitution congruence without domain-telescope well-formedness -/

/-- If for every variable `v`, either `σ₁ v = σ₂ v` or `σ₁ v ≡ σ₂ v` at some type, and
`e.subst σ₁ : A`, then `e.subst σ₁ ≡ e.subst σ₂ : A`. No well-formedness of a source context or
typing of unchanged (possibly dead) variables is required. -/
theorem Defeq.subst_congr_or_eq {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ m n} {e : Expr ζ ℓ m} {A : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hσ : ∀ v : Var m, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ₁ v ≡ σ₂ v : T)
    (ht : E[Γ] ⊢ e.subst σ₁ : A) :
    E[Γ] ⊢ e.subst σ₁ ≡ e.subst σ₂ : A := by
  induction e generalizing n Γ A with
  | var v =>
    rcases hσ v with heq | ⟨T, h⟩
    · change E[Γ] ⊢ σ₁ v : A at ht
      change E[Γ] ⊢ σ₁ v ≡ σ₂ v : A
      rw [← heq]; exact ht
    · exact Defeq.retype hE hΓ h ht
  | sort u => exact ht
  | const η ls => exact ht
  | ind η s ls ps is ihps ihis =>
    have ⟨ps', is', hps, his, hA⟩ := Defeq.ind_inv ht
    have hps₂ : ∀ p, E[Γ] ⊢ ps' p ≡ (ps p).subst σ₂ : (E.get η).block.paramType ls ps' p :=
      fun p => (hps p).trans (ihps p hΓ hσ (hps p).right)
    have his₂ : ∀ i, E[Γ] ⊢ is' i ≡ (is i).subst σ₂ : (E.get η).block.indexType ls s ps' is' i :=
      fun i => (his i).trans (ihis i hΓ hσ (his i).right)
    exact hA.symm.conv ((Defeq.indDF hps his).symm.trans (Defeq.indDF hps₂ his₂))
  | ctor η s c ls ps fds recFds ihps ihfds ihrecFds =>
    have hB := hE.inductiveWF η
    have ⟨ps', fds', recFds', hps, hfds, hrecFds, _, hA⟩ := Defeq.ctor_inv ht
    have hps₂ : ∀ p, E[Γ] ⊢ ps' p ≡ (ps p).subst σ₂ : (E.get η).block.paramType ls ps' p :=
      fun p => (hps p).trans (ihps p hΓ hσ (hps p).right)
    have hfds₂ : ∀ f, E[Γ] ⊢ fds' f ≡ (fds f).subst σ₂ :
        (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps' fun previous : Fin f.val => fds' (previous.castLE f.isLt.le)) :=
      fun f => (hfds f).trans (ihfds f hΓ hσ (hfds f).right)
    have hrecFds₂ : ∀ f, E[Γ] ⊢ recFds' f ≡ (recFds f).subst σ₂ :
        (((E.get η).block.ctors s c).recursive f).instantiatedType
          (E.get η).block η ls ps' (Fin.append ps' fds') :=
      fun f => (hrecFds f).trans (ihrecFds f hΓ hσ (hrecFds f).right)
    have hleft := Defeq.ctorDF hps hfds hrecFds
      (fun f => hB.ordinaryFieldExpr_congr s c f hps (fun g _ => hfds g))
      (fun f => (hB.recursiveFieldExpr_congr s c f hps hfds).choose_spec)
      (Defeq.indDF hps fun i => hB.targetIndex_congr s c i hps hfds)
    have hright := Defeq.ctorDF hps₂ hfds₂ hrecFds₂
      (fun f => hB.ordinaryFieldExpr_congr s c f hps₂ (fun g _ => hfds₂ g))
      (fun f => (hB.recursiveFieldExpr_congr s c f hps₂ hfds₂).choose_spec)
      (Defeq.indDF hps₂ fun i => hB.targetIndex_congr s c i hps₂ hfds₂)
    exact hA.symm.conv (hleft.symm.trans hright)
  | recr η s ls u ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    have hB := hE.inductiveWF η
    have ⟨ps', ms', mins', is', maj', hallowed, hps, hms, hmins, his, hmaj, hresult, hA⟩ :=
      Defeq.recr_inv ht
    have hps₂ := fun p => (hps p).trans (ihps p hΓ hσ (hps p).right)
    have hms₂ := fun t => (hms t).trans (ihms t hΓ hσ (hms t).right)
    have hmins₂ := fun t c => (hmins t c).trans (ihmins t c hΓ hσ (hmins t c).right)
    have his₂ := fun i => (his i).trans (ihis i hΓ hσ (his i).right)
    have hmaj₂ := hmaj.trans (ihmaj hΓ hσ hmaj.right)
    have hresult₂ := hB.motiveResult_congr s hΓ hps₂ (hms₂ s) his₂ hmaj₂
    exact hA.symm.conv
      ((Defeq.recrDF hallowed hps hms hmins his hmaj hresult).symm.trans
        (Defeq.recrDF hallowed hps₂ hms₂ hmins₂ his₂ hmaj₂ hresult₂))
  | quot η l α r ihα ihr =>
    have ⟨hα, hr⟩ := Defeq.quot_formation_inv ht
    exact ht.quot_inv.symm.conv (.quotDF (ihα hΓ hσ hα) (ihr hΓ hσ hr))
  | quotMk η l α r a ihα ihr iha =>
    have ⟨α', r', a', hα, hr, ha, hA⟩ := Defeq.quotMk_prem ht
    have hα₂ := hα.trans (ihα hΓ hσ hα.right)
    have hr₂ := hr.trans (ihr hΓ hσ hr.right)
    have ha₂ := ha.trans (iha hΓ hσ ha.right)
    exact hA.symm.conv ((Defeq.quotMkDF hα hr ha).symm.trans (Defeq.quotMkDF hα₂ hr₂ ha₂))
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    have ⟨α', r', β', f', h', a', hα, hr, hβ, hf, hh, ha, hA⟩ := Defeq.quotLift_prem ht
    have hα₂ := hα.trans (ihα hΓ hσ hα.right)
    have hr₂ := hr.trans (ihr hΓ hσ hr.right)
    have hβ₂ := hβ.trans (ihβ hΓ hσ hβ.right)
    have hf₂ := hf.trans (ihf hΓ hσ hf.right)
    have hh₂ := hh.trans (ihh hΓ hσ hh.right)
    have ha₂ := ha.trans (iha hΓ hσ ha.right)
    exact hA.symm.conv
      ((Defeq.quotLiftDF hα hr hβ hf hh ha).symm.trans
        (Defeq.quotLiftDF hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂))
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    have ⟨α', r', β', f', a', hα, hr, hβ, hf, ha, hres, hA⟩ := Defeq.quotInd_prem ht
    have hα₂ := hα.trans (ihα hΓ hσ hα.right)
    have hr₂ := hr.trans (ihr hΓ hσ hr.right)
    have hβ₂ := hβ.trans (ihβ hΓ hσ hβ.right)
    have hf₂ := hf.trans (ihf hΓ hσ hf.right)
    have ha₂ := ha.trans (iha hΓ hσ ha.right)
    have ⟨_, hm⟩ := hβ.regular
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres₂ : E[Γ] ⊢ .app β' a' ≡ .app (β.subst σ₂) (a.subst σ₂) : .prop :=
      .appDF hq hp hβ₂ ha₂ (hp.inst_congr ha₂)
    exact hA.symm.conv
      ((Defeq.quotIndDF hα hr hβ hf ha hres).symm.trans
        (Defeq.quotIndDF hα₂ hr₂ hβ₂ hf₂ ha₂ hres₂))
  | app f a ihf iha =>
    have ⟨t₁, t', hf, ha, hA⟩ := Defeq.app_inv ht
    have ⟨_, hπ⟩ := hf.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := ihf hΓ hσ hf
    have ha' := iha hΓ hσ ha
    exact hA.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))
  | lam dom body ihdom ihbody =>
    have ⟨t', hbody, hA⟩ := Defeq.lam_inv ht hΓ
    have ⟨_, hπ⟩ := hA.right
    have ⟨⟨_, hdom₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hdom := ihdom hΓ hσ hdom₁
    have hΓ' : E[Γ.snoc (dom.subst σ₁)] ⊢ ok := hΓ.snoc ⟨_, hdom₁⟩
    have hσ' : ∀ w : Var (_ + 1),
        σ₁.lift w = σ₂.lift w ∨ ∃ T, E[Γ.snoc (dom.subst σ₁)] ⊢ σ₁.lift w ≡ σ₂.lift w : T := by
      intro w
      cases w using Fin.lastCases with
      | last => exact .inl (by simp)
      | cast v =>
        rcases hσ v with heq | ⟨T, hv⟩
        · exact .inl (by simp [heq])
        · exact .inr ⟨T.wk, by simpa using hv.wk (dom.subst σ₁)⟩
    have hbody₁ := ihbody hΓ' hσ' hbody
    exact hA.symm.conv
      (.lamDF hdom ht' (Defeq.snocConv hdom ht') hbody₁ (Defeq.snocConv hdom hbody₁))
  | forallE dom cod ihdom ihcod =>
    have ⟨l₁, l₂, hdom₁, hcod₁, hA⟩ := Defeq.forallE_ty_inv ht
    have hdom := ihdom hΓ hσ hdom₁
    have hΓ' : E[Γ.snoc (dom.subst σ₁)] ⊢ ok := hΓ.snoc ⟨_, hdom₁⟩
    have hσ' : ∀ w : Var (_ + 1),
        σ₁.lift w = σ₂.lift w ∨ ∃ T, E[Γ.snoc (dom.subst σ₁)] ⊢ σ₁.lift w ≡ σ₂.lift w : T := by
      intro w
      cases w using Fin.lastCases with
      | last => exact .inl (by simp)
      | cast v =>
        rcases hσ v with heq | ⟨T, hv⟩
        · exact .inl (by simp [heq])
        · exact .inr ⟨T.wk, by simpa using hv.wk (dom.subst σ₁)⟩
    have hcod := ihcod hΓ' hσ' hcod₁
    exact hA.symm.conv (.forallEDF hdom hcod (Defeq.snocConv hdom hcod))
  | letE ty val body ihty ihval ihbody =>
    have ⟨r, ⟨l₁, hty₁⟩, hval₁, hinst₁, hA⟩ := Defeq.letE_inv ht hΓ
    have hty := ihty hΓ hσ hty₁
    have hval := ihval hΓ hσ hval₁
    have hσ' : ∀ w : Var (_ + 1),
        (σ₁.extend (val.subst σ₁)) w = (σ₂.extend (val.subst σ₂)) w ∨
          ∃ T, E[Γ] ⊢ (σ₁.extend (val.subst σ₁)) w ≡ (σ₂.extend (val.subst σ₂)) w : T := by
      intro w
      cases w using Fin.lastCases with
      | last => exact .inr ⟨_, by simpa using hval⟩
      | cast v => simpa using hσ v
    have hinst₁' : E[Γ] ⊢ body.subst (σ₁.extend (val.subst σ₁)) : r := by
      rwa [← Expr.inst_subst_lift]
    have hbody' := ihbody hΓ hσ' hinst₁'
    rw [← Expr.inst_subst_lift, ← Expr.inst_subst_lift] at hbody'
    have ⟨l₂, hr⟩ := hinst₁.regular
    have hzeta₁ := Defeq.zeta hty₁ hval₁ hr hinst₁
    have hzeta₂ := Defeq.zeta hty.right (.defeqDF hty hval.right) hr hbody'.right
    exact hA.symm.conv (hzeta₁.trans (hbody'.trans hzeta₂.symm))

/-- If `σ₁ v ≡ σ₂ v` at some type for every variable `v`, and `e.subst σ₁ : A`, then
`e.subst σ₁ ≡ e.subst σ₂ : A`. No well-formedness of a source context for `e` is required. -/
theorem Defeq.subst_congr_of_typed {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ m n} {e : Expr ζ ℓ m} {A : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hσ : ∀ v : Var m, ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ₁ v ≡ σ₂ v : T)
    (ht : E[Γ] ⊢ e.subst σ₁ : A) :
    E[Γ] ⊢ e.subst σ₁ ≡ e.subst σ₂ : A :=
  Defeq.subst_congr_or_eq hE hΓ (fun v => .inr (hσ v)) ht

theorem lift_both_typed_hyp {Γ : Ctx ζ ℓ 0 n} {d : Expr ζ ℓ n}
    {σ₁ σ₂ : Subst ζ ℓ m n}
    (hσ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var m) (T₁ T₂ : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) : T₁ →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ v) : T₂ →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) ≡ Expr.wkLE hnp (σ₂ v) : T₁) :
    ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx ζ ℓ (n + 1) p), E[Γ.snoc d ++ Δ] ⊢ ok →
      ∀ (w : Var (m + 1)) (T₁ T₂ : Expr ζ ℓ p),
        E[Γ.snoc d ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift w) : T₁ →
        E[Γ.snoc d ++ Δ] ⊢ Expr.wkLE hnp (σ₂.lift w) : T₂ →
        E[Γ.snoc d ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift w) ≡ Expr.wkLE hnp (σ₂.lift w) : T₁ := by
  intro p hnp Δ hΓΔ w T₁ T₂ hw₁ hw₂
  cases w using Fin.lastCases with
  | last => simpa [Subst.lift_last] using hw₁
  | cast v =>
    simp only [Subst.lift_castSucc, Expr.wkLE_wk] at hw₁ hw₂ ⊢
    have hctx : Γ.snoc d ++ Δ = Γ ++ (Tele.snoc .nil d ++ Δ) := by
      simpa using Tele.append_assoc Γ (Tele.snoc .nil d) Δ
    rw [hctx] at hΓΔ hw₁ hw₂ ⊢
    exact hσ p (Nat.le_of_succ_le hnp) (Tele.snoc .nil d ++ Δ) hΓΔ v T₁ T₂ hw₁ hw₂

/-- Pointwise coherence of substitutions across arbitrary context extensions:
when `σ₁` and `σ₂` agree on every variable that is typed on both sides (allowing untyped dead
variables), and BOTH `e.subst σ₁` and `e.subst σ₂` are well-typed, they are definitionally equal. -/
theorem Defeq.subst_congr_of_both_typed {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ m n} {e : Expr ζ ℓ m} {A₁ A₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hσ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var m) (T₁ T₂ : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) : T₁ →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ v) : T₂ →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ v) ≡ Expr.wkLE hnp (σ₂ v) : T₁)
    (ht₁ : E[Γ] ⊢ e.subst σ₁ : A₁)
    (ht₂ : E[Γ] ⊢ e.subst σ₂ : A₂) :
    E[Γ] ⊢ e.subst σ₁ ≡ e.subst σ₂ : A₁ := by
  induction e generalizing n Γ A₁ A₂ with
  | var v =>
    simpa using hσ n (Nat.le_refl n) #t[] hΓ v A₁ A₂ (by simpa using ht₁) (by simpa using ht₂)
  | sort u => exact ht₁
  | const η ls => exact ht₁
  | ind η s ls ps is ihps ihis =>
    have ⟨ps₁', is₁', hps₁, his₁, hA₁⟩ := Defeq.ind_inv ht₁
    have ⟨_, _, hps₂, his₂, _⟩ := Defeq.ind_inv ht₂
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ (ps p).subst σ₂ : (E.get η).block.paramType ls ps₁' p :=
      fun p => (hps₁ p).trans (ihps p hΓ hσ (hps₁ p).right (hps₂ p).right)
    have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ (is i).subst σ₂ : (E.get η).block.indexType ls s ps₁' is₁' i :=
      fun i => (his₁ i).trans (ihis i hΓ hσ (his₁ i).right (his₂ i).right)
    exact hA₁.symm.conv ((Defeq.indDF hps₁ his₁).symm.trans (Defeq.indDF hps' his'))
  | ctor η s c ls ps fds recFds ihps ihfds ihrecFds =>
    have hB := hE.inductiveWF η
    have ⟨ps₁', fds₁', recFds₁', hps₁, hfds₁, hrecFds₁, _, hA₁⟩ := Defeq.ctor_inv ht₁
    have ⟨_, _, _, hps₂, hfds₂, hrecFds₂, _, _⟩ := Defeq.ctor_inv ht₂
    have hps' := fun p => (hps₁ p).trans (ihps p hΓ hσ (hps₁ p).right (hps₂ p).right)
    have hfds' := fun f => (hfds₁ f).trans (ihfds f hΓ hσ (hfds₁ f).right (hfds₂ f).right)
    have hrecFds' := fun f => (hrecFds₁ f).trans (ihrecFds f hΓ hσ (hrecFds₁ f).right (hrecFds₂ f).right)
    have hleft := Defeq.ctorDF hps₁ hfds₁ hrecFds₁
      (fun f => hB.ordinaryFieldExpr_congr s c f hps₁ (fun g _ => hfds₁ g))
      (fun f => (hB.recursiveFieldExpr_congr s c f hps₁ hfds₁).choose_spec)
      (Defeq.indDF hps₁ fun i => hB.targetIndex_congr s c i hps₁ hfds₁)
    have hright := Defeq.ctorDF hps' hfds' hrecFds'
      (fun f => hB.ordinaryFieldExpr_congr s c f hps' (fun g _ => hfds' g))
      (fun f => (hB.recursiveFieldExpr_congr s c f hps' hfds').choose_spec)
      (Defeq.indDF hps' fun i => hB.targetIndex_congr s c i hps' hfds')
    exact hA₁.symm.conv (hleft.symm.trans hright)
  | recr η s ls u ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    have hB := hE.inductiveWF η
    have ⟨ps₁', ms₁', mins₁', is₁', maj₁', hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hA₁⟩ :=
      Defeq.recr_inv ht₁
    have ⟨_, _, _, _, _, _, hps₂, hms₂, hmins₂, his₂, hmaj₂, _, _⟩ := Defeq.recr_inv ht₂
    have hps' := fun p => (hps₁ p).trans (ihps p hΓ hσ (hps₁ p).right (hps₂ p).right)
    have hms' := fun t => (hms₁ t).trans (ihms t hΓ hσ (hms₁ t).right (hms₂ t).right)
    have hmins' := fun t c => (hmins₁ t c).trans (ihmins t c hΓ hσ (hmins₁ t c).right (hmins₂ t c).right)
    have his' := fun i => (his₁ i).trans (ihis i hΓ hσ (his₁ i).right (his₂ i).right)
    have hmaj' := hmaj₁.trans (ihmaj hΓ hσ hmaj₁.right hmaj₂.right)
    have hres' := hB.motiveResult_congr s hΓ hps' (hms' s) his' hmaj'
    exact hA₁.symm.conv
      ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
        (Defeq.recrDF hallowed hps' hms' hmins' his' hmaj' hres'))
  | quot η l α r ihα ihr =>
    have ⟨hα₁, hr₁⟩ := Defeq.quot_formation_inv ht₁
    have ⟨hα₂, hr₂⟩ := Defeq.quot_formation_inv ht₂
    exact ht₁.quot_inv.symm.conv (.quotDF (ihα hΓ hσ hα₁ hα₂) (ihr hΓ hσ hr₁ hr₂))
  | quotMk η l α r a ihα ihr iha =>
    have ⟨α₁', r₁', a₁', hα₁, hr₁, ha₁, hA₁⟩ := Defeq.quotMk_prem ht₁
    have ⟨_, _, _, hα₂, hr₂, ha₂, _⟩ := Defeq.quotMk_prem ht₂
    have hα' := hα₁.trans (ihα hΓ hσ hα₁.right hα₂.right)
    have hr' := hr₁.trans (ihr hΓ hσ hr₁.right hr₂.right)
    have ha' := ha₁.trans (iha hΓ hσ ha₁.right ha₂.right)
    exact hA₁.symm.conv ((Defeq.quotMkDF hα₁ hr₁ ha₁).symm.trans (Defeq.quotMkDF hα' hr' ha'))
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    have ⟨α₁', r₁', β₁', f₁', h₁', a₁', hα₁, hr₁, hβ₁, hf₁, hh₁, ha₁, hA₁⟩ := Defeq.quotLift_prem ht₁
    have ⟨_, _, _, _, _, _, hα₂, hr₂, hβ₂, hf₂, hh₂, ha₂, _⟩ := Defeq.quotLift_prem ht₂
    have hα' := hα₁.trans (ihα hΓ hσ hα₁.right hα₂.right)
    have hr' := hr₁.trans (ihr hΓ hσ hr₁.right hr₂.right)
    have hβ' := hβ₁.trans (ihβ hΓ hσ hβ₁.right hβ₂.right)
    have hf' := hf₁.trans (ihf hΓ hσ hf₁.right hf₂.right)
    have hh' := hh₁.trans (ihh hΓ hσ hh₁.right hh₂.right)
    have ha' := ha₁.trans (iha hΓ hσ ha₁.right ha₂.right)
    exact hA₁.symm.conv
      ((Defeq.quotLiftDF hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁).symm.trans
        (Defeq.quotLiftDF hα' hr' hβ' hf' hh' ha'))
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    have ⟨α₁', r₁', β₁', f₁', a₁', hα₁, hr₁, hβ₁, hf₁, ha₁, hres₁, hA₁⟩ := Defeq.quotInd_prem ht₁
    have ⟨_, _, _, _, _, hα₂, hr₂, hβ₂, hf₂, ha₂, _, _⟩ := Defeq.quotInd_prem ht₂
    have hα' := hα₁.trans (ihα hΓ hσ hα₁.right hα₂.right)
    have hr' := hr₁.trans (ihr hΓ hσ hr₁.right hr₂.right)
    have hβ' := hβ₁.trans (ihβ hΓ hσ hβ₁.right hβ₂.right)
    have hf' := hf₁.trans (ihf hΓ hσ hf₁.right hf₂.right)
    have ha' := ha₁.trans (iha hΓ hσ ha₁.right ha₂.right)
    have ⟨_, hm⟩ := hβ₁.regular
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres' : E[Γ] ⊢ .app β₁' a₁' ≡ .app (β.subst σ₂) (a.subst σ₂) : .prop :=
      .appDF hq hp hβ' ha' (hp.inst_congr ha')
    exact hA₁.symm.conv
      ((Defeq.quotIndDF hα₁ hr₁ hβ₁ hf₁ ha₁ hres₁).symm.trans
        (Defeq.quotIndDF hα' hr' hβ' hf' ha' hres'))
  | app f a ihf iha =>
    have ⟨t₁, t', hf₁, ha₁, hA₁⟩ := Defeq.app_inv ht₁
    have ⟨_, _, hf₂, ha₂, _⟩ := Defeq.app_inv ht₂
    have ⟨_, hπ⟩ := hf₁.regular
    have ⟨⟨_, ht₁'⟩, ⟨_, ht''⟩⟩ := hπ.forallE_inv
    have hf := ihf hΓ hσ hf₁ hf₂
    have ha := iha hΓ hσ ha₁ ha₂
    exact hA₁.symm.conv (.appDF ht₁' ht'' hf ha (ht''.inst_congr ha))
  | lam dom body ihdom ihbody =>
    have ⟨t₁', hbody₁, hA₁⟩ := Defeq.lam_inv ht₁ hΓ
    have ⟨t₂', hbody₂, hA₂⟩ := Defeq.lam_inv ht₂ hΓ
    have ⟨_, hπ₁⟩ := hA₁.right
    have ⟨_, hπ₂⟩ := hA₂.right
    have ⟨⟨_, hdom₁⟩, ⟨_, ht₁'⟩⟩ := hπ₁.forallE_inv
    have ⟨⟨_, hdom₂⟩, _⟩ := hπ₂.forallE_inv
    have hdom := ihdom hΓ hσ hdom₁ hdom₂
    have hΓ' : E[Γ.snoc (dom.subst σ₁)] ⊢ ok := hΓ.snoc ⟨_, hdom₁⟩
    have hbody := ihbody hΓ' (lift_both_typed_hyp hσ) hbody₁ (Defeq.snocConv hdom.symm hbody₂)
    exact hA₁.symm.conv
      (.lamDF hdom ht₁' (Defeq.snocConv hdom ht₁') hbody (Defeq.snocConv hdom hbody))
  | forallE dom cod ihdom ihcod =>
    have ⟨l₁, l₂, hdom₁, hcod₁, hA₁⟩ := Defeq.forallE_ty_inv ht₁
    have ⟨_, _, hdom₂, hcod₂, _⟩ := Defeq.forallE_ty_inv ht₂
    have hdom := ihdom hΓ hσ hdom₁ hdom₂
    have hΓ' : E[Γ.snoc (dom.subst σ₁)] ⊢ ok := hΓ.snoc ⟨_, hdom₁⟩
    have hcod := ihcod hΓ' (lift_both_typed_hyp hσ) hcod₁ (Defeq.snocConv hdom.symm hcod₂)
    exact hA₁.symm.conv (.forallEDF hdom hcod (Defeq.snocConv hdom hcod))
  | letE ty val body ihty ihval ihbody =>
    have ⟨r₁, ⟨l₁, hty₁⟩, hval₁, hinst₁, hA₁⟩ := Defeq.letE_inv ht₁ hΓ
    have ⟨r₂, ⟨_, hty₂⟩, hval₂, hinst₂, _⟩ := Defeq.letE_inv ht₂ hΓ
    have hty := ihty hΓ hσ hty₁ hty₂
    have hval := ihval hΓ hσ hval₁ hval₂
    have hσ' : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (w : Var (_ + 1)) (T₁ T₂ : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((σ₁.extend (val.subst σ₁)) w) : T₁ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((σ₂.extend (val.subst σ₂)) w) : T₂ →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((σ₁.extend (val.subst σ₁)) w) ≡
            Expr.wkLE hnp ((σ₂.extend (val.subst σ₂)) w) : T₁ := by
      intro p hnp Δ hΓΔ w T₁ T₂ hw₁ hw₂
      cases w using Fin.lastCases with
      | last =>
        simp only [Subst.extend_last] at hw₁ ⊢
        exact Defeq.retype hE hΓΔ (Defeq.wkLE hnp Δ hval) hw₁
      | cast v =>
        simpa using hσ p hnp Δ hΓΔ v T₁ T₂ (by simpa using hw₁) (by simpa using hw₂)
    have hinst₁' : E[Γ] ⊢ body.subst (σ₁.extend (val.subst σ₁)) : r₁ := by
      rwa [← Expr.inst_subst_lift]
    have hinst₂' : E[Γ] ⊢ body.subst (σ₂.extend (val.subst σ₂)) : r₂ := by
      rwa [← Expr.inst_subst_lift]
    have hbody' := ihbody hΓ hσ' hinst₁' hinst₂'
    rw [← Expr.inst_subst_lift, ← Expr.inst_subst_lift] at hbody'
    have ⟨l₂, hr₁⟩ := hinst₁.regular
    have hzeta₁ := Defeq.zeta hty₁ hval₁ hr₁ hinst₁
    have hzeta₂ := Defeq.zeta hty.right (.defeqDF hty hval.right) hr₁ hbody'.right
    exact hA₁.symm.conv (hzeta₁.trans (hbody'.trans hzeta₂.symm))

end Metalean.Checker.Value
