/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SessionTheory.Rows

/-!
# Context and substitution equivalence

`CtxEquiv` (in `SessionTheory.Rows`) relates entrywise convertible contexts and `SubstEquiv` relates
pointwise convertible substitutions. This module proves their transport, symmetry, transitivity and
well-formedness lemmas once, for the model, module and statement layers.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

/-- Pointwise equality or conversion of two substitutions in `E[Γ]`. -/
def SubstEquiv {ζ : Sigs} (E : Env ζ) {ℓ k n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢ σ₁ v ≡ σ₂ v : T

/-- A well-formed context is `CtxEquiv` to itself. -/
theorem ctxEquiv_refl {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : CtxEquiv E Γ Γ := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih (.ofDefEq hty)

/-- Type equality transports along a map of definitional equalities between contexts. -/
theorem typeEq_map_ctx {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h12 d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Type equality weakens under an added binder. -/
theorem typeEq_wk_snoc {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (d.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Corresponding entries of `CtxEquiv` contexts are equal types. -/
theorem ctxEquiv_get_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using typeEq_wk_snoc _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using typeEq_wk_snoc _ (ih w)

/-- `CtxEquiv` transports definitional equality and context well-formedness in both directions. -/
theorem ctxEquiv_transport_all {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) :
    (∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t) ∧
    (∀ {e₁ e₂ t}, E[Γ₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁] ⊢ e₁ ≡ e₂ : t) ∧
    (E[Γ₁] ⊢ ok → E[Γ₂] ⊢ ok) ∧
    (E[Γ₂] ⊢ ok → E[Γ₁] ⊢ ok) := by
  induction h with
  | nil => exact ⟨id, id, id, id⟩
  | @snoc n Γ₁ Γ₂ t₁ t₂ hprev ht ih =>
    obtain ⟨h12, h21, hwf12, hwf21⟩ := ih
    have ht_in_2 : E[Γ₂] ⊢ t₁ ≡ t₂ typ := typeEq_map_ctx h12 ht
    have hwf_snoc12 : E[Γ₁.snoc t₁] ⊢ ok → E[Γ₂.snoc t₂] ⊢ ok := by
      intro hok; cases hok with | snoc hok1 _ => exact .snoc (hwf12 hok1) ht_in_2.right
    have hwf_snoc21 : E[Γ₂.snoc t₂] ⊢ ok → E[Γ₁.snoc t₁] ⊢ ok := by
      intro hok; cases hok with | snoc hok2 _ => exact .snoc (hwf21 hok2) ht.left
    have h12_snoc : ∀ {e₁ e₂ t}, E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₁.snoc t₂] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht hd
      have hsub : E[Γ₂.snoc t₂] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₁.snoc t₂ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₂⟩ := ht_in_2.right
          have htwk : E[Γ₂.snoc t₂] ⊢ t₂.wk : .sort u := ht₂.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : t₂.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₂.snoc t₂) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : ((Γ₁.snoc t₂).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget2 : E[Γ₂] ⊢ Γ₁.get w ≡ Γ₂.get w typ := typeEq_map_ctx h12 (ctxEquiv_get_eq hprev w)
          have ⟨u, hw2⟩ := hget2.right
          have hw2wk : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk : .sort u := hw2.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var w.castSucc : (Γ₂.get w).wk := by
            simpa [Ctx.get, hne] using Defeq.var (Γ := Γ₂.snoc t₂) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw2wk)
          have hconv : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk ≡ (Γ₁.get w).wk typ := typeEq_wk_snoc t₂ hget2.symm
          change E[Γ₂.snoc t₂] ⊢ .var w.castSucc : ((Γ₁.snoc t₂).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    have h21_snoc : ∀ {e₁ e₂ t}, E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₂.snoc t₁] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht_in_2.symm hd
      have hsub : E[Γ₁.snoc t₁] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₂.snoc t₁ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₁⟩ := ht.left
          have htwk : E[Γ₁.snoc t₁] ⊢ t₁.wk : .sort u := ht₁.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : t₁.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₁.snoc t₁) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : ((Γ₂.snoc t₁).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢ Γ₁.get w ≡ Γ₂.get w typ := ctxEquiv_get_eq hprev w
          have ⟨u, hw1⟩ := hget.left
          have hw1wk : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk : .sort u := hw1.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var w.castSucc : (Γ₁.get w).wk := by
            simpa [Ctx.get, hne] using Defeq.var (Γ := Γ₁.snoc t₁) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw1wk)
          have hconv : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk ≡ (Γ₂.get w).wk typ := typeEq_wk_snoc t₁ hget
          change E[Γ₁.snoc t₁] ⊢ .var w.castSucc : ((Γ₂.snoc t₁).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    exact ⟨h12_snoc, h21_snoc, hwf_snoc12, hwf_snoc21⟩

/-- Definitional equality transports from the left to the right context of a `CtxEquiv`. -/
theorem ctxEquiv_toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {e₁ e₂ t} (hd : E[Γ₁] ⊢ e₁ ≡ e₂ : t) : E[Γ₂] ⊢ e₁ ≡ e₂ : t :=
  (ctxEquiv_transport_all h).1 hd

/-- Definitional equality transports from the right to the left context of a `CtxEquiv`. -/
theorem ctxEquiv_toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    {e₁ e₂ t} (hd : E[Γ₂] ⊢ e₁ ≡ e₂ : t) : E[Γ₁] ⊢ e₁ ≡ e₂ : t :=
  (ctxEquiv_transport_all h).2.1 hd

/-- The right context of a `CtxEquiv` is well formed when the left one is. -/
theorem ctxEquiv_wf_right {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    (hΓ₁ : E[Γ₁] ⊢ ok) : E[Γ₂] ⊢ ok :=
  (ctxEquiv_transport_all h).2.2.1 hΓ₁

/-- The left context of a `CtxEquiv` is well formed when the right one is. -/
theorem ctxEquiv_wf_left {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂)
    (hΓ₂ : E[Γ₂] ⊢ ok) : E[Γ₁] ⊢ ok :=
  (ctxEquiv_transport_all h).2.2.2 hΓ₂

/-- `CtxEquiv` is symmetric. -/
theorem ctxEquiv_symm {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) : CtxEquiv E Γ₂ Γ₁ := by
  induction h with
  | nil => exact .nil
  | snoc hprev ht ih =>
    exact .snoc ih (typeEq_map_ctx (ctxEquiv_toRight hprev) ht.symm)

/-- `SubstEquiv` is symmetric. -/
theorem substEquiv_symm {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) : SubstEquiv E Γ σ₂ σ₁ := fun v =>
  match h v with
  | .inl heq => .inl heq.symm
  | .inr ⟨T, hd⟩ => .inr ⟨T, hd.symm⟩

/-- `SubstEquiv` lifts under a binder. -/
theorem substEquiv_lift {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {D : Expr ζ ℓ n} {σ₁ σ₂ : Subst ζ ℓ k n} (h : SubstEquiv E Γ σ₁ σ₂) :
    SubstEquiv E (Γ.snoc D) σ₁.lift σ₂.lift := fun v => by
  cases v using Fin.lastCases with
  | last => exact .inl (by simp [Subst.lift])
  | cast w =>
    simp only [Subst.lift_castSucc]
    rcases h w with heq | ⟨T, hd⟩
    · exact .inl (congrArg Expr.wk heq)
    · exact .inr ⟨T.wk, Defeq.wk D hd⟩

/-- Instantiating the body of a lifted substitution is extending the substitution. -/
theorem subst_lift_inst {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1))
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    (e.subst sub.lift).inst a = e.subst (sub.extend a) := by
  change (e.subst sub.lift).subst (Subst.id.extend a) = _
  rw [Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift, Subst.extend]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.comp, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom_subst,
      Subst.extend_castSucc]
    have hsub : (fun x : Var n => (Subst.id.extend a) (Ren.wkFrom n x)) = Subst.id := by
      funext x
      have hx : Ren.wkFrom n x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n by omega]
      rw [hx, Subst.extend_castSucc]
    rw [hsub, Expr.subst_id]
    rfl

/-- `SubstEquiv` extends by definitionally equal values. -/
theorem substEquiv_extend {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {σ₁ σ₂ : Subst ζ ℓ k n} {v₁ v₂ T : Expr ζ ℓ n}
    (hσ : SubstEquiv E Γ σ₁ σ₂) (hv : E[Γ] ⊢ v₁ ≡ v₂ : T) :
    SubstEquiv E Γ (σ₁.extend v₁) (σ₂.extend v₂) := fun i => by
  cases i using Fin.lastCases with
  | last =>
    simp only [Subst.extend_last]
    exact .inr ⟨T, hv⟩
  | cast j =>
    simp only [Subst.extend_castSucc]
    exact hσ j

/-- Congruence of typed application. -/
theorem app_typed_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : D) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hπTy
  exact Defeq.appDF hD hB hf ha (hB.inst_congr ha)

/-- Typing inversion for `canonicalProjTerm`: the parameter typings and the major premise's typing. -/
theorem canonicalProjTerm_typing_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj T : Expr ζ ℓ n}
    (hE : EnvWF E)
    (ht : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj : T) :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) ∧
    (E[Γ] ⊢ maj : .ind η s ls ps hi.elim) := by
  unfold canonicalProjTerm derivedProjTerm at ht
  obtain ⟨ps₁, _, _, is₁, maj₁, _, hps, _, _, _, hmaj, _, _⟩ := Defeq.recr_inv ht
  have hps_r : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p := by
    intro p
    have hpe := (hps p).right
    have hptEq := (hE.inductiveWF η).paramType_congr p hps
    exact hptEq.conv hpe
  have hindEq : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps hi.elim :
      .sort (E.get η).block.level{ls} :=
    Defeq.indDF hps (fun i => hi.elim i)
  have hmaj_r : E[Γ] ⊢ maj : .ind η s ls ps hi.elim := by
    have hsortEq : (E.get η).block.sortType η (.inl s) ls ps₁ is₁ = .ind η s ls ps₁ is₁ := rfl
    rw [hsortEq] at hmaj
    exact Defeq.defeqDF hindEq hmaj.right
  exact ⟨hps_r, hmaj_r⟩

/-- `CtxEquiv` is transitive. -/
theorem ctxEquiv_trans {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ Γ₃ : Ctx ζ ℓ 0 n},
      CtxEquiv E Γ₁ Γ₂ → CtxEquiv E Γ₂ Γ₃ → CtxEquiv E Γ₁ Γ₃
  | 0, .nil, .nil, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc _ _, .snoc h12 ht12, .snoc h23 ht23 =>
    .snoc (ctxEquiv_trans h12 h23) (ht12.trans (typeEq_map_ctx (ctxEquiv_toLeft h12) ht23))

/-- The left context of a `CtxEquiv` is well formed. -/
theorem ctxEquiv_left_ok {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}, CtxEquiv E Γ₁ Γ₂ → E[Γ₁] ⊢ ok
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h hA => (ctxEquiv_left_ok h).snoc hA.left

/-- Type equality transports from the left to the right context of a `CtxEquiv`. -/
theorem typeEq_ctxEquiv_toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂)
    {A B : Expr ζ ℓ n} (h : E[Γ₁] ⊢ A ≡ B typ) : E[Γ₂] ⊢ A ≡ B typ := by
  induction h with
  | single hd =>
    obtain ⟨u, hd⟩ := hd
    exact .single ⟨u, ctxEquiv_toRight hEq hd⟩
  | tail _ hd ih =>
    obtain ⟨u, hd⟩ := hd
    exact ih.trans (.single ⟨u, ctxEquiv_toRight hEq hd⟩)

/-- Type equality transports from the right to the left context of a `CtxEquiv`. -/
theorem typeEq_ctxEquiv_toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂)
    {A B : Expr ζ ℓ n} (h : E[Γ₂] ⊢ A ≡ B typ) : E[Γ₁] ⊢ A ≡ B typ := by
  induction h with
  | single hd =>
    obtain ⟨u, hd⟩ := hd
    exact .single ⟨u, ctxEquiv_toLeft hEq hd⟩
  | tail _ hd ih =>
    obtain ⟨u, hd⟩ := hd
    exact ih.trans (.single ⟨u, ctxEquiv_toLeft hEq hd⟩)

end Leap.SessionTheory
