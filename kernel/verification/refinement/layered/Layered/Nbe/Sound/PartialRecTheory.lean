import Layered.Nbe.Sound.UnitLikeTheory
import Metalean.Metatheory.Unique

/-!
# Partial Recursor Eta-Expansion + Iota: Metalean Opening & Closing Lemmas

Pure Metalean derived lemmas supporting interleaved open comparison (`MotivePartialRec`):
- `partialRec_base_close_fwd` / `partialRec_base_close_rev`: base-case closure using
  `Defeq.uniqTy` without requiring a separate final `conv_types(o_ty, s_ty)` check.
- `partialRec_step_open`: opening both `s : T_s` and `other : T_o` at a shared fresh variable
  `x : D_s` given `E[Γ] ⊢ D_o ≡ D_s typ`.
- `partialRec_step_close`: closing the inductive hypothesis at BOTH original types `T_o` and `T_s`
  via `Defeq.snocConvTy`, `TypeEq.forallE_dom`/`forallE_cod`, `Defeq.lamDF`, and `Defeq.eta`.
-/

set_option autoImplicit false

open Metalean

namespace Layered.Nbe.Sound

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- Base case (forward `conv other r`): from `o' : T_o`, `s' : T_s`, iota step `s' ≡ r' : T_s`,
and `o' ≡ r' : T_o`, derives `T_o ≡ T_s typ`, `o' ≡ s' : T_s`, and `o' ≡ s' : T_o`. -/
theorem partialRec_base_close_fwd (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {o' s' r' T_o T_s : Expr ζ ℓ n}
    (hIota : E[Γ] ⊢ s' ≡ r' : T_s)
    (hConv : E[Γ] ⊢ o' ≡ r' : T_o) :
    (E[Γ] ⊢ T_o ≡ T_s typ) ∧ (E[Γ] ⊢ o' ≡ s' : T_s) ∧ (E[Γ] ⊢ o' ≡ s' : T_o) := by
  have hTyEq : E[Γ] ⊢ T_o ≡ T_s typ := Defeq.uniqTy hE hΓ hConv.right hIota.right
  have ho_s_To : E[Γ] ⊢ o' ≡ s' : T_o := hConv.trans (hTyEq.symm.conv hIota.symm)
  exact ⟨hTyEq, hTyEq.conv ho_s_To, ho_s_To⟩

/-- Base case (reverse `conv r other`): from `o' : T_o`, `s' : T_s`, iota step `s' ≡ r' : T_s`,
and `r' ≡ o' : T_s`, derives `T_o ≡ T_s typ`, `o' ≡ s' : T_s`, and `o' ≡ s' : T_o`. -/
theorem partialRec_base_close_rev (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {o' s' r' T_o T_s : Expr ζ ℓ n}
    (ho : E[Γ] ⊢ o' : T_o)
    (hIota : E[Γ] ⊢ s' ≡ r' : T_s)
    (hConv : E[Γ] ⊢ r' ≡ o' : T_s) :
    (E[Γ] ⊢ T_o ≡ T_s typ) ∧ (E[Γ] ⊢ o' ≡ s' : T_s) ∧ (E[Γ] ⊢ o' ≡ s' : T_o) := by
  have hTyEq : E[Γ] ⊢ T_o ≡ T_s typ := Defeq.uniqTy hE hΓ ho hConv.right
  have ho_s_Ts : E[Γ] ⊢ o' ≡ s' : T_s := hConv.symm.trans hIota.symm
  exact ⟨hTyEq, ho_s_Ts, hTyEq.symm.conv ho_s_Ts⟩

/-- Opening step in `Γ.snoc D_s`: given `o' : Π D_o, B_o`, `s' : Π D_s, B_s`, and `D_o ≡ D_s typ`,
both weakened applications `o'.wk #last : B_o` and `s'.wk #last : B_s` are well-typed in `Γ.snoc D_s`. -/
theorem partialRec_step_open (hΓ : E[Γ] ⊢ ok)
    {uD uBo uBs : Level ℓ}
    {o' s' D_o D_s : Expr ζ ℓ n} {B_o B_s : Expr ζ ℓ (n + 1)}
    (hDo : E[Γ] ⊢ D_o : .sort uD)
    (hDs : E[Γ] ⊢ D_s : .sort uD)
    (hDomEq : E[Γ] ⊢ D_o ≡ D_s typ)
    (hBo : E[Γ.snoc D_o] ⊢ B_o : .sort uBo)
    (hBs : E[Γ.snoc D_s] ⊢ B_s : .sort uBs)
    (ho : E[Γ] ⊢ o' : .forallE D_o B_o)
    (hs : E[Γ] ⊢ s' : .forallE D_s B_s) :
    (E[Γ.snoc D_s] ⊢ ok) ∧
    (E[Γ.snoc D_s] ⊢ .app o'.wk (.var (Fin.last n)) : B_o) ∧
    (E[Γ.snoc D_s] ⊢ .app s'.wk (.var (Fin.last n)) : B_s) := by
  have hΓDs : E[Γ.snoc D_s] ⊢ ok := hΓ.snoc ⟨uD, hDs⟩
  have hsApp : E[Γ.snoc D_s] ⊢ .app s'.wk (.var (Fin.last n)) : B_s :=
    app_wk_last hΓ hDs hBs hs
  have hoAppDo : E[Γ.snoc D_o] ⊢ .app o'.wk (.var (Fin.last n)) : B_o :=
    app_wk_last hΓ hDo hBo ho
  have hoAppDs : E[Γ.snoc D_s] ⊢ .app o'.wk (.var (Fin.last n)) : B_o :=
    Defeq.snocConvTy hDomEq hoAppDo
  exact ⟨hΓDs, hoAppDs, hsApp⟩

/-- Closing step for `MotivePartialRec`: from domain equality `D_o ≡ D_s typ` in `Γ` and the
inductive hypothesis in `Γ.snoc D_s` (`B_o ≡ B_s typ` and `o'.wk #last ≡ s'.wk #last : B_s`),
closes back at BOTH original types `T_o` and `T_s`. -/
theorem partialRec_step_close
    {uDs uBs : Level ℓ}
    {o' s' T_o T_s D_o D_s : Expr ζ ℓ n} {B_o B_s : Expr ζ ℓ (n + 1)}
    (hTo : E[Γ] ⊢ T_o ≡ .forallE D_o B_o typ)
    (hTs : E[Γ] ⊢ T_s ≡ .forallE D_s B_s typ)
    (hDs : E[Γ] ⊢ D_s : .sort uDs)
    (hBs : E[Γ.snoc D_s] ⊢ B_s : .sort uBs)
    (hDomEq : E[Γ] ⊢ D_o ≡ D_s typ)
    (hCodEq : E[Γ.snoc D_s] ⊢ B_o ≡ B_s typ)
    (ho : E[Γ] ⊢ o' : T_o)
    (hs : E[Γ] ⊢ s' : T_s)
    (hAppEq : E[Γ.snoc D_s] ⊢
      .app o'.wk (.var (Fin.last n)) ≡ .app s'.wk (.var (Fin.last n)) : B_s) :
    (E[Γ] ⊢ T_o ≡ T_s typ) ∧ (E[Γ] ⊢ o' ≡ s' : T_s) ∧ (E[Γ] ⊢ o' ≡ s' : T_o) := by
  have hBoTyp : E[Γ.snoc D_s] ⊢ B_o typ := hCodEq.left
  obtain ⟨uBo, hBoDs⟩ := hBoTyp
  have hBoDo : E[Γ.snoc D_o] ⊢ B_o : .sort uBo := Defeq.snocConvTy hDomEq.symm hBoDs
  have hPiDom : E[Γ] ⊢ .forallE D_o B_o ≡ .forallE D_s B_o typ :=
    TypeEq.forallE_dom hDomEq hBoDo
  have hPiCod : E[Γ] ⊢ .forallE D_s B_o ≡ .forallE D_s B_s typ :=
    TypeEq.forallE_cod hDs hCodEq
  have hPiEq : E[Γ] ⊢ .forallE D_o B_o ≡ .forallE D_s B_s typ := hPiDom.trans hPiCod
  have hTyEq : E[Γ] ⊢ T_o ≡ T_s typ := hTo.trans (hPiEq.trans hTs.symm)
  have hoPiS : E[Γ] ⊢ o' : .forallE D_s B_s := (hTo.trans hPiEq).conv ho
  have hsPiS : E[Γ] ⊢ s' : .forallE D_s B_s := hTs.conv hs
  have heqPiS : E[Γ] ⊢ o' ≡ s' : .forallE D_s B_s :=
    pi_eta_eq hDs hBs hoPiS hsPiS hAppEq
  have heqTs : E[Γ] ⊢ o' ≡ s' : T_s := hTs.symm.conv heqPiS
  exact ⟨hTyEq, heqTs, hTyEq.symm.conv heqTs⟩

end Layered.Nbe.Sound
