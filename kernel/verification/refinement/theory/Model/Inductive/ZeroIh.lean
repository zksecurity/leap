module

public import Model.Inductive.ZeroRank
public import Metalean.Metatheory.Injectivity
import Metalean.Semantics.Inversion

/-!
# Auxiliary IH slots and backed recursive edges (`Model.Inductive.ZeroIh`)

Exports for `NestedZeroGraph`:
1. `block_haux`: `StateEqNoRec` between `nestedStates a` and `NestedState.ofAux (blockOf …) a`.
2. `recBacked_of_matched`: a matched native recursive field of an auxiliary family member is backed
   by an `(M8)` IH slot of the container.
3. `zero_ihChild`: every `(M8)` IH slot of `blockOf` matches an ordinary child or native recursive
   field of its auxiliary container state.
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr CtorEv)

/-! ### 1. `block_haux` -/

/-- `nestedStates a` is `StateEqNoRec`-equivalent to `NestedState.ofAux (blockOf …) a`. -/
theorem block_haux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin (blockSig P b syn bev).nnested) :
    StateEqNoRec P.E (blockOf P b syn bev)
      (nestedStates P b syn bev a)
      (NestedState.ofAux (blockOf P b syn bev) a) :=
  StateEqNoRec.of_eq rfl (nestedStates_paramsTyping P b syn bev a)

/-! ### 2. Π-inductive injectivity in any well-formed environment (`EnvWF`) -/

section PiIndInjectivity

open CoherentShape CodeAssignment

theorem typeEq_ind_forallE_absurd {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {t₁ : Expr ζ ℓ n} {t₁' : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (h : E[Δ] ⊢ .ind η s ls ps is ≡ .forallE t₁ t₁' typ) : False := by
  have ⟨_, hl⟩ := h.left
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht₁⟩, ⟨_, ht₁'⟩⟩ := hr.forallE_inv
  have hB := hE.inductiveWF η
  have hI := IndTyping.ofTyping (Γ₁ := ⟨Δ, hΔ⟩) hB hl
  have heq := h.rawInterpret_eq hΔ hE
  have hp : ((piAtom (Ty.pairOfTyping (⟨Δ, hΔ⟩ : CtxCat E ℓ).as ht₁ ht₁')) ∈
      ((rawInterpret (piLimit E ℓ) (⟨Δ, hΔ⟩ : CtxCat E ℓ) (.forallE t₁ t₁')).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [rawInterpret_forallE _ ht₁ ht₁', RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← heq, rawInterpret_ind_typed _ hI hB, RawFamily.ind_value] at hp
  obtain ⟨_, _, hle⟩ := hp
  cases hle with
  | collapse hc => nomatch hc

private theorem typeEq_ind_inj {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
    {ι₁ ι₂ : IndSig} {η₁ : Head ζ (.inductive ι₁)} {η₂ : Head ζ (.inductive ι₂)}
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
    {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
    {ps₁ : Fin ι₁.nparams → Expr ζ ℓ n} {ps₂ : Fin ι₂.nparams → Expr ζ ℓ n}
    {is₁ : Fin (ι₁.nindices s₁) → Expr ζ ℓ n} {is₂ : Fin (ι₂.nindices s₂) → Expr ζ ℓ n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (h : E[Δ] ⊢ .ind η₁ s₁ ls₁ ps₁ is₁ ≡ .ind η₂ s₂ ls₂ ps₂ is₂ typ) :
    ∃ (hι : ι₁ = ι₂) (_ : HEq η₁ η₂) (_ : HEq s₁ s₂),
      HEq ls₁ ls₂ ∧
      (∀ p : Fin ι₁.nparams, ∃ T, E[Δ] ⊢ ps₁ p ≡ ps₂ (p.cast (congrArg IndSig.nparams hι)) : T) ∧
      (∀ (i : Fin (ι₁.nindices s₁)) (hidx : ι₁.nindices s₁ = ι₂.nindices s₂),
        ∃ T, E[Δ] ⊢ is₁ i ≡ is₂ (i.cast hidx) : T) := by
  have ⟨_, hl⟩ := h.left
  have ⟨_, hr⟩ := h.right
  have hB₁ := hE.inductiveWF η₁
  have hB₂ := hE.inductiveWF η₂
  have hI₁ := IndTyping.ofTyping (Γ₁ := ⟨Δ, hΔ⟩) hB₁ hl
  have hI₂ := IndTyping.ofTyping (Γ₁ := ⟨Δ, hΔ⟩) hB₂ hr
  have heq := h.rawInterpret_eq hΔ hE
  rw [rawInterpret_ind_typed _ hI₁ hB₁, rawInterpret_ind_typed _ hI₂ hB₂,
    RawFamily.ind_value, RawFamily.ind_value] at heq
  have hcode := RawValue.code_eq_of_ind_eq heq
  rw [IndCode.map_hom_id, IndCode.map_hom_id] at hcode
  dsimp only [IndTyping.code] at hcode
  simp only [IndCode.mk.injEq] at hcode
  obtain ⟨hι, hη, hs, hls, hps, his⟩ := hcode
  subst hι
  cases hη
  cases hs
  refine ⟨rfl, HEq.rfl, HEq.rfl, hls,
    fun p => ⟨_, (Quotient.exact (congrFun (eq_of_heq hps) p)).2⟩,
    fun i _ => ⟨_, (Quotient.exact (congrFun (eq_of_heq his) i)).2⟩⟩

/-- Binder-by-binder `TypeEq` agreement between two telescopes in `E` at `.all`. -/
def TeleEqAll {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat}
    (Γ : Ctx ζ ℓ 0 n) (Δ₁ Δ₂ : Ctx ζ ℓ n m) : Prop :=
  Tele.Forall₂ (fun Δ₁' _ A B => E[Γ ++ Δ₁'] ⊢ A ≡ B typ) Δ₁ Δ₂

theorem expr_rename_cast_rfl_zi {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.rename (Fin.cast (rfl : n = n)) = e :=
  Expr.rename_id e

theorem tele_nil_of_eq_zi {ζ : Sigs} {ℓ n : Nat} (Δ : Ctx ζ ℓ n n) : Δ = .nil := by
  cases Δ with
  | nil => rfl
  | snoc Δ₀ _ => have hlt := Tele.le Δ₀; omega

theorem tele_cons_decomp_zi {ζ : Sigs} {ℓ n : Nat} :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ n (n + (k + 1))),
      ∃ (A : Expr ζ ℓ n) (Δ' : Ctx ζ ℓ (n + 1) (n + 1 + k)),
        Δ = ((Ctx.nil.snoc A) ++ Δ').castEnd (by omega) := by
  intro k
  induction k with
  | zero =>
    intro Δ
    cases Δ with
    | snoc Δ₀ A =>
      have h0 : Δ₀ = .nil := tele_nil_of_eq_zi Δ₀
      subst h0
      exact ⟨A, .nil, rfl⟩
  | succ k ih =>
    intro Δ
    cases Δ with
    | snoc Δ₀ B =>
      obtain ⟨A, Δ', hΔ⟩ := ih Δ₀
      have hEq1 : n + (k + 1) = n + 1 + k := by omega
      refine ⟨A, Δ'.snoc (B.rename (Fin.cast hEq1)), ?_⟩
      subst hΔ
      have hcast : ∀ {a b : Nat} (hab : a = b) (G : Ctx ζ ℓ n a) (X : Expr ζ ℓ a),
          Ctx.snoc (G.castEnd hab) (X.rename (Fin.cast hab)) =
            (Ctx.snoc G X).castEnd (congrArg (· + 1) hab) := by
        intro a b hab G X; subst hab; exact congrArg (Ctx.snoc G) (expr_rename_cast_rfl_zi X)
      have h1 := hcast hEq1.symm ((Ctx.nil.snoc A) ++ Δ') (B.rename (Fin.cast hEq1))
      rw [Expr.rename_rename] at h1
      have hid : B.rename (Ren.comp (Fin.cast hEq1.symm) (Fin.cast hEq1)) = B := by
        have hcomp : Ren.comp (Fin.cast hEq1.symm) (Fin.cast hEq1) = Ren.id := by
          funext v; apply Fin.ext; rfl
        rw [hcomp, Expr.rename_id]
      rw [hid] at h1
      exact h1

theorem pi_castEnd_zi {ζ : Sigs} {ℓ a b b' : Nat} (h : b = b')
    (Δ : Ctx ζ ℓ a b) (e : Expr ζ ℓ b') :
    Ctx.pi e (Δ.castEnd h) = Ctx.pi (e.rename (Fin.cast h.symm)) Δ := by
  subst h; exact congrArg (Ctx.pi · Δ) (expr_rename_cast_rfl_zi e).symm

theorem pi_snoc_append_zi {ζ : Sigs} {ℓ n m : Nat} (A : Expr ζ ℓ n)
    (Δ : Ctx ζ ℓ (n + 1) m) (e : Expr ζ ℓ m) :
    Ctx.pi e ((Ctx.nil.snoc A) ++ Δ) = .forallE A (Ctx.pi e Δ) := by
  induction Δ with
  | nil => rfl
  | snoc Δ' B ih => exact ih (.forallE B e)

private theorem teleEqAll_cons {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A₁ A₂ : Expr ζ ℓ n} (hA : E[Γ] ⊢ A₁ ≡ A₂ typ) :
    ∀ {m : Nat} {Δ₁ Δ₂ : Ctx ζ ℓ (n + 1) m},
      TeleEqAll E (Γ.snoc A₁) Δ₁ Δ₂ →
      TeleEqAll E Γ ((Ctx.nil.snoc A₁) ++ Δ₁) ((Ctx.nil.snoc A₂) ++ Δ₂)
  | _, .nil, .nil, .nil => .snoc .nil hA
  | _, .snoc Δ₁' B₁, .snoc Δ₂' B₂, .snoc hrest hB => by
    have ih := teleEqAll_cons hA hrest
    refine .snoc ih ?_
    change E[Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁')] ⊢ B₁ ≡ B₂ typ
    have happ : Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁') = (Γ.snoc A₁) ++ Δ₁' := by
      rw [← Tele.append_assoc]; rfl
    rwa [happ]

private theorem teleEqAll_castEnd_zi {ζ : Sigs} {E : Env ζ} {ℓ n a b : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hab : a = b) (D₁ D₂ : Ctx ζ ℓ n a)
    (hD : TeleEqAll E Γ D₁ D₂) : TeleEqAll E Γ (D₁.castEnd hab) (D₂.castEnd hab) := by
  subst hab; exact hD

private theorem ctxWF_castEnd_zi {ζ : Sigs} {E : Env ζ} {ℓ n a b : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hab : a = b) (D₁ : Ctx ζ ℓ n a)
    (hok : E[Γ ++ D₁] ⊢ ok) : E[Γ ++ D₁.castEnd hab] ⊢ ok := by
  subst hab; exact hok

private theorem typeEq_castEnd_zi {ζ : Sigs} {E : Env ζ} {ℓ n a b : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hab : a = b) (D₁ : Ctx ζ ℓ n a) (e₁ e₂ : Expr ζ ℓ b)
    (hte : E[Γ ++ D₁] ⊢ e₁.rename (Fin.cast hab.symm) ≡ e₂.rename (Fin.cast hab.symm) typ) :
    E[Γ ++ D₁.castEnd hab] ⊢ e₁ ≡ e₂.rename (Fin.cast rfl) typ := by
  subst hab
  rw [expr_rename_cast_rfl_zi, expr_rename_cast_rfl_zi] at hte
  rwa [expr_rename_cast_rfl_zi]

private theorem pi_ind_typeEq_inv_step_zi {ζ : Sigs} {E : Env ζ} {ℓ k₁' k₂' n : Nat} (hE : EnvWF E)
    {Γ : Ctx ζ ℓ 0 n} (A₁ : Expr ζ ℓ n) (Δ₁' : Ctx ζ ℓ (n + 1) (n + 1 + k₁'))
    (A₂ : Expr ζ ℓ n) (Δ₂' : Ctx ζ ℓ (n + 1) (n + 1 + k₂'))
    {h1 : n + 1 + k₁' = n + (k₁' + 1)} {h2 : n + 1 + k₂' = n + (k₂' + 1)}
    {ι₁ ι₂ : IndSig} {η₁ : Head ζ (.inductive ι₁)} {η₂ : Head ζ (.inductive ι₂)}
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
    {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
    {ps₁ : Fin ι₁.nparams → Expr ζ ℓ (n + (k₁' + 1))} {ps₂ : Fin ι₂.nparams → Expr ζ ℓ (n + (k₂' + 1))}
    {is₁ : Fin (ι₁.nindices s₁) → Expr ζ ℓ (n + (k₁' + 1))} {is₂ : Fin (ι₂.nindices s₂) → Expr ζ ℓ (n + (k₂' + 1))}
    (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ Ctx.pi (Expr.ind η₁ s₁ ls₁ ps₁ is₁) (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1) ≡
      Ctx.pi (Expr.ind η₂ s₂ ls₂ ps₂ is₂) (((Ctx.nil.snoc A₂) ++ Δ₂').castEnd h2) typ) :
    (E[Γ] ⊢ A₁ ≡ A₂ typ) ∧
    (E[Γ.snoc A₁] ⊢ ok) ∧
    (E[Γ.snoc A₁] ⊢ Ctx.pi (Expr.ind η₁ s₁ ls₁ (fun q => (ps₁ q).rename (Fin.cast h1.symm))
        (fun i => (is₁ i).rename (Fin.cast h1.symm))) Δ₁' ≡
      Ctx.pi (Expr.ind η₂ s₂ ls₂ (fun q => (ps₂ q).rename (Fin.cast h2.symm))
        (fun i => (is₂ i).rename (Fin.cast h2.symm))) Δ₂' typ) := by
  have hL := (pi_castEnd_zi h1 ((Ctx.nil.snoc A₁) ++ Δ₁') (Expr.ind η₁ s₁ ls₁ ps₁ is₁)).trans
    (pi_snoc_append_zi A₁ Δ₁' _)
  have hR := (pi_castEnd_zi h2 ((Ctx.nil.snoc A₂) ++ Δ₂') (Expr.ind η₂ s₂ ls₂ ps₂ is₂)).trans
    (pi_snoc_append_zi A₂ Δ₂' _)
  have h' : E[Γ] ⊢ .forallE A₁ (Ctx.pi ((Expr.ind η₁ s₁ ls₁ ps₁ is₁).rename (Fin.cast h1.symm)) Δ₁') ≡
      .forallE A₂ (Ctx.pi ((Expr.ind η₂ s₂ ls₂ ps₂ is₂).rename (Fin.cast h2.symm)) Δ₂') typ :=
    hL ▸ hR ▸ h
  obtain ⟨hA, hbody⟩ := TypeEq.forallE_inj hE hΓ h'
  exact ⟨hA, .snoc hΓ hA.left, hbody⟩

private theorem pi_ind_typeEq_inv_reassemble_zi {ζ : Sigs} {E : Env ζ} {ℓ k₁' n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (A₁ : Expr ζ ℓ n) (Δ₁' : Ctx ζ ℓ (n + 1) (n + 1 + k₁'))
    (A₂ : Expr ζ ℓ n) (Δ₂' : Ctx ζ ℓ (n + 1) (n + 1 + k₁'))
    {h1 : n + 1 + k₁' = n + (k₁' + 1)}
    {ι₁ ι₂ : IndSig} {η₁ : Head ζ (.inductive ι₁)} {η₂ : Head ζ (.inductive ι₂)}
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
    {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
    {ps₁ : Fin ι₁.nparams → Expr ζ ℓ (n + (k₁' + 1))} {ps₂ : Fin ι₂.nparams → Expr ζ ℓ (n + (k₁' + 1))}
    {is₁ : Fin (ι₁.nindices s₁) → Expr ζ ℓ (n + (k₁' + 1))} {is₂ : Fin (ι₂.nindices s₂) → Expr ζ ℓ (n + (k₁' + 1))}
    (hA : E[Γ] ⊢ A₁ ≡ A₂ typ)
    (htele' : TeleEqAll E (Γ.snoc A₁) Δ₁' (Δ₂'.castEnd (congrArg ((n + 1) + ·) rfl)))
    (hΓ' : E[(Γ.snoc A₁) ++ Δ₁'] ⊢ ok)
    (hind' : E[(Γ.snoc A₁) ++ Δ₁'] ⊢
      Expr.ind η₁ s₁ ls₁ (fun q => (ps₁ q).rename (Fin.cast h1.symm)) (fun i => (is₁ i).rename (Fin.cast h1.symm)) ≡
      (Expr.ind η₂ s₂ ls₂ (fun q => (ps₂ q).rename (Fin.cast h1.symm)) (fun i => (is₂ i).rename (Fin.cast h1.symm))).rename
        (Fin.cast (congrArg ((n + 1) + ·) rfl)) typ) :
    TeleEqAll E Γ (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1)
      ((((Ctx.nil.snoc A₂) ++ Δ₂').castEnd h1).castEnd (congrArg (n + ·) rfl)) ∧
    (E[Γ ++ (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1)] ⊢ ok) ∧
    (E[Γ ++ (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1)] ⊢ Expr.ind η₁ s₁ ls₁ ps₁ is₁ ≡
      (Expr.ind η₂ s₂ ls₂ ps₂ is₂).rename (Fin.cast (congrArg (n + ·) rfl)) typ) := by
  have hApp : Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁') = (Γ.snoc A₁) ++ Δ₁' := by
    rw [← Tele.append_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · exact teleEqAll_castEnd_zi h1 _ _ (teleEqAll_cons hA htele')
  · exact ctxWF_castEnd_zi h1 ((Ctx.nil.snoc A₁) ++ Δ₁') (by rwa [hApp])
  · apply typeEq_castEnd_zi h1 ((Ctx.nil.snoc A₁) ++ Δ₁')
    rw [hApp]
    rw [expr_rename_cast_rfl_zi] at hind'
    exact hind'

private theorem pi_ind_typeEq_inv {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (hE : EnvWF E) :
    ∀ {k₁ k₂ n : Nat} {Γ : Ctx ζ ℓ 0 n}
      (Δ₁ : Ctx ζ ℓ n (n + k₁)) (Δ₂ : Ctx ζ ℓ n (n + k₂))
      {ι₁ ι₂ : IndSig} {η₁ : Head ζ (.inductive ι₁)} {η₂ : Head ζ (.inductive ι₂)}
      {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
      {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
      {ps₁ : Fin ι₁.nparams → Expr ζ ℓ (n + k₁)} {ps₂ : Fin ι₂.nparams → Expr ζ ℓ (n + k₂)}
      {is₁ : Fin (ι₁.nindices s₁) → Expr ζ ℓ (n + k₁)} {is₂ : Fin (ι₂.nindices s₂) → Expr ζ ℓ (n + k₂)},
      (E[Γ] ⊢ ok) →
      (E[Γ] ⊢ Ctx.pi (Expr.ind η₁ s₁ ls₁ ps₁ is₁) Δ₁ ≡ Ctx.pi (Expr.ind η₂ s₂ ls₂ ps₂ is₂) Δ₂ typ) →
      ∃ (hk : k₁ = k₂),
        TeleEqAll E Γ Δ₁ (Δ₂.castEnd (congrArg (n + ·) hk.symm)) ∧
        (E[Γ ++ Δ₁] ⊢ ok) ∧
        (E[Γ ++ Δ₁] ⊢ Expr.ind η₁ s₁ ls₁ ps₁ is₁ ≡
          (Expr.ind η₂ s₂ ls₂ ps₂ is₂).rename (Fin.cast (congrArg (n + ·) hk.symm)) typ) := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ n Γ Δ₁ Δ₂ ι₁ ι₂ η₁ η₂ s₁ s₂ ls₁ ls₂ ps₁ ps₂ is₁ is₂ hΓ h
    have hΔ₁ : Δ₁ = .nil := tele_nil_of_eq_zi Δ₁
    subst hΔ₁
    cases k₂ with
    | zero =>
      have hΔ₂ : Δ₂ = .nil := tele_nil_of_eq_zi Δ₂
      subst hΔ₂
      refine ⟨rfl, .nil, hΓ, ?_⟩
      rwa [expr_rename_cast_rfl_zi]
    | succ k₂' =>
      obtain ⟨A₂, Δ₂', rfl⟩ := tele_cons_decomp_zi Δ₂
      rw [pi_castEnd_zi, pi_snoc_append_zi] at h
      exact False.elim (typeEq_ind_forallE_absurd hE hΓ h)
  | succ k₁' ih =>
    intro k₂ n Γ Δ₁ Δ₂ ι₁ ι₂ η₁ η₂ s₁ s₂ ls₁ ls₂ ps₁ ps₂ is₁ is₂ hΓ h
    obtain ⟨A₁, Δ₁', rfl⟩ := tele_cons_decomp_zi Δ₁
    cases k₂ with
    | zero =>
      have hΔ₂ : Δ₂ = .nil := tele_nil_of_eq_zi Δ₂
      subst hΔ₂
      rw [pi_castEnd_zi, pi_snoc_append_zi] at h
      exact False.elim (typeEq_ind_forallE_absurd hE hΓ h.symm)
    | succ k₂' =>
      obtain ⟨A₂, Δ₂', rfl⟩ := tele_cons_decomp_zi Δ₂
      obtain ⟨hA, hΓA, hbody⟩ := pi_ind_typeEq_inv_step_zi hE A₁ Δ₁' A₂ Δ₂' hΓ h
      obtain ⟨hk', htele', hΓ', hind'⟩ := ih Δ₁' Δ₂' hΓA hbody
      subst hk'
      exact ⟨rfl, pi_ind_typeEq_inv_reassemble_zi A₁ Δ₁' A₂ Δ₂' hA htele' hΓ' hind'⟩

theorem teleWF_of_teleEqAll_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ₀ ℓ₁ n₀ m : Nat} {Γ₀ : Ctx ζ₀ ℓ₀ 0 n₀} (ls : Fin ℓ₀ → Level ℓ₁)
    {Δ₁ Δ₂ : Ctx ζ₀ ℓ₀ n₀ m} (h : TeleEqAll E₀ Γ₀ Δ₁ Δ₂) :
    TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True)
      ((Ctx.map (.step .refl) Γ₀){ls}) ((Ctx.map (.step .refl) Δ₁){ls}) := by
  induction h with
  | nil => exact .nil
  | snoc _ hB ih =>
    have hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
        .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)) := fun _ _ _ => trivial
    have hB1 := (TypeEqR.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) hMaps hB).instLevel ls
    rw [Ctx.map_append, Ctx.instL_append] at hB1
    obtain ⟨u, hu⟩ := hB1.left
    exact .snoc ih ⟨u, trivial, hu⟩

/-- Transport `TeleEqAll` in `E₀` at `.all` into `TeleEqNoRec` in `E₀.snoc (.inductive I)` along
`instLevel ls` and `SubstWFR σ`. -/
theorem teleEqAll_to_teleEqNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ₀ ℓ₁ n₀ n₁ : Nat} {Γ₀ : Ctx ζ₀ ℓ₀ 0 n₀} {Γ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₁ 0 n₁}
    (ls : Fin ℓ₀ → Level ℓ₁) {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ₁ n₀ n₁}
    (hσ : (E₀.snoc (.inductive I))[Γ₁] ⊢[.noRec] σ ⊣ (Γ₀.map (.step .refl)){ls}) :
    ∀ {k : Nat} {Δ₁ Δ₂ : Ctx ζ₀ ℓ₀ n₀ (n₀ + k)},
      TeleEqAll E₀ Γ₀ Δ₁ Δ₂ →
      TeleEqNoRec E₀ I Γ₁
        (Ctx.substN σ k ((Δ₁.map (.step .refl)){ls}))
        (Ctx.substN σ k ((Δ₂.map (.step .refl)){ls})) := by
  intro k
  induction k with
  | zero =>
    intro Δ₁ Δ₂ h
    have h1 : Δ₁ = .nil := tele_nil_of_eq_zi Δ₁
    have h2 : Δ₂ = .nil := tele_nil_of_eq_zi Δ₂
    subst h1; subst h2; exact .nil
  | succ k ih =>
    intro Δ₁ Δ₂ h
    cases Δ₁ with
    | snoc Δ₁' A₁ =>
      cases Δ₂ with
      | snoc Δ₂' A₂ =>
        cases h with
        | snoc hrest hA =>
          refine .snoc (ih hrest) ?_
          have hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
              .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)) := fun _ _ _ => trivial
          have hA1 := (TypeEqR.map (Env.Prefix.step (entry := .inductive I) .refl) hMaps hA).instLevel ls
          rw [Ctx.map_append, Ctx.instL_append] at hA1
          have hTeleWF : TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True)
              ((Ctx.map (.step .refl) Γ₀){ls}) ((Ctx.map (.step .refl) Δ₁'){ls}) :=
            teleWF_of_teleEqAll_zi ls hrest
          have hLift := SubstWFR.liftN hTeleWF hσ
          exact hA1.substitution hLift

end PiIndInjectivity

/-! ### 3. `recBacked_of_matched` -/

section RecBacked

/-- Syntactic peeled head of an `OpenTerm`, mirroring `DExpr.peeledHead`. -/
private def openTermPeeledHead : OpenTerm → Option SessionHead
  | .pi _ b => openTermPeeledHead b
  | e => match e.spine.1 with
    | .const hd _ => some hd
    | _ => none

private theorem openTermPeeledHead_toClosedDExpr_spine :
    ∀ {x : OpenTerm} {dx : DExpr SessionHead},
      OpenTerm.toClosedDExpr x = some dx →
      (match x.spine.1 with | .const hd _ => some hd | _ => none) =
      (match dx.spine.1 with | .const hd _ => some hd | _ => none)
  | .app f' a', dx, hx => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨df, hf, _, _, rfl⟩ := hx
    simpa [OpenTermH.spine, DExpr.spine] using openTermPeeledHead_toClosedDExpr_spine hf
  | .const hd us, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at hx; subst hx; rfl
  | .bound _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at hx; subst hx; rfl
  | .free _, _, hx => by simp [OpenTerm.toClosedDExpr] at hx
  | .sort _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at hx; subst hx; rfl
  | .lam _ _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx; rfl
  | .pi _ _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx; rfl
  | .letE _ _ _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hx; rfl
  | .proj _ _ _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl
  | .natLit _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at hx; subst hx; rfl
  | .strLit _, dx, hx => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at hx; subst hx; rfl

private theorem openTermPeeledHead_toClosedDExpr :
    ∀ (e : OpenTerm) (d : DExpr SessionHead),
      OpenTerm.toClosedDExpr e = some d →
      openTermPeeledHead e = DExpr.peeledHead d := by
  intro e
  induction e with
  | pi A B _ ihB =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, dB, hB, rfl⟩ := h
    exact ihB dB hB
  | app f a _ _ =>
    intro d h
    have hne : DExpr.peeledHead d = (match d.spine.1 with | .const hd _ => some hd | _ => none) := by
      simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; rfl
    rw [hne]; exact openTermPeeledHead_toClosedDExpr_spine h
  | const hd us =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at h; subst h; rfl
  | bound _ =>
    intro d h; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at h; subst h; rfl
  | free _ => intro _ h; simp [OpenTerm.toClosedDExpr] at h
  | sort _ =>
    intro d h; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at h; subst h; rfl
  | lam _ _ _ _ =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  | letE _ _ _ _ _ _ =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
  | proj _ _ _ _ =>
    intro d h
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; rfl
  | natLit _ =>
    intro d h; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at h; subst h; rfl
  | strLit _ =>
    intro d h; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at h; subst h; rfl

private theorem openTermPeeledHead_mapVars_const {hd : SessionHead} {onB onF : Nat → Nat → OpenTerm} :
    ∀ (e : OpenTerm) (d : Nat),
      openTermPeeledHead e = some hd →
      openTermPeeledHead (e.mapVars onB onF d) = some hd := by
  intro e
  induction e with
  | pi A B _ ihB => intro d h; exact ihB (d + 1) h
  | app f a _ _ =>
    intro d h
    have hsp : ∀ (x : OpenTerm) (d' : Nat),
        (match x.spine.1 with | .const h' _ => some h' | _ => none) = some hd →
        (match (x.mapVars onB onF d').spine.1 with | .const h' _ => some h' | _ => none) = some hd := by
      intro x; induction x with
      | app f' a' ihf _ =>
        intro d' hx; simpa [OpenTermH.mapVars, OpenTermH.spine] using ihf d' hx
      | const h' us => intro d' hx; simpa [OpenTermH.mapVars, OpenTermH.spine] using hx
      | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
        intro d' hx; simp [OpenTermH.spine] at hx
    exact hsp (.app f a) d h
  | const h' us => intro d h; exact h
  | bound _ | free _ | sort _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    intro d h; simp [openTermPeeledHead, OpenTermH.spine] at h

private theorem openTermPeeledHead_mapVars_inv {hd : SessionHead} {onB onF : Nat → Nat → OpenTerm}
    (hB : ∀ d i, openTermPeeledHead (onB d i) = none ∧ (match (onB d i).spine.1 with | .const _ _ => False | _ => True))
    (hF : ∀ d x, openTermPeeledHead (onF d x) = none ∧ (match (onF d x).spine.1 with | .const _ _ => False | _ => True)) :
    ∀ (e : OpenTerm) (d : Nat),
      openTermPeeledHead (e.mapVars onB onF d) = some hd →
      openTermPeeledHead e = some hd := by
  have hsp : ∀ (y : OpenTerm) (d' : Nat),
      (match (y.mapVars onB onF d').spine.1 with | .const h' _ => some h' | _ => none) = some hd →
      (match y.spine.1 with | .const h' _ => some h' | _ => none) = some hd := by
    intro y; induction y with
    | app f' a' ihf _ =>
      intro d' hy; exact ihf d' hy
    | const h' us => intro d' hy; exact hy
    | bound i =>
      intro d' hy
      have h1 := (hB d' i).2
      dsimp only [OpenTermH.mapVars] at hy
      cases hs : (onB d' i).spine.1 <;> rw [hs] at hy h1
      · cases hy
      · cases hy
      · cases hy
      · exact h1.elim
      · cases hy
      · cases hy
      · cases hy
      · cases hy
      · cases hy
      · cases hy
      · cases hy
    | free x =>
      intro d' hy
      have h1 := (hF d' x).2
      dsimp only [OpenTermH.mapVars] at hy
      cases hs : (onF d' x).spine.1 <;> rw [hs] at hy h1
      · cases hy
      · cases hy
      · cases hy
      · exact h1.elim
      · cases hy
      · cases hy
      · cases hy
      · cases hy
      · cases hy
      · cases hy
      · cases hy
    | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      intro d' hy; simp [OpenTermH.mapVars, OpenTermH.spine] at hy
  intro e
  induction e with
  | pi A B _ ihB => intro d h; exact ihB (d + 1) h
  | app f a _ _ => intro d h; exact hsp (.app f a) d h
  | const h' us => intro d h; exact h
  | bound i =>
    intro d h; dsimp only [OpenTermH.mapVars] at h; rw [(hB d i).1] at h; cases h
  | free x =>
    intro d h; dsimp only [OpenTermH.mapVars] at h; rw [(hF d x).1] at h; cases h
  | sort _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    intro d h; simp [openTermPeeledHead, OpenTermH.mapVars, OpenTermH.spine] at h

private theorem openTermPeeledHead_abstractAt_inv {hd : SessionHead} {x : Nat}
    (e : OpenTerm) (d : Nat) (h : openTermPeeledHead (e.abstractAt x d) = some hd) :
    openTermPeeledHead e = some hd :=
  openTermPeeledHead_mapVars_inv (fun _ _ => ⟨rfl, trivial⟩)
    (fun d' z => by by_cases hzx : z = x <;> simp [hzx, openTermPeeledHead, OpenTermH.spine]) e d h

private theorem piDomAt_abstractAt_inv {i : Nat} :
    ∀ (m : Nat) (e : OpenTerm) (d : Nat) {D : OpenTerm},
      (e.abstractAt i d).piDomAt m = some D →
      ∃ D₀, e.piDomAt m = some D₀ ∧ D₀.abstractAt i (d + m) = D := by
  intro m; induction m with
  | zero =>
    intro e d D h
    cases e with
    | pi t b =>
      simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomAt, Option.some.injEq] at h
      exact ⟨t, rfl, h⟩
    | free z => by_cases hzi : z = i <;> simp [OpenTermH.abstractAt, OpenTermH.mapVars, hzi, OpenTermH.piDomAt] at h
    | _ => simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomAt] at h
  | succ m' ihm =>
    intro e d D h
    cases e with
    | pi t b =>
      simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomAt] at h
      obtain ⟨D₀, h1, h2⟩ := ihm b (d + 1) h
      exact ⟨D₀, h1, by rwa [show d + 1 + m' = d + (m' + 1) by omega] at h2⟩
    | free z => by_cases hzi : z = i <;> simp [OpenTermH.abstractAt, OpenTermH.mapVars, hzi, OpenTermH.piDomAt] at h
    | _ => simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomAt] at h

private theorem piDomAt_abstractAt_fwd {i : Nat} :
    ∀ (m : Nat) (e : OpenTerm) (d : Nat) (D₀ : OpenTerm),
      e.piDomAt m = some D₀ → (e.abstractAt i d).piDomAt m = some (D₀.abstractAt i (d + m)) := by
  intro m; induction m with
  | zero =>
    intro e d D₀ h
    cases e with
    | pi t b => simp only [OpenTermH.piDomAt, Option.some.injEq] at h; subst h; rfl
    | _ => simp [OpenTermH.piDomAt] at h
  | succ m' ihm =>
    intro e d D₀ h
    cases e with
    | pi t b =>
      have h1 := ihm b (d + 1) D₀ h
      rwa [show d + 1 + m' = d + (m' + 1) by omega] at h1
    | _ => simp [OpenTermH.piDomAt] at h

private theorem openTermPeeledHead_bindRaw_piDomAt {hd : SessionHead} :
    ∀ (bs : List OpenBinderT) (ret : OpenTerm) (k : Nat) (hk : k < bs.length) {D : OpenTerm},
      (OpenTermH.bindRaw false bs ret).piDomAt k = some D →
      openTermPeeledHead D = some hd →
      openTermPeeledHead (bs[k]'hk).2 = some hd
  | [], _, _, hk, _, _, _ => by cases hk
  | (i, A) :: bs, ret, 0, _, D, hD, hhd => by
    simp only [OpenTermH.bindRaw] at hD
    cases hD
    exact hhd
  | (i, A) :: bs, ret, k + 1, hk, D, hD, hhd => by
    simp only [OpenTermH.bindRaw] at hD
    obtain ⟨D₀, hD₀, rfl⟩ := piDomAt_abstractAt_inv k (OpenTermH.bindRaw false bs ret) 0 hD
    exact openTermPeeledHead_bindRaw_piDomAt bs ret k (Nat.lt_of_succ_lt_succ hk) hD₀
      (openTermPeeledHead_abstractAt_inv D₀ (0 + k) hhd)

private theorem exposeStepT_not_of_peeledHead {rows₀ : List Row} {hd : SessionHead}
    (hneutral : ∀ r ∈ rows₀, hd ≠ .name r.name) :
    ∀ {x y : OpenTerm}, openTermPeeledHead x = some hd → ExposeStepT rows₀ x y → False := by
  intro x y hhd hstep
  have hnotPi : ∀ (A B : OpenTerm), ExposeStepT rows₀ (.pi A B) y → False := by
    intro A B hs
    cases hs with
    | select h _ | receiver h _ => cases h
    | head hs =>
      rcases hs with ⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, hsp, _⟩ |
          ⟨_, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _⟩ <;>
        simp [OpenTermH.spine] at hsp
  cases x with
  | pi A B => exact hnotPi A B hstep
  | _ =>
    simp only [openTermPeeledHead] at hhd
    cases hstep with
    | select hp _ | receiver hp _ => rw [hp] at hhd; cases hhd
    | head hstep =>
      rcases hstep with ⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, hsp, _⟩ |
          ⟨n, us, rest, r, v, hdef, V', hsp, hr, hnm, _, _, _, _, _, _⟩
      · rw [hsp] at hhd; cases hhd
      · rw [hsp] at hhd; cases hhd
      · rw [hsp] at hhd
        simp only [Option.some.injEq] at hhd
        subst hnm
        exact hneutral r hr hhd.symm

private theorem fieldWalk_peeledHead_preserved {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {hd : SessionHead}
    (hneutral : ∀ r ∈ rows₀, hd ≠ .name r.name)
    {x z : OpenTerm} {bs : List OpenBinderT}
    (hw : FieldWalkT rows₀ Avoid Indep unary binary x bs z)
    (hhd : openTermPeeledHead x = some hd) :
    openTermPeeledHead z = some hd := by
  induction hw with
  | done => exact hhd
  | expose hstep _ _ => exact False.elim (exposeStepT_not_of_peeledHead hneutral hhd hstep)
  | peel _ _ _ _ ih =>
    exact ih (openTermPeeledHead_mapVars_const _ 0 hhd)

private theorem openTerm_mentions_of_peeledHead {active : List SessionHead} {hd : SessionHead}
    (hmem : hd ∈ active) :
    ∀ {e : OpenTerm}, openTermPeeledHead e = some hd → OpenTerm.mentions active e = true
  | .pi A B, h => by
    have hB : OpenTerm.mentions active B = true := openTerm_mentions_of_peeledHead hmem h
    simp only [OpenTerm.mentions, hB, Bool.or_true]
  | .app f a, h => by
    have hsp : ∀ {x : OpenTerm},
        (match x.spine.1 with | .const h' _ => some h' | _ => none) = some hd →
        OpenTerm.mentions active x = true := by
      intro x; induction x with
      | app f' a' ihf _ =>
        intro hx
        simp only [OpenTerm.mentions, ihf hx, Bool.true_or]
      | const h' us =>
        intro hx; simp only [OpenTermH.spine, Option.some.injEq] at hx; subst hx
        simp [OpenTerm.mentions, hmem]
      | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
        intro hx; simp [OpenTermH.spine] at hx
    exact hsp h
  | .const h' us, h => by
    simp only [openTermPeeledHead, OpenTermH.spine, Option.some.injEq] at h; subst h
    simp [OpenTerm.mentions, hmem]
  | .bound _, h | .free _, h | .sort _, h | .lam _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .strLit _, h => by
    simp [openTermPeeledHead, OpenTermH.spine] at h

/-- A field of `i.syn` whose `outss` domain has neutral family peeled head `.name sib` or `.priv τ`
must exit recursively at that exact target. -/
theorem installed_field_exit_of_peeledHead
    {P₀ : Pred} {b' : BlockDecl} {syn' : BlockSyn b'} {rs' : List Row}
    (lay' : BlockLayoutPos P₀.rows b' syn' rs') (bev' : BlockEv P₀ b' syn')
    (a₁ : Fin syn'.registry.length)
    (c₁ : Fin (ctorsOfT syn'.outss (Fin.natAdd b'.types.length a₁ : Fin (memberCountT b' syn'.registry)).val))
    (g : Fin (syn'.fields (Fin.natAdd b'.types.length a₁) c₁).length)
    {tCt tDom : DExpr SessionHead}
    (htC : (syn'.outss[b'.types.length + a₁.val]?.bind (·[c₁.val]?)) = some tCt)
    (htD : DExpr.piDomainAt tCt g.val = some tDom)
    {hd : SessionHead} (hhd : DExpr.peeledHead tDom = some hd)
    (htgt : (∃ s' : Fin b'.types.length, hd = .name (b'.types[s']).sig.name) ∨
            (∃ τ : Fin syn'.registry.length, hd = .priv τ.val)) :
    ∃ (tgt : Fin b'.types.length ⊕ Fin syn'.registry.length) (idx : List OpenTerm),
      syn'.exits (Fin.natAdd b'.types.length a₁) c₁ g = .recursive tgt idx ∧
      (match tgt with
       | .inl s' => hd = .name (b'.types[s']).sig.name
       | .inr τ => hd = .priv τ.val) := by
  let j : Fin (memberCountT b' syn'.registry) := Fin.natAdd b'.types.length a₁
  have hne : syn'.registry ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt)
  obtain ⟨hpm, hroot, _, _, _, _, _, _⟩ := lay'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c₁
  obtain ⟨r, body, hr, hpeel, hbody⟩ := (lay'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c₁).2 hne
  have hbodyEq : body = tCt := Option.some.inj (hbody.symm.trans htC)
  subst hbodyEq
  have hPlen : (syn'.ctorParams j c₁).length = b'.params := by
    have := congrArg List.length hpm
    simp only [List.length_map] at this
    rw [this]; exact lay'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hltBs : b'.params + g.val < (syn'.ctorParams j c₁ ++ syn'.fields j c₁).length := by
    simp only [List.length_append, hPlen]; exact Nat.add_lt_add_left g.isLt _
  have hpiDom : ∃ D, (OpenTermH.bindRaw false (syn'.ctorParams j c₁ ++ syn'.fields j c₁) (syn'.ret j c₁)).piDomAt
      (b'.params + g.val) = some D := by
    have hgo : ∀ (bs : List OpenBinderT) (ret : OpenTerm) (k : Nat), k < bs.length →
        ∃ D, (OpenTermH.bindRaw false bs ret).piDomAt k = some D := by
      intro bs; induction bs with
      | nil => intro _ _ hk; cases hk
      | cons b0 bs' ih =>
        intro ret k hk
        cases k with
        | zero => exact ⟨b0.2, rfl⟩
        | succ k' =>
          obtain ⟨D₀, hD₀⟩ := ih ret k' (Nat.lt_of_succ_lt_succ hk)
          exact ⟨D₀.abstractAt b0.1 (0 + k'), piDomAt_abstractAt_fwd k' _ 0 D₀ hD₀⟩
    exact hgo _ _ _ hltBs
  obtain ⟨D, hD⟩ := hpiDom
  have hD_root : (syn'.expandedRoot j c₁).piDomAt (b'.params + g.val) = some D := by
    rw [hroot, ← OpenTermH.bindRaw_append]; exact hD
  obtain ⟨D', hD', hDD'⟩ := toClosedDExpr_piDomAt _ hr hD_root
  rw [DExpr.piDomainAt_peelPis _ _ hpeel, htD] at hD'
  have hD'Eq : D' = tDom := Option.some.inj hD'.symm
  subst hD'Eq
  have hhdD : openTermPeeledHead D = some hd := (openTermPeeledHead_toClosedDExpr D D' hDD').trans hhd
  have hhdField := openTermPeeledHead_bindRaw_piDomAt _ _ _ hltBs hD hhdD
  have hgetF : (syn'.ctorParams j c₁ ++ syn'.fields j c₁)[b'.params + g.val]'hltBs = (syn'.fields j c₁)[g] := by
    rw [List.getElem_append_right (by omega)]; simp [hPlen]
  rw [hgetF] at hhdField
  have hneutral : ∀ r₀ ∈ P₀.rows, hd ≠ .name r₀.name := by
    intro r₀ hr₀ heq
    rcases htgt with ⟨s', hs'⟩ | ⟨τ, hτ⟩
    · rw [hs'] at heq
      injection heq with hnm
      have hfresh := bev'.names_fresh (b'.types[s']).sig.name
        (primNamesFn_mem_blockRowNames b' syn' s')
      rw [hnm] at hfresh
      exact hfresh (List.mem_map_of_mem hr₀)
    · rw [hτ] at heq; cases heq
  obtain ⟨hfw, hexit, _, _⟩ := lay'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c₁ g
  have hhdZ := fieldWalk_peeledHead_preserved hneutral hfw hhdField
  cases hx : syn'.exits j c₁ g with
  | ordinary =>
    rw [hx] at hexit
    have hmemAct : hd ∈ (b'.types.map fun t => SessionHead.name t.sig.name) ++
        List.ofFn (fun a : Fin syn'.registry.length => SessionHead.priv a.val) := by
      rcases htgt with ⟨s', rfl⟩ | ⟨τ, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨b'.types[s'], List.getElem_mem s'.isLt, rfl⟩)
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨τ, rfl⟩)
    have hm := openTerm_mentions_of_peeledHead hmemAct hhdZ
    have hcl := hexit.1
    dsimp only at hcl
    rw [hm] at hcl; cases hcl
  | recursive tgt idx =>
    rw [hx] at hexit
    obtain ⟨hd', hmem, hsp, _, _⟩ := hexit
    have hhdZ' : openTermPeeledHead (syn'.tails j c₁ g) = some hd' := by
      cases ht : syn'.tails j c₁ g with
      | pi _ _ => rw [ht] at hsp; simp [OpenTermH.spine] at hsp
      | _ => simp only [openTermPeeledHead, ← ht, hsp]
    have hhdEq : hd' = hd := Option.some.inj (hhdZ'.symm.trans hhdZ)
    subst hhdEq
    refine ⟨tgt, idx, rfl, ?_⟩
    cases tgt with
    | inl s' =>
      simp only [memberHeadT, s'.isLt, ↓reduceDIte, Option.some.injEq] at hmem
      exact hmem.symm
    | inr τ =>
      have hnlt : ¬ b'.types.length + τ.val < b'.types.length := by omega
      simp only [memberHeadT, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left, τ.isLt, ↓reduceIte,
        Option.some.injEq] at hmem
      exact hmem.symm

/-- Converting `TeleIdxEqNoRec` from `st'` to `S k'` across `hSk' : StateEqNoRec E₀ I (S k') st'`. -/
theorem teleIdxEqNoRec_of_stateEqNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {n : Nat} (hn : ι.nparams ≤ n)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    (hwkΓ : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec]
      (fun p : Var ι.nparams => .var (Fin.castLE hn p)) ⊣ I.params.map (.step .refl))
    {k' : Fin nStates} {st' : NestedState E₀ I}
    (hSk' : StateEqNoRec E₀ I (S k') st')
    {is₁ is₂ : Fin (st'.sig.nindices st'.sort) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (his : TeleIdxEqNoRec E₀ I Γ (((E₀.get st'.head).block.indices st'.sort).map (.step .refl))
      st'.levels (fun q => (st'.params q).rename (Fin.castLE hn)) is₁ is₂) :
    NestedTarget.IdxEqNoRec S hn Γ (.inr k')
      (fun i => is₁ (i.cast hSk'.nindices_eq))
      (fun i => is₂ (i.cast hSk'.nindices_eq)) := by
  have hgen : ∀ (st₁ : NestedState E₀ I) (hEq : StateEqNoRec E₀ I st₁ st')
      (hSk_eq : S k' = st₁),
      NestedTarget.IdxEqNoRec S hn Γ (.inr k')
        (fun i => is₁ (i.cast hSk'.nindices_eq))
        (fun i => is₂ (i.cast hSk'.nindices_eq)) := by
    intro st₁ hEq hSk_eq
    obtain ⟨ps', rfl, hps'⟩ := hEq
    have hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
        .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)) := fun _ _ _ => trivial
    have hB : InductiveWF (E₀.snoc (.inductive I)) (.there st'.head) .noRec :=
      (hE₀.inductiveWF st'.head).map (.step .refl) hMaps HeadRuleSet.noRec_quotRegular
    have hblk : ((E₀.snoc (.inductive I)).get (.there st'.head)).block =
        (E₀.get st'.head).block.map (.step .refl) :=
      Entry.block_map (E₀.get st'.head) (.step .refl)
    have hpsWk : ∀ q : Fin st'.sig.nparams,
        DefeqNoRec E₀ I Γ ((st'.params q).rename (Fin.castLE hn)) ((ps' q).rename (Fin.castLE hn))
          (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType
            st'.levels (fun r => (st'.params r).rename (Fin.castLE hn)) q) := by
      intro q
      have hq := (hps' q).symm.substitution hwkΓ
      rw [Expr.subst_vars, Expr.subst_vars] at hq
      have hty : (((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType
          st'.levels st'.params q).subst (fun p : Var ι.nparams => .var (Fin.castLE hn p)) =
          ((E₀.snoc (.inductive I)).get (.there st'.head)).block.paramType
            st'.levels (fun r => (st'.params r).rename (Fin.castLE hn)) q := by
        unfold Inductive.paramType
        rw [Expr.subst_subst]
        congr 1; funext r; exact Expr.subst_vars _ _
      rwa [hty] at hq
    have hisEq : ∀ j : Fin (st'.sig.nindices st'.sort),
        DefeqNoRec E₀ I Γ (is₁ j) (is₁ j)
          (((E₀.snoc (.inductive I)).get (.there st'.head)).block.indexType
            st'.levels st'.sort (fun q => (st'.params q).rename (Fin.castLE hn)) is₁ j) := by
      intro j
      have hj := (his j).left
      unfold Inductive.indexType
      rw [hblk]; exact hj
    have hres : TeleIdxEqNoRec E₀ I Γ (((E₀.get st'.head).block.indices st'.sort).map (.step .refl))
        st'.levels (fun q => (ps' q).rename (Fin.castLE hn)) is₁ is₂ := by
      intro j
      have hcongr := hB.indexType_congr j hpsWk hisEq
      have hj' : DefeqNoRec E₀ I Γ (is₁ j) (is₂ j)
          (((E₀.snoc (.inductive I)).get (.there st'.head)).block.indexType
            st'.levels st'.sort (fun q => (st'.params q).rename (Fin.castLE hn)) is₁ j) := by
        unfold Inductive.indexType; rw [hblk]; exact his j
      have h1 := hcongr.conv hj'
      unfold Inductive.indexType at h1
      rw [hblk] at h1
      exact h1
    revert hSk'
    have hgoal : ∀ (st_k : NestedState E₀ I) (heq : st_k = ⟨st'.sig, st'.head, st'.sort, st'.levels, ps'⟩)
        (hSk'' : StateEqNoRec E₀ I st_k st'),
        TeleIdxEqNoRec E₀ I Γ (((E₀.get st_k.head).block.indices st_k.sort).map (.step .refl))
          st_k.levels (fun q => (st_k.params q).rename (Fin.castLE hn))
          (fun i => is₁ (i.cast hSk''.nindices_eq))
          (fun i => is₂ (i.cast hSk''.nindices_eq)) := by
      intro st_k heq hSk''
      subst heq
      exact hres
    intro hSk''
    exact hgoal (S k') hSk_eq hSk''
  exact hgen (S k') hSk' rfl

private theorem matchedHead_case_zi
    (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (k₀ : Fin syn.registry.length)
    (i : InstalledBlock P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (famIdx : (blockSig i.P₀ i.b i.syn i.bev).SortIdx → Fin syn.registry.length)
    (hfam : ∀ s' : Fin i.b.types.length,
      famIdx (.inl s') = sibEntry P b syn bev hprov gp k₀ (s'.cast (congrArg IndSig.nsorts i.sig_eq)))
    (hfam' : ∀ a₂ : Fin i.syn.registry.length, famIdx (.inr a₂) = F.famAux a₂)
    {tDom bDom : DExpr SessionHead} (k' : Fin syn.registry.length)
    (hm : matchedHead P b syn gp (gp.groupOf k₀) F.famAux tDom bDom = some (.priv k'.val)) :
    ∃ (hd : SessionHead), DExpr.peeledHead tDom = some hd ∧
      ((∃ s' : Fin i.b.types.length, hd = .name (i.b.types[s']).sig.name ∧ k' = famIdx (.inl s')) ∨
       (∃ τ : Fin i.syn.registry.length, hd = .priv τ.val ∧ k' = famIdx (.inr τ))) := by
  unfold matchedHead at hm
  cases ht_hd : DExpr.peeledHead tDom with
  | none => rw [ht_hd] at hm; cases hm
  | some hd =>
    rw [ht_hd] at hm
    cases hb_hd : DExpr.peeledHead bDom with
    | none => rw [hb_hd] at hm; simp only at hm; cases hm
    | some bhd =>
      rw [hb_hd] at hm
      cases hd with
      | name sib =>
        cases bhd with
        | name _ => simp only at hm; cases hm
        | priv a'' =>
          dsimp only at hm
          split at hm
          · next hcond =>
            injection hm with hmEq; injection hmEq with haEq
            obtain ⟨ha'', hgrp, hsib⟩ := hcond
            have hk'Eq : (⟨a'', ha''⟩ : Fin syn.registry.length) = k' := Fin.ext haEq
            rw [hk'Eq] at hgrp
            simp only [haEq] at hsib
            obtain ⟨hslen, hsco⟩ := group_sib_coords P b syn bev hprov gp k₀
            have hinst_sibs := installed_sibs i hslen hsco
            rw [hinst_sibs] at hsib
            have hs_lt : (syn.registry[k']).key.containerSort < i.b.types.length := by
              have := (List.getElem?_eq_some_iff.mp hsib).1
              simpa using this
            let s' : Fin i.b.types.length := ⟨(syn.registry[k']).key.containerSort, hs_lt⟩
            have hsibEq : (i.b.types[s']).sig.name = sib := by
              have hget := (List.getElem?_eq_some_iff.mp hsib).2
              simpa [s'] using hget
            have hk'Fam : k' = famIdx (.inl s') := by
              rw [hfam s']
              obtain ⟨hsg, hss⟩ := sibEntry_spec P b syn bev hprov gp k₀ (s'.cast (congrArg IndSig.nsorts i.sig_eq))
              exact entry_eq_of_group_sort P b syn hlay gp (hgrp.trans hsg.symm) (by rw [hss]; rfl)
            exact ⟨.name sib, rfl, Or.inl ⟨s', by rw [hsibEq], hk'Fam⟩⟩
          · cases hm
      | priv τ =>
        cases bhd with
        | name _ => simp only at hm; cases hm
        | priv a'' =>
          dsimp only at hm
          split at hm
          · next hcond =>
            injection hm with hmEq; injection hmEq with haEq
            obtain ⟨hτ, hfamEq⟩ := hcond
            let τ' : Fin i.syn.registry.length := ⟨τ, hτ⟩
            have hk'Fam : k' = famIdx (.inr τ') := by
              rw [hfam' τ']
              exact Fin.ext (haEq.symm.trans hfamEq.symm)
            exact ⟨.priv τ, rfl, Or.inr ⟨τ', rfl, hk'Fam⟩⟩
          · cases hm

private theorem matchedHead_hwr_eq_zi
    (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (k₀ : Fin syn.registry.length) (i : InstalledBlock P (bev.entry k₀).η)
    (a₁ : Fin i.syn.registry.length)
    (c₁ : Fin ((i.bev.entry a₁).J.nctors (i.bev.entry a₁).sort))
    (k_a : Fin syn.registry.length)
    (hJ_a : (bev.entry k_a).J = (i.bev.entry a₁).J)
    (hη_a : HEq (bev.entry k_a).η (((i.bev.entry a₁).η.map (.step .refl)).map i.ext.sigs))
    (hs_a : HEq (bev.entry k_a).sort (i.bev.entry a₁).sort)
    (c_k : Fin ((bev.entry k_a).J.nctors (bev.entry k_a).sort))
    (hc_k : c_k.val = c₁.val)
    (pK : Fin ((bev.entry k_a).J.allCtorArity (.inl (bev.entry k_a).sort) c_k))
    (pI : Fin ((i.bev.entry a₁).J.allCtorArity (.inl (i.bev.entry a₁).sort) c₁))
    (hp : pK.val = pI.val) :
    (((bev.entryDecor k_a).ctorPerm (.inl (bev.entry k_a).sort) c_k).toLean pK).val =
      (((i.bev.entryDecor a₁).ctorPerm (.inl (i.bev.entry a₁).sort) c₁).toLean pI).val := by
  let e' := i.bev.entry a₁
  have hdec_ext : P.ρ.indDecor ((e'.η.map (.step .refl)).map i.ext.sigs) =
      some (((i.bev.entryDecor a₁).map (.step .refl)).map i.ext) :=
    i.roles.indDecor_mono _ _
      ((blockRoles_extends i.P₀ i.b i.syn i.bev).indDecor_mono e'.η (i.bev.entryDecor a₁)
        (i.bev.entryDecor_eq a₁))
  have hdec_k := bev.entryDecor_eq k_a
  have hperm_val : ∀ {J₁ J₂ : IndSig} (hJ : J₁ = J₂)
      {η₁ : Head P.ζ (.inductive J₁)} {η₂ : Head P.ζ (.inductive J₂)} (hη : HEq η₁ η₂)
      {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts} (hs : HEq s₁ s₂)
      {d₁ : IndBlockDecor P.E η₁} {d₂ : IndBlockDecor P.E η₂}
      (hd₁ : P.ρ.indDecor η₁ = some d₁) (hd₂ : P.ρ.indDecor η₂ = some d₂)
      {cA : Fin (J₁.nctors s₁)} {cB : Fin (J₂.nctors s₂)} (hc : cA.val = cB.val)
      (idxA : Fin (J₁.allCtorArity (.inl s₁) cA)) (idxB : Fin (J₂.allCtorArity (.inl s₂) cB))
      (hidx : idxA.val = idxB.val),
      ((d₁.ctorPerm (.inl s₁) cA).toLean idxA).val = ((d₂.ctorPerm (.inl s₂) cB).toLean idxB).val := by
    intro J₁ J₂ hJ; subst hJ
    intro η₁ η₂ hη; cases hη
    intro s₁ s₂ hs; cases hs
    intro d₁ d₂ hd₁ hd₂
    rw [hd₁] at hd₂; cases hd₂
    intro cA cB hc
    have : cA = cB := Fin.ext hc; subst this
    intro idxA idxB hidx
    have : idxA = idxB := Fin.ext hidx; subst this; rfl
  have h1 := hperm_val hJ_a hη_a hs_a hdec_k hdec_ext hc_k pK pI hp
  simpa [IndBlockDecor.map] using h1

private theorem matchedHead_ihSlot_finish_zi
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {k₀ : Fin syn.registry.length}
    (i : InstalledBlock P (bev.entry k₀).η)
    (famIdx : (blockSig i.P₀ i.b i.syn i.bev).SortIdx → Fin syn.registry.length)
    (a₁ : Fin i.syn.registry.length)
    (c₁ : Fin ((i.bev.entry a₁).J.nctors (i.bev.entry a₁).sort))
    (pI : Fin ((i.bev.entry a₁).J.allCtorArity (.inl (i.bev.entry a₁).sort) c₁))
    (k' : Fin syn.registry.length)
    (tgt : (blockSig i.P₀ i.b i.syn i.bev).SortIdx)
    (idx : List OpenTerm)
    (hexit' : i.syn.exits (Fin.natAdd i.b.types.length a₁) (c₁.cast (i.bev.dims_aux_ctors a₁))
        ((((i.bev.entryDecor a₁).ctorPerm (.inl (i.bev.entry a₁).sort) c₁).toLean pI).cast
          ((i.bev.dims_aux_nf a₁ c₁).symm.trans (i.bev.dims_ctor _ _))) = .recursive tgt idx)
    (hk'_tgt : k' = famIdx tgt) :
    ∃ f : Fin ((blockSig i.P₀ i.b i.syn i.bev).auxCtors a₁ c₁).nIhs,
      (((blockSig i.P₀ i.b i.syn i.bev).auxCtors a₁ c₁).ihFieldPos f).val = pI.val ∧
      k' = famIdx (((blockSig i.P₀ i.b i.syn i.bev).auxCtors a₁ c₁).ihTarget f) := by
  let c₁_out : Fin (ctorsOfT i.syn.outss (Fin.natAdd i.b.types.length a₁ : Fin (memberCountT i.b i.syn.registry)).val) :=
    c₁.cast (i.bev.dims_aux_ctors a₁)
  let g' : Fin (i.syn.fields (Fin.natAdd i.b.types.length a₁) c₁_out).length :=
    (((i.bev.entryDecor a₁).ctorPerm (.inl (i.bev.entry a₁).sort) c₁).toLean pI).cast
      ((i.bev.dims_aux_nf a₁ c₁).symm.trans (i.bev.dims_ctor _ _))
  let ev' := i.bev.ctor (Fin.natAdd i.b.types.length a₁) c₁_out
  let g'_ev : Fin ev'.nf := ⟨g'.val, by rw [i.bev.dims_ctor]; exact g'.isLt⟩
  have hexRd := i.bev.reads.2.2.1 (Fin.natAdd i.b.types.length a₁) c₁_out g'
  dsimp only [ExitReadsT] at hexRd
  have hexRd' := hexRd
  rw [hexit'] at hexRd'
  cases hex_ev : ev'.exit g'_ev with
  | ordinary _ _ =>
    change match FieldExitT.recursive tgt idx, ev'.exit g'_ev with | _, _ => _ at hexRd'
    rw [hex_ev] at hexRd'; exact hexRd'.elim
  | recursive arity' Δ' t' κ' _ _ =>
    change match FieldExitT.recursive tgt idx, ev'.exit g'_ev with | _, _ => _ at hexRd'
    rw [hex_ev] at hexRd'
    have hrec_ev : ev'.isRec g'_ev = true := by simp [CtorEv.isRec, hex_ev]
    have hmem_rec : g'_ev ∈ ev'.recFields :=
      List.mem_filter.mpr ⟨List.mem_finRange g'_ev, hrec_ev⟩
    obtain ⟨f_i, hf_lt, hf_eq⟩ := List.mem_iff_getElem.mp hmem_rec
    let f : Fin ev'.recFields.length := ⟨f_i, hf_lt⟩
    refine ⟨f, ?_, ?_⟩
    · have hfg : ev'.recFields[f] = g'_ev := hf_eq
      dsimp only [blockSig, IndSig.auxCtors]
      have hval_g : (ev'.recFields[f]).val = g'.val := congrArg Fin.val hfg
      have hcast : (ev'.recFields[f]).cast (i.bev.dims_aux_nf a₁ c₁) =
          ((i.bev.entryDecor a₁).ctorPerm (.inl (i.bev.entry a₁).sort) c₁).toLean pI :=
        Fin.ext hval_g
      rw [hcast, ((i.bev.entryDecor a₁).ctorPerm (.inl (i.bev.entry a₁).sort) c₁).right_inv]
    · have hfg : ev'.recFields[f] = g'_ev := hf_eq
      have ht'_val := hexRd'.2.1
      have hrecTgt : ev'.recTargetFin f = t' := by
        have hgo : ∀ (g1 g2 : Fin ev'.nf) (_ : g1 = g2) (hr1 : ev'.isRec g1 = true) (hr2 : ev'.isRec g2 = true),
            (ev'.recExitAux g1 hr1).target = (ev'.recExitAux g2 hr2).target := by
          intro g1 g2 h12 _ _; subst h12; rfl
        have haux : (ev'.recExitAux g'_ev hrec_ev).target = t' := by
          unfold Leap.SessionTheory.CtorEv.recExitAux
          split
          · rename_i _ _ h'; rw [hex_ev] at h'; cases h'
          · rename_i _ _ _ _ _ _ h'; rw [hex_ev] at h'; cases h'; rfl
        exact (hgo _ _ hfg (ev'.recFields_get_isRec f) hrec_ev).trans haux
      have htoSort : toSortIdx i.b.types.length i.syn.registry.length t' = tgt := by
        cases tgt with
        | inl s =>
          dsimp only at ht'_val
          have hs_lt : s.val < i.b.types.length := s.isLt
          have hlt : t'.val < i.b.types.length := by omega
          unfold toSortIdx
          simp only [hlt, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext ht'_val.symm)
        | inr τ =>
          have ht'_val' : i.b.types.length + τ.val = t'.val := ht'_val
          have hnlt : ¬ t'.val < i.b.types.length := by omega
          unfold toSortIdx
          simp only [hnlt, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      dsimp only [blockSig, IndSig.auxCtors]
      rw [hrecTgt, htoSort]
      exact hk'_tgt

theorem matchedHead_gives_ihSlot_core
    (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (k₀ : Fin syn.registry.length)
    (i : InstalledBlock P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (famIdx : (blockSig i.P₀ i.b i.syn i.bev).SortIdx → Fin syn.registry.length)
    (hfam : ∀ s' : Fin i.b.types.length,
      famIdx (.inl s') = sibEntry P b syn bev hprov gp k₀ (s'.cast (congrArg IndSig.nsorts i.sig_eq)))
    (hfam' : ∀ a₂ : Fin i.syn.registry.length, famIdx (.inr a₂) = F.famAux a₂)
    (a₁ : Fin i.syn.registry.length)
    (c₁ : Fin ((i.bev.entry a₁).J.nctors (i.bev.entry a₁).sort))
    (k_a : Fin syn.registry.length)
    (hJ_a : (bev.entry k_a).J = (i.bev.entry a₁).J)
    (hη_a : HEq (bev.entry k_a).η (((i.bev.entry a₁).η.map (.step .refl)).map i.ext.sigs))
    (hs_a : HEq (bev.entry k_a).sort (i.bev.entry a₁).sort)
    (c_k : Fin ((bev.entry k_a).J.nctors (bev.entry k_a).sort))
    (hc_k : c_k.val = c₁.val)
    (pK : Fin ((bev.entry k_a).J.allCtorArity (.inl (bev.entry k_a).sort) c_k))
    (pI : Fin ((i.bev.entry a₁).J.allCtorArity (.inl (i.bev.entry a₁).sort) c₁))
    (hp : pK.val = pI.val)
    {tCt tDom bDom : DExpr SessionHead}
    (htC : (i.syn.outss[i.b.types.length + a₁.val]?.bind (·[c₁.val]?)) = some tCt)
    (htD : DExpr.piDomainAt tCt
      (((bev.entryDecor k_a).ctorPerm (.inl (bev.entry k_a).sort) c_k).toLean pK).val = some tDom)
    (k' : Fin syn.registry.length)
    (hm : matchedHead P b syn gp (gp.groupOf k₀) F.famAux tDom bDom = some (.priv k'.val)) :
    ∃ f : Fin ((blockSig i.P₀ i.b i.syn i.bev).auxCtors a₁ c₁).nIhs,
      (((blockSig i.P₀ i.b i.syn i.bev).auxCtors a₁ c₁).ihFieldPos f).val = pI.val ∧
      k' = famIdx (((blockSig i.P₀ i.b i.syn i.bev).auxCtors a₁ c₁).ihTarget f) := by
  have hwr_eq := matchedHead_hwr_eq_zi P b syn bev k₀ i a₁ c₁ k_a hJ_a hη_a hs_a c_k hc_k pK pI hp
  let c₁_out : Fin (ctorsOfT i.syn.outss (Fin.natAdd i.b.types.length a₁ : Fin (memberCountT i.b i.syn.registry)).val) :=
    c₁.cast (i.bev.dims_aux_ctors a₁)
  let g' : Fin (i.syn.fields (Fin.natAdd i.b.types.length a₁) c₁_out).length :=
    (((i.bev.entryDecor a₁).ctorPerm (.inl (i.bev.entry a₁).sort) c₁).toLean pI).cast
      ((i.bev.dims_aux_nf a₁ c₁).symm.trans (i.bev.dims_ctor _ _))
  rw [hwr_eq] at htD
  have hcase := matchedHead_case_zi P b syn bev hprov hlay gp pos k₀ i F famIdx hfam hfam' k' hm
  obtain ⟨hd, hhd_eq, hcase_tgt⟩ := hcase
  have htgt_disj : (∃ s' : Fin i.b.types.length, hd = .name (i.b.types[s']).sig.name) ∨
      (∃ τ : Fin i.syn.registry.length, hd = .priv τ.val) := by
    rcases hcase_tgt with ⟨s', hs', _⟩ | ⟨τ, hτ, _⟩
    · exact Or.inl ⟨s', hs'⟩
    · exact Or.inr ⟨τ, hτ⟩
  obtain ⟨tgt, idx, hexit', htgt_hd⟩ :=
    installed_field_exit_of_peeledHead i.layout i.bev a₁ c₁_out g' htC htD hhd_eq htgt_disj
  have hk'_tgt : k' = famIdx tgt := by
    cases tgt with
    | inl s' =>
      rcases hcase_tgt with ⟨s'', hs'', hk'⟩ | ⟨τ, hτ, _⟩
      · have hnm : (i.b.types[s']).sig.name = (i.b.types[s'']).sig.name := by
          have h := htgt_hd.symm.trans hs''; injection h
        have hsEq : s' = s'' := by
          have hnd := i.bev.primNames_nodup
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd (i := s'.val) (j := s''.val)
            (hi := by simp) (hj := by simp)).mp (by simpa using hnm))
        subst hsEq; exact hk'
      · have h := htgt_hd.symm.trans hτ; cases h
    | inr τ =>
      rcases hcase_tgt with ⟨s'', hs'', _⟩ | ⟨τ', hτ', hk'⟩
      · have h := htgt_hd.symm.trans hs''; cases h
      · have h := htgt_hd.symm.trans hτ'; injection h with hval
        have hτEq : τ = τ' := Fin.ext hval
        subst hτEq; exact hk'
  exact matchedHead_ihSlot_finish_zi i famIdx a₁ c₁ pI k' tgt idx hexit' hk'_tgt

theorem subst_liftN_comp_zi {ζ : Sigs} {ℓ m₁ m₂ m₃ : Nat}
    (σ₁ : Subst ζ ℓ m₁ m₂) (σ₂ : Subst ζ ℓ m₂ m₃) :
    ∀ (k : Nat) (v : Var (m₁ + k)),
      (σ₁.liftN k v).subst (σ₂.liftN k) = Subst.liftN (fun w => (σ₁ w).subst σ₂) k v :=
  fun k v => congrFun (Subst.liftN_comp σ₁ σ₂ k) v

theorem subst_liftN_rename_zi {ζ : Sigs} {ℓ m₁ m₂ m₃ : Nat}
    (σ : Subst ζ ℓ m₁ m₂) (ρ : Ren m₂ m₃) :
    ∀ (k : Nat) (v : Var (m₁ + k)),
      (σ.liftN k v).rename (ρ.liftN k) = Subst.liftN (fun w => (σ w).rename ρ) k v := by
  intro k
  have h : Subst.rename (ρ.liftN k) (σ.liftN k) = (Subst.rename ρ σ).liftN k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change Subst.rename (ρ.liftN k).lift (σ.liftN k).lift = ((Subst.rename ρ σ).liftN k).lift
      rw [Subst.rename_lift, ih]
  exact fun v => congrFun h v

theorem ctx_substN_substN_zi {ζ : Sigs} {ℓ m₁ m₂ m₃ : Nat}
    (σ₁ : Subst ζ ℓ m₁ m₂) (σ₂ : Subst ζ ℓ m₂ m₃) :
    ∀ (k : Nat) (Δ : Ctx ζ ℓ m₁ (m₁ + k)),
      Ctx.substN σ₂ k (Ctx.substN σ₁ k Δ) = Ctx.substN (fun v => (σ₁ v).subst σ₂) k Δ
  | 0, Δ => by rw [tele_nil_of_eq_zi Δ]; rfl
  | k + 1, .snoc Δ' A => by
    change Ctx.snoc (Ctx.substN σ₂ k (Ctx.substN σ₁ k Δ'))
      ((A.subst (σ₁.liftN k)).subst (σ₂.liftN k)) =
      Ctx.snoc (Ctx.substN (fun v => (σ₁ v).subst σ₂) k Δ')
        (A.subst (Subst.liftN (fun v => (σ₁ v).subst σ₂) k))
    rw [ctx_substN_substN_zi σ₁ σ₂ k Δ', Expr.subst_subst, Subst.liftN_comp]

theorem ctx_substN_rename_zi {ζ : Sigs} {ℓ m₁ m₂ m₃ : Nat}
    (σ : Subst ζ ℓ m₁ m₂) (ρ : Ren m₂ m₃) :
    ∀ (k : Nat) (Δ : Ctx ζ ℓ m₁ (m₁ + k)),
      Ctx.renameN ρ (Ctx.substN σ k Δ) = Ctx.substN (fun v => (σ v).rename ρ) k Δ
  | 0, Δ => by rw [tele_nil_of_eq_zi Δ]; rfl
  | k + 1, .snoc Δ' A => by
    change Ctx.snoc (Ctx.renameN ρ (Ctx.substN σ k Δ')) ((A.subst (σ.liftN k)).rename (ρ.liftN k)) =
      Ctx.snoc (Ctx.substN (fun v => (σ v).rename ρ) k Δ') (A.subst (Subst.liftN (fun v => (σ v).rename ρ) k))
    rw [ctx_substN_rename_zi σ ρ k Δ', Expr.subst_rename]
    congr 2
    funext v
    exact subst_liftN_rename_zi σ ρ k v

theorem subst_liftN_castAdd_zi {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (v : Var m),
      σ.liftN k (Fin.castAdd k v) = (σ v).rename (Fin.castAdd k) := by
  intro k v
  rw [Subst.liftN_castAdd, Expr.wkN_eq_rename]
  rfl

theorem subst_liftN_natAdd_zi {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (j : Fin k),
      σ.liftN k (Fin.natAdd m j) = .var (Fin.natAdd n j) :=
  fun _ j => Subst.liftN_var σ j

theorem teleWFR_split_zi {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ a b c : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 a} {Δ₁ : Ctx ζ ℓ a b} {Δ₂ : Ctx ζ ℓ b c}
    (h : TeleWFR E K P Γ (Δ₁ ++ Δ₂)) :
    TeleWFR E K P Γ Δ₁ ∧ TeleWFR E K P (Γ ++ Δ₁) Δ₂ := by
  induction Δ₂ with
  | nil => exact ⟨h, .nil⟩
  | snoc Δ₂' A ih =>
    cases h with
    | snoc h' hA =>
      obtain ⟨h1, h2⟩ := ih h'
      refine ⟨h1, .snoc h2 ?_⟩
      obtain ⟨u, hPu, hu⟩ := hA
      refine ⟨u, hPu, ?_⟩
      rw [Tele.append_assoc]; exact hu

theorem teleWFR_of_ctxWF_append_zi {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (h : E[Γ ++ Δ] ⊢ ok) :
    TeleWF E (fun _ => True) Γ Δ := by
  induction Δ with
  | nil => exact .nil
  | snoc Δ' A ih =>
    cases h with
    | snoc h' hA =>
      obtain ⟨u, hu⟩ := hA
      exact .snoc (ih h') ⟨u, trivial, hu⟩

theorem ctx_map_substN_zi {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ m n : Nat}
    (σ : Subst ζ₁ ℓ m n) :
    ∀ (k : Nat) (Δ : Ctx ζ₁ ℓ m (m + k)),
      (Ctx.substN σ k Δ).map pre = Ctx.substN (fun v => (σ v).map pre) k (Δ.map pre) :=
  fun k Δ => Ctx.map_substN pre σ k Δ

theorem ctx_instL_substN_zi {ζ : Sigs} {ℓ₁ ℓ₂ m n : Nat}
    (ls : Fin ℓ₁ → Level ℓ₂) (σ : Subst ζ ℓ₁ m n) :
    ∀ (k : Nat) (Δ : Ctx ζ ℓ₁ m (m + k)),
      (Ctx.substN σ k Δ){ls} = Ctx.substN (fun v => (σ v){ls}) k (Δ{ls}) :=
  fun _ Δ => Ctx.instL_substN ls σ Δ

theorem teleEqNoRec_castEnd_right_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n d₁ d₂ : Nat} (hd : d₁ = d₂) {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + d₁)}
    {Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + d₂)}
    (h : TeleEqNoRec E₀ I Γ Δ₁ (Δ₂.castEnd (by omega))) :
    TeleEqNoRec E₀ I Γ (Δ₁.castEnd (by omega)) Δ₂ := by
  subst hd; exact h

theorem ctx_substN_map_instL_castEnd_zi {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂)
    {ℓ₁ ℓ₂ m n d₁ d₂ : Nat} (hd : d₁ = d₂) (ls : Fin ℓ₁ → Level ℓ₂)
    (σ : Subst ζ₂ ℓ₂ m n) (Δ : Ctx ζ₁ ℓ₁ m (m + d₂)) :
    Ctx.substN σ d₁ ((Ctx.map pre (Δ.castEnd (show m + d₂ = m + d₁ by omega))){ls}) =
      (Ctx.substN σ d₂ ((Ctx.map pre Δ){ls})).castEnd (show n + d₂ = n + d₁ by omega) := by
  subst hd; rfl

theorem expr_map_instL_subst_rename_cast_zi {ζ₀ : Sigs} {ι : IndSig}
    {ℓ₀ n₀ nF d₁ d₂ : Nat} (hd : d₁ = d₂)
    (ls : Fin ℓ₀ → Level ι.nlevels)
    (σ : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels n₀ nF)
    (e : Expr ζ₀ ℓ₀ (n₀ + d₂)) :
    (((e.rename (Fin.cast (congrArg (n₀ + ·) hd.symm))).map (Sigs.Prefix.step (sig := .inductive ι) .refl)){ls}).subst
        (σ.liftN d₁) =
      (((e.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){ls}).subst (σ.liftN d₂)).rename
        (Fin.cast (congrArg (nF + ·) hd.symm)) := by
  subst hd
  have hid : ∀ {n : Nat} (x : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n), x.rename (Fin.cast rfl) = x :=
    fun x => Expr.rename_id x
  have hid0 : ∀ {n : Nat} (x : Expr ζ₀ ℓ₀ n), x.rename (Fin.cast rfl) = x := fun x => Expr.rename_id x
  rw [hid0, hid]

theorem tele_le_zi {T : Nat → Type _} {a : Nat} : ∀ {b : Nat}, Tele T a b → a ≤ b
  | _, .nil => Nat.le_refl _
  | _, .snoc Δ _ => Nat.le_succ_of_le (tele_le_zi Δ)

theorem substWF_castLE_append_zi {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ₀ : Ctx ζ ℓ 0 n} : ∀ {m : Nat} (Δ : Ctx ζ ℓ n m), E[Γ₀ ++ Δ] ⊢[K] ok →
      E[Γ₀ ++ Δ] ⊢[K] (fun p : Var n => .var (Fin.castLE (tele_le_zi Δ) p)) ⊣ Γ₀
  | _, .nil, hΓ => SubstWFR.id hΓ
  | _, .snoc Δ t, hΓ => by
    have .snoc hΓ' _ := hΓ
    exact SubstWFR.comp (substWF_castLE_append_zi Δ hΓ') (SubstWFR.wk t hΓ')

theorem teleIdxEqNoRec_castEnd_ctx_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nF d₁ d₂ ℓ₀ a m : Nat} (hd : d₁ = d₂)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF}
    {Δ₁ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + d₁)}
    {Δ_idx : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)}
    {ls_t : Fin ℓ₀ → Level ι.nlevels}
    {ps_t : Fin a → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (nF + d₂)}
    {is₁ is₂ : Fin m → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (nF + d₂)}
    (h : TeleIdxEqNoRec E₀ I (Γ ++ Δ₁) Δ_idx ls_t
      (fun q => (ps_t q).rename (Fin.cast (by omega)))
      (fun i => (is₁ i).rename (Fin.cast (by omega)))
      (fun i => (is₂ i).rename (Fin.cast (by omega)))) :
    TeleIdxEqNoRec E₀ I (Γ ++ Δ₁.castEnd (by omega)) Δ_idx ls_t ps_t is₁ is₂ := by
  subst hd
  have hid : ∀ {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n), e.rename (Fin.cast rfl) = e :=
    fun e => Expr.rename_id e
  simpa only [hid, Tele.castEnd_rfl] using h

private theorem recBacked_hisL_tr_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    (r : Fin (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields))
    (harity : ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r =
      (st₀.sig.auxCtors a₁ c₁).ihArity f)
    (hbase : ι.nparams + ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields ≤
      ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
    {σ_r₀ : Subst ζ₀ st₀.sig.nlevels
      (((E₀.get st₀.head).block.auxSorts a₁).containerSig.nparams +
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields)
      (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)}
    (hauxL_inst : ∀ l, ((E₀.get st₀.head).block.auxLevels a₁ Level.param l){st₀.levels} =
      (st₀.fam (.inr a₁)).levels l)
    (hσ_r₀_comp : ∀ u, (((σ_r₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} u)).subst
        (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) =
      ((Subst.liftN (st₀.fam (.inr a₁)).params
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields) u).rename
        (Fin.castLE hbase))
    (e : Expr ζ₀ ((E₀.get st₀.head).block.auxSorts a₁).containerSig.nlevels
      (((E₀.get st₀.head).block.auxSorts a₁).containerSig.nparams +
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields +
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r)) :
    ((((e{(E₀.get st₀.head).block.auxLevels a₁ Level.param}).subst
        (σ_r₀.liftN (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r))).map
        (.step .refl)){st₀.levels}).subst
      ((Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields).liftN
        (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r)) =
    (((st₀.fam (.inr a₁)).substParams₂ e).rename
      (wkInsertCastRen hbase harity)).rename (Fin.cast (by omega : ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f = ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r)) := by
  let st := st₀.fam (.inr a₁)
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let σ_F := Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  dsimp only [NestedState.substParams₂]
  rw [Expr.map_subst, Expr.instL_subst, Expr.subst_subst, Expr.rename_rename, Expr.subst_rename]
  have hinstL : (((e{(E₀.get st₀.head).block.auxLevels a₁ Level.param}).map
      (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) =
      Expr.instL st.levels (e.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) := by
    erw [Expr.map_instL, Expr.instL_instL]
    congr 1
    funext l; exact hauxL_inst l
  erw [hinstL]
  congr 1; funext w
  erw [Subst.map_liftN, Subst.instL_liftN]
  simp only [Subst.comp]
  erw [subst_liftN_comp_zi _ σ_F _ w]
  have hfun : (fun u => (((σ_r₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} u)).subst σ_F) =
      (fun u => ((Subst.liftN st.params _ ) u).rename (Fin.castLE hbase)) := funext hσ_r₀_comp
  erw [hfun, ← subst_liftN_rename_zi (Subst.liftN st.params _) (Fin.castLE hbase) _ w]
  congr 1

private theorem recBacked_hpsR_inl_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    {ar : Nat} (harity : ar = (st₀.sig.auxCtors a₁ c₁).ihArity f)
    (hσF_param : ∀ p : Fin st₀.sig.nparams,
      Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
        (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
          (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNfields p)) =
      (st₀.params p).rename (Fin.castLE (by omega)))
    (s' : Fin st₀.sig.nsorts) (q : Fin (st₀.fam (.inl s')).sig.nparams) :
    (((Expr.var ⟨q.val, by have := q.isLt; dsimp only [NestedState.fam] at this; omega⟩ :
          Expr ζ₀ st₀.sig.nlevels (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
            (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f)).rename
        (Fin.cast (congrArg ((st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) + ·) harity.symm))).map (.step .refl)){st₀.levels}.subst
      ((Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields).liftN ar) =
    (((st₀.fam (.inl s')).params q).rename (Fin.castLE (by omega : ι.nparams ≤
      ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
      (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f))).rename
      (Fin.cast (by omega)) := by
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let σ_F := Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  erw [expr_map_instL_subst_rename_cast_zi harity st₀.levels σ_F]
  congr 1
  change (σ_F.liftN ((st₀.sig.auxCtors a₁ c₁).ihArity f))
    (Fin.castAdd ((st₀.sig.auxCtors a₁ c₁).ihArity f) (Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ q))) = _
  erw [subst_liftN_castAdd_zi σ_F _ _]
  dsimp only [σ_F, nOrd₀, nRec₀]
  rw [hσF_param q, Expr.rename_rename]
  change Expr.rename _ (st₀.params q) = Expr.rename _ (st₀.params q)
  congr 1

private theorem recBacked_hpsR_inr_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    {ar : Nat} (harity : ar = (st₀.sig.auxCtors a₁ c₁).ihArity f)
    (hσF_param : ∀ p : Fin st₀.sig.nparams,
      Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
        (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
          (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNfields p)) =
      (st₀.params p).rename (Fin.castLE (by omega)))
    (a' : Fin st₀.sig.nnested) (q : Fin (st₀.fam (.inr a')).sig.nparams) :
    ((((E₀.get st₀.head).block.auxParams st₀.head a' Level.param
        (fun p => .var ⟨p.val, by have := p.isLt; omega⟩) q :
          Expr ζ₀ st₀.sig.nlevels (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
            (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f)).rename
        (Fin.cast (congrArg ((st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) + ·) harity.symm))).map (.step .refl)){st₀.levels}.subst
      ((Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields).liftN ar) =
    (((st₀.fam (.inr a')).params q).rename (Fin.castLE (by omega : ι.nparams ≤
      ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
      (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f))).rename
      (Fin.cast (by omega)) := by
  let B := (E₀.get st₀.head).block
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let σ_F := Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  erw [expr_map_instL_subst_rename_cast_zi harity st₀.levels σ_F]
  congr 1
  change ((((B.auxParams st₀.head a' Level.param (fun p => .var ⟨p.val, by omega⟩) q).map
      (.step .refl)){st₀.levels}).subst (σ_F.liftN ((st₀.sig.auxCtors a₁ c₁).ihArity f))) = _
  simp only [Inductive.auxParams, Expr.instL_param, Expr.map_subst, Expr.instL_subst, Expr.subst_subst]
  change ((((B.auxSorts a').params q).instSelf st₀.head).map (.step .refl)){st₀.levels}.subst _ =
    (((((B.auxSorts a').params q).instSelf st₀.head).map (.step .refl)){st₀.levels}.subst st₀.params).rename _
  rw [Expr.subst_rename]
  congr 1; funext p
  simp only [Subst.comp]
  change (σ_F.liftN ((st₀.sig.auxCtors a₁ c₁).ihArity f))
    (Fin.castAdd ((st₀.sig.auxCtors a₁ c₁).ihArity f) (Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ p))) = _
  erw [subst_liftN_castAdd_zi σ_F _ _]
  dsimp only [σ_F, nOrd₀, nRec₀]
  rw [hσF_param p, Expr.rename_rename]
  change Expr.rename _ (st₀.params p) = Expr.rename _ (st₀.params p)
  congr 1

private theorem recBacked_hidx_un_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    {n₀ n₁ m₀ : Nat}
    {Γ₀ : Ctx ζ₀ m₀ 0 n₀} {Γ₁ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n₁}
    {ls₀ : Fin m₀ → Level ι.nlevels}
    {σ : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels n₀ n₁}
    (hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
      .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)))
    (hσ : (E₀.snoc (.inductive I))[Γ₁] ⊢[.noRec] σ ⊣ (Γ₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){ls₀})
    (st' : NestedState E₀ I)
    {lsR : Fin st'.sig.nlevels → Level m₀}
    (hlsR_eq : (fun l => (lsR l){ls₀}) = st'.levels)
    {psR : Fin st'.sig.nparams → Expr ζ₀ m₀ n₀}
    {ps₁ : Fin st'.sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n₁}
    (hpsR : ∀ q, (((psR q).map (.step .refl)){ls₀}).subst σ = ps₁ q)
    {isL isR : Fin (st'.sig.nindices st'.sort) → Expr ζ₀ m₀ n₀}
    {isL₁ isR₁ : Fin (st'.sig.nindices st'.sort) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n₁}
    (hisL : ∀ j, (((isL j).map (.step .refl)){ls₀}).subst σ = isL₁ j)
    (hisR : ∀ j, (((isR j).map (.step .refl)){ls₀}).subst σ = isR₁ j)
    (hidx_all : ∀ j : Fin (st'.sig.nindices st'.sort),
      E₀[Γ₀] ⊢ isL j ≡ isR j :
        (E₀.get st'.head).block.indexType lsR st'.sort psR isL j) :
    TeleIdxEqNoRec E₀ I Γ₁
      (((E₀.get st'.head).block.indices st'.sort).map (.step .refl))
      st'.levels ps₁ isL₁ isR₁ := by
  intro j
  have hj := ((DefeqR.map (K₂ := .noRec) (Env.Prefix.step (entry := .inductive I) .refl) hMaps (hidx_all j)).instLevel
    ls₀).substitution hσ
  erw [hisL j, hisR j] at hj
  unfold Inductive.indexType at hj
  rw [Expr.map_subst, Expr.instL_subst, Expr.subst_subst] at hj
  have hproj : (((((E₀.get st'.head).block.indices st'.sort).proj j : Expr ζ₀ st'.sig.nlevels _){lsR}).map
      (Sigs.Prefix.step (sig := .inductive ι) .refl)){ls₀} =
      ((((E₀.get st'.head).block.indices st'.sort).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).proj j :
        Expr (ζ₀.snoc (.inductive ι)) st'.sig.nlevels _){st'.levels} := by
    rw [← Expr.map_instL, Expr.instL_instL, ← Ctx.map_proj, ← Expr.map_instL]
    congr 2
  erw [hproj] at hj
  have hsub : Subst.comp (fun v => ((Fin.append psR (fun prev => isL (prev.castLE j.isLt.le)) v).map (.step .refl)){ls₀}) σ =
      Fin.append ps₁ (fun prev => isL₁ (prev.castLE j.isLt.le)) := by
    funext v
    refine Fin.addCases ?_ ?_ v
    · intro q; simp only [Subst.comp, Fin.append_left]; exact hpsR q
    · intro prev; simp only [Subst.comp, Fin.append_right]; exact hisL (prev.castLE j.isLt.le)
  erw [hsub] at hj
  exact hj

private theorem recBacked_substF_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (hIp : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] ok)
    (hσ₀ : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] st₀.params ⊣
      (((E₀.get st₀.head).block.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}))
    (hAllF_noRec : TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True)
      (((E₀.get st₀.head).block.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels})
      (((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels})) :
    ((E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec]
      (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) ⊣
      ((((E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels})) ∧
    ((E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec] ok) := by
  let B := (E₀.get st₀.head).block
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let Γ_F₀ := B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
  let Γ_F := st₀.auxFieldCtx a₁ c₁
  let E' := E₀.snoc (.inductive I)
  let Δ_all := ((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
    (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}
  let sp := Tele.split (Nat.le_add_right st₀.sig.nparams nOrd₀) nRec₀ Δ_all
  have hsp : sp.1 ++ sp.2 = Δ_all := Tele.append_split (Nat.le_add_right st₀.sig.nparams nOrd₀) Δ_all
  have hAllF' : TeleWFR E' .noRec (fun _ => True)
      ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) (sp.1 ++ sp.2) := by
    rwa [hsp]
  obtain ⟨hΔ₁, hΔ₂⟩ := teleWFR_split_zi hAllF'
  have hσ₁ := SubstWFR.liftN hΔ₁ hσ₀
  have htgt : (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Ctx.substN st₀.params nOrd₀ sp.1) ++
      Ctx.substN (Subst.liftN st₀.params nOrd₀) nRec₀ sp.2 = Γ_F := by
    rw [Tele.append_assoc, ← Ctx.substN₂_append, hsp]; rfl
  refine ⟨?_, ?_⟩
  · have hσ₂ := SubstWFR.liftN hΔ₂ hσ₁
    have hsrc : ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} ++ sp.1) ++ sp.2 =
        (Γ_F₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} := by
      rw [Tele.append_assoc, hsp]; simp [Γ_F₀, Δ_all, Ctx.map_append, Ctx.instL_append]
    rwa [hsrc, htgt] at hσ₂
  · have hok₁ := (TeleWFR.substitution hσ₀ hΔ₁).appendCtxWF hIp
    have hok₂ := (TeleWFR.substitution hσ₁ hΔ₂).appendCtxWF hok₁
    rwa [htgt] at hok₂

private theorem recBacked_hidx_finish_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι}
    {n₀ nOrd₀ nRec₀ ar₁ ar₂ : Nat}
    (harity : ar₁ = ar₂)
    {Δ_all : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams (ι.nparams + nOrd₀ + nRec₀)}
    {Δ_r : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + nOrd₀ + nRec₀) (ι.nparams + nOrd₀ + nRec₀ + ar₁)}
    {Γ₀ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n₀}
    {Δ_r₀ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels n₀ (n₀ + ar₁)}
    {σ_F : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels n₀ (ι.nparams + nOrd₀ + nRec₀)}
    (hΓF_ok : (E₀.snoc (.inductive I))[I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Δ_all] ⊢[.noRec] ok)
    (hσ_F : (E₀.snoc (.inductive I))[I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Δ_all] ⊢[.noRec] σ_F ⊣ Γ₀)
    (hΔr₀_wf : TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) Γ₀ Δ_r₀)
    (hΔ_r_eq : Ctx.substN σ_F ar₁ Δ_r₀ = Δ_r)
    {st' stK : NestedState E₀ I}
    (hSk' : StateEqNoRec E₀ I stK st')
    {isL isR : Fin (st'.sig.nindices st'.sort) →
      Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + nOrd₀ + nRec₀ + ar₂)}
    (hidx_un : TeleIdxEqNoRec E₀ I
      ((I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Δ_all) ++ Δ_r)
      (((E₀.get st'.head).block.indices st'.sort).map (.step .refl))
      st'.levels
      (fun q => ((st'.params q).rename (Fin.castLE (by omega : ι.nparams ≤ ι.nparams + nOrd₀ + nRec₀ + ar₂))).rename (Fin.cast (by omega : ι.nparams + nOrd₀ + nRec₀ + ar₂ = ι.nparams + nOrd₀ + nRec₀ + ar₁)))
      (fun j => (isL j).rename (Fin.cast (by omega : ι.nparams + nOrd₀ + nRec₀ + ar₂ = ι.nparams + nOrd₀ + nRec₀ + ar₁)))
      (fun j => (isR j).rename (Fin.cast (by omega : ι.nparams + nOrd₀ + nRec₀ + ar₂ = ι.nparams + nOrd₀ + nRec₀ + ar₁)))) :
    TeleIdxEqNoRec E₀ I
      ((I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Δ_all) ++
        Δ_r.castEnd (by omega : ι.nparams + nOrd₀ + nRec₀ + ar₁ = ι.nparams + nOrd₀ + nRec₀ + ar₂))
      (((E₀.get stK.head).block.indices stK.sort).map (.step .refl))
      stK.levels
      (fun q => (stK.params q).rename (Fin.castLE (by omega : ι.nparams ≤ ι.nparams + nOrd₀ + nRec₀ + ar₂)))
      (fun j => isL (j.cast hSk'.nindices_eq))
      (fun j => isR (j.cast hSk'.nindices_eq)) := by
  have hidx_st' := teleIdxEqNoRec_castEnd_ctx_zi harity hidx_un
  have hΔr_tele := TeleWFR.substitution hσ_F hΔr₀_wf
  rw [hΔ_r_eq] at hΔr_tele
  have hok := (hΔr_tele.castEnd (by omega : _ = ι.nparams + nOrd₀ + nRec₀ + ar₂)).appendCtxWF hΓF_ok
  have hw := substWF_castLE_append_zi (Γ₀ := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
    (Δ_all ++ Δ_r.castEnd (by omega : _ = ι.nparams + nOrd₀ + nRec₀ + ar₂))
    (by rw [← Tele.append_assoc]; exact hok)
  rw [← Tele.append_assoc] at hw
  exact teleIdxEqNoRec_of_stateEqNoRec (S := fun _ : Fin 1 => stK) hE₀ _ hw (k' := 0) hSk' hidx_st'

private theorem recBacked_idx_retype_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ℓ n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} (hΓ : E₀[Γ] ⊢ ok)
    {ι₁ ι₂ : IndSig} (hι : ι₁ = ι₂)
    {η₁ : Head ζ₀ (.inductive ι₁)} {η₂ : Head ζ₀ (.inductive ι₂)} (hη : HEq η₁ η₂)
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts} (hs : HEq s₁ s₂)
    {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ} (hls : HEq ls₁ ls₂)
    {ps₁ : Fin ι₁.nparams → Expr ζ₀ ℓ n} {ps₂ : Fin ι₂.nparams → Expr ζ₀ ℓ n}
    {is₁ : Fin (ι₁.nindices s₁) → Expr ζ₀ ℓ n} {is₂ : Fin (ι₂.nindices s₂) → Expr ζ₀ ℓ n}
    (hni : ι₂.nindices s₂ = ι₁.nindices s₁)
    (hind : E₀[Γ] ⊢ .ind η₁ s₁ ls₁ ps₁ is₁ ≡ .ind η₂ s₂ ls₂ ps₂ is₂ typ)
    (hps : ∀ p : Fin ι₁.nparams, ∃ T, E₀[Γ] ⊢ ps₁ p ≡ ps₂ (p.cast (congrArg IndSig.nparams hι)) : T)
    (his : ∀ (i : Fin (ι₁.nindices s₁)) (hi : i.val < ι₂.nindices s₂),
      ∃ T, E₀[Γ] ⊢ is₁ i ≡ is₂ ⟨i.val, hi⟩ : T) :
    ∀ j : Fin (ι₂.nindices s₂),
      E₀[Γ] ⊢ is₁ (j.cast hni) ≡ is₂ j :
        (E₀.get η₂).block.indexType ls₂ s₂ ps₂ (fun prev => is₁ (prev.cast hni)) j := by
  subst hι
  cases hη
  cases hs
  cases hls
  have ⟨_, hL_ty⟩ := hind.left
  obtain ⟨_, _, hpsL_ty, hisL_ty, _⟩ := Defeq.ind_inv hL_ty
  have hB_t := hE₀.inductiveWF η₁
  have hps_rt : ∀ p : Fin ι₁.nparams,
      E₀[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₀.get η₁).block.paramType ls₁ ps₁ p := fun p => by
    obtain ⟨Tp, hp⟩ := hps p
    exact hp.retype hE₀ hΓ (hB_t.paramType_conv p hpsL_ty)
  have his_rt : ∀ j : Fin (ι₁.nindices s₁),
      E₀[Γ] ⊢ is₁ j ≡ is₂ j : (E₀.get η₁).block.indexType ls₁ s₁ ps₁ is₁ j := fun j => by
    obtain ⟨Tj, hj⟩ := his j j.isLt
    exact hj.retype hE₀ hΓ (hB_t.indexType_conv j hpsL_ty hisL_ty)
  intro j
  exact (hB_t.indexType_congr j hps_rt (fun prev => (his_rt prev).left)).conv (his_rt j)

private theorem sortType_to_ind_zi {ζ₀ : Sigs} {ι' : IndSig}
    (J : Inductive ζ₀ ι') (η' : Head ζ₀ (.inductive ι'))
    (t' : ι'.SortIdx) {ℓ' m' : Nat} (ls' : Fin ι'.nlevels → Level ℓ')
    (ps' : Fin ι'.nparams → Expr ζ₀ ℓ' m') (is' : Fin (ι'.allNindices t') → Expr ζ₀ ℓ' m') :
    ∃ (ιt : IndSig) (ηt : Head ζ₀ (.inductive ιt)) (st' : Fin ιt.nsorts)
      (lst : Fin ιt.nlevels → Level ℓ') (pst : Fin ιt.nparams → Expr ζ₀ ℓ' m')
      (ist : Fin (ιt.nindices st') → Expr ζ₀ ℓ' m')
      (hni : ιt.nindices st' = ι'.allNindices t'),
      J.sortType η' t' ls' ps' is' = .ind ηt st' lst pst ist ∧
      (∀ j, ist j = is' (j.cast hni)) := by
  cases t' with
  | inl s' => exact ⟨ι', η', s', ls', ps', is', rfl, rfl, fun _ => rfl⟩
  | inr a' => exact ⟨(J.auxSorts a').containerSig, (J.auxSorts a').head, (J.auxSorts a').sort,
      J.auxLevels a' ls', J.auxParams η' a' ls' ps',
      fun i => is' (i.cast (J.auxSorts a').nindices_eq), (J.auxSorts a').nindices_eq, rfl, fun _ => rfl⟩

private theorem recBacked_hpi_eq_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    (hf_pos : ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = (st₀.sig.auxCtors a₁ c₁).ctorNfields + r.val) :
    let B := (E₀.get st₀.head).block
    let aux₁ := B.auxSorts a₁
    let ac₁ := aux₁.ctors c₁
    let st := st₀.fam (.inr a₁)
    let c' := c₁.cast aux₁.nctors_eq.symm
    let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
    let I_a := (E₀.get aux₁.head).block
    let Γ_F₀ := B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
    TeleWF E₀ (fun _ => True) B.params (E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁) ∧
    (E₀[Γ_F₀] ⊢ ok) ∧
    (E₀[Γ_F₀] ⊢
      rfd.instantiatedType I_a aux₁.head (B.auxLevels a₁ Level.param)
        (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
        (Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
          fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (aux₁.ctorArity_eq c₁).1)) ≡
      Ctx.pi (B.sortType st₀.head ((st₀.sig.auxCtors a₁ c₁).ihTarget f) Level.param
        (fun p => .var ⟨p.val, by omega⟩) (fun i => (ac₁.ihIndices f i).instSelf st₀.head))
        ((ac₁.ihTele f).instSelf st₀.head) typ) := by
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let n₀ := st₀.sig.nparams + nOrd₀ + nRec₀
  let Γ_F₀ : Ctx ζ₀ st₀.sig.nlevels 0 n₀ :=
    B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
  have hB₀ : InductiveWF E₀ st₀.head := hE₀.inductiveWF st₀.head
  have hΓp : E₀[B.params] ⊢ ok := by simpa using hB₀.params.appendCtxWF .nil
  have hvarp : ∀ p : Fin st₀.sig.nparams, E₀[B.params] ⊢ .var p : B.paramType Level.param .var p := by
    intro p
    have h := Inductive.paramType_var (k := 0) (I := B) (ls := Level.param) (Δ := .nil) p
      (by simpa using hΓp)
    simpa using h
  have hAllF := hB₀.allFieldTele (.inr a₁) c₁ hΓp hvarp
  have hΓ_F₀ : E₀[Γ_F₀] ⊢ ok := hAllF.appendCtxWF hΓp
  have hconv_ih := hB₀.auxCtor_ihConv_raw a₁ c₁ f
  have hr_aux : r.val < nRec₀ := Nat.lt_of_lt_of_eq r.isLt (aux₁.ctorArity_eq c₁).2
  let r_aux : Fin nRec₀ := ⟨r.val, hr_aux⟩
  have hrec_var := hB₀.auxFieldRecursive a₁ c₁ r_aux hΓp hvarp
  have hvar_eq : ((st₀.sig.auxCtors a₁ c₁).fieldRecursive r_aux : Expr ζ₀ st₀.sig.nlevels n₀) =
      Expr.var (⟨st₀.sig.nparams + ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val,
        by have h := ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).isLt; omega⟩ : Var n₀) := by
    unfold AuxCtorSig.fieldRecursive
    congr 1; apply Fin.ext; simp only [Fin.val_natAdd, r_aux]; omega
  rw [hvar_eq] at hrec_var
  have hvar_ty := hΓ_F₀.var
    (⟨st₀.sig.nparams + ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val,
      by have h := ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).isLt; omega⟩ : Var n₀)
  exact ⟨hAllF, hΓ_F₀, (Defeq.uniqTy hE₀ hΓ_F₀ hrec_var hvar_ty).trans hconv_ih⟩

private theorem recBacked_build_σF_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι} (st₀ : NestedState E₀ I)
    (hpt₀ : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
      (st₀.params q) (st₀.params q)
      (((E₀.snoc (.inductive I)).get (.there st₀.head)).block.paramType st₀.levels st₀.params q))
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (hIp : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] ok)
    (hAllF : TeleWF E₀ (fun _ => True) (E₀.get st₀.head).block.params (E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁)) :
    let B := (E₀.get st₀.head).block
    let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
    let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
    let Γ_F₀ := B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
    let σ_F := Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
    ((E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec] σ_F ⊣
      ((Γ_F₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels})) ∧
    ((E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec] ok) ∧
    (∀ p : Fin st₀.sig.nparams,
      σ_F (Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ p)) =
        (st₀.params p).rename (fun v => Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ v))) := by
  let B := (E₀.get st₀.head).block
  let E' := E₀.snoc (.inductive I)
  have hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
      .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)) := fun _ _ _ => trivial
  have hσ₀ : E'[I.params.map (.step .refl)] ⊢[.noRec] st₀.params ⊣
      ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) := by
    intro q
    have hq := hpt₀ q
    have hblk : (E'.get (.there st₀.head)).block = B.map (.step .refl) :=
      Entry.block_map (E₀.get st₀.head) (.step .refl)
    rw [hblk] at hq
    have hget : (((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).get q).subst st₀.params =
        (B.map (.step .refl)).paramType st₀.levels st₀.params q := by
      rw [Ctx.get_subst _ _ q q.val q.isLt rfl, ← Ctx.entry_instL]
      rfl
    rw [hget]; exact hq
  let Δ_all := ((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
    (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}
  have hAllF_noRec : TeleWFR E' .noRec (fun _ => True)
      ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) Δ_all :=
    (TeleWFR.map (K₂ := .noRec) (Env.Prefix.step (entry := .inductive I) .refl) hMaps hAllF).instLevel
      (Q := fun _ => True) st₀.levels fun _ => trivial
  obtain ⟨hσ_F, hΓF_ok⟩ := recBacked_substF_zi st₀ a₁ c₁ hIp hσ₀ hAllF_noRec
  refine ⟨hσ_F, hΓF_ok, fun p => ?_⟩
  rw [Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
  rfl

private theorem recBacked_hσ_r₀_comp_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι} (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (hbase : ι.nparams + ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields ≤
      ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
    (hσF_param : ∀ p : Fin st₀.sig.nparams,
      Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
        (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNrecFields (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNfields p)) =
      (st₀.params p).rename (fun v => Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
        (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNfields v))) :
    let B := (E₀.get st₀.head).block
    let aux₁ := B.auxSorts a₁
    let st := st₀.fam (.inr a₁)
    let c' := c₁.cast aux₁.nctors_eq.symm
    let nOrd := (st.sig.ctors st.sort c').nfields
    let σ_r₀ : Subst ζ₀ st₀.sig.nlevels (aux₁.containerSig.nparams + nOrd)
      (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :=
      Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
        fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (aux₁.ctorArity_eq c₁).1)
    let σ_F := Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
    ∀ w : Fin (aux₁.containerSig.nparams + nOrd),
      (((σ_r₀ w).map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).subst σ_F =
      ((Subst.liftN st.params nOrd) w).rename (Fin.castLE hbase) := by
  dsimp only; intro w
  refine Fin.addCases ?_ ?_ w
  · intro q
    simp only [Fin.append_left, Inductive.auxParams,
      Expr.instL_param, Expr.map_subst, Expr.instL_subst, Expr.subst_subst]
    erw [Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_rename]
    change Expr.subst _ _ = Expr.rename _ (((((((E₀.get st₀.head).block.auxSorts a₁).params q).instSelf st₀.head).map
      (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).subst st₀.params)
    rw [Expr.subst_rename]
    congr 1
    funext p
    change Expr.subst _ (((((Expr.var p : Expr ζ₀ st₀.sig.nlevels st₀.sig.nparams).wkN _).wkN _).map
      (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) = (st₀.params p).rename _
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename]
    change Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
      (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNrecFields (Fin.castAdd (st₀.sig.auxCtors a₁ c₁).ctorNfields p)) =
      (st₀.params p).rename _
    rw [hσF_param p]
    congr 1
  · intro g
    simp only [Fin.append_right, AuxCtorSig.fieldOrdinary]
    rw [Expr.wkN_eq_rename]
    change Subst.liftN (Subst.liftN st₀.params _) _
        (Fin.castAdd _ (Fin.natAdd st₀.sig.nparams (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))) = _
    rw [Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename]
    erw [Subst.liftN_var]
    change Expr.var _ = Expr.var _
    congr 1

private theorem recBacked_hΔ_r_eq_zi {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι} (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (hbase : ι.nparams + ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields ≤
      ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
    (hauxL_inst : ∀ (l : Fin ((E₀.get st₀.head).block.auxSorts a₁).containerSig.nlevels),
      ((E₀.get st₀.head).block.auxLevels a₁ Level.param l){st₀.levels} = (st₀.fam (.inr a₁)).levels l)
    (hσ_r₀_comp : ∀ w : Fin (((E₀.get st₀.head).block.auxSorts a₁).containerSig.nparams +
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields),
      ((((Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
          (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))) w).map
          (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).subst
        (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) =
      ((Subst.liftN (st₀.fam (.inr a₁)).params
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields) w).rename (Fin.castLE hbase)) :
    let B := (E₀.get st₀.head).block
    let aux₁ := B.auxSorts a₁
    let st := st₀.fam (.inr a₁)
    let c' := c₁.cast aux₁.nctors_eq.symm
    let nOrd := (st.sig.ctors st.sort c').nfields
    let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
    let σ_r₀ : Subst ζ₀ st₀.sig.nlevels (aux₁.containerSig.nparams + nOrd)
      (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :=
      Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
        fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (aux₁.ctorArity_eq c₁).1)
    let Δ_r₀ := rfd.instantiatedTelescope (B.auxLevels a₁ Level.param) σ_r₀
    let σ_F := Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
    Ctx.substN σ_F ((st.sig.ctors st.sort c').recursiveArity r)
      ((Δ_r₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) =
    Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele) := by
  dsimp only [RecField.instantiatedTelescope, NestedState.substTele₂]
  erw [ctx_map_substN_zi, ctx_instL_substN_zi, ctx_substN_substN_zi, ctx_substN_rename_zi]
  congr 1
  · funext v; exact hσ_r₀_comp v
  erw [Ctx.map_instL (Sigs.Prefix.step (sig := .inductive ι) .refl) ((E₀.get st₀.head).block.auxLevels a₁ Level.param) _,
    Ctx.instL_instL ((E₀.get st₀.head).block.auxLevels a₁ Level.param) st₀.levels]
  congr 1; funext l; exact hauxL_inst l

private theorem recBacked_assemble_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I) (fam : st₀.sig.SortIdx → Fin nStates)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (k' : Fin nStates)
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    (hf_pos : ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = (st₀.sig.auxCtors a₁ c₁).ctorNfields + r.val)
    (hk' : k' = fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f))
    (hSk' : StateEqNoRec E₀ I (S k') (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)))
    (harity : ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r =
      (st₀.sig.auxCtors a₁ c₁).ihArity f)
    (hbase : ι.nparams + ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields ≤
      ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
    {ιL : IndSig} {sL : Fin ιL.nsorts}
    {isL : Fin (ιL.nindices sL) → Expr ζ₀ st₀.sig.nlevels
      (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields +
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r)}
    (hniL : ιL.nindices sL = (st₀.fam (.inr a₁)).sig.allNindices
      (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveTarget r))
    (hni_LR : (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sig.nindices
      (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sort = ιL.nindices sL)
    (hisL_eq : ∀ j : Fin (ιL.nindices sL), isL j =
      ((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedIndices
        ((E₀.get st₀.head).block.auxSorts a₁).head
        ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
        (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
          (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))))
        (j.cast hniL))
    (hTeleAll : TeleEqAll E₀ ((E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁)
      ((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedTelescope
        ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
        (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
          (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))))
      (((((E₀.get st₀.head).block.auxSorts a₁).ctors c₁).ihTele f).instSelf st₀.head |>.castEnd
        (congrArg ((st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) + ·) harity.symm)))
    (hΓ_r₀ : E₀[((E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁) ++
      ((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedTelescope
        ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
        (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
          (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))))] ⊢ ok)
    (hσ_F : (E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec]
      Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields ⊣
      ((((E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}))
    (hΓF_ok : (E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec] ok)
    (hauxL_inst : ∀ (l : Fin ((E₀.get st₀.head).block.auxSorts a₁).containerSig.nlevels),
      ((E₀.get st₀.head).block.auxLevels a₁ Level.param l){st₀.levels} = (st₀.fam (.inr a₁)).levels l)
    (hσ_r₀_comp : ∀ w : Fin (((E₀.get st₀.head).block.auxSorts a₁).containerSig.nparams +
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields),
      ((((Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
          (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))) w).map
          (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).subst
        (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) =
      ((Subst.liftN (st₀.fam (.inr a₁)).params
        ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields) w).rename (Fin.castLE hbase))
    (hΔ_r_eq : Ctx.substN (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
      (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r)
      ((((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedTelescope
          ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
          (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
            (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1)))).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) =
      Ctx.renameN (Fin.castLE hbase) ((st₀.fam (.inr a₁)).substTele₂
        (((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).tele))
    {lsR : Fin (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sig.nlevels → Level st₀.sig.nlevels}
    {psR : Fin (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sig.nparams →
      Expr ζ₀ st₀.sig.nlevels (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f)}
    (hlsR_eq : (fun l => (lsR l){st₀.levels}) = (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).levels)
    (hpsR_eq : ∀ q : Fin (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sig.nparams,
      ((((psR q).rename (Fin.cast (congrArg ((st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) + ·) harity.symm))).map (.step .refl)){st₀.levels}).subst
        ((Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields) (st₀.sig.auxCtors a₁ c₁).ctorNrecFields).liftN
          (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
            (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r)) =
      (((st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).params q).rename
        (Fin.castLE (by omega : ι.nparams ≤ ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f))).rename (Fin.cast (by omega)))
    (hidx_all : ∀ (j : Fin ((st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sig.nindices
        (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sort)),
      E₀[((E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁) ++
        ((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedTelescope
          ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
          (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
            (fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))))] ⊢
        isL (j.cast hni_LR) ≡
        ((((((E₀.get st₀.head).block.auxSorts a₁).ctors c₁).ihIndices f
          (j.cast (st₀.fam_nindices ((st₀.sig.auxCtors a₁ c₁).ihTarget f)))).instSelf st₀.head).rename
          (Fin.cast (congrArg ((st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
            (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) + ·) harity.symm))) :
        (E₀.get (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).head).block.indexType lsR
          (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)).sort
          (fun q => (psR q).rename (Fin.cast (congrArg ((st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
            (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) + ·) harity.symm)))
          (fun prev => isL (prev.cast hni_LR)) j) :
    NestedRecEdgeBacked S st₀ fam a₁ c₁ r k' := by
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let st := st₀.fam (.inr a₁)
  let c' := c₁.cast aux₁.nctors_eq.symm
  let nOrd := (st.sig.ctors st.sort c').nfields
  let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let n₀ := st₀.sig.nparams + nOrd₀ + nRec₀
  let Γ_F₀ := B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
  let σ_r₀ : Subst ζ₀ st₀.sig.nlevels (aux₁.containerSig.nparams + nOrd) n₀ :=
    Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
      fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (aux₁.ctorArity_eq c₁).1)
  let Δ_r₀ := rfd.instantiatedTelescope (B.auxLevels a₁ Level.param) σ_r₀
  let tgt := (st₀.sig.auxCtors a₁ c₁).ihTarget f
  let st' := st₀.fam tgt
  let E' := E₀.snoc (.inductive I)
  let σ_F := Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  have hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
      .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)) := fun _ _ _ => trivial
  let Δ_ih₀ := (ac₁.ihTele f).instSelf st₀.head
  refine ⟨f, hf_pos, hk', harity, ?_, ?_⟩
  · have hTele_noRec := teleEqAll_to_teleEqNoRec st₀.levels hσ_F hTeleAll
    rw [hΔ_r_eq, ctx_substN_map_instL_castEnd_zi (.step .refl) harity st₀.levels σ_F Δ_ih₀] at hTele_noRec
    exact teleEqNoRec_castEnd_right_zi harity hTele_noRec
  · have hidxEqI : (S k').sig.nindices (S k').sort = st₀.sig.allNindices tgt :=
      hSk'.nindices_eq.trans (st₀.fam_nindices tgt)
    have hidxEqR : (S k').sig.nindices (S k').sort =
        st.sig.allNindices ((st.sig.ctors st.sort c').recursiveTarget r) :=
      hSk'.nindices_eq.trans (hni_LR.trans hniL)
    refine ⟨hidxEqR, hidxEqI, ?_⟩
    have hΔr₀_wf : TeleWFR E' .noRec (fun _ => True)
        ((Γ_F₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) ((Δ_r₀.map (.step .refl)){st₀.levels}) :=
      (TeleWFR.map (K₂ := .noRec) (Env.Prefix.step (entry := .inductive I) .refl) hMaps
        (teleWFR_of_ctxWF_append_zi hΓ_r₀)).instLevel st₀.levels (fun _ => trivial)
    have hσ_r : E'[st₀.auxFieldCtx a₁ c₁ ++ Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)] ⊢[.noRec]
        σ_F.liftN ((st.sig.ctors st.sort c').recursiveArity r) ⊣
        ((Γ_F₀ ++ Δ_r₀).map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} := by
      have h1 := SubstWFR.liftN hΔr₀_wf hσ_F
      erw [hΔ_r_eq] at h1
      rw [Ctx.map_append, Ctx.instL_append]
      exact h1
    have hisL_tr : ∀ j : Fin (st'.sig.nindices st'.sort),
        (((isL (j.cast hni_LR)).map (.step .refl)){st₀.levels}).subst
          (σ_F.liftN ((st.sig.ctors st.sort c').recursiveArity r)) =
        ((st.substParams₂ ((rfd.indices ((j.cast hni_LR).cast hniL)).instSelf st.head)).rename
          (wkInsertCastRen hbase harity)).rename
          (Fin.cast (congrArg ((ι.nparams + nOrd₀ + nRec₀) + ·) harity.symm)) := fun j => by
      rw [hisL_eq (j.cast hni_LR)]
      exact recBacked_hisL_tr_zi st₀ a₁ c₁ f r harity hbase hauxL_inst hσ_r₀_comp
        ((rfd.indices ((j.cast hni_LR).cast hniL)).instSelf aux₁.head)
    have hisR_tr : ∀ j : Fin (st'.sig.nindices st'.sort),
        (((((ac₁.ihIndices f (j.cast (st₀.fam_nindices tgt))).instSelf st₀.head).rename
            (Fin.cast (congrArg (n₀ + ·) harity.symm))).map (.step .refl)){st₀.levels}).subst
          (σ_F.liftN ((st.sig.ctors st.sort c').recursiveArity r)) =
        (st₀.substParams₃ ((ac₁.ihIndices f (j.cast (st₀.fam_nindices tgt))).instSelf st₀.head)).rename
          (Fin.cast (congrArg ((ι.nparams + nOrd₀ + nRec₀) + ·) harity.symm)) := fun j => by
      erw [expr_map_instL_subst_rename_cast_zi harity st₀.levels σ_F]
      rfl
    have hidx_un := recBacked_hidx_un_zi hMaps hσ_r st' hlsR_eq hpsR_eq hisL_tr hisR_tr
      (isL := fun j => isL (j.cast hni_LR))
      (isR := fun j => ((ac₁.ihIndices f (j.cast (st₀.fam_nindices tgt))).instSelf st₀.head).rename
        (Fin.cast (congrArg (n₀ + ·) harity.symm)))
      hidx_all
    exact recBacked_hidx_finish_zi hE₀ harity hΓF_ok hσ_F hΔr₀_wf hΔ_r_eq hSk' hidx_un

private def recBacked_lsR_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I) (t : st₀.sig.SortIdx) :
    Fin (st₀.fam t).sig.nlevels → Level st₀.sig.nlevels :=
  match t with
  | .inl _ => Level.param
  | .inr a' => (E₀.get st₀.head).block.auxLevels a' Level.param

private def recBacked_psR_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I) (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs) (t : st₀.sig.SortIdx) :
    Fin (st₀.fam t).sig.nparams →
      Expr ζ₀ st₀.sig.nlevels
        (st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
  match t with
  | .inl _ => fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (by
      change st₀.sig.nparams ≤ st₀.sig.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields +
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields + (st₀.sig.auxCtors a₁ c₁).ihArity f
      omega)⟩
  | .inr a' => (E₀.get st₀.head).block.auxParams st₀.head a' Level.param
      (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (by omega)⟩)

private theorem recBacked_invert_core_zi {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    (hΓ_F₀ : E₀[(E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁] ⊢ ok)
    (hpi_eq : E₀[(E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁] ⊢
      Ctx.pi ((E₀.get ((E₀.get st₀.head).block.auxSorts a₁).head).block.sortType
          ((E₀.get st₀.head).block.auxSorts a₁).head
          (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
            (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveTarget r)
          ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
          (fun q => ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var) q).wkN
            (((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
              (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursiveArity r))
          ((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
            (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedIndices
            ((E₀.get st₀.head).block.auxSorts a₁).head
            ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
            (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
              fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))))
        ((((E₀.get (st₀.fam (.inr a₁)).head).block.ctors (st₀.fam (.inr a₁)).sort
          (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).recursive r).instantiatedTelescope
          ((E₀.get st₀.head).block.auxLevels a₁ Level.param)
          (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
            fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (((E₀.get st₀.head).block.auxSorts a₁).ctorArity_eq c₁).1))) ≡
      Ctx.pi ((E₀.get st₀.head).block.sortType st₀.head ((st₀.sig.auxCtors a₁ c₁).ihTarget f) Level.param
          (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (by omega)⟩)
          (fun i => (((((E₀.get st₀.head).block.auxSorts a₁).ctors c₁).ihIndices f i).instSelf st₀.head)))
        (((((E₀.get st₀.head).block.auxSorts a₁).ctors c₁).ihTele f).instSelf st₀.head) typ) :
    let B := (E₀.get st₀.head).block
    let aux₁ := B.auxSorts a₁
    let ac₁ := aux₁.ctors c₁
    let st := st₀.fam (.inr a₁)
    let c' := c₁.cast aux₁.nctors_eq.symm
    let nOrd := (st.sig.ctors st.sort c').nfields
    let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
    let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
    let n₀ := st₀.sig.nparams + nOrd₀ + nRec₀
    let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
    let σ_r₀ : Subst ζ₀ st₀.sig.nlevels (aux₁.containerSig.nparams + nOrd) n₀ :=
      Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
        fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (aux₁.ctorArity_eq c₁).1)
    let Δ_r₀ : Ctx ζ₀ st₀.sig.nlevels n₀ (n₀ + (st.sig.ctors st.sort c').recursiveArity r) :=
      rfd.instantiatedTelescope (B.auxLevels a₁ Level.param) σ_r₀
    let is_r₀ := rfd.instantiatedIndices aux₁.head (B.auxLevels a₁ Level.param) σ_r₀
    let Γ_F₀ := B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
    let tgt := (st₀.sig.auxCtors a₁ c₁).ihTarget f
    let st' := st₀.fam tgt
    ∃ (harity : (st.sig.ctors st.sort c').recursiveArity r = (st₀.sig.auxCtors a₁ c₁).ihArity f)
      (ιL : IndSig) (sL : Fin ιL.nsorts)
      (isL : Fin (ιL.nindices sL) → Expr ζ₀ st₀.sig.nlevels (n₀ + (st.sig.ctors st.sort c').recursiveArity r))
      (hniL : ιL.nindices sL = st.sig.allNindices ((st.sig.ctors st.sort c').recursiveTarget r))
      (hni_LR : st'.sig.nindices st'.sort = ιL.nindices sL),
      (∀ j : Fin (ιL.nindices sL), isL j = is_r₀ (j.cast hniL)) ∧
      TeleEqAll E₀ Γ_F₀ Δ_r₀ (((ac₁.ihTele f).instSelf st₀.head).castEnd (congrArg (n₀ + ·) harity.symm)) ∧
      (E₀[Γ_F₀ ++ Δ_r₀] ⊢ ok) ∧
      (∀ j : Fin (st'.sig.nindices st'.sort),
        E₀[Γ_F₀ ++ Δ_r₀] ⊢ isL (j.cast hni_LR) ≡
          (((ac₁.ihIndices f (j.cast (st₀.fam_nindices tgt))).instSelf st₀.head).rename
            (Fin.cast (congrArg (n₀ + ·) harity.symm))) :
          (E₀.get st'.head).block.indexType (recBacked_lsR_zi st₀ tgt) st'.sort
            (fun q => (recBacked_psR_zi st₀ a₁ c₁ f tgt q).rename (Fin.cast (congrArg (n₀ + ·) harity.symm)))
            (fun prev => isL (prev.cast hni_LR)) j) := by
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let st := st₀.fam (.inr a₁)
  let c' := c₁.cast aux₁.nctors_eq.symm
  let nOrd := (st.sig.ctors st.sort c').nfields
  let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
  let I_a := (E₀.get aux₁.head).block
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let n₀ := st₀.sig.nparams + nOrd₀ + nRec₀
  let σ_r₀ : Subst ζ₀ st₀.sig.nlevels (aux₁.containerSig.nparams + nOrd) n₀ :=
    Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
      fun g => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (g.cast (aux₁.ctorArity_eq c₁).1)
  let Δ_r₀ : Ctx ζ₀ st₀.sig.nlevels n₀ (n₀ + (st.sig.ctors st.sort c').recursiveArity r) :=
    rfd.instantiatedTelescope (B.auxLevels a₁ Level.param) σ_r₀
  let is_r₀ := rfd.instantiatedIndices aux₁.head (B.auxLevels a₁ Level.param) σ_r₀
  let ps_r₀ := fun q => (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var) q).wkN
    ((st.sig.ctors st.sort c').recursiveArity r)
  let Δ_ih₀ : Ctx ζ₀ st₀.sig.nlevels n₀ (n₀ + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
    (ac₁.ihTele f).instSelf st₀.head
  let is_ih₀ := fun i => (ac₁.ihIndices f i).instSelf st₀.head
  obtain ⟨ιL, ηL, sL, lsL, psL, isL, hniL, hL_ind, hisL_eq⟩ := sortType_to_ind_zi I_a aux₁.head
    ((st.sig.ctors st.sort c').recursiveTarget r) (B.auxLevels a₁ Level.param) ps_r₀ is_r₀
  let tgt := (st₀.sig.auxCtors a₁ c₁).ihTarget f
  let st' := st₀.fam tgt
  have hR_gen : ∀ (t : st₀.sig.SortIdx)
      (is : Fin (st₀.sig.allNindices t) → Expr ζ₀ st₀.sig.nlevels (n₀ + (st₀.sig.auxCtors a₁ c₁).ihArity f)),
      B.sortType st₀.head t Level.param (fun p => .var ⟨p.val, by omega⟩) is =
        .ind (st₀.fam t).head (st₀.fam t).sort (recBacked_lsR_zi st₀ t) (recBacked_psR_zi st₀ a₁ c₁ f t)
          (fun j => is (j.cast (st₀.fam_nindices t))) := fun t _ => by cases t <;> rfl
  let Γ_F₀ : Ctx ζ₀ st₀.sig.nlevels 0 n₀ :=
    B.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁
  change E₀[Γ_F₀] ⊢ Ctx.pi (I_a.sortType aux₁.head ((st.sig.ctors st.sort c').recursiveTarget r)
      (B.auxLevels a₁ Level.param) ps_r₀ is_r₀) Δ_r₀ ≡
    Ctx.pi (B.sortType st₀.head tgt Level.param
      (fun p => .var ⟨p.val, by omega⟩) is_ih₀) Δ_ih₀ typ at hpi_eq
  have hpi_eq' : E₀[Γ_F₀] ⊢ Ctx.pi (Expr.ind ηL sL lsL psL isL) Δ_r₀ ≡
      Ctx.pi (Expr.ind st'.head st'.sort (recBacked_lsR_zi st₀ tgt) (recBacked_psR_zi st₀ a₁ c₁ f tgt)
        (fun j => is_ih₀ (j.cast (st₀.fam_nindices tgt)))) Δ_ih₀ typ :=
    congrArg (Ctx.pi · Δ_r₀) hL_ind ▸ congrArg (Ctx.pi · Δ_ih₀) (hR_gen tgt is_ih₀) ▸ hpi_eq
  obtain ⟨harity, hTeleAll, hΓ_r₀, hind_eq⟩ := pi_ind_typeEq_inv hE₀ Δ_r₀ Δ_ih₀ hΓ_F₀ hpi_eq'
  have hind_eq' : E₀[Γ_F₀ ++ Δ_r₀] ⊢ Expr.ind ηL sL lsL psL isL ≡
      Expr.ind st'.head st'.sort (recBacked_lsR_zi st₀ tgt)
        (fun q => (recBacked_psR_zi st₀ a₁ c₁ f tgt q).rename (Fin.cast (congrArg (n₀ + ·) harity.symm)))
        (fun j => (is_ih₀ (j.cast (st₀.fam_nindices tgt))).rename (Fin.cast (congrArg (n₀ + ·) harity.symm))) typ :=
    hind_eq
  obtain ⟨hι_eq, hη_heq, hs_heq, hls_heq, hps_eq, his_eq⟩ := typeEq_ind_inj hE₀ hΓ_r₀ hind_eq'
  have hni_LR : st'.sig.nindices st'.sort = ιL.nindices sL := by
    have hgo : ∀ {ι₁ ι₂ : IndSig} (hι : ι₁ = ι₂) {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
        (hs : HEq s₁ s₂), ι₂.nindices s₂ = ι₁.nindices s₁ := by
      intro _ _ hι; subst hι; intro _ _ hs; cases hs; rfl
    exact hgo hι_eq hs_heq
  have hidx_all := recBacked_idx_retype_zi hE₀ hΓ_r₀ hι_eq hη_heq hs_heq hls_heq hni_LR hind_eq hps_eq (fun i _ => his_eq i hni_LR.symm)
  exact ⟨harity, ιL, sL, isL, hniL, hni_LR, hisL_eq, hTeleAll, hΓ_r₀, hidx_all⟩

/-- Pure `Metalean` core of `recBacked_of_matched`: given an `(M8)` IH slot `f` of `st₀` at
`(a₁, c₁)` whose position equals `ctorNfields + r` and whose target matches `k' = fam (ihTarget f)`,
`auxCtor_ihConv_raw` + `auxFieldRecursive` + `pi_ind_typeEq_inv` in `E₀` at `.all` yields
`NestedRecEdgeBacked` in `E₀.snoc (.inductive I)` at `.noRec`. -/
theorem recBacked_of_ihSlot {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I)
    (hpt₀ : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
      (st₀.params q) (st₀.params q)
      (((E₀.snoc (.inductive I)).get (.there st₀.head)).block.paramType st₀.levels st₀.params q))
    (fam : st₀.sig.SortIdx → Fin nStates)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (k' : Fin nStates)
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    (hf_pos : ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = (st₀.sig.auxCtors a₁ c₁).ctorNfields + r.val)
    (hk' : k' = fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f))
    (hSk' : StateEqNoRec E₀ I (S k') (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)))
    (hIp : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] ok) :
    NestedRecEdgeBacked S st₀ fam a₁ c₁ r k' := by
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let st := st₀.fam (.inr a₁)
  let c' := c₁.cast aux₁.nctors_eq.symm
  let nOrd := (st.sig.ctors st.sort c').nfields
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let n₀ := st₀.sig.nparams + nOrd₀ + nRec₀
  let nF := ι.nparams + nOrd₀ + nRec₀
  let tgt := (st₀.sig.auxCtors a₁ c₁).ihTarget f
  obtain ⟨hAllF, hΓ_F₀, hpi_eq⟩ := recBacked_hpi_eq_zi hE₀ st₀ a₁ c₁ r f hf_pos
  obtain ⟨harity, ιL, sL, isL, hniL, hni_LR, hisL_eq, hTeleAll, hΓ_r₀, hidx_all⟩ :=
    recBacked_invert_core_zi hE₀ st₀ a₁ c₁ r f hΓ_F₀ hpi_eq
  obtain ⟨hσ_F, hΓF_ok, hσF_param⟩ := recBacked_build_σF_zi st₀ hpt₀ a₁ c₁ hIp hAllF
  have hbase : ι.nparams + nOrd ≤ nF := by
    have h1 : nOrd = nOrd₀ := (aux₁.ctorArity_eq c₁).1
    change ι.nparams + nOrd ≤ ι.nparams + nOrd₀ + nRec₀; omega
  have hσ_r₀_comp := recBacked_hσ_r₀_comp_zi st₀ a₁ c₁ hbase hσF_param
  have hauxL_inst : ∀ (l : Fin aux₁.containerSig.nlevels),
      (B.auxLevels a₁ Level.param l){st₀.levels} = st.levels l := fun l => by
    change ((aux₁.levels l){Level.param}){st₀.levels} = (aux₁.levels l){st₀.levels}
    rw [Level.inst_id]
  have hΔ_r_eq := recBacked_hΔ_r_eq_zi st₀ a₁ c₁ r hbase hauxL_inst hσ_r₀_comp
  have hlsR_gen : ∀ t : st₀.sig.SortIdx, (fun l => (recBacked_lsR_zi st₀ t l){st₀.levels}) = (st₀.fam t).levels := fun t => by
    funext l; cases t with
    | inl _ => rfl
    | inr a' =>
      change (((B.auxSorts a').levels l){Level.param}){st₀.levels} = ((B.auxSorts a').levels l){st₀.levels}
      rw [Level.inst_id]
  let σ_F : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels n₀ nF :=
    Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  have hpsR_gen : ∀ (t : st₀.sig.SortIdx) (q : Fin (st₀.fam t).sig.nparams),
      ((((recBacked_psR_zi st₀ a₁ c₁ f t q).rename (Fin.cast (congrArg (n₀ + ·) harity.symm))).map (.step .refl)){st₀.levels}).subst
        (σ_F.liftN ((st.sig.ctors st.sort c').recursiveArity r)) =
      (((st₀.fam t).params q).rename (Fin.castLE (by omega : ι.nparams ≤ nF + (st₀.sig.auxCtors a₁ c₁).ihArity f))).rename
        (Fin.cast (congrArg (nF + ·) harity.symm)) := fun t q => by
    cases t with
    | inl s' => exact recBacked_hpsR_inl_zi st₀ a₁ c₁ f harity hσF_param s' q
    | inr a' => exact recBacked_hpsR_inr_zi st₀ a₁ c₁ f harity hσF_param a' q
  exact recBacked_assemble_zi hE₀ S st₀ fam a₁ c₁ r k' f hf_pos hk' hSk' harity hbase hniL hni_LR hisL_eq
    hTeleAll hΓ_r₀ hσ_F hΓF_ok hauxL_inst hσ_r₀_comp hΔ_r_eq (hlsR_gen tgt) (hpsR_gen tgt) hidx_all

theorem head_map_comp_zi {ζ₀ ζ₁ ζ₂ : Sigs} (p₁ : ζ₀ ⟶ ζ₁) :
    ∀ (p₂ : ζ₁ ⟶ ζ₂) {sig : Sig} (η : Head ζ₀ sig), (η.map p₁).map p₂ = η.map (p₁ ≫ p₂)
  | .refl, _, _ => rfl
  | .step p₂', _, η => congrArg Head.there (head_map_comp_zi p₁ p₂' η)

/-- A sort index read across an equality of signatures. -/
def sortIdxCast {J₁ J₂ : IndSig} (h : J₁ = J₂) (t : J₁.SortIdx) : J₂.SortIdx := h ▸ t

theorem sortIdx_inl_cast_zi {J₁ J₂ : IndSig} (h : J₁ = J₂) (s : Fin J₁.nsorts) :
    sortIdxCast h (Sum.inl s) = Sum.inl (s.cast (congrArg IndSig.nsorts h)) := by
  subst h; rfl

theorem sortIdx_inr_cast_zi {J₁ J₂ : IndSig} (h : J₁ = J₂) (a : Fin J₁.nnested) :
    sortIdxCast h (Sum.inr a) = Sum.inr (a.cast (congrArg IndSig.nnested h)) := by
  subst h; rfl

theorem slot_transport_zi {J₁ J₂ : IndSig} (h : J₁ = J₂) {X : Type} (fam : J₂.SortIdx → X)
    {a₁ : Fin J₁.nnested} {a₂ : Fin J₂.nnested} (ha : a₁.val = a₂.val)
    {c₁ : Fin (J₁.auxNctors a₁)} {c₂ : Fin (J₂.auxNctors a₂)} (hc : c₁.val = c₂.val) (n : Nat) (k' : X)
    (H : ∃ f : Fin (J₁.auxCtors a₁ c₁).nIhs,
      ((J₁.auxCtors a₁ c₁).ihFieldPos f).val = (J₁.auxCtors a₁ c₁).ctorNfields + n ∧
      k' = fam (sortIdxCast h ((J₁.auxCtors a₁ c₁).ihTarget f))) :
    ∃ f : Fin (J₂.auxCtors a₂ c₂).nIhs,
      ((J₂.auxCtors a₂ c₂).ihFieldPos f).val = (J₂.auxCtors a₂ c₂).ctorNfields + n ∧
      k' = fam ((J₂.auxCtors a₂ c₂).ihTarget f) := by
  subst h
  obtain rfl : a₁ = a₂ := Fin.ext ha
  obtain rfl : c₁ = c₂ := Fin.ext hc
  exact H

/-- Recursive-field backing in `NestedRankAt`: when `matchedHead` at a recursive field `r_k` of
auxiliary member `a₁` of `k₀` returns `.priv k'`, the edge `(a₁, c₁, r_k) → k'` is backed by an
`(M8)` IH slot of `k₀`. -/
theorem recBacked_of_matched
    (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (k₀ : Fin syn.registry.length)
    (i : InstalledBlock P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (famIdx : (nestedStates P b syn bev k₀).sig.SortIdx → Fin syn.registry.length)
    (hfam : ∀ s' : Fin (nestedStates P b syn bev k₀).sig.nsorts,
      famIdx (.inl s') = sibEntry P b syn bev hprov gp k₀ s')
    (hfam' : ∀ a₂ : Fin (nestedStates P b syn bev k₀).sig.nnested,
      famIdx (.inr a₂) = F.famAux (a₂.cast (installed_dims i).2))
    (a₁ : Fin (nestedStates P b syn bev k₀).sig.nnested)
    (c₁ : Fin ((nestedStates P b syn bev k₀).sig.auxNctors a₁))
    (hSk : StateEqNoRec P.E (blockOf P b syn bev)
      (nestedStates P b syn bev (famIdx (.inr a₁)))
      ((nestedStates P b syn bev k₀).fam (.inr a₁)))
    (r_k : Fin (((nestedStates P b syn bev (famIdx (.inr a₁))).sig.ctors
      (nestedStates P b syn bev (famIdx (.inr a₁))).sort
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).nrecFields))
    {tCt bCt tDom bDom : DExpr SessionHead}
    (htC : (i.syn.outss[i.b.types.length + a₁.val]?.bind (·[c₁.val]?)) = some tCt)
    (_hbC : (syn.outss[b.types.length + (famIdx (.inr a₁)).val]?.bind (·[c₁.val]?)) = some bCt)
    (htD : DExpr.piDomainAt tCt
      (wrRec bev (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm) r_k).val = some tDom)
    (_hbD : DExpr.piDomainAt bCt
      (wrRec bev (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm) r_k).val = some bDom)
    (hm : matchedHead P b syn gp (gp.groupOf k₀) F.famAux tDom bDom =
      some (.priv ((nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm)).recTargetIdx r_k).val)) :
    NestedRecEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx a₁ c₁
      (r_k.cast (hSk.nrecFields_eq
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm)))
      ((nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm)).recTargetIdx r_k) := by
  let S := nestedStates P b syn bev
  let st₀ := S k₀
  let c_k := (c₁.cast ((P.E.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm
  let r_fam := r_k.cast (hSk.nrecFields_eq c_k)
  let k' := (nestedCtorValid hlay bev hprov (famIdx (.inr a₁)) c_k).recTargetIdx r_k
  -- Obtain the `(M8)` IH slot `f` by transporting `i.sig_eq` and `i.head_eq`
  have hslot : ∃ f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs,
      ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = (st₀.sig.auxCtors a₁ c₁).ctorNfields + r_fam.val ∧
      k' = famIdx ((st₀.sig.auxCtors a₁ c₁).ihTarget f) := by
    let a₁' : Fin i.syn.registry.length := a₁.cast (installed_dims i).2
    have hka : famIdx (.inr a₁) = F.famAux a₁' := hfam' a₁
    have hocc : (syn.registry[famIdx (.inr a₁)]).key.containerOcc = (i.syn.registry[a₁']).key.containerOcc :=
      (congrArg (fun x : Fin syn.registry.length => (syn.registry[x]).key.containerOcc) hka).trans (F.key a₁').1
    obtain ⟨hJ_a, hs_a⟩ := entry_installed_sig P b syn bev i a₁' _ hocc
    have hη_a : HEq (bev.entry (famIdx (.inr a₁))).η (((i.bev.entry a₁').η.map (.step .refl)).map i.ext.sigs) := by
      have hc1 := ((blockRoles_extends i.P₀ i.b i.syn i.bev).trans i.roles).coord_mono _ _
        (i.bev.reads.2.2.2.2.2.1 a₁').1
      have hck := (bev.reads.2.2.2.2.2.1 (famIdx (.inr a₁))).1
      rw [hocc] at hck
      obtain ⟨_, hη, _⟩ := RoleCoord.ind.inj (Option.some.inj (hck.symm.trans hc1))
      rw [head_map_comp_zi]
      exact (heq_head_map_prefix _ _ _ _ hη).symm
    have hcong : ∀ {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts}
        (hs : HEq s₁ s₂), J₁.nctors s₁ = J₂.nctors s₂ ∧ ∀ (cA : Fin (J₁.nctors s₁)) (cB : Fin (J₂.nctors s₂)),
          cA.val = cB.val → (J₁.ctors s₁ cA).nrecFields = (J₂.ctors s₂ cB).nrecFields ∧
            (J₁.ctors s₁ cA).nfields = (J₂.ctors s₂ cB).nfields := by
      intro _ _ hJ; subst hJ; intro _ _ hs; cases hs
      exact ⟨rfl, fun cA cB hc => by rw [Fin.ext hc]; exact ⟨rfl, rfl⟩⟩
    obtain ⟨hnc, hnrf⟩ := hcong hJ_a hs_a
    have hnr := fun cA cB hc => (hnrf cA cB hc).1
    have hnf := fun cA cB hc => (hnrf cA cB hc).2
    let c₁' : Fin ((i.bev.entry a₁').J.nctors (i.bev.entry a₁').sort) := ⟨c_k.val, hnc ▸ c_k.isLt⟩
    have hr' : r_k.val < ((i.bev.entry a₁').J.ctors (i.bev.entry a₁').sort c₁').nrecFields := by
      rw [← hnr c_k c₁' rfl]; exact r_k.isLt
    have hfamC : ∀ s' : Fin i.b.types.length,
        famIdx (sortIdxCast i.sig_eq (Sum.inl s')) =
          sibEntry P b syn bev hprov gp k₀ (s'.cast (congrArg IndSig.nsorts i.sig_eq)) := by
      intro s'
      exact (congrArg famIdx (sortIdx_inl_cast_zi i.sig_eq s')).trans (hfam _)
    have hfamC' : ∀ a₂ : Fin i.syn.registry.length,
        famIdx (sortIdxCast i.sig_eq (Sum.inr a₂)) = F.famAux a₂ := by
      intro a₂
      exact (congrArg famIdx (sortIdx_inr_cast_zi i.sig_eq a₂)).trans
        ((hfam' _).trans (congrArg F.famAux (Fin.ext rfl)))
    have hpK : ((bev.entry (famIdx (.inr a₁))).J.ctors (bev.entry (famIdx (.inr a₁))).sort c_k).nfields + r_k.val <
        (bev.entry (famIdx (.inr a₁))).J.allCtorArity (.inl (bev.entry (famIdx (.inr a₁))).sort) c_k := by
      have : r_k.val < ((bev.entry (famIdx (.inr a₁))).J.ctors (bev.entry (famIdx (.inr a₁))).sort c_k).nrecFields :=
        r_k.isLt
      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]
      omega
    have hpI : ((i.bev.entry a₁').J.ctors (i.bev.entry a₁').sort c₁').nfields + r_k.val <
        (i.bev.entry a₁').J.allCtorArity (.inl (i.bev.entry a₁').sort) c₁' := by
      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]
      omega
    have core := matchedHead_gives_ihSlot_core P b syn bev hprov hlay gp pos k₀ i F
      (fun t => famIdx (sortIdxCast i.sig_eq t)) hfamC hfamC' a₁' c₁' (famIdx (.inr a₁)) hJ_a hη_a hs_a c_k rfl
      ⟨_, hpK⟩ ⟨_, hpI⟩ (by simp only; rw [hnf c_k c₁' rfl]) htC htD k' hm
    exact slot_transport_zi i.sig_eq famIdx rfl rfl r_fam.val k' core
  obtain ⟨f, hf_pos, hk'⟩ := hslot
  have hSk' : StateEqNoRec P.E (blockOf P b syn bev) (S k') (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)) := by
    rw [hk']
    cases ht : (st₀.sig.auxCtors a₁ c₁).ihTarget f with
    | inl s' =>
      rw [hfam s']
      exact sibEntry_state P b syn bev hprov gp k₀ s'
    | inr a₂ =>
      rw [hfam' a₂]
      exact famAux_state P b syn bev gp pos k₀ i F a₂
  exact recBacked_of_ihSlot P.wf S st₀ (nestedStates_paramsTyping P b syn bev k₀) famIdx a₁ c₁
    r_fam k' f hf_pos hk' hSk' (by
      have h1 := (TeleWFR.map (K₂ := .noRec) (Env.Prefix.step (E₁ := P.E)
        (entry := .inductive (blockOf P b syn bev)) .refl) (fun _ _ _ => trivial)
        (blockOf_wf P b syn bev hlay).params).appendCtxWF .nil
      have h2 : (P.E.snoc (.inductive (blockOf P b syn bev)))[Ctx.nil ++
          (blockOf P b syn bev).params.map (Sigs.Prefix.step .refl)] ⊢[.noRec] ok := h1
      rwa [Tele.nil_append] at h2)

end RecBacked

end Model

