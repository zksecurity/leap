import Layered.Check.SigsEmbSyntax
import SessionTheory.Rows

/-!
# The former and constructor row clauses along a head renaming

A former row's completed field exchange and a constructor row's written telescope move along an environment map `EnvMap E₁ E₂ r` with the decoration renamed by `indBlockDecorMapHead`, over the same cells: every context, substitution and judgment in them is renamed head by head.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {r : HeadRen ζ₁ ζ₂}

theorem params_mapHead (hE : EnvMap E₁ E₂ r) {ι : IndSig} (η : Head ζ₁ (.inductive ι)) :
    (E₂.get (r.apply η)).block.params = (E₁.get η).block.params.mapHead r := by
  rw [hE.get_block η]; rfl

theorem posFields_mapHead (hE : EnvMap E₁ E₂ r) {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (c : Fin (ι.allNctors s)) :
    posFields E₂ (r.apply η) s c = (posFields E₁ η s c).mapHead r := by
  simp only [posFields, Ctx.mapHead, Tele.map_castEnd]
  congr 1
  rw [← Ctx.mapHead, env_allFieldTele_mapHead hE]
  rfl

@[simp] theorem decor_mapHead_srcFields {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (indBlockDecorMapHead (E₂ := E₂) r d).srcFields s c = (d.srcFields s c).mapHead r := rfl

@[simp] theorem decor_mapHead_ctorPerm {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η) :
    (indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm = d.ctorPerm := rfl

theorem publicIhCoreIdx_mapHead {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (k : Fin (ι.allCtorNIhs s c)) :
    publicIhCoreIdx (indBlockDecorMapHead (E₂ := E₂) r d) s c k = publicIhCoreIdx d s c k := rfl

/-- The completed field exchange moves along a head renaming. -/
theorem rowFieldExchange_mapHead (hE : EnvMap E₁ E₂ r) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    {dec : IndBlockDecor E₁ η} {s : ι.SortIdx} {c : Fin (ι.allNctors s)} (h : RowFieldExchange E₁ η dec s c) :
    RowFieldExchange E₂ (r.apply η) (indBlockDecorMapHead r dec) s c := by
  have hK : MapsToHeadRen (.all : HeadRuleSet ζ₁) r .all := MapsToHeadRen.all_right .all r
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold RowFieldExchange
  simp only [params_mapHead hE, posFields_mapHead hE, decor_mapHead_srcFields, decor_mapHead_ctorPerm,
    publicIhCoreIdx_mapHead, ← Ctx.mapHead_append]
  refine ⟨ctxWFR_mapHead hE hK h1, ctxWFR_mapHead hE hK h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h10⟩
  · intro v
    simpa only [← Ctx.mapHead_append, ctx_get_mapHead, Expr.mapHead_subst, apply_dite (Expr.mapHead _),
      Expr.mapHead] using defeqR_mapHead hE hK (h3 v)
  · intro v
    simpa only [← Ctx.mapHead_append, ctx_get_mapHead, Expr.mapHead_subst, apply_dite (Expr.mapHead _),
      Expr.mapHead] using defeqR_mapHead hE hK (h4 v)
  · intro v
    simpa only [Expr.mapHead_subst, apply_dite (Expr.mapHead _), Expr.mapHead]
      using congrArg (Expr.mapHead r) (h5 v)
  · intro v
    simpa only [Expr.mapHead_subst, apply_dite (Expr.mapHead _), Expr.mapHead]
      using congrArg (Expr.mapHead r) (h6 v)
  · intro f
    obtain ⟨a, b⟩ := h7 f
    exact ⟨by simpa only [← Ctx.mapHead_append, ctx_get_mapHead, Expr.mapHead_subst,
        apply_dite (Expr.mapHead _), Expr.mapHead] using typeEqR_mapHead hE hK a,
      by simpa only [← Ctx.mapHead_append, ctx_get_mapHead, Expr.mapHead_subst,
        apply_dite (Expr.mapHead _), Expr.mapHead] using typeEqR_mapHead hE hK b⟩
  · intro k
    obtain ⟨⟨t₁, a⟩, ⟨t₂, b⟩⟩ := h8 k
    exact ⟨⟨t₁.mapHead r, by simpa only [← Ctx.mapHead_append, env_allTargetIndex_mapHead hE,
        Expr.mapHead_subst, apply_dite (Expr.mapHead _), Expr.mapHead] using defeqR_mapHead hE hK a⟩,
      ⟨t₂.mapHead r, by simpa only [← Ctx.mapHead_append, env_allTargetIndex_mapHead hE,
        Expr.mapHead_subst, apply_dite (Expr.mapHead _), Expr.mapHead] using defeqR_mapHead hE hK b⟩⟩
  · intro q
    simpa only [← Ctx.mapHead_append, ctx_get_mapHead, Expr.mapHead_subst,
      apply_dite (Expr.mapHead _), Expr.mapHead] using typeEqR_mapHead hE hK (h9 q)

theorem ctxEquiv_mapHead (hE : EnvMap E₁ E₂ r) {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ₁ ℓ 0 n} (h : CtxEquiv E₁ Γ₁ Γ₂) :
    CtxEquiv E₂ (Γ₁.mapHead r) (Γ₂.mapHead r) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (typeEq_mapHead hE ht)

theorem ctx_split_mapHead {ℓ a b : Nat} (hab : a ≤ b) (k : Nat) :
    ∀ (Δ : Ctx ζ₁ ℓ a (b + k)),
      Tele.split hab k (Δ.mapHead r) = (Ctx.mapHead r (Tele.split hab k Δ).1, Ctx.mapHead r (Tele.split hab k Δ).2) := by
  induction k with
  | zero => intro Δ; rfl
  | succ k ih =>
    intro Δ
    cases Δ with
    | nil => omega
    | snoc Δ t =>
      change Tele.split hab (k + 1) ((Ctx.mapHead r Δ).snoc (t.mapHead r)) = _
      simp only [Tele.split]
      rw [ih Δ]
      rfl

theorem ren_toSubst_mapHead {ℓ m n : Nat} (ρ : Ren m n) (e : Expr ζ₁ ℓ m) :
    (e.subst (Ren.toSubst ρ)).mapHead r = (e.mapHead r).subst (Ren.toSubst ρ) := by
  rw [Expr.mapHead_subst]; rfl

section Ctor

variable {H : Type} (index : H → Nat)

/-- The support conversion moves along a head renaming over the same cells. -/
theorem supportConv_mapHead (hE : EnvMap E₁ E₂ r) {nodes : Nat → Option (NodeView H)} {t : H}
    {nl np k : Nat} {PW posCtx : Ctx ζ₁ nl 0 (np + k)} {p : Perm k} {nf : Nat} {g : Fin k}
    (h : SupportConv index E₁ nodes t PW posCtx p nf g) :
    SupportConv index E₂ nodes t (PW.mapHead r) (posCtx.mapHead r) p nf g := by
  obtain ⟨m, ΓS, incl, A, τ, hpar, hmono, hS, hent, hA, hτp, hτm, hconv⟩ := h
  refine ⟨m, ΓS.mapHead r, incl, A.mapHead r, fun v => (τ v).mapHead r, hpar, hmono, hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [ctx_get_mapHead, ← ren_toSubst_mapHead, hent v]
    have hc : (PW.mapHead r).castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega) =
        Ctx.mapHead r (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega)) := by
      simp only [Ctx.mapHead, Tele.map_castEnd]
    rw [hc, ctx_split_mapHead, ctx_get_mapHead]
  · rw [← ren_toSubst_mapHead, hA, ctx_entry_mapHead]
  · intro v hv
    simp [hτp v hv, Expr.mapHead]
  · intro q' hq' hqf hmen
    rw [ctx_entry_mapHead, expr_mentions_mapHead] at hmen
    obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := hτm q' hq' hqf hmen
    exact ⟨hlt, hsup, huse, v, hv, by simp [hτ, Expr.mapHead]⟩
  · have := typeEq_mapHead hE hconv
    simpa [ctx_entry_mapHead, Expr.mapHead_subst] using this

/-- The written constructor telescope moves along a head renaming over the same cells. -/
theorem writtenCtorTele_mapHead (hE : EnvMap E₁ E₂ r) {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
    {B₁ : BindingTable H E₁ pre₁} {B₂ : BindingTable H E₂ pre₂} {nodes : Nat → Option (NodeView H)}
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor E₁ η} {t : H} {ty : Expr ζ₁ ι.nlevels 0}
    (h : WrittenCtorTele index E₁ η B₁ nodes t sSort c hi dec ty) :
    WrittenCtorTele index E₂ (r.apply η) B₂ nodes t sSort c hi (indBlockDecorMapHead r dec) (ty.mapHead r) := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩ := h
  have hP := params_mapHead hE η
  have hF := posFields_mapHead hE η (.inl sSort) c
  refine ⟨Pw.mapHead r, w.mapHead r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hty, ctx_pi_mapHead, Ctx.mapHead_append]; rfl
  · rw [hP]; exact ctxEquiv_mapHead hE hPw
  · rw [hP, decor_mapHead_srcFields, ← Ctx.mapHead_append]; exact ctxWF_mapHead hE hok₁
  · rw [decor_mapHead_srcFields, ← Ctx.mapHead_append]; exact ctxWF_mapHead hE hok₂
  · have := typeEq_mapHead hE hw
    rw [decor_mapHead_srcFields, ← Ctx.mapHead_append]
    simp only [Expr.mapHead] at this
    convert this using 3
  · refine ⟨hd.mapHead r, ?_, ?_⟩
    · simp only [Leap.SessionTheory.denoteCoord, Option.map_eq_some_iff] at hhd ⊢
      obtain ⟨ls, hls, rfl⟩ := hhd
      refine ⟨ls, hls, ?_⟩
      symm
      apply headSpec_term_mapHead r _ _ rfl
      · simp only [indHeadSpec, Ctx.mapHead_instL, Inductive.argTele, Ctx.mapHead_append,
          hE.get_block η, inductiveMapHead, Tele.castEnd]
      · simp [indHeadSpec]; rfl
    · rw [hwhd, expr_apps_mapHead, expr_wkClosed_mapHead]; rfl
  · intro f hf
    exact (huses f hf).trans srcFieldMentioned_mapHead.symm
  · intro g
    have := supportConv_mapHead index hE (hsupp g)
    rw [Ctx.mapHead_append, Ctx.mapHead_append, ← hP, ← hF] at this
    exact this

end Ctor

/-- The written constructor telescope does not depend on the binding table: it reads the former's head
term, whose denotation is the same through every table. -/
theorem writtenCtorTele_table {H : Type} {index : H → Nat} {ζ : Sigs} {E : Env ζ} {pre₁ pre₂ : punitEnv.as ⟶ E.as}
    {B₁ : BindingTable H E pre₁} (B₂ : BindingTable H E pre₂) {nodes : Nat → Option (NodeView H)}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor E η} {t : H} {ty : Expr ζ ι.nlevels 0}
    (h : WrittenCtorTele index E η B₁ nodes t sSort c hi dec ty) :
    WrittenCtorTele index E η B₂ nodes t sSort c hi dec ty := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩ := h
  exact ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩

end Layered.Check
