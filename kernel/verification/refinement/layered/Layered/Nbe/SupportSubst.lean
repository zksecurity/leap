import SessionTheory.Rows
import Metalean.Typing.InstLevel
import Metalean.Typing.TypeEq

/-!
# Written domains read through their support

A written field's support conversion (`SupportConv`) identifies its domain, over the block parameters and the written fields of its strict prefix support, with its positional domain. At a universe instance, a substitution of the written prefix that is typed at the parameters and at the support fields reads the written domain as the positional domain read through the support: at the parameters it is the substitution itself, and at each ordinary positional field the domain mentions it is the substitution at that field's written position, which lies in the support and is used.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.SessionTheory

namespace Layered.Nbe

variable {ζ : Sigs} {E : Env ζ} {H : Type} {index : H → Nat} {nodes : Nat → Option (NodeView H)}

theorem ctx_split_fst_entry {ℓ a b : Nat} (h : a ≤ b) :
    ∀ (k : Nat) (Δ : Ctx ζ ℓ a (b + k)) (p : Nat) (hp : a ≤ p) (hpb : p < b),
      Ctx.entry (Tele.split h k Δ).1 hp hpb = Ctx.entry Δ hp (by omega)
  | 0, Δ, p, hp, hpb => rfl
  | k + 1, Δ, p, hp, hpb => by
    cases Δ with
    | nil => omega
    | snoc Δ' t =>
      change Ctx.entry (Tele.split h k Δ').1 hp hpb = _
      rw [ctx_split_fst_entry h k Δ' p hp hpb, Ctx.entry_snoc_of_lt _ _ _ _ (Nat.lt_of_lt_of_le hpb (Nat.le_add_right b k))]

theorem ctx_castEnd_entry {ℓ a b₁ b₂ p : Nat} (h : b₁ = b₂) (Δ : Ctx ζ ℓ a b₁) (ha : a ≤ p) (hp : p < b₂) :
    Ctx.entry (Δ.castEnd h) ha hp = Ctx.entry Δ ha (h ▸ hp) := by
  subst h; rfl

/-- An entry of the written prefix telescope of a support conversion is the written entry. -/
theorem support_prefix_get {nl np k : Nat} (PW : Ctx ζ nl 0 (np + k)) (g : Fin k) (v : Var (np + g.val)) :
    Ctx.get v (Tele.split (Nat.zero_le _) (k - g.val)
        (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega))).1 =
      (PW.entry (p := v.val) (Nat.zero_le _) (by have := g.isLt; omega)).rename
        (fun slot : Var v.val => slot.castLE (by omega)) := by
  rw [Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, ctx_split_fst_entry, ctx_castEnd_entry]

theorem supportConv_subst {t : H} {nl np k : Nat} {PW posCtx : Ctx ζ nl 0 (np + k)} {p : Perm k} {nf : Nat}
    {g : Fin k} (hS : SupportConv index E nodes t PW posCtx p nf g)
    {ℓ m : Nat} (ls : Param nl → Level ℓ) {Γ : Ctx ζ ℓ 0 m} (σ : Subst ζ ℓ (np + g.val) m)
    (hσ : ∀ v : Var (np + g.val), (v.val < np ∨ RawSupport index nodes t np g.val (v.val - np)) →
      E[Γ] ⊢ σ v : ((Ctx.get v (Tele.split (Nat.zero_le _) (k - g.val)
        (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega))).1){ls}).subst σ) :
    ∃ ρ : Subst ζ ℓ (np + (p.toMeta g).val) m,
      (∀ (v : Var (np + (p.toMeta g).val)) (hv : v.val < np), ρ v = σ ⟨v.val, by omega⟩) ∧
      (∀ (q' : Nat) (hq' : q' < (p.toMeta g).val), q' < nf →
        (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
          (by have := (p.toMeta g).isLt; omega)).mentions ⟨np + q', by omega⟩ = true →
        ∃ hlt : (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val < g.val,
        RawUses index nodes t np (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
        ρ ⟨np + q', by omega⟩ = σ ⟨np + (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val, by omega⟩) ∧
      (E[Γ] ⊢ ((PW.entry (p := np + g.val) (Nat.zero_le _) (by have := g.isLt; omega)){ls}).subst σ ≡
        ((posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
          (by have := (p.toMeta g).isLt; omega)){ls}).subst ρ typ) := by
  obtain ⟨m', ΓS, incl, A, τ, hpar, hmono, hSup, hent, hA, hτp, hτm, hconv⟩ := hS
  let σS : Subst ζ ℓ (np + m') m := fun v => σ (incl v)
  refine ⟨fun v => ((τ v){ls}).subst σS, ?_, ?_, ?_⟩
  · intro v hv
    simp only [hτp v hv, Expr.inst_var, Expr.subst_var, σS]
    congr 1
    exact Fin.ext (hpar _ hv)
  · intro q' hq' hqf hmen
    obtain ⟨hlt, -, huse, v, hv, hτ⟩ := hτm q' hq' hqf hmen
    refine ⟨hlt, huse, ?_⟩
    simp only [hτ, Expr.inst_var, Expr.subst_var, σS]
    congr 1
    exact Fin.ext hv
  · have hge : ∀ v : Var (np + m'), np ≤ v.val → np ≤ (incl v).val := by
      intro v hv
      rcases Nat.eq_zero_or_pos np with h0 | h0
      · omega
      · have hlast := hpar ⟨np - 1, by omega⟩ (show np - 1 < np by omega)
        have hlt := hmono ⟨np - 1, by omega⟩ v (show np - 1 < v.val by omega)
        rw [Fin.lt_def] at hlt
        have hd : ((⟨np - 1, by omega⟩ : Var (np + m')) : Nat) = np - 1 := rfl
        omega
    have hσS : E[Γ] ⊢ σS ⊣ ΓS{ls} := by
      intro v
      have hcls : (incl v).val < np ∨ RawSupport index nodes t np g.val ((incl v).val - np) := by
        by_cases hv : v.val < np
        · left; rw [hpar v hv]; exact hv
        · right
          have h1 := hge v (by omega)
          have h2 := (incl v).isLt
          exact (hSup ((incl v).val - np) (by omega)).mpr ⟨v, by omega⟩
      have h := hσ (incl v) hcls
      have hty : ((Ctx.get v ΓS){ls}).subst σS =
          ((Ctx.get (incl v) (Tele.split (Nat.zero_le _) (k - g.val)
            (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega))).1){ls}).subst σ := by
        rw [← hent v, Expr.instL_subst, Expr.subst_subst]
        congr 1
      rw [← Ctx.get_instL, hty]
      exact h
    have h1 := TypeEqR.instLevel ls hconv
    have h2 := TypeEq.substitution hσS h1
    have hL : ((PW.entry (p := np + g.val) (Nat.zero_le _) (by have := g.isLt; omega)){ls}).subst σ =
        (A{ls}).subst σS := by
      rw [← hA, Expr.instL_subst, Expr.subst_subst]
      congr 1
    have hR : ((posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
          (by have := (p.toMeta g).isLt; omega)){ls}).subst (fun v => ((τ v){ls}).subst σS) =
        (((posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
          (by have := (p.toMeta g).isLt; omega)).subst τ){ls}).subst σS := by
      rw [Expr.instL_subst, Expr.subst_subst]
      rfl
    rw [hL, hR]
    exact h2

end Layered.Nbe
