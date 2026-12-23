module

public import SessionTheory.Inductive.Transfer

@[expose] public section

/-!
# Metatheory at a Stage Rule Set (L3, L6)

At a stage rule set of a block over a well formed predecessor, judgments are read in the predecessor
behind a slot context (`stage_reading`), where its metatheory applies, and come back as judgments about
the unfoldings, which are convertible to the originals. This gives uniqueness of types (`uniqTy_at`),
retyping (`retype_at`) and a single sort for a type conversion (`TypeEqR.sort_uniq_at`).
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

theorem Ctx.SlotsIn.finite {P : Slot ι ℓ → Prop} {a b : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b}
    (h : Γ.SlotsIn P) : ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, P x) ∧ Γ.SlotsIn (· ∈ S) := by
  induction Γ with
  | nil => exact ⟨∅, by simp, by simp [Ctx.SlotsIn]⟩
  | snoc Γ t ih =>
    obtain ⟨S₁, h₁, hΓ⟩ := ih h.1
    obtain ⟨S₂, h₂, ht⟩ := h.2.finite
    refine ⟨S₁ ∪ S₂, fun x hx => ?_, hΓ.mono fun x hx => Finset.mem_union_left _ hx,
      ht.mono fun x hx => Finset.mem_union_right _ hx⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h₁ x hx
    · exact h₂ x hx

section Collect

variable {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : ∀ k, K.allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF)
include hK

/-- A judgment at `K` reads behind any slot context typing a finite set of permitted roles that contains
the roles of its terms. -/
theorem slots_full {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ SlotsBody E₀ I S Γ e₁ e₂ t ∧
      e₁.SlotsIn (· ∈ S) ∧ e₂.SlotsIn (· ∈ S) ∧ t.SlotsIn (· ∈ S) := by
  obtain ⟨S₁, p₁, b₁⟩ := slots_sound hK h
  obtain ⟨o₁, o₂, o₃⟩ := slotsIn_permitted (E₀ := E₀) (I := I) h
  obtain ⟨S₂, p₂, h₂⟩ := o₁.finite
  obtain ⟨S₃, p₃, h₃⟩ := o₂.finite
  obtain ⟨S₄, p₄, h₄⟩ := o₃.finite
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, fun x hx => ?_, b₁.mono (fun x hx => by simp [hx]),
    h₂.mono fun x hx => by simp [hx], h₃.mono fun x hx => by simp [hx], h₄.mono fun x hx => by simp [hx]⟩
  simp only [Finset.mem_union] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact p₁ x hx
  · exact p₂ x hx
  · exact p₃ x hx
  · exact p₄ x hx

/-- A context well formed at `K` reads behind any slot context typing a finite set of permitted roles that
contains the roles of its entries. -/
theorem ctx_slots_full {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧
      (∀ {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N), E₀[Ω] ⊢ ok →
        (∀ x ∈ S, SlotOK E₀ I Ω sl x) → E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok) ∧
      Γ.SlotsIn (· ∈ S) := by
  obtain ⟨S₁, p₁, r₁⟩ := ctx_slots_sound hK h
  obtain ⟨S₂, p₂, h₂⟩ := Ctx.SlotsIn.finite (ctx_slotsIn_permitted h)
  refine ⟨S₁ ∪ S₂, fun x hx => ?_, fun Ω sl hΩ hsl => r₁ Ω sl hΩ fun x hx => hsl x (by simp [hx]),
    h₂.mono fun x hx => by simp [hx]⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact p₁ x hx
  · exact p₂ x hx

end Collect

section Stage

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- A finite set of permitted roles has a well formed slot context typing it, behind which every judgment
about terms with listed roles in a stage context with listed roles comes back as the judgment about their
unfoldings. -/
theorem stage_reading {S₀ : Finset (Slot ι ℓ)} (hS₀ : ∀ x ∈ S₀, Permitted K I x) :
    ∃ (N : Nat) (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N), E₀[Ω] ⊢ ok ∧
      (∀ x ∈ S₀, SlotOK E₀ I Ω sl x) ∧
      ∀ {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}, (E₀.snoc (.inductive I))[Γ] ⊢[K] ok →
        Γ.SlotsIn (· ∈ S₀) → ∀ {a b t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}, a.SlotsIn (· ∈ S₀) →
        b.SlotsIn (· ∈ S₀) → t.SlotsIn (· ∈ S₀) →
        E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl a ≡ slotInterp Level.param sl b :
          slotInterp Level.param sl t →
        (E₀.snoc (.inductive I))[Γ] ⊢[K] unslot E₀ I a ≡ unslot E₀ I b : unslot E₀ I t := by
  have hsub := subset_depClosure hE₀ hI S₀
  have hSc : ∀ x ∈ depClosure hE₀ hI S₀, deps hE₀ hI x ⊆ depClosure hE₀ hI S₀ :=
    fun x hx => deps_subset_depClosure hE₀ hI S₀ hx
  have hSp := permitted_depClosure hE₀ hI (stage_noRec_le hK) (stage_recr_ctor hK) hS₀
  have up : ∀ {m : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ m}, e.SlotsIn (· ∈ S₀) →
      e.SlotsIn (· ∈ depClosure hE₀ hI S₀) := fun he => he.mono fun x hx => hsub hx
  exact ⟨_, _, _, slotCtx_ok hE₀ hI _ hSc _ le_rfl, fun x hx => slotOK_slotCtx hE₀ hI _ hSc x (hsub hx),
    by
      intro n Γ hΓ hΓS a b t ha hb ht h
      exact transfer_back hE₀ hI hK hSc hSp hΓ (hΓS.mono fun x hx => hsub hx) (up ha) (up hb) (up ht) h⟩

/-- L3: uniqueness of types at a stage rule set. -/
theorem uniqTy_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok)
    {e T₁ T₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K] e : T₁)
    (h₂ : (E₀.snoc (.inductive I))[Γ] ⊢[K] e : T₂) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] T₁ ≡ T₂ typ := by
  have hQ : K.QuotRegular := stage_quotRegular hK
  have hF := stage_formation hK
  have hHead := headOK_stage (ℓ := ℓ) hE₀ hI hK
  obtain ⟨u₁, hT₁⟩ := h₁.regular hQ
  obtain ⟨u₂, hT₂⟩ := h₂.regular hQ
  obtain ⟨SΓ, pΓ, rΓ, oΓ⟩ := ctx_slots_full hF hΓ
  obtain ⟨S₁, p₁, b₁, -, -, o₁⟩ := slots_full hF h₁
  obtain ⟨S₂, p₂, b₂, -, -, o₂⟩ := slots_full hF h₂
  have hS₀ : ∀ x ∈ SΓ ∪ S₁ ∪ S₂, Permitted K I x := by
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact pΓ x hx
    · exact p₁ x hx
    · exact p₂ x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, back⟩ := stage_reading hE₀ hI hK hS₀
  have hΓ' := rΓ Ω sl hΩ fun x hx => hsl x (by simp [hx])
  have h₁' := b₁ Ω sl hΓ' fun x hx => hsl x (by simp [hx])
  have h₂' := b₂ Ω sl hΓ' fun x hx => hsl x (by simp [hx])
  obtain ⟨l, hE⟩ := (Defeq.uniqTy hE₀ hΓ' h₁' h₂').sort_uniq hE₀ hΓ'
  have hback := back hΓ (oΓ.mono fun x hx => by simp [hx]) (o₁.mono fun x hx => by simp [hx])
    (o₂.mono fun x hx => by simp [hx]) (t := .sort l) trivial
    (by
      rw [show slotInterp Level.param sl (.sort l : Expr (ζ₀.snoc (.inductive ι)) ℓ n) = .sort l from
        congrArg Expr.sort (Level.inst_id l)]
      exact hE)
  have r₁ := (slots_back hQ hHead hT₁).2
  have r₂ := (slots_back hQ hHead hT₂).1
  exact .tail (.tail (.single ⟨_, r₁⟩) ⟨_, hback⟩) ⟨_, r₂⟩

/-- L6: retyping at a stage rule set. -/
theorem retype_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok)
    {e₁ e₂ T₁ T₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : T₁)
    (ht : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ : T₂) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : T₂ :=
  (uniqTy_at hE₀ hI hK hΓ h.left ht).conv h

/-- A type conversion at a stage rule set holds at a single sort. -/
theorem TypeEqR.sort_uniq_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {T₁ T₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] T₁ ≡ T₂ typ) :
    ∃ l, (E₀.snoc (.inductive I))[Γ] ⊢[K] T₁ ≡ T₂ : .sort l := by
  induction h with
  | single h => exact h
  | tail _ hstep ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨l', hl'⟩ := hstep
    exact ⟨l, hl.trans (retype_at hE₀ hI hK hΓ hl' hl.right)⟩

end Stage

end Leap.SessionTheory
