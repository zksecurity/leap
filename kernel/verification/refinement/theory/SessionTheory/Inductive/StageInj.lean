module

public import SessionTheory.Inductive.StageSubst

@[expose] public section

/-!
# Injectivity of Older Families at a Stage Rule Set (L5)

At a stage rule set of a block over a well formed predecessor, two convertible applications of an older
family have equal universe arguments and pairwise convertible parameters (`ind_inj_at`): their readings
are applications of the same family in the predecessor, whose injectivity comes back through the
unfoldings.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

theorem SlotsIn.paramType_there {P : Slot ι ℓ → Prop} {ι' : IndSig} (B : Inductive ζ₀ ι')
    (ls : Fin ι'.nlevels → Level ℓ) {n : Nat} {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ q, (ps q).SlotsIn P) (p : Fin ι'.nparams) :
    ((B.map (.step .refl)).paramType ls ps p).SlotsIn P := by
  have h : (B.map (.step .refl)).paramType ls ps p =
      ((B.paramType ls (fun q => (Expr.var q : Expr ζ₀ ℓ ι'.nparams)) p).map (.step .refl)).subst ps := by
    rw [Inductive.paramType_map, Inductive.paramType_subst]
    rfl
  rw [h]
  exact (Expr.SlotsIn.of_step _).subst hps

section Stage

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- L5: two convertible applications of an older family at a stage rule set have equal universe arguments
and pairwise convertible parameters. -/
theorem ind_inj_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {s : Fin ι'.nsorts} {ls₁ ls₂ : Fin ι'.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is₁ is₂ : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind (.there η₀) s ls₁ ps₁ is₁ ≡ .ind (.there η₀) s ls₂ ps₂ is₂ :
      .sort ((E₀.get η₀).block.level{ls₁})) :
    ls₁ = ls₂ ∧ ∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p ≡ ps₂ p :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls₁ ps₁ p := by
  have hQ : K.QuotRegular := stage_quotRegular hK
  have hF := stage_formation hK
  have hHead := headOK_stage (ℓ := ℓ) hE₀ hI hK
  have hB := inductiveWF_stage hE₀ hI hK (.there η₀)
  obtain ⟨SΓ, pΓ, rΓ, oΓ⟩ := ctx_slots_full hF hΓ
  obtain ⟨Sh, ph, bh, oh₁, oh₂, -⟩ := slots_full hF h
  have hS₀ : ∀ x ∈ SΓ ∪ Sh, Permitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact pΓ x hx
    · exact ph x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, back⟩ := stage_reading hE₀ hI hK hS₀
  have hΓ' := rΓ Ω sl hΩ fun x hx => hsl x (by simp [hx])
  have h' := bh Ω sl hΓ' fun x hx => hsl x (by simp [hx])
  have hsi : ∀ (ls : Fin ι'.nlevels → Level ℓ) (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
      (is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      slotInterp Level.param sl (.ind (.there η₀) s ls ps is) =
        .ind η₀ s ls (fun p => slotInterp Level.param sl (ps p)) (fun i => slotInterp Level.param sl (is i)) :=
    fun ls _ _ => congrArg (fun u => Expr.ind η₀ s u _ _) (funext fun i => Level.inst_id (ls i))
  rw [hsi, hsi, show slotInterp Level.param sl (.sort ((E₀.get η₀).block.level{ls₁}) : Expr _ ℓ n) =
      .sort ((E₀.get η₀).block.level{ls₁}) from congrArg Expr.sort (Level.inst_id _)] at h'
  obtain ⟨hls, hpsE₀, -⟩ := Defeq.ind_inj hE₀ hΓ' h'
  subst hls
  refine ⟨rfl, fun p => ?_⟩
  -- typings of the parameters in the extension
  obtain ⟨ps₁', -, hps₁', -, -⟩ := DefeqR.ind_inv h.left
  obtain ⟨ps₂', -, hps₂', -, -⟩ := DefeqR.ind_inv h.right
  have hp₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls₁ ps₁ p :=
    (hB.paramType_congr p hps₁').conv (hps₁' p).right
  have hp₂ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₂ p :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls₁ ps₂ p :=
    (hB.paramType_congr p hps₂').conv (hps₂' p).right
  -- the reading of the parameters' conversion at the read parameter type
  obtain ⟨ps₁₀, -, hps₁₀, -, -⟩ := Defeq.ind_inv h'.left
  have hp₁E₀ : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (ps₁ p) :
      (E₀.get η₀).block.paramType ls₁ (fun q => slotInterp Level.param sl (ps₁ q)) p :=
    ((hE₀.inductiveWF η₀).paramType_congr p hps₁₀).conv (hps₁₀ p).right
  obtain ⟨t, ht⟩ := hpsE₀ p
  have hE := Defeq.retype hE₀ hΓ' ht hp₁E₀
  have hsl₁ : ∀ q, (ps₁ q).SlotsIn (· ∈ SΓ ∪ Sh) := fun q => oh₁.1 q |>.mono fun x hx => by simp [hx]
  have hsl₂ : ∀ q, (ps₂ q).SlotsIn (· ∈ SΓ ∪ Sh) := fun q => oh₂.1 q |>.mono fun x hx => by simp [hx]
  have hback := back hΓ (oΓ.mono fun x hx => by simp [hx]) (hsl₁ p) (hsl₂ p)
    (t := ((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls₁ ps₁ p)
    (by rw [block_there]; exact SlotsIn.paramType_there _ _ hsl₁ p)
    (by rw [block_there, slotInterp_paramType]; exact hE)
  -- back in the extension
  obtain ⟨u, hT⟩ := hp₁.regular hQ
  have hTconv := (slots_back hQ hHead hT).2
  have h₁ := (slots_back hQ hHead hp₁).2
  have hmid := DefeqR.defeqDF hTconv.symm hback
  have h₂ := retype_at hE₀ hI hK hΓ (slots_back hQ hHead hp₂).1 hmid.right
  exact h₁.trans (hmid.trans h₂)

end Stage

end Leap.SessionTheory
