module

public import Model.Inductive.ZeroIh
public import Model.Inductive.ZeroIhChild
public import SessionTheory.Inductive.StageInj

/-!
# Backed ordinary edges (`Model.Inductive.ZeroBacked`)

1. Injectivity at a stage rule set beyond `ind_inj_at`: `Π` binders and bodies
   (`forallE_inj_at`), the indices of an older family (`ind_idx_inj_at`), and the distinctness of an
   older family and a `Π` (`ind_forallE_absurd_at`). Each reads the stage judgment in the
   predecessor (`stage_reading`), applies the predecessor's injectivity there, and comes back along
   the unfoldings (`slots_back`), as `ind_inj_at` does.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

/-! ### 1. Injectivity at a stage rule set -/

section StageInjectivity

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

theorem SlotsIn.indexType_there {P : Slot ι ℓ → Prop} {ι' : IndSig} (B : Inductive ζ₀ ι')
    (ls : Fin ι'.nlevels → Level ℓ) (s : Fin ι'.nsorts) {n : Nat}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ q, (ps q).SlotsIn P) (his : ∀ j, (is j).SlotsIn P) (i : Fin (ι'.nindices s)) :
    ((B.map (.step .refl)).indexType ls s ps is i).SlotsIn P := by
  have h : (B.map (.step .refl)).indexType ls s ps is i =
      ((B.indexType ls s (fun q => (Expr.var (Fin.castAdd _ q) : Expr ζ₀ ℓ (ι'.nparams + ι'.nindices s)))
        (fun j => .var (Fin.natAdd _ j)) i).map (.step .refl)).subst (Fin.append ps is) := by
    rw [Inductive.indexType_map, Inductive.indexType_subst]
    simp
  rw [h]
  refine (Expr.SlotsIn.of_step _).subst fun v => ?_
  refine Fin.addCases (fun q => ?_) (fun j => ?_) v
  · simpa only [Fin.append_left] using hps q
  · simpa only [Fin.append_right] using his j

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- `Π`-injectivity at a stage rule set: convertible `Π`s have convertible domains and, over the
first domain, convertible bodies. -/
theorem forallE_inj_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok)
    {A A' : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {B B' : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)}
    {u : Level ℓ}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .forallE A B ≡ .forallE A' B' : .sort u) :
    TypeEqR (E₀.snoc (.inductive I)) K Γ A A' ∧ TypeEqR (E₀.snoc (.inductive I)) K (Γ.snoc A) B B' := by
  have hQ : K.QuotRegular := stage_quotRegular hK
  have hF := stage_formation hK
  have hHead := headOK_stage (ℓ := ℓ) hE₀ hI hK
  obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := DefeqR.forallE_inv h.left
  obtain ⟨⟨uA', hA'⟩, ⟨uB', hB'⟩⟩ := DefeqR.forallE_inv h.right
  have hΓA : (E₀.snoc (.inductive I))[Γ.snoc A] ⊢[K] ok := .snoc hΓ ⟨uA, hA⟩
  obtain ⟨SΓ, pΓ, rΓ, oΓ⟩ := ctx_slots_full hF hΓA
  obtain ⟨Sh, ph, bh, oh₁, oh₂, -⟩ := slots_full hF h
  have hS₀ : ∀ x ∈ SΓ ∪ Sh, Permitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact pΓ x hx
    · exact ph x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, back⟩ := stage_reading hE₀ hI hK hS₀
  have hΓA' := rΓ Ω sl hΩ fun x hx => hsl x (Finset.mem_union_left _ hx)
  have hΓ' : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok := by
    have .snoc h0 _ := hΓA'
    exact h0
  have h' := bh Ω sl hΓ' fun x hx => hsl x (Finset.mem_union_right _ hx)
  change E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      .forallE (slotInterp Level.param sl A) (slotInterp Level.param sl B) ≡
      .forallE (slotInterp Level.param sl A') (slotInterp Level.param sl B') : .sort (u{(Level.param : Fin ℓ → Level ℓ)}) at h'
  rw [Level.inst_id] at h'
  obtain ⟨hAA, hBB⟩ := TypeEq.forallE_inj hE₀ hΓ' (.single ⟨_, h'⟩)
  -- the domains
  obtain ⟨lA, hAl⟩ := TypeEq.sort_uniq hE₀ hΓ' hAA
  have hbackA := back hΓ (oΓ.1.mono fun x hx => Finset.mem_union_left _ hx) (oh₁.1.mono fun x hx => Finset.mem_union_right _ hx)
    (oh₂.1.mono fun x hx => Finset.mem_union_right _ hx) (t := .sort lA) trivial
    (by change E₀[_] ⊢ _ ≡ _ : .sort (lA{Level.param}); rw [Level.inst_id]; exact hAl)
  have rA₁ := (slots_back hQ hHead hA).2
  have rA₂ := (slots_back hQ hHead hA').1
  have hAtyp : TypeEqR (E₀.snoc (.inductive I)) K Γ A A' :=
    .tail (.tail (.single ⟨_, rA₁⟩) ⟨_, hbackA⟩) ⟨_, rA₂⟩
  refine ⟨hAtyp, ?_⟩
  -- the bodies
  obtain ⟨lB, hBl⟩ := TypeEq.sort_uniq hE₀ hΓA' hBB
  have hbackB := back hΓA (oΓ.mono fun x hx => Finset.mem_union_left _ hx) (oh₁.2.mono fun x hx => Finset.mem_union_right _ hx)
    (oh₂.2.mono fun x hx => Finset.mem_union_right _ hx) (t := .sort lB) trivial
    (by change E₀[_] ⊢ _ ≡ _ : .sort (lB{Level.param}); rw [Level.inst_id]; exact hBl)
  have hB'A : (E₀.snoc (.inductive I))[Γ.snoc A] ⊢[K] B' : .sort uB' :=
    DefeqR.snocConvTy (TypeEqR.symm hAtyp) hB'
  have rB₁ := (slots_back hQ hHead hB).2
  have rB₂ := (slots_back hQ hHead hB'A).1
  exact .tail (.tail (.single ⟨_, rB₁⟩) ⟨_, hbackB⟩) ⟨_, rB₂⟩

/-- An older family is not convertible to a `Π` at a stage rule set. -/
theorem ind_forallE_absurd_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {s : Fin ι'.nsorts} {ls : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {A : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {B : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)} {u : Level ℓ}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind (.there η₀) s ls ps is ≡ .forallE A B : .sort u) : False := by
  have hF := stage_formation hK
  obtain ⟨SΓ, pΓ, rΓ, -⟩ := ctx_slots_full hF hΓ
  obtain ⟨Sh, ph, bh, -, -, -⟩ := slots_full hF h
  have hS₀ : ∀ x ∈ SΓ ∪ Sh, Permitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact pΓ x hx
    · exact ph x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, -⟩ := stage_reading hE₀ hI hK hS₀
  have hΓ' := rΓ Ω sl hΩ fun x hx => hsl x (Finset.mem_union_left _ hx)
  have h' := bh Ω sl hΓ' fun x hx => hsl x (Finset.mem_union_right _ hx)
  change E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      .ind η₀ s (fun l => (ls l){(Level.param : Fin ℓ → Level ℓ)}) (fun q => slotInterp Level.param sl (ps q))
        (fun i => slotInterp Level.param sl (is i)) ≡
      .forallE (slotInterp Level.param sl A) (slotInterp Level.param sl B) : .sort (u{(Level.param : Fin ℓ → Level ℓ)}) at h'
  rw [Level.inst_id] at h'
  exact typeEq_ind_forallE_absurd hE₀ hΓ' (.single ⟨_, h'⟩)

/-- Index injectivity of an older family at a stage rule set. -/
theorem ind_idx_inj_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {s : Fin ι'.nsorts} {ls₁ ls₂ : Fin ι'.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is₁ is₂ : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind (.there η₀) s ls₁ ps₁ is₁ ≡ .ind (.there η₀) s ls₂ ps₂ is₂ :
      .sort ((E₀.get η₀).block.level{ls₁})) :
    ∀ i, (E₀.snoc (.inductive I))[Γ] ⊢[K] is₁ i ≡ is₂ i :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₁ is₁ i := by
  intro i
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
  have hΓ' := rΓ Ω sl hΩ fun x hx => hsl x (Finset.mem_union_left _ hx)
  have h' := bh Ω sl hΓ' fun x hx => hsl x (Finset.mem_union_right _ hx)
  change E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      .ind η₀ s (fun l => (ls₁ l){(Level.param : Fin ℓ → Level ℓ)}) (fun q => slotInterp Level.param sl (ps₁ q))
        (fun i => slotInterp Level.param sl (is₁ i)) ≡
      .ind η₀ s (fun l => (ls₂ l){(Level.param : Fin ℓ → Level ℓ)}) (fun q => slotInterp Level.param sl (ps₂ q))
        (fun i => slotInterp Level.param sl (is₂ i)) : .sort (((E₀.get η₀).block.level{ls₁}){(Level.param : Fin ℓ → Level ℓ)}) at h'
  have hls1 : (fun l => (ls₁ l){(Level.param : Fin ℓ → Level ℓ)}) = ls₁ := funext fun l => Level.inst_id (ls₁ l)
  have hls2 : (fun l => (ls₂ l){(Level.param : Fin ℓ → Level ℓ)}) = ls₂ := funext fun l => Level.inst_id (ls₂ l)
  rw [hls1, hls2, Level.inst_id] at h'
  obtain ⟨hls, -, hisE₀⟩ := Defeq.ind_inj hE₀ hΓ' h'
  subst hls
  -- typings of the indices in the extension
  obtain ⟨ps₁', is₁', hps₁', his₁', -⟩ := DefeqR.ind_inv h.left
  obtain ⟨ps₂', is₂', hps₂', his₂', -⟩ := DefeqR.ind_inv h.right
  have hi₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K] is₁ i :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₁ is₁ i :=
    (hB.indexType_congr i hps₁' his₁').conv (his₁' i).right
  have hi₂ : (E₀.snoc (.inductive I))[Γ] ⊢[K] is₂ i :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₂ is₂ i :=
    (hB.indexType_congr i hps₂' his₂').conv (his₂' i).right
  -- the reading of the indices' conversion at the read index type
  obtain ⟨ps₁₀, is₁₀, hps₁₀, his₁₀, -⟩ := Defeq.ind_inv h'.left
  have hi₁E₀ := ((hE₀.inductiveWF η₀).indexType_congr i hps₁₀ his₁₀).conv (his₁₀ i).right
  obtain ⟨t, ht⟩ := hisE₀ i
  have hE := Defeq.retype hE₀ hΓ' ht hi₁E₀
  have hslp : ∀ q, (ps₁ q).SlotsIn (· ∈ SΓ ∪ Sh) := fun q => oh₁.1 q |>.mono fun x hx => Finset.mem_union_right _ hx
  have hsli₁ : ∀ j, (is₁ j).SlotsIn (· ∈ SΓ ∪ Sh) := fun j => oh₁.2 j |>.mono fun x hx => Finset.mem_union_right _ hx
  have hsli₂ : ∀ j, (is₂ j).SlotsIn (· ∈ SΓ ∪ Sh) := fun j => oh₂.2 j |>.mono fun x hx => Finset.mem_union_right _ hx
  have hback := back hΓ (oΓ.mono fun x hx => Finset.mem_union_left _ hx) (hsli₁ i) (hsli₂ i)
    (t := ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₁ is₁ i)
    (by rw [block_there]; exact SlotsIn.indexType_there _ _ _ hslp hsli₁ i)
    (by rw [block_there, slotInterp_indexType]; exact hE)
  -- back in the extension
  obtain ⟨u, hT⟩ := hi₁.regular hQ
  have hTconv := (slots_back hQ hHead hT).2
  have h₁ := (slots_back hQ hHead hi₁).2
  have hmid := DefeqR.defeqDF hTconv.symm hback
  have h₂ := retype_at hE₀ hI hK hΓ (slots_back hQ hHead hi₂).1 hmid.right
  exact h₁.trans (hmid.trans h₂)

end StageInjectivity

/-! ### 2. Inverting convertible `Π`-telescopes over older families at `.noRec` -/

section PiInv

variable {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

theorem teleEqNoRec_cons_zb {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A₁ A₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (hA : TypeEqNoRec E₀ I Γ A₁ A₂) :
    ∀ {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ (n + 1) m},
      TeleEqNoRec E₀ I (Γ.snoc A₁) Δ₁ Δ₂ →
      TeleEqNoRec E₀ I Γ ((Ctx.nil.snoc A₁) ++ Δ₁) ((Ctx.nil.snoc A₂) ++ Δ₂)
  | _, .nil, .nil, .nil => .snoc .nil hA
  | _, .snoc Δ₁' B₁, .snoc Δ₂' B₂, .snoc hrest hB => by
    have ih := teleEqNoRec_cons_zb hA hrest
    refine .snoc ih ?_
    change TypeEqNoRec E₀ I (Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁')) B₁ B₂
    have happ : Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁') = (Γ.snoc A₁) ++ Δ₁' := by
      rw [← Tele.append_assoc]; rfl
    rwa [happ]

private theorem pi_ind_noRec_step_zb {ℓ k₁' k₂' n : Nat} (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (A₁ : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (Δ₁' : Ctx (ζ₀.snoc (.inductive ι)) ℓ (n + 1) (n + 1 + k₁'))
    (A₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (Δ₂' : Ctx (ζ₀.snoc (.inductive ι)) ℓ (n + 1) (n + 1 + k₂'))
    {h1 : n + 1 + k₁' = n + (k₁' + 1)} {h2 : n + 1 + k₂' = n + (k₂' + 1)}
    {ι₁ ι₂ : IndSig} {η₁ : Head ζ₀ (.inductive ι₁)} {η₂ : Head ζ₀ (.inductive ι₂)}
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
    {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
    {ps₁ : Fin ι₁.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₁' + 1))}
    {ps₂ : Fin ι₂.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₂' + 1))}
    {is₁ : Fin (ι₁.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₁' + 1))}
    {is₂ : Fin (ι₂.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₂' + 1))}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ok)
    (h : TypeEqNoRec E₀ I Γ
      (Ctx.pi (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁) (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1))
      (Ctx.pi (Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂) (((Ctx.nil.snoc A₂) ++ Δ₂').castEnd h2))) :
    TypeEqNoRec E₀ I Γ A₁ A₂ ∧
    ((E₀.snoc (.inductive I))[Γ.snoc A₁] ⊢[.noRec] ok) ∧
    TypeEqNoRec E₀ I (Γ.snoc A₁)
      (Ctx.pi (Expr.ind (.there η₁) s₁ ls₁ (fun q => (ps₁ q).rename (Fin.cast h1.symm))
        (fun i => (is₁ i).rename (Fin.cast h1.symm))) Δ₁')
      (Ctx.pi (Expr.ind (.there η₂) s₂ ls₂ (fun q => (ps₂ q).rename (Fin.cast h2.symm))
        (fun i => (is₂ i).rename (Fin.cast h2.symm))) Δ₂') := by
  have hL := (pi_castEnd_zi h1 ((Ctx.nil.snoc A₁) ++ Δ₁') (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁)).trans
    (pi_snoc_append_zi A₁ Δ₁' _)
  have hR := (pi_castEnd_zi h2 ((Ctx.nil.snoc A₂) ++ Δ₂') (Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂)).trans
    (pi_snoc_append_zi A₂ Δ₂' _)
  have h' : TypeEqNoRec E₀ I Γ
      (.forallE A₁ (Ctx.pi ((Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁).rename (Fin.cast h1.symm)) Δ₁'))
      (.forallE A₂ (Ctx.pi ((Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂).rename (Fin.cast h2.symm)) Δ₂')) :=
    hL ▸ hR ▸ h
  obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hΓ h'
  obtain ⟨hA, hbody⟩ := forallE_inj_at hE₀ hI (Or.inl rfl) hΓ hl
  exact ⟨hA, .snoc hΓ (TypeEqR.left hA), hbody⟩

private theorem pi_ind_noRec_reassemble_zb {ℓ k₁' n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (A₁ : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (Δ₁' : Ctx (ζ₀.snoc (.inductive ι)) ℓ (n + 1) (n + 1 + k₁'))
    (A₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (Δ₂' : Ctx (ζ₀.snoc (.inductive ι)) ℓ (n + 1) (n + 1 + k₁'))
    {h1 : n + 1 + k₁' = n + (k₁' + 1)}
    {ι₁ ι₂ : IndSig} {η₁ : Head ζ₀ (.inductive ι₁)} {η₂ : Head ζ₀ (.inductive ι₂)}
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
    {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
    {ps₁ : Fin ι₁.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₁' + 1))}
    {ps₂ : Fin ι₂.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₁' + 1))}
    {is₁ : Fin (ι₁.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₁' + 1))}
    {is₂ : Fin (ι₂.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + (k₁' + 1))}
    (hA : TypeEqNoRec E₀ I Γ A₁ A₂)
    (htele' : TeleEqNoRec E₀ I (Γ.snoc A₁) Δ₁' (Δ₂'.castEnd (congrArg ((n + 1) + ·) rfl)))
    (hΓ' : (E₀.snoc (.inductive I))[(Γ.snoc A₁) ++ Δ₁'] ⊢[.noRec] ok)
    (hind' : TypeEqNoRec E₀ I ((Γ.snoc A₁) ++ Δ₁')
      (Expr.ind (.there η₁) s₁ ls₁ (fun q => (ps₁ q).rename (Fin.cast h1.symm)) (fun i => (is₁ i).rename (Fin.cast h1.symm)))
      ((Expr.ind (.there η₂) s₂ ls₂ (fun q => (ps₂ q).rename (Fin.cast h1.symm)) (fun i => (is₂ i).rename (Fin.cast h1.symm))).rename
        (Fin.cast (congrArg ((n + 1) + ·) rfl)))) :
    TeleEqNoRec E₀ I Γ (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1)
      ((((Ctx.nil.snoc A₂) ++ Δ₂').castEnd h1).castEnd (congrArg (n + ·) rfl)) ∧
    ((E₀.snoc (.inductive I))[Γ ++ (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1)] ⊢[.noRec] ok) ∧
    TypeEqNoRec E₀ I (Γ ++ (((Ctx.nil.snoc A₁) ++ Δ₁').castEnd h1))
      (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁)
      ((Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂).rename (Fin.cast (congrArg (n + ·) rfl))) := by
  have hApp : Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁') = (Γ.snoc A₁) ++ Δ₁' := by
    rw [← Tele.append_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hcast : ∀ {a b : Nat} (hab : a = b) (D₁ D₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n a),
        TeleEqNoRec E₀ I Γ D₁ D₂ → TeleEqNoRec E₀ I Γ (D₁.castEnd hab) (D₂.castEnd hab) := by
      intro a b hab D₁ D₂ hD; subst hab; exact hD
    exact hcast h1 _ _ (teleEqNoRec_cons_zb hA htele')
  · have hcast : ∀ {a b : Nat} (hab : a = b) (D₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n a),
        ((E₀.snoc (.inductive I))[Γ ++ D₁] ⊢[.noRec] ok) →
        ((E₀.snoc (.inductive I))[Γ ++ D₁.castEnd hab] ⊢[.noRec] ok) := by
      intro a b hab D₁ hok; subst hab; exact hok
    exact hcast h1 ((Ctx.nil.snoc A₁) ++ Δ₁') (by rwa [hApp])
  · have hcast : ∀ {a b : Nat} (hab : a = b) (D₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n a)
        (e₁ e₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ b),
        TypeEqNoRec E₀ I (Γ ++ D₁) (e₁.rename (Fin.cast hab.symm)) (e₂.rename (Fin.cast hab.symm)) →
        TypeEqNoRec E₀ I (Γ ++ D₁.castEnd hab) e₁ (e₂.rename (Fin.cast rfl)) := by
      intro a b hab D₁ e₁ e₂ hte; subst hab
      rw [expr_rename_cast_rfl_zi, expr_rename_cast_rfl_zi] at hte
      rwa [expr_rename_cast_rfl_zi]
    apply hcast h1 ((Ctx.nil.snoc A₁) ++ Δ₁')
    rw [hApp]
    rw [expr_rename_cast_rfl_zi] at hind'
    exact hind'

/-- Two convertible `Π`-telescopes over older families at `.noRec` have the same length,
binder-wise convertible telescopes and convertible families. -/
theorem pi_ind_typeEqNoRec_inv {ℓ : Nat} (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) :
    ∀ {k₁ k₂ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      (Δ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k₁)) (Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k₂))
      {ι₁ ι₂ : IndSig} {η₁ : Head ζ₀ (.inductive ι₁)} {η₂ : Head ζ₀ (.inductive ι₂)}
      {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
      {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
      {ps₁ : Fin ι₁.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₁)}
      {ps₂ : Fin ι₂.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₂)}
      {is₁ : Fin (ι₁.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₁)}
      {is₂ : Fin (ι₂.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₂)},
      ((E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ok) →
      TypeEqNoRec E₀ I Γ (Ctx.pi (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁) Δ₁)
        (Ctx.pi (Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂) Δ₂) →
      ∃ (hk : k₁ = k₂),
        TeleEqNoRec E₀ I Γ Δ₁ (Δ₂.castEnd (congrArg (n + ·) hk.symm)) ∧
        ((E₀.snoc (.inductive I))[Γ ++ Δ₁] ⊢[.noRec] ok) ∧
        TypeEqNoRec E₀ I (Γ ++ Δ₁) (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁)
          ((Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂).rename (Fin.cast (congrArg (n + ·) hk.symm))) := by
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
      obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hΓ h
      exact False.elim (ind_forallE_absurd_at hE₀ hI (Or.inl rfl) hΓ hl)
  | succ k₁' ih =>
    intro k₂ n Γ Δ₁ Δ₂ ι₁ ι₂ η₁ η₂ s₁ s₂ ls₁ ls₂ ps₁ ps₂ is₁ is₂ hΓ h
    obtain ⟨A₁, Δ₁', rfl⟩ := tele_cons_decomp_zi Δ₁
    cases k₂ with
    | zero =>
      have hΔ₂ : Δ₂ = .nil := tele_nil_of_eq_zi Δ₂
      subst hΔ₂
      rw [pi_castEnd_zi, pi_snoc_append_zi] at h
      obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hΓ (TypeEqR.symm h)
      exact False.elim (ind_forallE_absurd_at hE₀ hI (Or.inl rfl) hΓ hl)
    | succ k₂' =>
      obtain ⟨A₂, Δ₂', rfl⟩ := tele_cons_decomp_zi Δ₂
      obtain ⟨hA, hΓA, hbody⟩ := pi_ind_noRec_step_zb hE₀ hI A₁ Δ₁' A₂ Δ₂' hΓ h
      obtain ⟨hk', htele', hΓ', hind'⟩ := ih Δ₁' Δ₂' hΓA hbody
      subst hk'
      exact ⟨rfl, pi_ind_noRec_reassemble_zb A₁ Δ₁' A₂ Δ₂' hA htele' hΓ' hind'⟩

end PiInv

theorem ctx_substN_vars_zb {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => Expr.var (ρ v)) k Δ = Ctx.renameN ρ Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    change (Ctx.substN (fun v => Expr.var (ρ v)) k Δ).snoc
        (A.subst (Subst.liftN (fun v => Expr.var (ρ v)) k)) =
      (Ctx.renameN ρ Δ).snoc (A.rename (ρ.liftN k))
    rw [ih, Subst.liftN_vars, Expr.subst_vars]

/-! ### 3. States differing by convertible parameters -/

/-- The next ordinary field type of two states that differ only by `DefeqNoRec`-convertible
parameters is convertible over the first state's ordinary prefix. -/
theorem ordField_params_congr {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} (stK : NestedState E₀ I)
    (ps : Fin stK.sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams)
    (hps : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps q) (stK.params q)
      (((E₀.snoc (.inductive I)).get (.there stK.head)).block.paramType stK.levels stK.params q))
    (c : Fin (stK.sig.nctors stK.sort)) (k : Nat) (hk : k < (stK.sig.ctors stK.sort c).nfields) :
    let st : NestedState E₀ I := ⟨stK.sig, stK.head, stK.sort, stK.levels, ps⟩
    TypeEqNoRec E₀ I (st.ctorOrdCtx c k hk.le)
      (st.substParams (((E₀.get stK.head).block.ctors stK.sort c).ordinary ⟨k, hk⟩).type)
      (stK.substParams (((E₀.get stK.head).block.ctors stK.sort c).ordinary ⟨k, hk⟩).type) := by
  intro st
  have hQ : (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)).QuotRegular := HeadRuleSet.noRec_quotRegular
  have hB' : InductiveWF (E₀.snoc (.inductive I)) (.there stK.head) .noRec :=
    (hE₀.inductiveWF stK.head).map (.step .refl) (fun _ _ _ => trivial) HeadRuleSet.noRec_quotRegular
  have hblk : ((E₀.snoc (.inductive I)).get (.there stK.head)).block =
      (E₀.get stK.head).block.map (.step .refl) := Entry.block_map _ _
  have hσ0 : SubstEqR (E₀.snoc (.inductive I)) .noRec
      ((((E₀.snoc (.inductive I)).get (.there stK.head)).block.params){stK.levels})
      (I.params.map (.step .refl)) ps stK.params :=
    (Inductive.paramSubstEq (fun q => (hps q).symm)).symm hQ (hB'.paramClosedWF stK.levels)
  have hT := (hB'.ordinaryTeleAux stK.sort c k hk.le).instLevel (Q := fun _ => True) stK.levels (fun _ => trivial)
  have hσk := SubstEqR.liftN hT hσ0
  have hty := (hB'.ordinary stK.sort c ⟨k, hk⟩).instLevel stK.levels
  rw [Ctx.instL_append] at hty
  have hΓ1 := hT.appendCtxWF (hB'.paramClosedWF stK.levels)
  have h := DefeqR.substitution_congr hQ hΓ1 hσk hty
  rw [hblk] at h
  erw [← Ctor.ordinaryTeleAux_map] at h
  exact .single ⟨_, h⟩

/-- The ordinary prefixes of two states that differ only by convertible parameters are
`CtxEquivNoRec`. -/
theorem ctorOrd_params_congr {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} (stK : NestedState E₀ I)
    (ps : Fin stK.sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams)
    (hps : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps q) (stK.params q)
      (((E₀.snoc (.inductive I)).get (.there stK.head)).block.paramType stK.levels stK.params q))
    (hIp : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] ok)
    (c : Fin (stK.sig.nctors stK.sort)) :
    ∀ (k : Nat) (hk : k ≤ (stK.sig.ctors stK.sort c).nfields),
      Layered.Check.CtxEquivNoRec E₀ I
        ((⟨stK.sig, stK.head, stK.sort, stK.levels, ps⟩ : NestedState E₀ I).ctorOrdCtx c k hk)
        (stK.ctorOrdCtx c k hk)
  | 0, _ => Layered.Check.CtxEquivNoRec.of_teleWF hIp.teleWF
  | k + 1, hk =>
    .snoc (ctorOrd_params_congr hE₀ stK ps hps hIp c k (Nat.le_of_succ_le hk))
      (ordField_params_congr hE₀ stK ps hps c k hk)

/-! ### 3. `ordBacked_of_ihSlot` -/

private theorem ordBacked_ord_subst {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι}
    (st₀ : NestedState E₀ I)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (hIp : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] ok)
    (hvarp : ∀ p : Fin st₀.sig.nparams,
      E₀[(E₀.get st₀.head).block.params] ⊢ .var p :
        (E₀.get st₀.head).block.paramType Level.param .var p)
    (hΓ_F₀ : E₀[(E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁] ⊢ ok)
    (hMaps : HeadRuleSet.MapsTo (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs
      .all (HeadRuleSet.noRec (ζ₀ := ζ₀) (ι := ι)))
    (hσ₀ : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] st₀.params ⊣
      (((E₀.get st₀.head).block.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}))
    (hAllF' : TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True)
      (((E₀.get st₀.head).block.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels})
      (((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}))
    (hσ_F : (E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec]
      (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
        (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) ⊣
      ((((E₀.get st₀.head).block.params ++ E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}))
    (key : ∀ (k : Nat) (hk : k ≤ (st₀.sig.auxCtors a₁ c₁).ctorNfields)
      (hb : ι.nparams + k ≤ ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
      (T : Expr ζ₀ ((E₀.get st₀.head).block.auxSorts a₁).containerSig.nlevels
        (((E₀.get st₀.head).block.auxSorts a₁).containerSig.nparams + k)),
      Expr.subst (Subst.liftN (Subst.liftN st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields)
          (st₀.sig.auxCtors a₁ c₁).ctorNrecFields)
        ((((T{(E₀.get st₀.head).block.auxLevels a₁ Level.param}).subst
          (Fin.append ((E₀.get st₀.head).block.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
            fun previous : Fin k => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (previous.castLE hk))).map
          (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs){st₀.levels}) =
      ((st₀.fam (.inr a₁)).substParams (k := k) T).rename (Fin.castLE hb))
    (fdVal : Nat) (hfd_lt : fdVal < (st₀.sig.auxCtors a₁ c₁).ctorNfields)
    (hfd_stK : fdVal < ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
      ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast
        (rfl : (st₀.fam (.inr a₁)).sig.nctors (st₀.fam (.inr a₁)).sort = _))).nfields)
    (hbaseF : ι.nparams + fdVal ≤ ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :
    ((E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec] ok) ∧
    ((E₀.snoc (.inductive I))[st₀.auxFieldCtx a₁ c₁] ⊢[.noRec]
      (fun v : Var (ι.nparams + fdVal) => .var (Fin.castLE hbaseF v)) ⊣
      (st₀.fam (.inr a₁)).ctorOrdCtx
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast
          (rfl : (st₀.fam (.inr a₁)).sig.nctors (st₀.fam (.inr a₁)).sort = _))
        fdVal hfd_stK.le) := by
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let c' := c₁.cast aux₁.nctors_eq.symm
  let nOrd₀ := (st₀.sig.auxCtors a₁ c₁).ctorNfields
  let nRec₀ := (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let n₀ := st₀.sig.nparams + nOrd₀ + nRec₀
  let nF := ι.nparams + nOrd₀ + nRec₀
  let stK := st₀.fam (.inr a₁)
  let Γ_F := st₀.auxFieldCtx a₁ c₁
  let E' := E₀.snoc (.inductive I)
  let Δ_all := ((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map
    (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}
  let σ_F := Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  have hB₀ : InductiveWF E₀ st₀.head := hE₀.inductiveWF st₀.head
  have hΓF_ok : E'[Γ_F] ⊢[.noRec] ok := by
    let sp := Tele.split (Nat.le_add_right st₀.sig.nparams nOrd₀) nRec₀ Δ_all
    have hsp : sp.1 ++ sp.2 = Δ_all := Tele.append_split (Nat.le_add_right st₀.sig.nparams nOrd₀) Δ_all
    have hAllF'' : TeleWFR E' .noRec (fun _ => True)
        ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) (sp.1 ++ sp.2) := by
      rwa [hsp]
    obtain ⟨hΔ₁, hΔ₂⟩ := teleWFR_split_zi hAllF''
    have hσ₁ := SubstWFR.liftN hΔ₁ hσ₀
    have hok₁ := (TeleWFR.substitution hσ₀ hΔ₁).appendCtxWF hIp
    have hok₂ := (TeleWFR.substitution hσ₁ hΔ₂).appendCtxWF hok₁
    have htgt : (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Ctx.substN st₀.params nOrd₀ sp.1) ++
        Ctx.substN (Subst.liftN st₀.params nOrd₀) nRec₀ sp.2 = Γ_F := by
      rw [Tele.append_assoc, ← Ctx.substN₂_append, hsp]; rfl
    rwa [htgt] at hok₂
  have hord_j : ∀ (j : Nat) (hj : j < nOrd₀) (hbj : ι.nparams + j ≤ nF),
      E'[Γ_F] ⊢[.noRec] .var (⟨ι.nparams + j, by dsimp only [nF]; omega⟩ : Var nF) :
        (stK.substParams (k := j) (((E₀.get aux₁.head).block.ctors aux₁.sort c').ordinary
          ((⟨j, hj⟩ : Fin nOrd₀).cast (aux₁.ctorArity_eq c₁).1.symm)).type).rename (Fin.castLE hbj) := by
    intro j hj hbj
    let v₀ : Var n₀ := ⟨st₀.sig.nparams + j, by dsimp only [n₀]; omega⟩
    have hoj := hB₀.auxFieldOrdinary a₁ c₁ ⟨j, hj⟩ hvarp
    have hvj_eq : ((st₀.sig.auxCtors a₁ c₁).fieldOrdinary (⟨j, hj⟩ : Fin nOrd₀) : Expr ζ₀ st₀.sig.nlevels n₀) =
        Expr.var v₀ := by
      unfold AuxCtorSig.fieldOrdinary
      rw [Expr.wkN_eq_rename]
      change Expr.var _ = Expr.var v₀
      congr 1
    rw [hvj_eq] at hoj
    have heqj := Defeq.uniqTy hE₀ hΓ_F₀ (hΓ_F₀.var v₀) hoj
    have heqj' := ((TypeEqR.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) hMaps heqj).instLevel
      st₀.levels).substitution hσ_F
    dsimp only at heqj'
    erw [key j hj.le hbj] at heqj'
    have htyv := hσ_F v₀
    have hσv : σ_F v₀ = .var (⟨ι.nparams + j, by dsimp only [nF]; omega⟩ : Var nF) := by
      change Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀ (Fin.castAdd nRec₀ (Fin.natAdd st₀.sig.nparams ⟨j, hj⟩)) = _
      rw [Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename]
      change Expr.var _ = Expr.var _
      congr 1
    change E'[Γ_F] ⊢[.noRec] σ_F v₀ : _ at htyv
    rw [hσv, ← Ctx.get_instL, Ctx.get_map] at htyv
    exact heqj'.conv htyv
  refine ⟨hΓF_ok, fun v => ?_⟩
  refine Fin.addCases (fun q => ?_) (fun j => ?_) v
  · have hw := substWF_castLE_append_zi (Γ₀ := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
      (Ctx.substN₂ st₀.params nOrd₀ nRec₀ Δ_all) hΓF_ok q
    rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Expr.subst_vars, Expr.rename_rename] at hw
    dsimp only [NestedState.ctorOrdCtx]
    rw [Ctx.get_eq_entry_rename _ (Fin.castAdd fdVal q) q.val (by omega) rfl,
      Ctx.entry_append_left _ _ _ q.isLt, Expr.subst_vars, Expr.rename_rename]
    convert hw using 2
    all_goals rfl
  · have hj : j.val < nOrd₀ := Nat.lt_trans j.isLt hfd_lt
    have hbj : ι.nparams + j.val ≤ nF := by dsimp only [nF]; omega
    have h1 := hord_j j.val hj hbj
    dsimp only [NestedState.ctorOrdCtx]
    rw [ctx_get_append_natAdd_zc, ctx_substN_proj_zc, ← ctx_proj_instL_zc, ← Ctx.map_proj,
      Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry, Expr.subst_vars, Expr.rename_rename]
    convert h1 using 2
    all_goals rfl

private theorem ordBacked_idx_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} (hI : InductiveBlockWF E₀ I)
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    (hok : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ok)
    {ι₁ ι₂ : IndSig} (hι : ι₁ = ι₂) {η₁ : Head ζ₀ (.inductive ι₁)} {η₂ : Head ζ₀ (.inductive ι₂)}
    (hη : HEq η₁ η₂) {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts} (hs : HEq s₁ s₂)
    {ls₁ : Fin ι₁.nlevels → Level ι.nlevels} {ls₂ : Fin ι₂.nlevels → Level ι.nlevels}
    {ps₁ : Fin ι₁.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    {ps₂ : Fin ι₂.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    {is₁ : Fin (ι₁.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    {is₂ : Fin (ι₂.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (hni : ι₂.nindices s₂ = ι₁.nindices s₁)
    (h : (E₀.snoc (.inductive I))[Γ]
      ⊢[.noRec] .ind (.there η₁) s₁ ls₁ ps₁ is₁ ≡ .ind (.there η₂) s₂ ls₂ ps₂ is₂ :
        .sort (((E₀.snoc (.inductive I)).get (.there η₁)).block.level{ls₁})) :
    ∀ j : Fin (ι₁.nindices s₁),
      (E₀.snoc (.inductive I))[Γ]
        ⊢[.noRec] is₁ j ≡ is₂ (j.cast hni.symm) :
          ((E₀.snoc (.inductive I)).get (.there η₁)).block.indexType ls₁ s₁ ps₁ is₁ j := by
  subst hι
  cases hη
  cases hs
  intro j
  have hlev : ((E₀.snoc (.inductive I)).get (.there η₁)).block.level = (E₀.get η₁).block.level := by
    rw [block_there]; rfl
  rw [hlev] at h
  exact ind_idx_inj_at hE₀ hI (Or.inl rfl) hok h j

private theorem ordBacked_idx_convert {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {ι : IndSig} {I : Inductive ζ₀ ι}
    {nF m arity : Nat} (hbaseF : ι.nparams + m ≤ nF) (hfin : ι.nparams ≤ nF + arity)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (nF + arity)}
    (stT : NestedState E₀ I)
    {is₁ is₂ : Fin (stT.sig.nindices stT.sort) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (nF + arity)}
    (hidx : ∀ j : Fin (stT.sig.nindices stT.sort),
      (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] is₁ j ≡ is₂ j :
        ((E₀.snoc (.inductive I)).get (.there stT.head)).block.indexType stT.levels stT.sort
          (fun q => (((stT.params q).wkN m).wkN arity).rename
            (Ren.liftN (Fin.castLE hbaseF) arity))
          is₁ j) :
    ∀ j : Fin (stT.sig.nindices stT.sort),
      (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] is₁ j ≡ is₂ j :
        ((((E₀.get stT.head).block.indices stT.sort).map (.step .refl)).proj j){stT.levels}.subst
          (Fin.append (fun q => (stT.params q).rename (Fin.castLE hfin))
            (fun prev => is₁ (prev.castLE j.isLt.le))) := by
  intro j
  have h := hidx j
  unfold Inductive.indexType at h
  convert h using 3
  · funext q
    simp only [Expr.wkN_eq_rename, Expr.rename_rename]
    congr 1
    funext x
    apply Fin.ext
    simp only [Ren.comp, Ren.wkN, ren_liftN_castAdd_zc, Fin.val_castAdd, Fin.val_castLE]
  · rw [block_there]; rfl

/-- Metalean core of `backed_of_matched`: an `(M8)` IH slot `f` of `st₀` at `(a₁, c₁)` sitting at the
position of the ordinary child `fd`, with target `k' = fam (ihTarget f)`, backs the edge. The child's
positive field converts to the container's ordinary field type (`pf.conv`), which the container's
well-formedness (`auxCtor_ihConv_raw`) converts to the slot's IH type; `pi_ind_typeEqNoRec_inv` and
`ind_idx_inj_at` split the conversion into telescope and index agreement. -/
theorem ordBacked_of_ihSlot {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    {ι : IndSig} {I : Inductive ζ₀ ι} (hI : InductiveBlockWF E₀ I)
    {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I)
    (hpt₀ : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
      (st₀.params q) (st₀.params q)
      (((E₀.snoc (.inductive I)).get (.there st₀.head)).block.paramType st₀.levels st₀.params q))
    (fam : st₀.sig.SortIdx → Fin nStates)
    (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    {st : NestedState E₀ I} (hSk : StateEqNoRec E₀ I st (st₀.fam (.inr a₁)))
    {isChild : Fin (st.sig.ctors st.sort
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm)).nfields → Bool}
    {fd : Fin (st.sig.ctors st.sort
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm)).nfields}
    (pf : NestedPosField (E₀ := E₀) (I := I) S st
        ((c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm) isChild fd)
    (k' : Fin nStates) (htgt : pf.target = .inr k')
    (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs)
    (hf_pos : ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = fd.val)
    (hk' : k' = fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f))
    (hSk' : StateEqNoRec E₀ I (S k') (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)))
    (hIp : (E₀.snoc (.inductive I))[I.params.map (.step .refl)] ⊢[.noRec] ok) :
    NestedOrdEdgeBacked S st₀ fam a₁ c₁ hSk pf k' htgt := by
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let c' := c₁.cast aux₁.nctors_eq.symm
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
  -- 1. The slot's field is the ordinary field `fd`; its type converts to the IH type in `E₀[Γ_F₀]`:
  have hfd_lt : fd.val < nOrd₀ := by
    have h1 := fd.isLt
    have h2 := hSk.nfields_eq ((c₁.cast aux₁.nctors_eq.symm).cast hSk.nctors_eq.symm)
    have h3 := (aux₁.ctorArity_eq c₁).1
    have hcast : (((c₁.cast aux₁.nctors_eq.symm).cast hSk.nctors_eq.symm).cast hSk.nctors_eq) =
        c₁.cast aux₁.nctors_eq.symm := by ext; rfl
    rw [hcast] at h2
    dsimp only [NestedState.fam, aux₁, B, nOrd₀] at h1 h2 h3 ⊢
    omega
  let fd₀ : Fin nOrd₀ := ⟨fd.val, hfd_lt⟩
  have hconv_ih := hB₀.auxCtor_ihConv_raw a₁ c₁ f
  have hord := hB₀.auxFieldOrdinary a₁ c₁ fd₀ hvarp
  have hvar_eq : ((st₀.sig.auxCtors a₁ c₁).fieldOrdinary fd₀ : Expr ζ₀ st₀.sig.nlevels n₀) =
      Expr.var (⟨st₀.sig.nparams + ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val,
        by have h := ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).isLt; omega⟩ : Var n₀) := by
    unfold AuxCtorSig.fieldOrdinary
    rw [Expr.wkN_eq_rename]
    change Expr.var _ = Expr.var _
    congr 1; apply Fin.ext
    simp only [Ren.wkN, Fin.val_castAdd, Fin.val_natAdd, fd₀]
    omega
  rw [hvar_eq] at hord
  have hvar_ty := hΓ_F₀.var
    (⟨st₀.sig.nparams + ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val,
      by have h := ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).isLt; omega⟩ : Var n₀)
  have hord_eq_get := Defeq.uniqTy hE₀ hΓ_F₀ hord hvar_ty
  have hpi_eq := hord_eq_get.trans hconv_ih
  -- 2. Move to `E' := E₀.snoc (.inductive I)` at `.noRec`, instantiate `st₀`:
  let stK := st₀.fam (.inr a₁)
  let nF := ι.nparams + nOrd₀ + nRec₀
  let Γ_F := st₀.auxFieldCtx a₁ c₁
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
  let σ_F : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels n₀ nF :=
    Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
  have hσ_F : E'[Γ_F] ⊢[.noRec] σ_F ⊣ ((Γ_F₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) := by
    let sp := Tele.split (Nat.le_add_right st₀.sig.nparams nOrd₀) nRec₀ Δ_all
    have hsp : sp.1 ++ sp.2 = Δ_all := Tele.append_split (Nat.le_add_right st₀.sig.nparams nOrd₀) Δ_all
    have hAllF' : TeleWFR E' .noRec (fun _ => True)
        ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) (sp.1 ++ sp.2) := by rwa [hsp]
    obtain ⟨hΔ₁, hΔ₂⟩ := teleWFR_split_zi hAllF'
    have hσ₁ := SubstWFR.liftN hΔ₁ hσ₀
    have hσ₂ := SubstWFR.liftN hΔ₂ hσ₁
    have hsrc : ((B.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} ++ sp.1) ++ sp.2 =
        (Γ_F₀.map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels} := by
      rw [Tele.append_assoc, hsp]; simp [Γ_F₀, Δ_all, Ctx.map_append, Ctx.instL_append]
    have htgt : (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++ Ctx.substN st₀.params nOrd₀ sp.1) ++
        Ctx.substN (Subst.liftN st₀.params nOrd₀) nRec₀ sp.2 = Γ_F := by
      rw [Tele.append_assoc, ← Ctx.substN₂_append, hsp]; rfl
    rwa [hsrc, htgt] at hσ₂
  have hK := ((TypeEqR.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl) hMaps hpi_eq).instLevel
    st₀.levels).substitution hσ_F
  dsimp only at hK
  -- 3. The field side of `hK` is the container's ordinary field type at `stK`, weakened:
  have hσF_param : ∀ p : Fin st₀.sig.nparams,
      σ_F (Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ p)) =
        (st₀.params p).rename (fun v => Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ v)) := by
    intro p
    change Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀ (Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ p)) = _
    rw [Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
    rfl
  have hbaseF : ι.nparams + fd.val ≤ nF := by
    have : fd.val < nOrd₀ := hfd_lt
    dsimp only [nF]; omega
  let σ_ord : (k : Nat) → k ≤ nOrd₀ → Subst ζ₀ st₀.sig.nlevels (aux₁.containerSig.nparams + k) n₀ :=
    fun k hk => Fin.append (B.auxParams st₀.head a₁ Level.param ((st₀.sig.auxCtors a₁ c₁).fieldParams .var))
      fun previous : Fin k => (st₀.sig.auxCtors a₁ c₁).fieldOrdinary (previous.castLE hk)
  have hσ_ord : ∀ (k : Nat) (hk : k ≤ nOrd₀) (hb : ι.nparams + k ≤ nF) (w : Fin (aux₁.containerSig.nparams + k)),
      (((σ_ord k hk w).map (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).subst σ_F =
      ((Subst.liftN stK.params k) w).rename (Fin.castLE hb) := by
    intro k hk hb w
    refine Fin.addCases ?_ ?_ w
    · intro q
      simp only [σ_ord, Fin.append_left, Inductive.auxParams,
        Expr.instL_param, Expr.map_subst, Expr.instL_subst, Expr.subst_subst]
      erw [Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_rename]
      change Expr.subst _ _ = Expr.rename _ (((((((B.auxSorts a₁).params q).instSelf st₀.head).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}).subst st₀.params))
      rw [Expr.subst_rename]
      congr 1
      funext p
      change Expr.subst σ_F (((((Expr.var p : Expr ζ₀ st₀.sig.nlevels st₀.sig.nparams).wkN nOrd₀).wkN nRec₀).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)){st₀.levels}) = (st₀.params p).rename _
      rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename]
      change σ_F (Fin.castAdd nRec₀ (Fin.castAdd nOrd₀ p)) = _
      rw [hσF_param p]
      congr 1
    · intro g
      simp only [σ_ord, Fin.append_right, AuxCtorSig.fieldOrdinary]
      rw [Expr.wkN_eq_rename]
      change Subst.liftN (Subst.liftN st₀.params nOrd₀) nRec₀
          (Fin.castAdd nRec₀ (Fin.natAdd st₀.sig.nparams (g.castLE hk))) = _
      rw [Subst.liftN_castAdd, Subst.liftN_var, Expr.wkN_eq_rename]
      erw [Subst.liftN_var]
      change Expr.var _ = Expr.var _
      congr 1
  have hauxL_inst : ∀ (l : Fin aux₁.containerSig.nlevels),
      (B.auxLevels a₁ Level.param l){st₀.levels} = stK.levels l := by
    intro l
    change ((aux₁.levels l){Level.param}){st₀.levels} = (aux₁.levels l){st₀.levels}
    rw [Level.inst_id]
  have key : ∀ (k : Nat) (hk : k ≤ nOrd₀) (hb : ι.nparams + k ≤ nF)
      (T : Expr ζ₀ aux₁.containerSig.nlevels (aux₁.containerSig.nparams + k)),
      Expr.subst σ_F ((((T{B.auxLevels a₁ Level.param}).subst (σ_ord k hk)).map
        (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs){st₀.levels}) =
      (stK.substParams (k := k) T).rename (Fin.castLE hb) := by
    intro k hk hb T
    simp only [NestedState.substParams]
    rw [Expr.map_subst, Expr.instL_subst, Expr.subst_subst, Expr.subst_rename]
    let lsK : Fin aux₁.containerSig.nlevels → Level ι.nlevels := stK.levels
    have hinstL : (((T{B.auxLevels a₁ Level.param}).map
        (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs){st₀.levels}) =
        ((T.map (Env.Prefix.step (E₁ := E₀) (entry := .inductive I) .refl).sigs){lsK}) := by
      rw [← Expr.map_instL, Expr.instL_instL, ← Expr.map_instL]
      congr 2
      funext l; exact hauxL_inst l
    erw [hinstL]
    congr 1; funext w
    exact hσ_ord k hk hb w
  erw [key fd.val hfd_lt.le hbaseF, Ctx.map_pi, Ctx.pi_instL, Ctx.pi_subst] at hK
  -- 4. The child's positive field, moved to `stK`'s ordinary prefix:
  obtain ⟨ps, rfl, hps⟩ := hSk
  revert htgt
  rcases pf with ⟨arity, tele, teleAvoids, target, indices, conv, teleSmall⟩
  intro htgt
  cases htgt
  have hCE := ctorOrd_params_congr hE₀ stK ps hps hIp _ fd.val fd.isLt.le
  have hF := ordField_params_congr hE₀ stK ps hps _ fd.val fd.isLt
  have hpf := Layered.Check.typeEqNoRec_ctxEquiv hCE
    (Layered.Check.typeEqNoRec_trans (Layered.Check.typeEqNoRec_symm hF) conv)
  -- 5. Weaken `stK`'s ordinary prefix into `Γ_F`:
  obtain ⟨hΓF_ok, hτ⟩ := ordBacked_ord_subst hE₀ st₀ a₁ c₁ hIp hvarp hΓ_F₀ hMaps hσ₀ hAllF_noRec hσ_F key
    fd.val hfd_lt fd.isLt hbaseF
  -- 6. Chain the two conversions in `Γ_F`:
  have hpfΓ := Layered.Check.typeEqNoRec_substitution hτ hpf
  rw [Expr.subst_vars, Ctx.pi_subst, Subst.liftN_vars, Expr.subst_vars, ctx_substN_vars_zb] at hpfΓ
  have hchain := Layered.Check.typeEqNoRec_trans (Layered.Check.typeEqNoRec_symm hpfΓ) hK
  have hR_gen : ∀ (t : st₀.sig.SortIdx)
      (is : Fin (st₀.sig.allNindices t) →
        Expr ζ₀ st₀.sig.nlevels (n₀ + (st₀.sig.auxCtors a₁ c₁).ihArity f)),
      (E₀.get st₀.head).block.sortType st₀.head t Level.param (fun p => .var ⟨p.val, by omega⟩) is =
        .ind (st₀.fam t).head (st₀.fam t).sort
          (match t with | .inl _ => Level.param | .inr a' => B.auxLevels a' Level.param)
          (match t with
            | .inl _ => fun p => .var ⟨p.val, by have := p.isLt; dsimp only [n₀, NestedState.fam] at *; omega⟩
            | .inr a' => B.auxParams st₀.head a' Level.param (fun p => .var ⟨p.val, by omega⟩))
          (fun j => is (j.cast (st₀.fam_nindices t))) := by
    intro t is
    cases t <;> rfl
  rw [hR_gen] at hchain
  obtain ⟨harity, htele, hok, hind⟩ := pi_ind_typeEqNoRec_inv hE₀ hI _ _ hΓF_ok hchain
  -- 7. Assemble `NestedOrdEdgeBacked`:
  unfold NestedOrdEdgeBacked
  refine ⟨f, hf_pos, hk', ?_⟩
  dsimp only
  subst harity
  refine ⟨rfl, ?_, ?_⟩
  · have hgo : ∀ (h : nF + (st₀.sig.auxCtors a₁ c₁).ihArity f = nF + (st₀.sig.auxCtors a₁ c₁).ihArity f)
        (D₁ D₂ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f)),
        TeleEqNoRec E₀ I Γ_F D₁ (D₂.castEnd h) → TeleEqNoRec E₀ I Γ_F (D₁.castEnd h) D₂ := by
      intro h D₁ D₂ hD
      rw [Tele.castEnd_rfl] at hD ⊢
      exact hD
    exact hgo _ _ _ htele
  · refine ⟨hSk'.nindices_eq.trans (st₀.fam_nindices _), ?_⟩
    rw [Tele.castEnd_rfl]
    obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hok hind
    obtain ⟨_, _, _, _, hlv⟩ := DefeqR.ind_inv hl.left
    have hl' := (TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hok hlv)
    dsimp only [NestedTarget.IdxEqNoRec]
    rw [expr_rename_cast_rfl_zi] at hl
    have hlB := DefeqR.defeqDF hl'.choose_spec hl
    have hidx := ordBacked_idx_eq hE₀ hI hok hSk'.sig_eq hSk'.head_heq hSk'.sort_heq hSk'.nindices_eq.symm hlB
    exact ordBacked_idx_convert hbaseF (by omega) (S k') hidx


end Model
