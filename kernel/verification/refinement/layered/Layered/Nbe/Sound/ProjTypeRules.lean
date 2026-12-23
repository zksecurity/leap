import Layered.Nbe.FieldExchange
import Layered.Nbe.SupportSubst
import Layered.Nbe.RawSupport
import Layered.Nbe.NodeBridge
import Layered.Nbe.Sound.ProjectionAndEtaRules

/-!
# Soundness Preservation — Projection Telescope & `projType` Rules (3 Rules)

Proves `SoundnessMotive` preservation for the 3 remaining projection-typing rules:
1. `sound_projFieldsUses` (`Derives.projFieldsUses` → `MotiveProjFields`)
2. `sound_projFieldsAvoids` (`Derives.projFieldsAvoids` → `MotiveProjFields`)
3. `sound_projType` (`Derives.projType` → `MotiveProjType`), covering both:
   - non-`Prop` structures (`(L.E.get η).block.level ≠ .zero`, ordinary & recursive fields, via `pis = none`
     and `hLevelLe` + `GenericProjOK.of_allRecAllowed` / `GenericProjOK.mk_of_earlier`), and
   - `Prop`-level structures (`(L.E.get η).block.level = .zero`, both `gr = .io` and `gr = .full`,
     via `pis = some (cd.ty, ι.nparams, arity)` and `WorldAgreesC.propProjMotiveOK`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

private abbrev cFootprint_mono := @CFootprint.of_sub
private abbrev cFootprint_bind := @CFootprint.mono

/-! ### 1. Inductive vs `forallE` Disjointness and Avoidance Bridges -/

open CoherentShape Presheaf in
theorem TypeEq_ind_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ .ind η s ls ps is ≡ .forallE D B typ) : False := by
  have ⟨_, hl⟩ := h.left
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hr.forallE_inv
  have hp : piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as hD hB) ∈
      ((rawInterpret (CodeAssignment.piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _) := by
    rw [rawInterpret_forallE _ hD hB, RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΓ hE,
      rawInterpret_ind_typed _ (IndTyping.ofTyping (hE.inductiveWF η) hl) (hE.inductiveWF η),
      RawFamily.ind_value] at hp
  obtain ⟨_, _, hle⟩ := hp
  cases hle with
  | collapse hc => nomatch hc

theorem nodesAvoids_of_avoids {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e : Std.U32} {i : Nat} (h : Avoids W e i) : NodesAvoids L.nodes e i := by
  induction h with
  | bound hw hne => exact .bound (hL.nodesAgree _ _ hw) hne
  | free hw => exact .free (hL.nodesAgree _ _ hw)
  | sort hw => exact .sort (hL.nodesAgree _ _ hw)
  | const hw => exact .const (hL.nodesAgree _ _ hw)
  | nat hw => exact .nat (hL.nodesAgree _ _ hw)
  | str hw => exact .str (hL.nodesAgree _ _ hw)
  | byteArray hw => exact .byteArray (hL.nodesAgree _ _ hw)
  | app hw _ _ ih1 ih2 => exact .app (hL.nodesAgree _ _ hw) ih1 ih2
  | lam hw _ _ ih1 ih2 => exact .lam (hL.nodesAgree _ _ hw) ih1 ih2
  | pi hw _ _ ih1 ih2 => exact .pi (hL.nodesAgree _ _ hw) ih1 ih2
  | letE hw _ _ _ ih1 ih2 ih3 => exact .letE (hL.nodesAgree _ _ hw) ih1 ih2 ih3
  | proj hw _ ih => exact .proj (hL.nodesAgree _ _ hw) ih

theorem avoids_of_nodesAvoids {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e : Std.U32} {i : Nat} (h : NodesAvoids L.nodes e i) : Avoids W e i := by
  induction h with
  | bound hl hne => exact .bound (hL.nodesAgreeInv _ _ hl) hne
  | free hl => exact .free (hL.nodesAgreeInv _ _ hl)
  | sort hl => exact .sort (hL.nodesAgreeInv _ _ hl)
  | const hl => exact .const (hL.nodesAgreeInv _ _ hl)
  | nat hl => exact .nat (hL.nodesAgreeInv _ _ hl)
  | str hl => exact .str (hL.nodesAgreeInv _ _ hl)
  | byteArray hl => exact .byteArray (hL.nodesAgreeInv _ _ hl)
  | app hl _ _ ih1 ih2 => exact .app (hL.nodesAgreeInv _ _ hl) ih1 ih2
  | lam hl _ _ ih1 ih2 => exact .lam (hL.nodesAgreeInv _ _ hl) ih1 ih2
  | pi hl _ _ ih1 ih2 => exact .pi (hL.nodesAgreeInv _ _ hl) ih1 ih2
  | letE hl _ _ _ ih1 ih2 ih3 => exact .letE (hL.nodesAgreeInv _ _ hl) ih1 ih2 ih3
  | proj hl _ ih => exact .proj (hL.nodesAgreeInv _ _ hl) ih

theorem exprDenotes_not_mentions_avoids {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {k m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : Std.U32 → Option (Var k)}
    {e : Std.U32} {e' : Expr ζ ps.length k}
    (hden : ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e e')
    (hφ : ∀ x, φ x = none)
    {i : Nat} (hi : i < k)
    (hm : e'.mentions ⟨k - 1 - i, by omega⟩ = false) :
    NodesAvoids nodes e i := by
  induction hden generalizing i with
  | @bound n _ _ _ _ idx hlt hnd' =>
    have hne : idx.val ≠ i := by
      intro heq
      have hvar : (⟨n - 1 - idx.val, by omega⟩ : Var n) = ⟨n - 1 - i, by omega⟩ :=
        Fin.ext (by simp [heq])
      rw [hvar] at hm
      simp [Expr.mentions] at hm
    exact .bound hnd' hne
  | free _ hfx => rw [hφ] at hfx; cases hfx
  | sort hnd' _ => exact .sort hnd'
  | const hnd' _ _ _ _ => exact .const hnd'
  | natLit hnd' _ => exact .nat hnd'
  | strLit hnd' _ => exact .str hnd'
  | byteArrayLit hnd' _ => exact .byteArray hnd'
  | app hnd' _ _ ihf iha =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    exact .app hnd' (ihf hφ hi hm.1) (iha hφ hi hm.2)
  | @lam n _ _ φ' _ _ _ _ _ hnd' _ _ iht ihb =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    have hφ' : ∀ x, Leap.EndStatement.liftFree φ' x = none := fun x => by
      simp [Leap.EndStatement.liftFree, hφ]
    have hcast : (⟨n - 1 - i, by omega⟩ : Var n).castSucc = ⟨n + 1 - 1 - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast] at hm
    exact .lam hnd' (iht hφ hi hm.1) (ihb hφ' (by omega) hm.2)
  | @pi n _ _ φ' _ _ _ _ _ hnd' _ _ iht ihb =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    have hφ' : ∀ x, Leap.EndStatement.liftFree φ' x = none := fun x => by
      simp [Leap.EndStatement.liftFree, hφ]
    have hcast : (⟨n - 1 - i, by omega⟩ : Var n).castSucc = ⟨n + 1 - 1 - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast] at hm
    exact .pi hnd' (iht hφ hi hm.1) (ihb hφ' (by omega) hm.2)
  | @letE n _ _ φ' _ _ _ _ _ _ _ hnd' _ _ _ iht ihv ihb =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    have hφ' : ∀ x, Leap.EndStatement.liftFree φ' x = none := fun x => by
      simp [Leap.EndStatement.liftFree, hφ]
    have hcast : (⟨n - 1 - i, by omega⟩ : Var n).castSucc = ⟨n + 1 - 1 - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast] at hm
    exact .letE hnd' (iht hφ hi hm.1.1) (ihv hφ hi hm.1.2) (ihb hφ' (by omega) hm.2)
  | proj hnd' _ _ _ _ _ _ _ _ _ _ ihs =>
    simp only [Metalean.Checker.Value.canonicalProjTerm, Metalean.Checker.Value.derivedProjTerm,
      Expr.mentions, Bool.or_eq_false_iff] at hm
    exact .proj hnd' (ihs hφ hi hm.2)

theorem piBodyAt_unique {nodes : Nat → Option expr_ast.Node} {root : Std.U32}
    {k : Nat} {b₁ b₂ : Std.U32}
    (h1 : PiBodyAt nodes root k b₁) (h2 : PiBodyAt nodes root k b₂) : b₁ = b₂ := by
  induction h1 generalizing b₂ with
  | zero hnd1 =>
    cases h2 with
    | zero hnd2 => rw [hnd1] at hnd2; cases hnd2; rfl
  | succ hnd1 _ ih =>
    cases h2 with
    | succ hnd2 hb2 => rw [hnd1] at hnd2; cases hnd2; exact ih hb2

theorem piBodyAt_step {nodes : Nat → Option expr_ast.Node} {root : Std.U32}
    {k : Nat} {b d₂ b₂ : Std.U32}
    (h1 : PiBodyAt nodes root k b) (hnd : nodes b.val = some (.Pi d₂ b₂)) :
    PiBodyAt nodes root (k + 1) b₂ := by
  induction h1 with
  | zero hnd0 => exact .succ hnd0 (.zero hnd)
  | succ hnd0 _ ih => exact .succ hnd0 (ih hnd)

/-! ### 2. `ProjFieldsPermAux` Congruence & Exact `RepC` Step for `.pi` -/

private theorem projFieldsPermAux_congr {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {s : CVal} {owner : Std.U32} {Post : Expr L.ζ L.ps.length n → Prop}
    (hΓ : L.E[Γ] ⊢ ok)
    (hPostCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post A → Post B)
    {k f : Nat} {A B : Expr L.ζ L.ps.length n} {u : Level L.ps.length}
    (hAB : L.E[Γ] ⊢ A ≡ B : .sort u)
    (hA : ProjFieldsPermAux W L Γ ρ s owner Post k f A) :
    ProjFieldsPermAux W L Γ ρ s owner Post k f B := by
  cases k with
  | zero => exact hPostCongr A B u hAB hA
  | succ k' =>
    intro D B' u' hBpi
    have hApi : L.E[Γ] ⊢ A ≡ .forallE D B' : .sort u' := by
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ
        (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact (huEq ▸ hAB).trans hBpi
    exact hA D B' u' hApi

private theorem subst_comp_lift_extend {ζ : Sigs} {ℓ k n : Nat}
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    Subst.comp sub.lift (Subst.id.extend a) = sub.extend a := by
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var, Subst.extend_last]
  | cast w =>
    simp only [Subst.comp, Subst.lift_castSucc, Subst.extend_castSucc]
    exact Expr.inst_wk (sub w) a

/-! ### 3. `sound_projFieldsUses` & `sound_projFieldsAvoids` -/

theorem sound_projFieldsUses {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {f i : Nat} {T P fv T' R : CVal}
    (hlt : f < i)
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihProj : SoundnessMotiveP BInv W g Δ (.project s n f fv))
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P fv T'))
    (ihRest : SoundnessMotiveP BInv W g Δ (.projFields s n (f + 1) i T' R)) :
    SoundnessMotiveP BInv W g Δ (.projFields s n f i T R) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.projFields s n f i T R) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
  have hfoot_proj : ∀ x, Form.inputNames W Δ (.project s n f fv) x →
      Form.inputNames W Δ (.projFields s n f i T R) x := by
    intro x hx
    rcases hx with hx | hx | rfl
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl rfl))
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P fv T') x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · exact cFootprint_mono hfoot_proj (ihProj.1 x hx)
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.projFields s n (f + 1) i T' R) x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
  refine ⟨fun c hc => cFootprint_bind hfoot_rest (ihRest.1 c hc), ?_⟩
  intro L hL dep _ Γ ρ T₀' Post hΓ hρ hloc hsB hTB hsTyped hPostCongr hTRep hTSort hperm
  have hLw := hL.of_sub hfoot_w
  have hLproj := hL.of_sub hfoot_proj
  have hLinst := hL.mono hfoot_inst
  have hLrest := hL.mono hfoot_rest
  have hsubEq : i - f = (i - (f + 1)) + 1 := by omega
  have hpermAux : ProjFieldsPermAux W L Γ ρ s n Post ((i - (f + 1)) + 1) f T₀' :=
    hsubEq ▸ hperm.2
  obtain ⟨uT, hT₀Sort⟩ := hTSort
  obtain ⟨hPB, P', hPRep, hTP⟩ :=
    ihWhnf.2 L hLw dep Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hT₀Sort⟩
  have hTP' := hTP (.sort uT) hT₀Sort
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P with
    | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
    | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
  obtain ⟨p', hp'Rep, hp'Ty, hCont⟩ := hpermAux D₀ B₀ uT hTP'
  obtain ⟨hfvB, fv', hfv'Rep, hp'fv'⟩ :=
    (ihProj.2 L hLproj dep Γ ρ hΓ hρ hloc hsB).2 p' hp'Rep ⟨D₀, hp'Ty⟩
  have hp'fv'Eq := hp'fv' D₀ hp'Ty
  have ⟨⟨_, _⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hT'B, T₁', hT₁Rep, hBT₁⟩ :=
    (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB hfvB hPRep hTP'.right).1
      fv' hp'fv'Eq.right (Or.inl hfv'Rep)
  have hB_fv_sort : L.E[Γ] ⊢ B₀.subst (Subst.id.extend fv') : .sort uB := by
    simpa [Expr.inst] using hB₀Sort.substitution (SubstWF.inst hΓ hp'fv'Eq.right)
  have hB_p_fv : L.E[Γ] ⊢ B₀.subst (Subst.id.extend p') ≡ B₀.subst (Subst.id.extend fv') : .sort uB := by
    have hsubEq' : L.E[Γ] ⊢ Subst.id.extend p' ≡ Subst.id.extend fv' ⊣ Γ.snoc D₀ :=
      SubstEq.extend (by simpa [Expr.subst_id] using hp'fv'Eq) (SubstWF.id hΓ)
    exact (CtxWF.teleWF (hΓ.snoc ⟨_, hp'Ty.regular.choose_spec⟩)).substitution_congr hsubEq' hB₀Sort
  have hB_T₁ : L.E[Γ] ⊢ B₀.subst (Subst.id.extend p') ≡ T₁' : .sort uB :=
    hB_p_fv.trans (hBT₁ uB hB_fv_sort)
  have hCont' : ProjFieldsPermAux W L Γ ρ s n Post (i - (f + 1)) (f + 1) T₁' :=
    projFieldsPermAux_congr hΓ hPostCongr hB_T₁ hCont
  exact ihRest.2 L hLrest dep Γ ρ T₁' Post hΓ hρ hloc hsB hT'B hsTyped hPostCongr
    hT₁Rep ⟨uB, hB_T₁.right⟩ ⟨by omega, hCont'⟩

theorem sound_projFieldsAvoids {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {f i : Nat} {T P T' R : CVal}
    (hlt : f < i)
    (ihWhnf : SoundnessMotiveP BInv W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (hAv : PiAvoids W P)
    (ihInst : SoundnessMotiveP BInv W g Δ (.inst P .unused T'))
    (ihRest : SoundnessMotiveP BInv W g Δ (.projFields s n (f + 1) i T' R)) :
    SoundnessMotiveP BInv W g Δ (.projFields s n f i T R) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.projFields s n f i T R) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P .unused T') x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · cases hx
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.projFields s n (f + 1) i T' R) x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
  refine ⟨fun c hc => cFootprint_bind hfoot_rest (ihRest.1 c hc), ?_⟩
  intro L hL dep _ Γ ρ T₀' Post hΓ hρ hloc hsB hTB hsTyped hPostCongr hTRep hTSort hperm
  have hLw := hL.of_sub hfoot_w
  have hLinst := hL.mono hfoot_inst
  have hLrest := hL.mono hfoot_rest
  have hsubEq : i - f = (i - (f + 1)) + 1 := by omega
  have hpermAux : ProjFieldsPermAux W L Γ ρ s n Post ((i - (f + 1)) + 1) f T₀' :=
    hsubEq ▸ hperm.2
  obtain ⟨uT, hT₀Sort⟩ := hTSort
  obtain ⟨hPB, P', hPRep, hTP⟩ :=
    ihWhnf.2 L hLw dep Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hT₀Sort⟩
  have hTP' := hTP (.sort uT) hT₀Sort
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P with
    | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
    | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
  obtain ⟨p', _, hp'Ty, hCont⟩ := hpermAux D₀ B₀ uT hTP'
  have ⟨⟨_, _⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hT'B, T₁', hT₁Rep, hBT₁⟩ :=
    (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB .unused hPRep hTP'.right).1
      p' hp'Ty (Or.inr ⟨rfl, hAv⟩)
  have hB_p_sort : L.E[Γ] ⊢ B₀.subst (Subst.id.extend p') : .sort uB := by
    simpa [Expr.inst] using hB₀Sort.substitution (SubstWF.inst hΓ hp'Ty)
  have hBT₁' := hBT₁ uB hB_p_sort
  have hCont' : ProjFieldsPermAux W L Γ ρ s n Post (i - (f + 1)) (f + 1) T₁' :=
    projFieldsPermAux_congr hΓ hPostCongr hBT₁' hCont
  exact ihRest.2 L hLrest dep Γ ρ T₁' Post hΓ hρ hloc hsB hT'B hsTyped hPostCongr
    hT₁Rep ⟨uB, hBT₁'.right⟩ ⟨by omega, hCont'⟩

/-! ### 4. Telescope Tail Pi (`tailPi`) and Exact `constType` + `instMany` Extraction -/

/-- Suffix Π-type of `Θ : Ctx ζ ℓ a b` starting at position `p` (`a ≤ p ≤ b`), avoiding
`Tele.split`/`castEnd` boilerplate. -/
private def tailPi {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b) (ret : Expr ζ ℓ b) :
    (p : Nat) → a ≤ p → p ≤ b → Expr ζ ℓ p :=
  fun p hap hpb =>
    if h : p < b then
      .forallE (Θ.entry hap h) (tailPi Θ ret (p + 1) (by omega) (by omega))
    else
      (show b = p by omega) ▸ ret
termination_by p => b - p

private theorem tailPi_end {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) : tailPi Θ ret b Θ.le (Nat.le_refl b) = ret := by
  unfold tailPi; simp

private theorem tailPi_step {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) {p : Nat} (hap : a ≤ p) (hpb : p < b) :
    tailPi Θ ret p hap (by omega) =
      .forallE (Θ.entry hap hpb) (tailPi Θ ret (p + 1) (by omega) (by omega)) := by
  conv_lhs => unfold tailPi
  simp [hpb]

private theorem tailPi_snoc_eq {ζ : Sigs} {ℓ a n : Nat} (Θ₀ : Metalean.Ctx ζ ℓ a n)
    (t : Expr ζ ℓ n) (ret : Expr ζ ℓ (n + 1)) {p : Nat} (hap : a ≤ p) (hpn : p ≤ n) :
    tailPi (Θ₀.snoc t) ret p hap (by omega) = tailPi Θ₀ (.forallE t ret) p hap hpn := by
  by_cases hlt : p < n
  · rw [tailPi_step (Θ₀.snoc t) ret hap (by omega),
        tailPi_step Θ₀ (.forallE t ret) hap hlt]
    rw [Ctx.entry_snoc_of_lt Θ₀ t hap (by omega) hlt]
    rw [tailPi_snoc_eq Θ₀ t ret (by omega) (by omega)]
  · rcases (show p = n by omega) with rfl
    rw [tailPi_step (Θ₀.snoc t) ret hap (Nat.lt_succ_self p), tailPi_end, tailPi_end,
      Ctx.entry_snoc_self]
termination_by n - p

private theorem tailPi_eq_pi {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) : tailPi Θ ret a (Nat.le_refl a) Θ.le = Θ.pi ret := by
  induction Θ with
  | nil => exact tailPi_end .nil ret
  | snoc Θ₀ t ih =>
    rw [tailPi_snoc_eq Θ₀ t ret (Nat.le_refl a) Θ₀.le, ih]
    rfl

private theorem tailPi_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    (Θ : Metalean.Ctx ζ ℓ₁ a b) (ret : Expr ζ ℓ₁ b) {p : Nat} (hap : a ≤ p) (hpb : p ≤ b) :
    (tailPi Θ ret p hap hpb){ls} = tailPi (Θ{ls}) (ret{ls}) p hap hpb := by
  by_cases hlt : p < b
  · rw [tailPi_step Θ ret hap hlt, tailPi_step (Θ{ls}) (ret{ls}) hap hlt]
    change Expr.forallE ((Θ.entry hap hlt){ls}) ((tailPi Θ ret (p + 1) (by omega) (by omega)){ls}) = _
    rw [tailPi_instL ls Θ ret (by omega) (by omega), Ctx.entry_instL]
  · have heq : p = b := by omega
    subst heq
    rw [tailPi_end, tailPi_end]
termination_by b - p

private theorem tailPi_mentions_false {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) {p : Nat} (hap : a ≤ p) (hpb : p ≤ b) (v : Var p)
    (hΘ : ∀ k (hpk : p ≤ k) (hkb : k < b),
      (Θ.entry (p := k) (by omega) hkb).mentions ⟨v.val, by have := v.isLt; omega⟩ = false)
    (hret : ret.mentions ⟨v.val, by have := v.isLt; omega⟩ = false) :
    (tailPi Θ ret p hap hpb).mentions v = false := by
  by_cases hlt : p < b
  · rw [tailPi_step Θ ret hap hlt]
    simp only [Expr.mentions, Bool.or_eq_false_iff]
    refine ⟨?_, tailPi_mentions_false Θ ret (by omega) (by omega) v.castSucc
      (fun k hpk hkb => hΘ k (by omega) hkb) hret⟩
    simpa using hΘ p (Nat.le_refl p) hlt
  · have heq : p = b := by omega
    subst heq
    rw [tailPi_end]; exact hret
termination_by b - p

private theorem subst_extend_wk_of_not_mentions {ζ : Sigs} {ℓ p n : Nat}
    (e : Expr ζ ℓ (p + 1)) (hm : e.mentions (Fin.last p) = false)
    (sub : Subst ζ ℓ p n) (dummy : Expr ζ ℓ n) :
    e.subst sub.lift = (e.subst (sub.extend dummy)).wk := by
  rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
  apply Expr.subst_eq_of_agrees_on_mentions
  intro w hw
  cases w using Fin.lastCases with
  | last => rw [hm] at hw; cases hw
  | cast u => simp [Subst.lift_castSucc, Subst.rename, Subst.extend_castSucc, Expr.wk, Expr.wkFrom]

private theorem tailPi_append_right {ζ : Sigs} {ℓ a p b : Nat}
    (Θ₁ : Metalean.Ctx ζ ℓ a p) (Θ₂ : Metalean.Ctx ζ ℓ p b) (ret : Expr ζ ℓ b)
    {q : Nat} (hpq : p ≤ q) (hqb : q ≤ b) :
    tailPi (Θ₁ ++ Θ₂) ret q (Nat.le_trans Θ₁.le hpq) hqb = tailPi Θ₂ ret q hpq hqb := by
  by_cases hlt : q < b
  · rw [tailPi_step (Θ₁ ++ Θ₂) ret (Nat.le_trans Θ₁.le hpq) hlt, tailPi_step Θ₂ ret hpq hlt,
      Ctx.entry_append_right Θ₁ Θ₂ (Nat.le_trans Θ₁.le hpq) hpq hlt,
      tailPi_append_right Θ₁ Θ₂ ret (by omega) (by omega)]
  · rcases (show q = b by omega) with rfl
    rw [tailPi_end, tailPi_end]
termination_by b - q

private theorem tele_castEnd_append_aux {F : Nat → Type _} {a b c c' : Nat}
    (h : c = c') (t1 : Tele F a b) (t2 : Tele F b c) :
    (t1 ++ t2).castEnd h = t1 ++ t2.castEnd h := by
  subst h; rfl

private theorem generic_ctx_wf_pt {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hE : EnvWF E) (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls}] ⊢ ok := by
  have hparams := (hE.inductiveWF η).params.instLevel (Q := fun _ => True) ls fun _ => trivial
  simpa using hparams.appendCtxWF (Γ := .nil) .nil

private theorem generic_ps_typed_pt {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hE : EnvWF E) (ls : Fin ι.nlevels → Level ℓ) :
    ∀ p : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p :
        (E.get η).block.paramType ls Subst.id p := by
  intro p
  have hΓ₀ := generic_ctx_wf_pt (η := η) hE ls
  have hvar := hΓ₀.var p
  rw [← Metalean.Ctx.get_instL] at hvar
  rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
  exact hvar

private theorem canonicalProjections_wf
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {s' : Expr L.ζ L.ps.length m}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok)
    (hEx : Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c)
    (hGP_ord : ∀ (f : Fin (ι.ctors sSort c).nfields),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f))
    (hGP_rec : ∀ (r : Fin (ι.ctors sSort c).nrecFields),
      ∃ v_r : Level L.ps.length,
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_r (.inr r)) :
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  let srcF := (dec.srcFields (.inl sSort) c){lsFun}
  ∀ (hGP_all : ∀ (j : Fin arity),
      ∃ v_j : Level L.ps.length,
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_j
          (splitFields (perm.toMeta j))),
  let projs_all : Fin arity → Expr L.ζ L.ps.length m := fun j =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
      (hGP_all j).choose ps_raw (splitFields (perm.toMeta j)) s'
  L.E[Γ] ⊢ Fin.append ps_raw projs_all ⊣ ((L.E.get η).block.params{lsFun} ++ srcF) := by
    intro arity perm srcF hGP_all projs_all
    have hArity : arity = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
    let p_ord : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length m := fun f =>
      Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} ps_raw (.inl f) s'
    let p_rec : Fin (ι.ctors sSort c).nrecFields → Expr L.ζ L.ps.length m := fun r =>
      Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (hGP_rec r).choose ps_raw (.inr r) s'
    have hord_wf : L.E[Γ] ⊢ Fin.append ps_raw p_ord ⊣
        ((L.E.get η).block.params ++ ((L.E.get η).block.ctors sSort c).ordinaryTele){lsFun} := by
      refine Ctor.forall_ordinarySubst (le_refl _) hps_raw fun prior => ?_
      have ht := (hGP_ord prior).hasType L.hE hps_raw hs_ind
      have htyEq : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun ps_raw (.inl prior)).inst s' =
          ((((L.E.get η).block.ctors sSort c).ordinary prior).type{lsFun}).subst
            (Fin.append ps_raw fun prev : Fin prior.val => p_ord (prev.castLE prior.isLt.le)) := by
        unfold Metalean.Checker.Value.canonicalProjMotive Metalean.Checker.Value.canonicalOrdProjMotive
        rw [Expr.inst, Expr.subst_subst]
        apply Expr.subst_eq_of_agrees_on_mentions
        intro w hw
        rw [Expr.mentions_instL] at hw
        cases w using Fin.addCases with
        | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_extend, Expr.subst_id]
        | right j =>
          have hment : (((L.E.get η).block.ctors sSort c).ordinary prior).type.mentions
              ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
          simp only [Subst.comp, Fin.append_right, hment, ↓reduceIte]
          change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
            (((L.E.get η).block.ctors sSort c).ordinary (j.castLE prior.isLt.le)).level{lsFun}
            (fun p => (ps_raw p).wk) (.inl (j.castLE prior.isLt.le)) (.var (Fin.last m))).subst (Subst.id.extend s') = _
          rw [Metalean.Checker.Value.canonicalProjTerm_subst]
          simp only [Expr.subst_var, Subst.extend_last]
          congr 1; funext p; exact Expr.inst_wk (ps_raw p) s'
      rwa [htyEq] at ht
    have hrec_ty : ∀ (r : Fin (ι.ctors sSort c).nrecFields),
        L.E[Γ] ⊢ p_rec r :
          (((L.E.get η).block.ctors sSort c).recursive r).instantiatedType (L.E.get η).block η lsFun ps_raw
            (Fin.append ps_raw p_ord) := by
      intro r
      have ht := (hGP_rec r).choose_spec.hasType L.hE hps_raw hs_ind
      rw [← Metalean.Checker.Value.recFieldBaseType_instL_subst L.E η sSort c r lsFun ps_raw p_ord]
      have htyEq : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun ps_raw (.inr r)).inst s' =
          ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r){lsFun}).subst (Fin.append ps_raw p_ord) := by
        unfold Metalean.Checker.Value.canonicalProjMotive Metalean.Checker.Value.canonicalRecProjMotive
        rw [Expr.inst, Expr.subst_subst]
        apply Expr.subst_eq_of_agrees_on_mentions
        intro w hw
        rw [Expr.mentions_instL] at hw
        cases w using Fin.addCases with
        | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_extend, Expr.subst_id]
        | right j =>
          have hment : (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r).mentions
              ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
          simp only [Subst.comp, Fin.append_right, hment, ↓reduceIte]
          change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
            (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun}
            (fun p => (ps_raw p).wk) (.inl j) (.var (Fin.last m))).subst (Subst.id.extend s') = _
          rw [Metalean.Checker.Value.canonicalProjTerm_subst]
          simp only [Expr.subst_var, Subst.extend_last]
          congr 1; funext p; exact Expr.inst_wk (ps_raw p) s'
      rwa [htyEq] at ht
    let σ_canon : Subst L.ζ L.ps.length (ι.nparams + arity) m := fun v =>
      if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩
      else if hf : v.val - ι.nparams < (ι.ctors sSort c).nfields then p_ord ⟨v.val - ι.nparams, hf⟩
      else p_rec ⟨v.val - ι.nparams - (ι.ctors sSort c).nfields, by have := v.isLt; omega⟩
    have hfieldTeleWF := (L.hE.inductiveWF η).fieldTele sSort c hΓpOk (generic_ps_typed_pt L.hE lsFun)
    have hcanon_wf : L.E[Γ] ⊢ σ_canon ⊣
        ((L.E.get η).block.params{lsFun} ++
          ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))) := by
      have hraw : L.E[Γ] ⊢ (fun v : Fin (ι.nparams + (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) =>
            σ_canon ⟨v.val, by have := v.isLt; omega⟩) ⊣
          ((L.E.get η).block.params{lsFun} ++
            (((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var)) := by
        rw [Ctor.fieldTele, ← Tele.append_assoc]
        have hordTeleEq : ((L.E.get η).block.ctors sSort c).ordinaryFieldTele η lsFun .var =
            ((L.E.get η).block.ctors sSort c).ordinaryTele{lsFun} := by
          unfold Ctor.ordinaryFieldTele Ctor.ordinaryFieldTeleAux Ctor.ordinaryTele
          have hsubId : ∀ {a b : Nat} (Δ : Metalean.Ctx L.ζ L.ps.length a (a + b)),
              Metalean.Ctx.substN (Subst.id : Subst L.ζ L.ps.length a a) b Δ = Δ := by
            intro a b Δ
            induction Δ using Tele.addInduction with
            | nil => rfl
            | snoc k Δ' t ih =>
              simp only [Metalean.Ctx.substN, ih]
              congr 1
              have hlift : ∀ j : Nat, Subst.liftN (Subst.id : Subst L.ζ L.ps.length a a) j = Subst.id := by
                intro j
                induction j with
                | zero => rfl
                | succ j' ihj =>
                  funext w; cases w using Fin.lastCases with
                  | last => simp [Subst.liftN, Subst.lift_last, Subst.id]
                  | cast u =>
                    change (Subst.liftN (Subst.id : Subst L.ζ L.ps.length a a) j').lift u.castSucc = Subst.id u.castSucc
                    rw [ihj, Subst.lift_castSucc]
                    simp [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom]
              rw [hlift k, Expr.subst_id]
          exact hsubId _
        have hrec_tele := (TeleWF.of_append (by simpa [Ctor.fieldTele] using hfieldTeleWF)).2
        have hord_wf' : L.E[Γ] ⊢ Fin.append ps_raw p_ord ⊣
            ((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryFieldTele η lsFun .var) := by
          rw [hordTeleEq, ← Metalean.Ctx.instL_append]; exact hord_wf
        have h1 : L.E[Γ] ⊢ Fin.append (Fin.append ps_raw p_ord) p_rec ⊣
            (((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryFieldTele η lsFun .var) ++
              ((L.E.get η).block.ctors sSort c).recursiveFieldTele (L.E.get η).block η lsFun
                (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
                (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0)) := by
          refine SubstEq.extendFamily hrec_tele hord_wf' fun r => ?_
          rw [Ctor.recursiveFieldTeleAux, Metalean.Ctx.entry_ofTypes,
            Expr.wkN_subst_append, RecField.instantiatedType_subst]
          have hpsW : (fun p : Fin ι.nparams => ((Subst.id p).wkN (ι.ctors sSort c).nfields).subst (Fin.append ps_raw p_ord)) = ps_raw := by
            funext p
            rw [Expr.wkN_eq_rename, Expr.rename_subst]
            simp [Subst.id, Subst.precomp, Ren.wkN, Expr.subst_var, Fin.append_left]
          have hbdW : Subst.comp
              (Fin.append (fun p : Fin ι.nparams => (Subst.id p).wkN (ι.ctors sSort c).nfields)
                (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0))
              (Fin.append ps_raw p_ord) = Fin.append ps_raw p_ord := by
            funext v
            cases v using Fin.addCases with
            | left p =>
              simp only [Subst.comp, Fin.append_left]
              rw [Expr.wkN_eq_rename, Expr.rename_subst]
              simp [Subst.id, Subst.precomp, Ren.wkN, Expr.subst_var, Fin.append_left]
            | right j =>
              simp [Subst.comp, Fin.append_right, Expr.boundVars, Expr.subst_var]
          rw [hpsW, hbdW]
          exact hrec_ty r
        have hσEq : Fin.append (Fin.append ps_raw p_ord) p_rec =
            (fun v : Fin (ι.nparams + (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) =>
              σ_canon ⟨v.val, by have := v.isLt; omega⟩) := by
          funext v
          cases v using Fin.addCases with
          | left v0 =>
            cases v0 using Fin.addCases with
            | left p => simp [Fin.append_left, σ_canon, p.isLt]
            | right j =>
              simp [Fin.append_left, Fin.append_right, σ_canon,
                Nat.not_lt.mpr (Nat.le_add_right ι.nparams j.val), j.isLt]
          | right r =>
            simp [Fin.append_right, σ_canon,
              show ¬ (ι.nparams + (ι.ctors sSort c).nfields + r.val < ι.nparams) by omega,
              show ¬ ((ι.nparams + (ι.ctors sSort c).nfields + r.val) - ι.nparams < (ι.ctors sSort c).nfields) by omega,
              show (ι.nparams + (ι.ctors sSort c).nfields + r.val) - ι.nparams - (ι.ctors sSort c).nfields = r.val by omega]
        rwa [hσEq] at h1
      have hcastWf : ∀ {a b : Nat} (heq : a = b) (Δ : Metalean.Ctx L.ζ L.ps.length 0 a)
          (σ : Subst L.ζ L.ps.length b m),
          (L.E[Γ] ⊢ (fun v : Fin a => σ ⟨v.val, heq ▸ v.isLt⟩) ⊣ Δ) →
          L.E[Γ] ⊢ σ ⊣ Δ.castEnd heq := by
        rintro _ _ rfl _ _ h; exact h
      have hteleCast : ((L.E.get η).block.params{lsFun} ++
          ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))) =
          (((L.E.get η).block.params{lsFun} ++
            (((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var))).castEnd (Nat.add_assoc ..) :=
        (tele_castEnd_append_aux (Nat.add_assoc ..) _ _).symm
      rw [hteleCast]
      exact hcastWf (Nat.add_assoc ..) _ σ_canon hraw
    have hinvWf := Layered.Nbe.exchange_invSubst hEx lsFun
    have hcomp := hinvWf.comp hcanon_wf
    have hcompEq : Subst.comp perm.invSubst σ_canon = Fin.append ps_raw projs_all := by
      funext v
      cases v using Fin.addCases with
      | left p =>
        simp only [Subst.comp, Metalean.Checker.Value.Perm.invSubst, Metalean.Checker.Value.Perm.invRen,
          Fin.val_castAdd, p.isLt, ↓reduceDIte, Expr.subst_var]
        dsimp only [σ_canon]
        simp only [p.isLt, ↓reduceDIte]
        exact (Fin.append_left ps_raw projs_all p).symm
      | right j =>
        simp only [Subst.comp, Metalean.Checker.Value.Perm.invSubst, Metalean.Checker.Value.Perm.invRen,
          Fin.natAdd, Nat.not_lt.mpr (Nat.le_add_right ι.nparams j.val), ↓reduceDIte,
          Nat.add_sub_cancel_left, Expr.subst_var]
        have hRhs : Fin.append ps_raw projs_all (Fin.natAdd ι.nparams j) = projs_all j := Fin.append_right _ _ _
        change σ_canon ⟨ι.nparams + (perm.toMeta j).val, _⟩ = Fin.append ps_raw projs_all (Fin.natAdd ι.nparams j)
        rw [hRhs]
        dsimp only [σ_canon, projs_all]
        by_cases hlt : (perm.toMeta j).val < (ι.ctors sSort c).nfields
        · simp only [Nat.not_lt.mpr (Nat.le_add_right ι.nparams _), ↓reduceDIte,
            Nat.add_sub_cancel_left, hlt]
          have hsf : splitFields (perm.toMeta j) = .inl ⟨(perm.toMeta j).val, hlt⟩ := by
            simp only [splitFields, hlt, ↓reduceDIte]
          have hvEq : (hGP_all j).choose = (((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta j).val, hlt⟩).level{lsFun} := by
            have h1' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
                sSort c hi lsFun (hGP_all j).choose (.inl ⟨(perm.toMeta j).val, hlt⟩) :=
              hsf ▸ (hGP_all j).choose_spec
            exact Metalean.Checker.Value.GenericProjOK.level_unique L.hE h1' (hGP_ord ⟨(perm.toMeta j).val, hlt⟩)
          rw [hvEq, hsf]
        · simp only [Nat.not_lt.mpr (Nat.le_add_right ι.nparams _), ↓reduceDIte,
            Nat.add_sub_cancel_left, hlt]
          set r : Fin (ι.ctors sSort c).nrecFields := ⟨(perm.toMeta j).val - (ι.ctors sSort c).nfields, by
            have := (perm.toMeta j).isLt; omega⟩
          have hsf : splitFields (perm.toMeta j) = .inr r := by
            simp only [splitFields, hlt, ↓reduceDIte, r]
          have hvEq : (hGP_all j).choose = (hGP_rec r).choose := by
            have h1' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
                sSort c hi lsFun (hGP_all j).choose (.inr r) :=
              hsf ▸ (hGP_all j).choose_spec
            exact Metalean.Checker.Value.GenericProjOK.level_unique L.hE h1' (hGP_rec r).choose_spec
          rw [hvEq, hsf]
    rwa [hcompEq] at hcomp

private theorem recursiveField_generic {L : LogicalWorld}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hRecLe : ∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c').nrecFields),
        ∃ u : Level ι.nlevels,
          (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c').ordinaryTele] ⊢
            Metalean.Checker.Value.recFieldBaseType L.E η s' c' r : .sort u) ∧
          u ≤ (L.E.get η).block.level)
    (hRecAllowed : ∀ {u : Level ι.nlevels}, u ≤ (L.E.get η).block.level →
      (L.E.get η).block.RecAllowed lsFun (u{lsFun}))
    (hGP_ord : ∀ (f : Fin (ι.ctors sSort c).nfields),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f)) :
    ∀ (r : Fin (ι.ctors sSort c).nrecFields),
    ∃ v_r : Level L.ps.length,
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_r (.inr r) := by
  have hU := L.punitBlock
  intro r
  obtain ⟨u_r, hu_r_ty, hu_r_le⟩ := hRecLe sSort c r
  have hps₀ := generic_ps_typed_pt (η := η) L.hE lsFun
  have hps₁ : ∀ p, L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
      ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk :
      (L.E.get η).block.paramType lsFun (fun q => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) q).wk) p := by
    intro p
    have h1 := (hps₀ p).wk (.ind η sSort lsFun Subst.id hi.elim)
    simpa only [Expr.wk, Inductive.paramType_wkFrom] using h1
  let fds : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length (ι.nparams + 1) := fun j =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
      (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun}
      (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk) (.inl j) (.var (Fin.last ι.nparams))
  have hσ : L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
      Fin.append (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk) fds ⊣
      ((L.E.get η).block.params ++ ((L.E.get η).block.ctors sSort c).ordinaryTele){lsFun} := by
    refine Ctor.forall_ordinarySubst (le_refl _) hps₁ fun prior => ?_
    have hgt := (hGP_ord prior).generic_hasType L.hE
    have htyEq : Metalean.Checker.Value.canonicalOrdProjMotive L.E η (Head.here.map L.pre.sigs)
          sSort c hi lsFun Subst.id prior =
        ((((L.E.get η).block.ctors sSort c).ordinary prior).type{lsFun}).subst
          (Fin.append (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk)
            fun prev : Fin prior.val => fds (prev.castLE prior.isLt.le)) := by
      unfold Metalean.Checker.Value.canonicalOrdProjMotive
      apply Expr.subst_eq_of_agrees_on_mentions
      intro w hw
      rw [Expr.mentions_instL] at hw
      cases w using Fin.addCases with
      | left p => simp [Fin.append_left]
      | right j =>
        simp only [Fin.append_right]
        have hment : (((L.E.get η).block.ctors sSort c).ordinary prior).type.mentions
            ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
        simp only [hment, ↓reduceIte]; rfl
    change L.E[_] ⊢ _ : Metalean.Checker.Value.canonicalOrdProjMotive _ _ _ _ _ _ _ _ prior at hgt
    rwa [htyEq] at hgt
  have hmRaw := (hu_r_ty.instLevel lsFun).substitution hσ
  have hmotive_r : L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
      Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        Subst.id (.inr r) : .sort (u_r{lsFun}) := by
    have htyEq : ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r){lsFun}).subst
          (Fin.append (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk) fds) =
        Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          Subst.id (.inr r) := by
      simp only [Metalean.Checker.Value.canonicalProjMotive, Metalean.Checker.Value.canonicalRecProjMotive]
      apply Expr.subst_eq_of_agrees_on_mentions
      intro w hw
      rw [Expr.mentions_instL] at hw
      cases w using Fin.addCases with
      | left p => simp [Fin.append_left]
      | right j =>
        simp only [Fin.append_right]
        have hment : (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r).mentions
            ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
        simp only [hment, ↓reduceIte]; rfl
    rwa [htyEq] at hmRaw
  exact ⟨u_r{lsFun}, Metalean.Checker.Value.GenericProjOK.mk_of_earlier L.hE hU hc_uniq
    (hRecAllowed hu_r_le) hmotive_r fun j _ => hGP_ord j⟩

/-- Unified predicative projection-typing core (`has_projections = true` → `is_impredicative = false`). -/
private theorem sound_projType_predicative {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {i : Nat} {τ : CVal}
    {T1 T2 P : CVal}
    {L : LogicalWorld} {dep m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {s' T1' : Expr L.ζ L.ps.length m}
    {occI : Occurrence}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    (hLpf : WorldAgreesP BInv W g (Form.inputNames W Δ (.projFields s n 0 i T1 T2)) L)
    (hLw2 : WorldAgreesP BInv W g (Form.inputNames W Δ (.whnf T2 P)) L)
    (hLdom : WorldAgreesP BInv W g (Form.inputNames W Δ (.dom P τ)) L)
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep)
    (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hsB : s.Below dep) (hT1B : T1.Below dep)
    (hsRep : RepC W L Γ ρ s s')
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok)
    (hresI : L.B.resolve n = some occI)
    (hcoI : L.B.coord occI = some (.ind η sSort))
    (hdec : L.B.indDecor η = some dec)
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hEx : Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c)
    (hOrdLe : ∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c').nfields),
      (((L.E.get η).block.ctors s' c').ordinary f).level ≤ (L.E.get η).block.level)
    (hRecLe : ∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c').nrecFields),
      ∃ u : Level ι.nlevels,
        (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c').ordinaryTele] ⊢
          Metalean.Checker.Value.recFieldBaseType L.E η s' c' r : .sort u) ∧
        u ≤ (L.E.get η).block.level)
    (hT1Rep : RepC W L Γ ρ T1 T1')
    (hT1_eq : L.E[Γ] ⊢ T1' ≡
      (((dec.srcFields (.inl sSort) c){lsFun}).pi
        (Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun (dec.ctorPerm (.inl sSort) c)
          ((dec.srcFields (.inl sSort) c){lsFun})).ret).subst ps_raw typ)
    (ihPF : SoundnessMotiveP BInv W g Δ (.projFields s n 0 i T1 T2))
    (ihWhnf2 : SoundnessMotiveP BInv W g Δ (.whnf T2 P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotiveP BInv W g Δ (.dom P τ)) :
    τ.Below dep ∧
    ∃ (p' τ' : Expr L.ζ L.ps.length m),
      CHeadRep W L Γ ρ (.proj n i s) p' ∧
      RepC W L Γ ρ τ τ' ∧
      L.E[Γ] ⊢ p' : τ' := by
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  let srcF := (dec.srcFields (.inl sSort) c){lsFun}
  let HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm srcF
  have hU : (L.E.get (Head.here.map L.pre.sigs)).block = Metalean.Checker.Value.PUnit.block := L.punitBlock
  have hRecAllowed : ∀ {u : Level ι.nlevels}, u ≤ (L.E.get η).block.level →
      (L.E.get η).block.RecAllowed lsFun (u{lsFun}) := by
    intro u hle
    right; intro ν
    have h := hle (Level.eval ν ∘ lsFun)
    rw [Level.eval_imax, Level.eval_inst, Level.eval_inst]
    by_cases h0 : (L.E.get η).block.level.eval (Level.eval ν ∘ lsFun) = 0
    · rw [h0] at h ⊢; simp [Nat.imax]; omega
    · simp only [Nat.imax, h0, ↓reduceIte]; exact Nat.le_max_left _ _
  have hGP_ord : ∀ (f : Fin (ι.ctors sSort c).nfields),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f) := fun f =>
    Metalean.Checker.Value.GenericProjOK.of_allRecAllowed L.hE hU hc_uniq f
      (fun j _ => hRecAllowed (hOrdLe sSort c j))
  have hGP_rec := recursiveField_generic (hi := hi) hc_uniq hRecLe hRecAllowed hGP_ord
  have hGP_all : ∀ (j : Fin arity),
      ∃ v_j : Level L.ps.length,
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_j
          (splitFields (perm.toMeta j)) := fun j => by
    cases hsf : splitFields (perm.toMeta j) with
    | inl f => exact ⟨_, hGP_ord f⟩
    | inr r => exact hGP_rec r
  let projs_all : Fin arity → Expr L.ζ L.ps.length m := fun j =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
      (hGP_all j).choose ps_raw (splitFields (perm.toMeta j)) s'
  have hprojs_rep : ∀ (j : Fin arity), CHeadRep W L Γ ρ (.proj n j.val s) (projs_all j) := fun j =>
    CHeadRep.proj hresI hcoI hdec hc_uniq j.isLt rfl hsRep hs_ind (fun _ => trivial)
      (hGP_all j).choose_spec (fun q _ hqt _ => hGP_all ⟨q, hqt⟩)
  have hxs_wf := canonicalProjections_wf hs_ind hps_raw hΓpOk hEx hGP_ord hGP_rec hGP_all
  let ΘL : Metalean.Ctx L.ζ L.ps.length 0 (ι.nparams + arity) := (L.E.get η).block.params{lsFun} ++ srcF
  let subAt : (f : Nat) → f ≤ arity → Subst L.ζ L.ps.length (ι.nparams + f) m := fun f hf v =>
    if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩
    else projs_all ⟨v.val - ι.nparams, by have := v.isLt; omega⟩
  have hproj_ty_entry : ∀ (f : Nat) (hf : f < arity),
      L.E[Γ] ⊢ projs_all ⟨f, hf⟩ :
        (ΘL.entry (p := ι.nparams + f) (by omega) (by omega)).subst (subAt f (Nat.le_of_lt hf)) := by
    intro f hf
    have hv := hxs_wf ⟨ι.nparams + f, by omega⟩
    have hval : (Fin.append ps_raw projs_all) ⟨ι.nparams + f, by omega⟩ = projs_all ⟨f, hf⟩ := by
      have h1 : (⟨ι.nparams + f, by omega⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams ⟨f, hf⟩ := rfl
      rw [h1, Fin.append_right]
    rw [hval] at hv
    rw [Metalean.Ctx.get_eq_entry_rename ΘL ⟨ι.nparams + f, by omega⟩ (ι.nparams + f) (by omega) rfl,
      Expr.rename_subst] at hv
    have hsubEq : Subst.precomp (Fin.append ps_raw projs_all) (fun slot : Var (ι.nparams + f) => slot.castLE (by omega)) =
        subAt f (Nat.le_of_lt hf) := by
      funext w
      simp only [Subst.precomp, subAt]
      by_cases hwp : w.val < ι.nparams
      · simp only [hwp, ↓reduceDIte]
        have h1 : (w.castLE (by omega) : Fin (ι.nparams + arity)) =
            Fin.castAdd arity ⟨w.val, hwp⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]
      · simp only [hwp, ↓reduceDIte]
        have h1 : (w.castLE (by omega) : Fin (ι.nparams + arity)) =
            Fin.natAdd ι.nparams ⟨w.val - ι.nparams, by have := w.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [h1, Fin.append_right]
    rwa [hsubEq] at hv
  let PostNP : Expr L.ζ L.ps.length m → Prop :=
    if hiLt : i < arity then
      fun A => (∃ uA, L.E[Γ] ⊢ A : .sort uA) ∧
        ∀ D B u, (L.E[Γ] ⊢ A ≡ .forallE D B : .sort u) → L.E[Γ] ⊢ projs_all ⟨i, hiLt⟩ : D
    else
      fun A => (∃ uA, L.E[Γ] ⊢ A : .sort uA) ∧
        ∀ D B u, ¬ (L.E[Γ] ⊢ A ≡ .forallE D B : .sort u)
  have hPostNPCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → PostNP A → PostNP B := by
    intro A B u hAB hPA
    dsimp only [PostNP] at hPA ⊢
    by_cases hiLt : i < arity
    · simp only [hiLt, ↓reduceDIte] at hPA ⊢
      refine ⟨⟨u, hAB.right⟩, fun D B' u' hBpi => ?_⟩
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact hPA.2 D B' u' ((huEq ▸ hAB).trans hBpi)
    · simp only [hiLt, ↓reduceDIte] at hPA ⊢
      refine ⟨⟨u, hAB.right⟩, fun D B' u' hBpi => ?_⟩
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact hPA.2 D B' u' ((huEq ▸ hAB).trans hBpi)
  have hBuildNP : ∀ (rem : Nat) (f : Nat) (_ : i - f = rem) (hfi : f ≤ i) (hfa : f ≤ arity)
      (T_f : Expr L.ζ L.ps.length m),
      (L.E[Γ] ⊢ T_f ≡ (tailPi ΘL HC.ret (ι.nparams + f) (by omega) (by omega)).subst (subAt f hfa) typ) →
      ProjFieldsPermAux W L Γ ρ s n PostNP rem f T_f := by
    intro rem
    induction rem with
    | zero =>
      intro f hrem hfi hfa T_f hEq
      rcases (show f = i by omega) with rfl
      dsimp only [PostNP]
      split
      · rename_i hiLt
        refine ⟨hEq.left, fun D B u hPi => ?_⟩
        rw [tailPi_step ΘL HC.ret (by omega) (by omega)] at hEq
        simp only [Expr.subst_forallE] at hEq
        have hte := (TypeEq.forallE_inj L.hE hΓ (hEq.symm.trans (.ofDefEq hPi))).1
        exact hte.conv (hproj_ty_entry f hiLt)
      · rename_i hiGe
        rcases (show f = arity by omega) with rfl
        rw [tailPi_end ΘL HC.ret] at hEq
        have hretEq : HC.ret.subst (subAt arity hfa) = .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1
          · funext p; simp [subAt, p.isLt]
          · funext x; exact hi.elim x
        rw [hretEq] at hEq
        exact ⟨hEq.left, fun D B u hPi => TypeEq_ind_ne_forallE L.hE hΓ (hEq.symm.trans (.ofDefEq hPi))⟩
    | succ rem' ihR =>
      intro f hrem hfi hfa T_f hEq D B u hTpi
      by_cases hlt : f < arity
      · rw [tailPi_step ΘL HC.ret (by omega) (by omega)] at hEq
        simp only [Expr.subst_forallE] at hEq
        have ⟨hDomEq, hCodEq⟩ := TypeEq.forallE_inj L.hE hΓ (hEq.symm.trans (.ofDefEq hTpi))
        have hpD : L.E[Γ] ⊢ projs_all ⟨f, hlt⟩ : D := hDomEq.conv (hproj_ty_entry f hlt)
        refine ⟨projs_all ⟨f, hlt⟩, hprojs_rep ⟨f, hlt⟩, hpD, ?_⟩
        have hCodInst : L.E[Γ] ⊢ B.subst (Subst.id.extend (projs_all ⟨f, hlt⟩)) ≡
            (tailPi ΘL HC.ret (ι.nparams + (f + 1)) (by omega) (by omega)).subst (subAt (f + 1) (by omega)) typ := by
          have h1 := TypeEq.instCongr hΓ (hproj_ty_entry f hlt) hCodEq
          have h2 : ((tailPi ΘL HC.ret (ι.nparams + f + 1) (by omega) (by omega)).subst (subAt f hfa).lift).inst
              (projs_all ⟨f, hlt⟩) =
              (tailPi ΘL HC.ret (ι.nparams + (f + 1)) (by omega) (by omega)).subst (subAt (f + 1) (by omega)) := by
            rw [Expr.inst, Expr.subst_subst, subst_comp_lift_extend]
            congr 1; funext v
            cases v using Fin.lastCases with
            | last =>
              simp [Subst.extend_last, subAt, Nat.not_lt.mpr (Nat.le_add_right ι.nparams f)]
            | cast w =>
              simp only [Subst.extend_castSucc, subAt, Fin.val_castSucc]
          rw [h2] at h1
          exact h1.symm
        exact ihR (f + 1) (by omega) (by omega) (by omega) _ hCodInst
      · exfalso
        rcases (show f = arity by omega) with rfl
        rw [tailPi_end ΘL HC.ret] at hEq
        have hretEq : HC.ret.subst (subAt arity hfa) = .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1
          · funext p; simp [subAt, p.isLt]
          · funext x; exact hi.elim x
        rw [hretEq] at hEq
        exact TypeEq_ind_ne_forallE L.hE hΓ (hEq.symm.trans (.ofDefEq hTpi))
  have hT1_tail : L.E[Γ] ⊢ T1' ≡
      (tailPi ΘL HC.ret (ι.nparams + 0) (by omega) (by omega)).subst (subAt 0 (Nat.zero_le arity)) typ := by
    have htail0 : tailPi ΘL HC.ret ι.nparams (by omega) (by omega) = srcF.pi HC.ret := by
      have h1 := tailPi_append_right ((L.E.get η).block.params{lsFun}) srcF HC.ret (Nat.le_refl _) (by omega)
      exact h1.trans (tailPi_eq_pi srcF HC.ret)
    have hsub0 : subAt 0 (Nat.zero_le arity) = ps_raw := funext fun p => by simp [subAt]
    simpa [htail0, hsub0] using hT1_eq
  have hPermNP : ProjFieldsPerm W L Γ ρ s n PostNP 0 i T1' :=
    ⟨Nat.zero_le i, hBuildNP i 0 (by omega) (Nat.zero_le i) (Nat.zero_le arity) T1' hT1_tail⟩
  obtain ⟨hT2B, T2', hT2Rep, hPostT2⟩ :=
    ihPF.2 L hLpf dep Γ ρ T1' PostNP hΓ hρ hloc hsB hT1B
      ⟨s', _, hsRep, hs_ind⟩ hPostNPCongr hT1Rep hT1_eq.left hPermNP
  dsimp only [PostNP] at hPostT2
  split at hPostT2
  · rename_i hiLt
    obtain ⟨⟨uT2, hT2Sort⟩, hProjOfPi⟩ := hPostT2
    obtain ⟨hPB, P', hPRep, hT2P⟩ :=
      ihWhnf2.2 L hLw2 dep Γ ρ T2' hΓ hρ hloc hT2B hT2Rep ⟨.sort uT2, hT2Sort⟩
    obtain ⟨D_P, B_P, rfl⟩ : ∃ D_P B_P, P' = .forallE D_P B_P := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    have hT2P' := hT2P (.sort uT2) hT2Sort
    have hp_DP : L.E[Γ] ⊢ projs_all ⟨i, hiLt⟩ : D_P := hProjOfPi D_P B_P uT2 hT2P'
    have ⟨⟨uD, hDP_sort⟩, _⟩ := Defeq.forallE_inv hT2P'.right
    obtain ⟨hτB, τ', hτRep, hDP_τ⟩ :=
      ihDom.2.1 L hLdom dep Γ ρ D_P B_P hΓ hρ hloc hPB (Or.inl hPRep) ⟨uD, hDP_sort⟩
    exact ⟨hτB, projs_all ⟨i, hiLt⟩, τ', hprojs_rep ⟨i, hiLt⟩, hτRep,
      Defeq.defeqDF (hDP_τ uD hDP_sort) hp_DP⟩
  · rename_i hiGe
    obtain ⟨⟨uT2, hT2Sort⟩, hNoPi⟩ := hPostT2
    obtain ⟨_, P', hPRep, hT2P⟩ :=
      ihWhnf2.2 L hLw2 dep Γ ρ T2' hΓ hρ hloc hT2B hT2Rep ⟨.sort uT2, hT2Sort⟩
    obtain ⟨D_P, B_P, rfl⟩ : ∃ D_P B_P, P' = .forallE D_P B_P := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | byteArray _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    exact absurd (hT2P (.sort uT2) hT2Sort) (hNoPi D_P B_P uT2)

/-- Full soundness preservation for `Derives.projType` (`MotiveProjType`). -/
theorem sound_projType {BInv : BindingPred} {W : World} {g : GenContextC} {Δ : Ctx}
    {gr : Grade} {s st : CVal} {n : Std.U32} {i : Nat} {τ : CVal}
    {ls : List Lvl} {cs : nbe.Class} {sargs : List CVal}
    {d : DeclInfo} {params indices : Std.Usize} {ctors : alloc.vec.Vec Std.U32}
    {rec : Bool} {nst : Std.Usize} {all : alloc.vec.Vec Std.U32} {res idx : Std.U32}
    {isImp isK hasEta hasLarge : Bool} {ctor : Std.U32}
    {T0 T1 T2 P : CVal}
    (ihWhnf1 : SoundnessMotiveP BInv W g Δ (.whnf st (.neutral (.const n ls cs) sargs)))
    (hdecl : W.decl n = some d)
    (hkind : d.kind = .Inductive params indices ctors rec nst all res idx isImp isK true hasEta hasLarge)
    (hctors : ctors.val = [ctor])
    (hidxLen : indices = 0#usize ∧ sargs.length = params.val)
    (ihCT : SoundnessMotiveP BInv W g Δ (.constType ctor ls T0))
    (ihIM : SoundnessMotiveP BInv W g Δ (.instMany T0 (sargs.take params.val) T1))
    (ihPF : SoundnessMotiveP BInv W g Δ (.projFields s n 0 i T1 T2))
    (ihWhnf2 : SoundnessMotiveP BInv W g Δ (.whnf T2 P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotiveP BInv W g Δ (.dom P τ)) :
    SoundnessMotiveP BInv W g Δ (.projType gr s st n i τ) := by
  have hmemCtor : ctor ∈ ctors.val := by simp [hctors]
  have htakeEq : sargs.take params.val = sargs := List.take_of_length_le (Nat.le_of_eq hidxLen.2)
  have hfoot_w1 : ∀ x, Form.inputNames W Δ (.whnf st (.neutral (.const n ls cs) sargs)) x →
      Form.inputNames W Δ (.projType gr s st n i τ) x := by
    intro x hx; rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
  have hfoot_ct : ∀ x, Form.inputNames W Δ (.constType ctor ls T0) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | rfl
    · exact .ofKey (.inl hx)
    · exact .step (.ofKey (.inr (.inr (.inr rfl)))) (.indCtor hdecl hkind hmemCtor)
  have hfoot_im : ∀ x, Form.inputNames W Δ (.instMany T0 (sargs.take params.val) T1) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_ct (ihCT.1 x hx)
    · exact cFootprint_mono hfoot_w1 (ihWhnf1.1 x (.neuSpine (List.mem_of_mem_take hv) hvn))
  have hfoot_pf : ∀ x, Form.inputNames W Δ (.projFields s n 0 i T1 T2) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inr rfl)))
    · exact cFootprint_bind hfoot_im (ihIM.1 x hx)
  have hfoot_w2 : ∀ x, Form.inputNames W Δ (.whnf T2 P) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_pf (ihPF.1 x hx)
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P τ) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_w2 (ihWhnf2.1 x hx)
  refine ⟨fun x hx => cFootprint_bind hfoot_dom (ihDom.1 x hx), ?_⟩
  intro L hL dep m Γ ρ s' st' hΓ hρ hloc hsB hstB hsRep hstRep hs_st _hIO_proj
  have hLw1 := hL.of_sub hfoot_w1
  have hLct := hL.mono hfoot_ct
  have hLim := hL.mono hfoot_im
  have hLpf := hL.mono hfoot_pf
  have hLw2 := hL.mono hfoot_w2
  have hLdom := hL.mono hfoot_dom
  have ⟨uSt, hst'Sort⟩ := hs_st.regular
  obtain ⟨hneuB, neu', hneuRep, hst_neu⟩ :=
    ihWhnf1.2 L hLw1 dep Γ ρ st' hΓ hρ hloc hstB hstRep ⟨.sort uSt, hst'Sort⟩
  have hst_neu' := hst_neu (.sort uSt) hst'Sort
  have hs_neu : L.E[Γ] ⊢ s' : neu' := Defeq.defeqDF hst_neu' hs_st
  cases hneuRep with
  | @neutral _ _ hind' sargs' hIndHead hlenSargs hsargsRep =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI hlsI hdenI =>
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound n d occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, hdec, hnpEq, hniEq, _, ⟨hctLen, hctRes⟩, _, hExch0, hLevelLe, hProjInfo, _, _⟩ :=
        hindInfo params indices ctors rec nst all res idx isImp isK true hasEta hasLarge hkind
      obtain ⟨hIsImpF, _, _⟩ := hProjInfo rfl
      obtain ⟨hOrdLe, hRecLe⟩ := hLevelLe hIsImpF
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, hlsFun, rfl⟩ := hdenI
      have hni0 : ι.nindices sSort = 0 := by rw [← hniEq, hidxLen.1]; rfl
      have hi : IsEmpty (Fin (ι.nindices sSort)) := ⟨fun x => by have := x.isLt; omega⟩
      have hct1 : ι.nctors sSort = 1 := by rw [← hctLen, hctors]; rfl
      let c : Fin (ι.nctors sSort) := ⟨0, by omega⟩
      have hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c := fun c' => Fin.ext (by omega)
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      have hHIarity : HI.arity = ι.nparams := by change ι.nparams + ι.nindices sSort = ι.nparams; omega
      have hsargsLen : sargs'.length = ι.nparams := by omega
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m := fun p => sargs'[p.val]'(by omega)
      have hHIapps : applyArgs HI.term.wkClosed sargs' =
          HI.term.wkClosed.apps (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) :=
        applyArgs_eq_apps HI.term.wkClosed sargs' (show sargs'.length = HI.arity by omega)
      have hneuBeta : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sargs' ≡
          .ind η sSort lsFun ps_raw hi.elim : .sort uSt := by
        have htyHI : L.E[Γ] ⊢ HI.term.wkClosed.apps (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) : .sort uSt := by
          have h1 : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sargs' : .sort uSt := hst_neu'.right
          rwa [hHIapps] at h1
        have hsat := HI.term_saturate_defeq L.hE hΓ htyHI
        have hbody : HI.body.subst (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) =
            .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HI, Metalean.Checker.Value.indHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1; funext j; exact hi.elim j
        rw [hbody] at hsat
        rwa [← hHIapps] at hsat
      have hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim := Defeq.defeqDF hneuBeta hs_neu
      obtain ⟨ps_raw0, _, hps_raw0, _, _⟩ := Defeq.ind_inv hneuBeta.right
      have hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p := fun p =>
        ((L.hE.inductiveWF η).paramType_congr p hps_raw0).conv (hps_raw0 p).right
      have hps_wf : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun} := Inductive.paramSubstEq hps_raw
      obtain ⟨occC, hresC, hcoC⟩ := hctRes 0 (by simp [hctors])
      have hctor0' : ctors.val[0]'(by simp [hctors]) = ctor := by simp [hctors]
      rw [hctor0'] at hresC
      have hcoC' : L.B.coord occC = some (.ctor η sSort c) := by simpa [c] using hcoC
      obtain ⟨cd, hdeclC, _⟩ := hL.resolveSafe ctor occC hresC
      obtain ⟨rcC', _, _, _, hcoC2, _, _, _, hdenCAll, _, _, _, _, _⟩ :=
        hL.declSound ctor cd occC hdeclC hresC
      rw [hcoC'] at hcoC2; cases hcoC2
      let perm := dec.ctorPerm (.inl sSort) c
      let srcF := (dec.srcFields (.inl sSort) c){lsFun}
      let HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm srcF
      have hdenC : denoteCoord L.E L.B (.ctor η sSort c) lvList = some HC.term := by
        simp [denoteCoord, hdec, hlsFun, HC, perm, srcF]
      have hlvLenC : lvList.length = cd.params.length := by
        obtain ⟨tRep, hdenRep, _⟩ := hdenCAll (List.replicate cd.params.length (Level.zero : Level L.ps.length)) (by simp)
        simpa using denoteCoord_length_unique hdenC hdenRep
      obtain ⟨tC', hdenC', -⟩ := hdenCAll lvList hlvLenC
      rw [hdenC] at hdenC'; cases hdenC'
      have hHC_wf := Layered.Nbe.ctorHeadSpec_wf_of_exchange L.hE (hExch0 c) lsFun
      have hHC_ty : L.E[Γ] ⊢ HC.term.wkClosed : HC.type.wkClosed := HC.term_hasType hHC_wf.1 hHC_wf.2
      have hsargsRepF : List.Forall₂ (RepC W L Γ ρ) sargs sargs' := by
        rw [List.forall₂_iff_get]
        exact ⟨hlenSargs, fun j hj1 _ => hsargsRep j hj1⟩
      have hpiApps : ∀ {k0 : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 k0)
          (ret₀ : Expr L.ζ L.ps.length k0) {f₀ : Expr L.ζ L.ps.length m}
          (xs₀ : Fin k0 → Expr L.ζ L.ps.length m),
          (L.E[Δ₀] ⊢ ok) → (L.E[Δ₀] ⊢ ret₀ typ) →
          (L.E[Γ] ⊢ f₀ : (Δ₀.pi ret₀).wkClosed) → (L.E[Γ] ⊢ xs₀ ⊣ Δ₀) →
          L.E[Γ] ⊢ f₀.apps xs₀ : ret₀.subst xs₀ := by
        intro k0 Δ₀
        induction Δ₀ with
        | nil =>
          intro ret₀ f₀ xs₀ _ _ hf₀ _
          have h1 : xs₀ = Fin.elim0 := funext fun v => v.elim0
          subst h1; simpa [Expr.apps, Expr.subst_closed] using hf₀
        | @snoc m0 Δ₁ t₁ ihΔ =>
          intro ret₀ f₀ xs₀ hOk1 hRet1 hf₀ hxs1
          have hOk0 : L.E[Δ₁] ⊢ ok := by cases hOk1 with | snoc h _ => exact h
          have ⟨_, ht1⟩ : L.E[Δ₁] ⊢ t₁ typ := by cases hOk1 with | snoc _ h => exact h
          have ⟨_, hret1⟩ := hRet1
          have hxs0 : L.E[Γ] ⊢ (fun v : Fin m0 => xs₀ v.castSucc) ⊣ Δ₁ := fun v => by
            have hv := hxs1 v.castSucc
            have hget : Ctx.get v.castSucc (Δ₁.snoc t₁) = (Ctx.get v Δ₁).wk := by
              simp [Ctx.get, Nat.ne_of_lt v.isLt]
            rw [hget] at hv
            have hwk : ((Ctx.get v Δ₁).wk).subst xs₀ = (Ctx.get v Δ₁).subst (fun w => xs₀ w.castSucc) := by
              rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
              congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
            rwa [hwk] at hv
          have hf1 := ihΔ (.forallE t₁ ret₀) (fun v => xs₀ v.castSucc) hOk0
            ⟨_, Defeq.forallEDF ht1 hret1 hret1⟩ hf₀ hxs0
          have hlast : L.E[Γ] ⊢ xs₀ (Fin.last m0) : t₁.subst (fun v => xs₀ v.castSucc) := by
            have hv := hxs1 (Fin.last m0)
            have hget : Ctx.get (Fin.last m0) (Δ₁.snoc t₁) = t₁.wk := by simp [Ctx.get]
            rw [hget] at hv
            have hwk : t₁.wk.subst xs₀ = t₁.subst (fun w => xs₀ w.castSucc) := by
              rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
              congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
            rwa [hwk] at hv
          have ⟨⟨_, htSub⟩, ⟨_, hretSub⟩⟩ := Defeq.forallE_inv hf1.regular.choose_spec
          have hinstSub : (ret₀.subst (Subst.lift (fun v => xs₀ v.castSucc))).inst (xs₀ (Fin.last m0)) = ret₀.subst xs₀ := by
            rw [Expr.inst, Expr.subst_subst]
            congr 1; funext v
            cases v using Fin.lastCases with
            | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var, Subst.extend_last]
            | cast w => simp only [Subst.comp, Subst.lift_castSucc]; exact Expr.inst_wk _ _
          have hretInst := hretSub.substitution (SubstWF.inst hΓ hlast)
          have happ := Defeq.appDF htSub hretSub hf1 hlast hretInst
          rw [hinstSub] at happ
          simpa [Expr.apps_last] using happ
      have hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok := by
        simpa [Tele.nil_append] using (CtxWF.teleWF hHC_wf.1).of_append.1.appendCtxWF .nil
      have hFdsWF : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun}) srcF := by
        have h := (CtxWF.teleWF hHC_wf.1).of_append.2
        rw [Tele.nil_append] at h; exact h
      have hFdsPi : L.E[(L.E.get η).block.params{lsFun}] ⊢ srcF.pi HC.ret typ := by
        have hpi : ∀ {x y : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 x)
            (Φ : Metalean.Ctx L.ζ L.ps.length x y) (r : Expr L.ζ L.ps.length y),
            TeleWF L.E (fun _ => True) Δ₀ Φ → (L.E[Δ₀ ++ Φ] ⊢ r typ) → L.E[Δ₀] ⊢ Φ.pi r typ := by
          intro x y Δ₀ Φ
          induction Φ with
          | nil => intro r _ hr; exact hr
          | snoc Φ' t ih =>
            intro r hwf hr
            have ⟨_, _, ht⟩ := hwf.last
            have ⟨_, hr'⟩ := hr
            exact ih (.forallE t r) hwf.init ⟨_, Defeq.forallEDF ht hr' hr'⟩
        exact hpi _ _ HC.ret hFdsWF hHC_wf.2.regular
      have hHC_type_eq : HC.type = ((L.E.get η).block.params{lsFun}).pi (srcF.pi HC.ret) := by
        simp [HC, Metalean.Checker.Value.ctorHeadSpec, Metalean.Checker.Value.HeadSpec.type, Ctx.pi, Tele.foldr_append]
      have hHC_pargs_ty : L.E[Γ] ⊢ applyArgs HC.term.wkClosed sargs' : (srcF.pi HC.ret).subst ps_raw := by
        rw [applyArgs_eq_apps HC.term.wkClosed sargs' hsargsLen]
        exact hpiApps _ _ ps_raw hΓpOk hFdsPi (hHC_type_eq ▸ hHC_ty) hps_wf
      obtain ⟨hT0B, T0', hT0Rep, hT0Ty⟩ :=
        ihCT.2 L hLct Γ ρ occC (.ctor η sSort c) lvList HC.term hΓ hloc hresC hcoC' hlsI hdenC
      have hsargsB : ∀ a ∈ sargs.take params.val, a.Below dep := fun a ha => by
        cases hneuB with | neutral _ h => exact h a (List.mem_of_mem_take ha)
      have hsargsRepTake : List.Forall₂ (RepC W L Γ ρ) (sargs.take params.val) sargs' := by
        rw [htakeEq]; exact hsargsRepF
      obtain ⟨hT1B, T1', hT1Rep, hT1_ty⟩ :=
        ihIM.2 L hLim dep Γ ρ HC.term.wkClosed T0' sargs' hΓ hρ hloc
          (hT0B.mono (Nat.zero_le dep)) hsargsB hT0Rep hsargsRepTake hT0Ty ⟨_, hHC_pargs_ty⟩
      have hT1_eq : L.E[Γ] ⊢ T1' ≡ (srcF.pi HC.ret).subst ps_raw typ :=
        Defeq.uniqTy L.hE hΓ hT1_ty hHC_pargs_ty
      exact sound_projType_predicative hLpf hLw2 hLdom hΓ hρ hloc hsB hT1B hsRep hs_ind
        hps_raw hΓpOk hresI hcoI hdec hc_uniq (hExch0 c) hOrdLe hRecLe
        hT1Rep hT1_eq ihPF ihWhnf2 hIsPi ihDom

end Layered.Nbe.Sound
