/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Soundness.Judgment
public import Metalean.Semantics.Soundness.Rules.Core
public import Metalean.Semantics.Soundness.Rules.Constant
public import Metalean.Semantics.Soundness.Rules.Function
public import Metalean.Semantics.Soundness.Rules.Inductive
public import Metalean.Semantics.Soundness.Rules.Quotient
public import Metalean.Semantics.Soundness.Structure.Eta
import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Typing.Map
import Metalean.Typing.Substitution
import Metalean.Semantics.Domain.Decoder.FixedPoint
import Metalean.Semantics.Soundness.Recursor.Iota
import Mathlib.CategoryTheory.Whiskering

@[expose] public section

namespace Metalean

open CategoryTheory CoherentShape CodeAssignment Presheaf

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ n : Nat} {Δ : Ctx ζ₂ ℓ 0 n}

private theorem EnvWF.inductive_prefix_spec {ι : IndSig}
    (hE : EnvWF E₁) (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ (.inductive ι)) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (I₀ : Inductive ζ₀ ι)
      (pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as),
      (ζ₀.snoc (.inductive ι)).length ≤ ζ₁.length ∧
        η.map pre.sigs = Head.here.map pre₀.sigs ∧
        EnvWF E₀ ∧ InductiveBlockWF E₀ I₀ := by
  induction hE with
  | nil => cases η
  | @snoc ζ' sig E' entry hE' hentry ih =>
    cases η with
    | here =>
      cases entry with
      | «inductive» I₀ =>
        have .«inductive» hI₀ := hentry
        exact ⟨ζ', E', I₀, pre, le_rfl, rfl, hE', hI₀⟩
    | there η' =>
      have ⟨ζ₀, E₀, I₀, pre₀, hlen, hη, hE₀, hI₀⟩ := ih (.step .refl ≫ pre) η'
      refine ⟨ζ₀, E₀, I₀, pre₀, Nat.le_succ_of_le hlen, ?_, hE₀, hI₀⟩
      have hsigs := Env.forget.map_comp (X := E'.as) (Y := (E'.snoc entry).as) (Z := E₂.as)
        (.step .refl) pre
      have hmap := ConcreteCategory.congr_hom ((Head.functor _).map_comp
        (Sigs.Prefix.step .refl : ζ' ⟶ ζ'.snoc sig) pre.sigs) η'
      dsimp at hsigs hmap
      rw [← hη, hsigs]
      exact hmap.symm

private theorem RawSoundR.of_rules (hE : EnvWF E₂) (pre : E₁.as ⟶ E₂.as) (K : HeadRuleSet ζ₁)
    (hdef : ∀ {m : Nat} (η : Head ζ₁ (.const .def m)) (ls : Fin m → Level ℓ),
      RawJudgment (CtxCat.nil E₂ ℓ) (E₂.get (η.map pre.sigs)).defValue{ls}
        (E₂.get (η.map pre.sigs)).defValue{ls}
        (E₂.get (η.map pre.sigs)).constType{ls})
    (hind : ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)),
      ∃ (ζ₃ : Sigs) (E₃ : Env ζ₃) (incl : E₃.as ⟶ E₂.as) (I : Inductive ζ₃ ι),
        RawSound E₂ ℓ incl ∧ InductiveBlockWF E₃ I ∧
          (E₂.get (η.map pre.sigs)).block = I.map incl.sigs)
    (hrec : ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (k : HeadRuleKind),
      k ≠ .indDF → K.allow η k →
      ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (I₀ : Inductive ζ₀ ι)
        (pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as),
        η.map pre.sigs = Head.here.map pre₀.sigs ∧
          EnvWF E₀ ∧ InductiveBlockWF E₀ I₀ ∧ RawSoundR E₂ ℓ .noRec pre₀) :
    RawSoundR E₂ ℓ K pre := by
  have hlookup {ι : IndSig} (η : Head ζ₁ (.inductive ι)) :=
    (Env.lookup _ ≫ Functor.whiskerLeft Env.forget (Entry.blockNatTrans _)).naturality_apply pre η
  dsimp at hlookup
  have hctors {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
      (E₂.get (η.map pre.sigs)).block.ctors s c = ((E₁.get η).block.ctors s c).map pre.sigs := by
    rw [hlookup η]
    rfl
  intro n Δ e₁ e₂ t d hΔ hR
  induction d with
  | var =>
    rw [← Ctx.get_map]
    exact RawJudgment.var hR _
  | symm _ ih₁ => exact (ih₁ hΔ hR).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hΔ hR).trans (ih₂ hΔ hR)
  | sortDF => exact RawJudgment.sort _ _
  | @constDF _ _ kind _ η ls _ _ _ ihtype =>
    have pT := ihtype hΔ hR
    simp only [Expr.map_wkClosed, Expr.map_instL,
      ← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Env.lookup _).naturality_apply pre] at pT ⊢
    cases kind with
    | «def» => exact (RawJudgment.delta _ (hdef η ls) pT).leftRefl
    | «axiom» => exact RawJudgment.const_bot _ (fun _ => rawInterpret_const_axiom _ _ _) pT
    | «opaque» => exact RawJudgment.const_bot _ (fun _ => rawInterpret_const_opaque _ _ _) pT
  | @indDF _ _ ι η s ls ps₁ ps₂ is₁ is₂ _ _ _ ihps ihis =>
    have ⟨_, _, _, _, hsound, hI, hb⟩ := hind η
    have pps := fun p => ihps p hΔ hR
    have pis := fun i => ihis i hΔ hR
    simp only [Inductive.paramType_map, Inductive.indexType_map, ← hlookup η] at pps pis
    rw [show (E₁.get η).block.level = (E₂.get (η.map pre.sigs)).block.level by
      simp [hlookup η, Inductive.map]]
    exact RawJudgment.indDF (hE.inductiveWF _)
      (fun c => hsound.ctorTypeFnProperties _ hI hb s c _) pps pis
  | @ctorDF _ _ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ fieldLevels recFieldLevels
      _ _ _ hfieldTypes hrecFieldTypes _ _ ihps ihfields ihrecFields _ _ ihtype =>
    have ⟨_, _, _, _, hsound, hI, hb⟩ := hind η
    have pps := fun p => ihps p hΔ hR
    have pf := fun f =>
      show RawJudgment ⟨_, hΔ⟩ _ _
          ((((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f).map pre.sigs) from
        ihfields f hΔ hR
    have pr := fun f =>
      show RawJudgment ⟨_, hΔ⟩ _ _
          ((((E₁.get η).block.ctors s c).recursiveFieldExpr (E₁.get η).block η ls ps₁ fds₁ f).map pre.sigs) from
        ihrecFields f hΔ hR
    have hft := fun f => (hfieldTypes f).map (K₂ := .all) pre (fun _ _ _ => trivial)
    have hrft := fun f => (hrecFieldTypes f).map (K₂ := .all) pre (fun _ _ _ => trivial)
    have pT := ihtype hΔ hR
    simp only [Expr.map.ctor, Expr.map.ind, Expr.map.sort, Inductive.paramType_map, Ctor.ordinaryFieldExpr_map,
      Ctor.recursiveFieldExpr_map, Ctor.targetIndex_map, ← hctors, ← hlookup η]
      at pps pf pr hft hrft pT ⊢
    rw [show (E₁.get η).block.level = (E₂.get (η.map pre.sigs)).block.level by
      simp [hlookup η, Inductive.map]] at pT
    exact RawJudgment.ctorDF hsound hI hb (hE.inductiveWF _) pps pf pr hft hrft pT
  | @recrDF _ _ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hallowed hps hms hmins
      his hmaj hresult hK ihps ihms ihmins ihis ihmaj ihresult =>
    have ptype := ihresult hΔ hR
    have hrecD := (DefeqR.recrDF hallowed hps hms hmins his hmaj hresult hK).map (K₂ := .all) pre (fun _ _ _ => trivial)
    simp only [Inductive.motiveResult_map] at ptype hrecD ⊢
    have ⟨_, _, _, _, hη, hE₀, hI₀, hsoundF⟩ := hrec η .recrDF (by decide) hK
    have pps := fun p => ihps p hΔ hR
    have pms := fun t => ihms t hΔ hR
    have pmins := fun t c => ihmins t c hΔ hR
    have pis := fun i => ihis i hΔ hR
    have pmaj := ihmaj hΔ hR
    simp only [Inductive.paramType_map, Env.allIndexType_map, Env.allMotiveType_map,
      Env.allCaseFnType_map, Inductive.sortType_map, ← hlookup η] at pps pms pmins pis pmaj
    have hB := hE.inductiveWF (η.map pre.sigs)
    have ha : (E₂.get (η.map pre.sigs)).block.RecAllowed ls l := by simpa [hlookup η] using hallowed
    exact RawJudgment.recrDF hsoundF hE₀ hI₀ hη
      (RecTyping.left hB ha (fun p => (pps p).syntactic) (fun t => (pms t).syntactic)
        (fun t c => (pmins t c).syntactic) (fun i => (pis i).syntactic) pmaj.syntactic)
      (RecTyping.right hB ha hΔ (fun p => (pps p).syntactic) (fun t => (pms t).syntactic)
        (fun t c => (pmins t c).syntactic) (fun i => (pis i).syntactic) pmaj.syntactic)
      hrecD (Env.forall_recrSubst (motive := fun _ e₁ e₂ t => RawJudgment _ e₁ e₂ t) pps pms pmins pis pmaj) ptype
  | appDF _ _ _ _ _ iht iht' ihf ihe ihres =>
    have pt := iht hΔ hR
    have pRes := ihres hΔ hR
    simp only [Expr.map_inst] at pRes ⊢
    exact RawJudgment.appDF pt (iht' _ (hR.extension hΔ pt.left)) (ihf hΔ hR)
      (ihe hΔ hR) pRes
  | lamDF _ _ _ _ _ iht iht' _ ihe ihe' =>
    have pt := iht hΔ hR
    exact RawJudgment.lamDF pt (iht' _ (hR.extension hΔ pt.left))
      (ihe _ (hR.extension hΔ pt.left)) (ihe' _ (hR.extension hΔ pt.right))
  | forallEDF _ _ _ iht iht' iht'' =>
    have pt := iht hΔ hR
    exact RawJudgment.forallEDF pt (iht' _ (hR.extension hΔ pt.left))
      (iht'' _ (hR.extension hΔ pt.right))
  | defeqDF _ _ ihtt₁ ihe => exact RawJudgment.convert (ihtt₁ hΔ hR) (ihe hΔ hR)
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee =>
    have pt := iht hΔ hR
    have pTE := ihte hΔ hR
    have pEE := ihee hΔ hR
    simp only [Expr.map_inst] at pTE pEE ⊢
    exact RawJudgment.beta pt (iht' _ (hR.extension hΔ pt.left))
      (ihe' _ (hR.extension hΔ pt.left)) (ihe hΔ hR) pTE pEE
  | zeta _ _ _ _ iht ihv _ ihbody =>
    have pb := ihbody hΔ hR
    simp only [Expr.map_inst] at pb ⊢
    exact RawJudgment.zeta (iht hΔ hR) (ihv hΔ hR) pb
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    have pt := iht hΔ hR
    have hR' := hR.extension hΔ pt.left
    have pTW := ihtw (hΔ.snoc ⟨_, pt.syntactic⟩) hR'
    have pEW := ihew (hΔ.snoc ⟨_, pt.syntactic⟩) hR'
    simp only [Expr.map.forallE, Expr.map.lam, Expr.map.app, Expr.map.var, Expr.map_wk, Expr.map_wkFrom] at pTW pEW ⊢
    exact RawJudgment.eta pt (iht' _ hR') pTW pEW (ihe hΔ hR)
  | @etaStruct _ _ ι η s c ls ps is maj h _ _ _ hK ihps ihmaj ihrebuild =>
    have ⟨_, _, _, _, hη, hE₀, hI₀, hsoundF⟩ := hrec η .etaStruct (by decide) hK
    have pmaj := ihmaj hΔ hR
    have prebuild := ihrebuild hΔ hR
    have pps := fun p => ihps p hΔ hR
    have hs : (E₂.get (η.map pre.sigs)).block.IsStructure s c := hlookup η ▸ h.map pre.sigs
    have hidx : (fun i => (is i).map pre.sigs) = (hs.indices : Fin (ι.nindices s) → Expr ζ₂ ℓ _) :=
      funext h.no_indices.elim
    simp only [Expr.map.ind] at pmaj prebuild ⊢
    rw [hidx] at pmaj prebuild ⊢
    simp only [Inductive.paramType_map, ← hlookup η] at pps
    have he := RawJudgment.etaStruct hsoundF hE₀ hI₀ hη hs (hE.inductiveWF _) hR
      (fun p => (pps p).toRawTyped) pmaj.toRawTyped
    simpa [← hlookup η] using he (by simpa [← hlookup η] using prebuild.toRawTyped)
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    have pP := ihp hΔ hR
    exact RawJudgment.proofIrrel pP (ih₁ hΔ hR) (ih₂ hΔ hR)
  | @iota _ _ ι η s c ls u ps ms mins fds recFds hallowed hps hms hmins hfields hrecFields
      htype hlhs hrhs hK ihps ihms ihmins ihfields ihrecFields ihtype ihlhs ihrhs =>
    have ptype := ihtype hΔ hR
    have plhs := ihlhs hΔ hR
    have prhs := ihrhs hΔ hR
    have hIota :=
      (DefeqR.iota hallowed hps hms hmins hfields hrecFields htype hlhs hrhs hK).map (K₂ := .all) pre (fun _ _ _ => trivial)
    by_cases hu : u = .zero
    · subst hu
      exact RawJudgment.of_typings hIota plhs prhs
        (HasEquality.proofIrrel ptype.syntactic.left plhs.syntactic.left prhs.syntactic.left
          ptype.fixed plhs.fixed prhs.fixed)
    have ⟨_, _, _, _, hη, hE₀, hI₀, hsoundF⟩ := hrec η .iota (by decide) hK
    have pps := fun p => ihps p hΔ hR
    have pms := fun t => ihms t hΔ hR
    have pmins := fun t c₁ => ihmins t c₁ hΔ hR
    have pf := fun f =>
      show RawJudgment ⟨_, hΔ⟩ _ _
        ((((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f).map pre.sigs) from
        ihfields f hΔ hR
    have prf := fun f =>
      show RawJudgment ⟨_, hΔ⟩ _ _
        ((((E₁.get η).block.ctors s c).recursiveFieldExpr (E₁.get η).block η ls ps fds f).map pre.sigs) from
        ihrecFields f hΔ hR
    simp only [Inductive.paramType_map, Ctor.ordinaryFieldExpr_map, Ctor.recursiveFieldExpr_map,
      Env.allMotiveType_map, Env.allCaseFnType_map, ← hctors, ← hlookup η]
      at pps pf prf pms pmins
    have h : RecData (⟨_, hΔ⟩ : CtxCat E₂ ℓ) (η.map pre.sigs) ls u
        (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs)
        (fun t c₁ => (mins t c₁).map pre.sigs) :=
      { block := hE.inductiveWF _, allowed := by simpa [hlookup η] using hallowed,
        param := fun p => (pps p).syntactic, motive := fun t => (pms t).syntactic,
        case := fun t c₁ => (pmins t c₁).syntactic }
    simp only [Inductive.iotaLhs_map, Inductive.iotaRhs_map, Inductive.iotaType_map,
      ← hlookup η] at hIota plhs prhs ⊢
    exact RawJudgment.of_typings hIota plhs prhs (RawSoundR.iota hsoundF hE₀ hI₀ hη h (by simp [hu]) hR
      ⟨fun f => (fds f).map pre.sigs, fun f => (recFds f).map pre.sigs,
        fun f => (pf f).syntactic, fun f => (prf f).syntactic⟩
      (fun p => (pps p).toRawTyped) (fun t => (pms t).toRawTyped) (fun t c₁ => (pmins t c₁).toRawTyped)
      (fun f => (pf f).toRawTyped) (fun f => (prf f).toRawTyped) hIota prhs.toRawTyped)
  | @auxIota _ _ ι η a ca ls u ps ms mins fds recFds hallowed hps hms hmins hfields hrecFields
      htype hlhs hrhs hK ihps ihms ihmins ihfields ihrecFields ihtype ihlhs ihrhs =>
    have ptype := ihtype hΔ hR
    have plhs := ihlhs hΔ hR
    have prhs := ihrhs hΔ hR
    have hAuxIota :=
      (DefeqR.auxIota hallowed hps hms hmins hfields hrecFields htype hlhs hrhs hK).map (K₂ := .all) pre (fun _ _ _ => trivial)
    by_cases hu : u = .zero
    · subst hu
      exact RawJudgment.of_typings hAuxIota plhs prhs
        (HasEquality.proofIrrel ptype.syntactic.left plhs.syntactic.left prhs.syntactic.left
          ptype.fixed plhs.fixed prhs.fixed)
    have ⟨_, _, _, _, hη, hE₀, hI₀, hsoundF⟩ := hrec η .auxIota (by decide) hK
    have pps := fun p => ihps p hΔ hR
    have pms := fun t => ihms t hΔ hR
    have pmins := fun t c₁ => ihmins t c₁ hΔ hR
    simp only [Inductive.paramType_map, Env.allMotiveType_map, Env.allCaseFnType_map,
      ← hlookup η] at pps pms pmins
    have pf : ∀ f : Fin (ι.auxCtors a ca).ctorNfields,
        let I := (E₂.get (η.map pre.sigs)).block
        let aux := I.auxSorts a
        let I_a := (E₂.get aux.head).block
        let c' := ca.cast aux.nctors_eq.symm
        RawTyped (⟨_, hΔ⟩ : CtxCat E₂ ℓ) ((fds f).map pre.sigs)
          ((I_a.ctors aux.sort c').ordinaryFieldExpr (I.auxLevels a ls)
            (I.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
            (fun g => (fds (g.cast (aux.ctorArity_eq ca).1)).map pre.sigs)
            (f.cast (aux.ctorArity_eq ca).1.symm)) := by
      intro f
      have hf := (ihfields f hΔ hR).toRawTyped
      dsimp only at hf ⊢
      rw [Expr.map_subst, Expr.map_instL] at hf
      suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
          RawTyped (⟨_, hΔ⟩ : CtxCat E₂ ℓ) ((fds f).map pre.sigs)
            (let aux := I₂.auxSorts a
             let I_a := (E₂.get aux.head).block
             let c' := ca.cast aux.nctors_eq.symm
             (I_a.ctors aux.sort c').ordinaryFieldExpr (I₂.auxLevels a ls)
               (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
               (fun g => (fds (g.cast (aux.ctorArity_eq ca).1)).map pre.sigs)
               (f.cast (aux.ctorArity_eq ca).1.symm)) from
        this _ (hlookup η)
      rintro _ rfl
      suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
          I_a₂ = (E₁.get ((E₁.get η).block.auxSorts a).head).block.map pre.sigs →
          RawTyped (⟨_, hΔ⟩ : CtxCat E₂ ℓ) ((fds f).map pre.sigs)
            (let aux := (E₁.get η).block.auxSorts a
             let c' := ca.cast aux.nctors_eq.symm
             (I_a₂.ctors aux.sort c').ordinaryFieldExpr ((E₁.get η).block.auxLevels a ls)
               (((E₁.get η).block.map pre.sigs).auxParams (η.map pre.sigs) a ls
                 (fun p => (ps p).map pre.sigs))
               (fun g => (fds (g.cast (aux.ctorArity_eq ca).1)).map pre.sigs)
               (f.cast (aux.ctorArity_eq ca).1.symm)) from
        this _ (hlookup _)
      rintro _ rfl
      simpa [Subst.map, Fin.append_comp, Ctor.ordinaryFieldExpr, Inductive.auxParams_map,
        Inductive.auxLevels_map, Inductive.map, Ctor.map, Field.map] using hf
    have prf : ∀ f : Fin (ι.auxCtors a ca).ctorNrecFields,
        let I := (E₂.get (η.map pre.sigs)).block
        let aux := I.auxSorts a
        let I_a := (E₂.get aux.head).block
        let c' := ca.cast aux.nctors_eq.symm
        RawTyped (⟨_, hΔ⟩ : CtxCat E₂ ℓ) ((recFds f).map pre.sigs)
          ((I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I.auxLevels a ls)
            (I.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
            (fun g => (fds (g.cast (aux.ctorArity_eq ca).1)).map pre.sigs)
            (f.cast (aux.ctorArity_eq ca).2.symm)) := by
      intro f
      have hf := (ihrecFields f hΔ hR).toRawTyped
      dsimp only at hf ⊢
      rw [RecField.instantiatedType_map] at hf
      suffices ∀ (I₂ : Inductive ζ₂ ι), I₂ = (E₁.get η).block.map pre.sigs →
          RawTyped (⟨_, hΔ⟩ : CtxCat E₂ ℓ) ((recFds f).map pre.sigs)
            (let aux := I₂.auxSorts a
             let I_a := (E₂.get aux.head).block
             let c' := ca.cast aux.nctors_eq.symm
             (I_a.ctors aux.sort c').recursiveFieldExpr I_a aux.head (I₂.auxLevels a ls)
               (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
               (fun g => (fds (g.cast (aux.ctorArity_eq ca).1)).map pre.sigs)
               (f.cast (aux.ctorArity_eq ca).2.symm)) from
        this _ (hlookup η)
      rintro _ rfl
      suffices ∀ (I_a₂ : Inductive ζ₂ ((E₁.get η).block.auxSorts a).containerSig),
          I_a₂ = (E₁.get ((E₁.get η).block.auxSorts a).head).block.map pre.sigs →
          RawTyped (⟨_, hΔ⟩ : CtxCat E₂ ℓ) ((recFds f).map pre.sigs)
            (let aux := (E₁.get η).block.auxSorts a
             let c' := ca.cast aux.nctors_eq.symm
             (I_a₂.ctors aux.sort c').recursiveFieldExpr I_a₂ (aux.head.map pre.sigs)
               ((E₁.get η).block.auxLevels a ls)
               (((E₁.get η).block.map pre.sigs).auxParams (η.map pre.sigs) a ls
                 (fun p => (ps p).map pre.sigs))
               (fun g => (fds (g.cast (aux.ctorArity_eq ca).1)).map pre.sigs)
               (f.cast (aux.ctorArity_eq ca).2.symm)) from
        this _ (hlookup _)
      rintro _ rfl
      simpa [Subst.map, Fin.append_comp, Ctor.recursiveFieldExpr, Inductive.auxParams_map,
        Inductive.auxLevels_map, Inductive.map, Ctor.map] using hf
    have h : RecData (⟨_, hΔ⟩ : CtxCat E₂ ℓ) (η.map pre.sigs) ls u
        (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs)
        (fun t c₁ => (mins t c₁).map pre.sigs) :=
      { block := hE.inductiveWF _, allowed := by simpa [hlookup η] using hallowed,
        param := fun p => (pps p).syntactic, motive := fun t => (pms t).syntactic,
        case := fun t c₁ => (pmins t c₁).syntactic }
    simp only [Env.auxIotaLhs_map, Inductive.auxIotaRhs_map, Env.auxIotaType_map,
      ← hlookup η] at hAuxIota plhs prhs ⊢
    exact RawJudgment.of_typings hAuxIota plhs prhs
      (RawSoundR.auxIota hsoundF hE₀ hI₀ hη h (by simp [hu]) hR
        ⟨fun f => (fds f).map pre.sigs, fun f => (recFds f).map pre.sigs,
          fun f => by
            have h := (pf (f.cast (((E₂.get (η.map pre.sigs)).block.auxSorts a).ctorArity_eq ca).1)).typed
            dsimp only at h
            simpa only [Fin.cast_cast, Fin.cast_eq_self] using h,
          fun f => by
            have h := (prf (f.cast (((E₂.get (η.map pre.sigs)).block.auxSorts a).ctorArity_eq ca).2)).typed
            dsimp only at h
            simpa only [Fin.cast_cast, Fin.cast_eq_self] using h⟩
        (fun p => (pps p).toRawTyped) (fun t => (pms t).toRawTyped) (fun t c₁ => (pmins t c₁).toRawTyped)
        pf prf hAuxIota prhs.toRawTyped)
  | quotDF _ _ _ ihα ihr =>
    have pr := ihr hΔ hR
    simp only [Expr.map.forallE, Expr.map.sort, Expr.map_wk] at pr
    exact RawJudgment.quotDF (ihα hΔ hR) pr
  | quotMkDF _ _ _ _ ihα ihr iha =>
    have pr := ihr hΔ hR
    simp only [Expr.map.forallE, Expr.map.sort, Expr.map_wk] at pr
    exact RawJudgment.quotMkDF (ihα hΔ hR) pr (iha hΔ hR)
  | quotLiftDF _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    have pr := ihr hΔ hR
    have pf := ihf hΔ hR
    have ph := ihh hΔ hR
    simp only [Expr.map.forallE, Expr.map.sort, Expr.map.app, Expr.map.var, Expr.map.ind,
      Expr.map_wk, Expr.appList_cons, Expr.appList_nil, Fin.fun_vecCons,
      Fin.fun_vecEmpty, ← dsimp% Entry.eqHeadNatTrans.naturality_apply,
      ← dsimp% (Env.lookup _).naturality_apply pre] at pr pf ph
    exact RawJudgment.quotLiftDF (ihα hΔ hR) pr (ihβ hΔ hR) pf ph (iha hΔ hR)
  | quotIndDF _ _ _ _ _ _ _ ihα ihr ihβ ihf iha ihresult =>
    have pr := ihr hΔ hR
    have pβ := ihβ hΔ hR
    have pf := ihf hΔ hR
    simp only [Expr.map.forallE, Expr.map.sort, Expr.map.app, Expr.map.var, Expr.map.quot,
      Expr.map.quotMk, Expr.map_wk] at pr pβ pf
    exact RawJudgment.quotIndDF (ihα hΔ hR) pr pβ pf (iha hΔ hR) (ihresult hΔ hR)
  | quotIota _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha _ ihrhs =>
    have pr := ihr hΔ hR
    have pf := ihf hΔ hR
    have ph := ihh hΔ hR
    simp only [Expr.map.forallE, Expr.map.sort, Expr.map.app, Expr.map.var, Expr.map.ind,
      Expr.map_wk, Expr.appList_cons, Expr.appList_nil, Fin.fun_vecCons,
      Fin.fun_vecEmpty, ← dsimp% Entry.eqHeadNatTrans.naturality_apply,
      ← dsimp% (Env.lookup _).naturality_apply pre] at pr pf ph
    exact RawJudgment.quotIota (ihα hΔ hR) pr (ihβ hΔ hR) pf ph (iha hΔ hR)
      (ihrhs hΔ hR)
  | @delta _ _ _ η ls _ _ _ _ ihtype _ =>
    have pT := ihtype hΔ hR
    simp only [Expr.map_wkClosed, Expr.map_instL,
      ← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Entry.defValueNatTrans _).naturality_apply,
      ← dsimp% (Env.lookup _).naturality_apply pre] at pT ⊢
    exact RawJudgment.delta _ (hdef η ls) pT

theorem EnvWF.rawSound (hE : EnvWF E₂) (pre : E₁.as ⟶ E₂.as) :
    RawSound E₂ ℓ pre := by
  induction hk : ζ₁.length using Nat.strong_induction_on generalizing ζ₁ with
  | _ k ih =>
  have hE₁ := hE.comap pre
  have hdef {m : Nat} (η : Head ζ₁ (.const .def m)) (ls : Fin m → Level ℓ) :
      RawJudgment (CtxCat.nil E₂ ℓ) (E₂.get (η.map pre.sigs)).defValue{ls}
        (E₂.get (η.map pre.sigs)).defValue{ls}
        (E₂.get (η.map pre.sigs)).constType{ls} := by
    have ⟨_, _, incl, _, _, hlen, he, hη⟩ := hE₁.def_spec pre η
    have p := ih _ (hlen.trans_eq hk) (incl ≫ pre) rfl (he.instLevel ls) .nil .nil
    simp only [Expr.map_instL] at p
    rw [hη]
    exact p
  have hind {ι : IndSig} (η : Head ζ₁ (.inductive ι)) :
      ∃ (ζ₃ : Sigs) (E₃ : Env ζ₃) (incl : E₃.as ⟶ E₂.as) (I : Inductive ζ₃ ι),
        RawSound E₂ ℓ incl ∧ InductiveBlockWF E₃ I ∧
          (E₂.get (η.map pre.sigs)).block = I.map incl.sigs :=
    have ⟨_, _, incl, I, hlen, _, hI, hb⟩ := hE₁.block_spec pre η
    ⟨_, _, incl ≫ pre, I, ih _ (hlen.trans_eq hk) _ rfl, hI, hb⟩
  cases hE₁ with
  | nil =>
    exact fun {_ _ _ _ _} d => RawSoundR.of_rules hE pre .all hdef hind (fun η => nomatch η) d
  | @snoc ζ₀ sig E₀ entry hE₀ hentry =>
    have hthere {ι : IndSig} (η' : Head ζ₀ (.inductive ι)) :
        ∃ (ζ₃ : Sigs) (E₃ : Env ζ₃) (I₃ : Inductive ζ₃ ι)
          (pre₃ : (E₃.snoc (.inductive I₃)).as ⟶ E₂.as),
          (Head.there η').map pre.sigs = Head.here.map pre₃.sigs ∧
            EnvWF E₃ ∧ InductiveBlockWF E₃ I₃ ∧ RawSoundR E₂ ℓ .noRec pre₃ := by
      have ⟨ζ₃, E₃, I₃, pre₃, hlen, hη, hE₃, hI₃⟩ :=
        hE₀.inductive_prefix_spec (.step .refl ≫ pre) η'
      have hsigs := Env.forget.map_comp (X := E₀.as) (Y := (E₀.snoc entry).as) (Z := E₂.as)
        (.step .refl) pre
      have hmap := ConcreteCategory.congr_hom ((Head.functor _).map_comp
        (Sigs.Prefix.step .refl : ζ₀ ⟶ ζ₀.snoc sig) pre.sigs) η'
      dsimp at hsigs hmap
      have hlt : (ζ₃.snoc (.inductive ι)).length < k := by
        rw [← hk]; exact Nat.lt_succ_of_le hlen
      exact ⟨ζ₃, E₃, I₃, pre₃, by rw [← hη, hsigs]; exact hmap.symm, hE₃, hI₃,
        fun d hΔ hR => ih _ hlt pre₃ rfl (d.mono (fun _ _ _ => trivial)) hΔ hR⟩
    cases entry with
    | «inductive» I₀ =>
      have .«inductive» hI₀ := hentry
      have hsoundF : RawSoundR E₂ ℓ .noRec pre :=
        fun {_ _ _ _ _} d => RawSoundR.of_rules hE pre .noRec hdef hind (fun η k' hk' hK => by
          cases η with
          | here => exact absurd hK (by dsimp [HeadRuleSet.noRec]; exact hk')
          | there η' => exact hthere η') d
      exact fun {_ _ _ _ _} d => RawSoundR.of_rules hE pre .all hdef hind (fun η _ _ _ => by
        cases η with
        | here => exact ⟨ζ₀, E₀, I₀, pre, rfl, hE₀, hI₀, hsoundF⟩
        | there η' => exact hthere η') d
    | _ =>
      exact fun {_ _ _ _ _} d => RawSoundR.of_rules hE pre .all hdef hind (fun η _ _ _ => by
        cases η with
        | there η' => exact hthere η') d

theorem Defeq.rawSoundness (hE : EnvWF E₂) {e₁ e₂ t : Expr ζ₂ ℓ n}
    (hΔ : E₂[Δ] ⊢ ok) (d : E₂[Δ] ⊢ e₁ ≡ e₂ : t) :
    RawJudgment ⟨Δ, hΔ⟩ e₁ e₂ t := by
  convert RawSound.properties (hE.rawSound .refl) hΔ d using 1 <;>
    simp! [dsimp% [CategoryStruct.id] (Expr.functor ℓ n).map_id_apply ζ₂,
      dsimp% [CategoryStruct.id] (Ctx.functor ℓ 0 n).map_id_apply ζ₂]

theorem CtxWF.bottom_admissible (hE : EnvWF E₂) (hΔ : E₂[Δ] ⊢ ok) {Γ : CtxCat E₂ ℓ}
    (σ : Γ ⟶ (⟨Δ, hΔ⟩ : CtxCat E₂ ℓ)) : SourceAdmissible σ fun _ ↦ ⊥ := by
  induction hΔ with
  | nil => exact .nil σ _
  | @snoc _ Δ t hΔ ht ih =>
    have ⟨u, ht⟩ := ht
    have htail := ih (σ ≫ CtxCat.rawProjection ⟨Δ, hΔ⟩ ht)
    exact SourceAdmissible.cons ht σ (fun _ ↦ ⊥) htail ((Defeq.rawSoundness hE hΔ ht).left.ideal _ _ htail)
      ΩLower.isDirected_bot (rawExtend_bottom_payload piLimit_isPayloadStrict _ _)

end Metalean
