/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Inductive.IsStructure

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {maj maj₁ maj₂ : Expr ζ ℓ n}

theorem projTypeWith_hasType
    (hB : InductiveWF E η)
    {f : Fin (ι.ctors s c).nfields}
    {previous : Fin f.val → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hprevious : ∀ prior, E[Γ] ⊢ previous prior :
      projTypeWith (E.get η).block ls ps
        (prior.castLE f.isLt.le)
        fun earlier => previous (earlier.castLE prior.isLt.le)) :
    E[Γ] ⊢ projTypeWith (E.get η).block ls ps f previous :
      .sort (((E.get η).block.ctors s c).ordinary f).level{ls} := by
  have hσ := Ctor.forall_ordinarySubst
    f.isLt.le hps fun prior => by
      simpa [projTypeWith] using hprevious prior
  simpa [projTypeWith] using ((hB.ordinary s c f).instLevel ls).substitution hσ

theorem projTypeWith_congr
    (hB : InductiveWF E η)
    {f : Fin (ι.ctors s c).nfields}
    {previous previous' : Fin f.val → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hprevious : ∀ prior, E[Γ] ⊢ previous prior ≡ previous' prior :
      projTypeWith (E.get η).block ls ps
        (prior.castLE f.isLt.le)
        fun earlier => previous (earlier.castLE prior.isLt.le)) :
    E[Γ] ⊢ projTypeWith (E.get η).block ls ps f previous ≡
      projTypeWith (E.get η).block ls ps f previous' :
        .sort (((E.get η).block.ctors s c).ordinary f).level{ls} := by
  have hpsEq := paramSubstEq hps
  have hfieldsTele := (hB.ordinaryTeleAux s c f.val f.isLt.le).instLevel
    (Q := fun _ => True) ls fun _ => trivial
  have hfullEq := SubstEq.extendFamily hfieldsTele hpsEq fun prior => by
    rw [← Ctx.entry_instL]
    simpa [projTypeWith] using hprevious prior
  have hsource := hB.params.append
    (by simpa using hB.ordinaryTeleAux s c f.val f.isLt.le)
  have hfield := (hB.ordinary s c f).instLevel ls
  rw [Ctx.instL_append] at hfield
  have hsourceInst := hsource.instLevel (Q := fun _ => True) ls fun _ => trivial
  rw [Ctx.instL_append] at hsourceInst
  have hfield := TeleWF.substitution_congr hsourceInst hfullEq hfield
  simpa [projTypeWith] using hfield

structure Projection
    (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (h : (E.get η).block.IsStructure s c)
    (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (maj : Expr ζ ℓ n) : Prop where
  type : E[Γ] ⊢ h.projType η ls ps f maj :
    .sort (((E.get η).block.ctors s c).ordinary f).level{ls}
  result : E[Γ] ⊢ Inductive.motiveResult
        (h.projectionMotives η ls ps f maj (.inl s)) h.indices maj ≡
      h.projType η ls ps f maj :
        .sort (((E.get η).block.ctors s c).ordinary f).level{ls}
  term : E[Γ] ⊢ h.projTerm η ls ps f maj : h.projType η ls ps f maj
  case (other : ι.SortIdx) (otherCtor : Fin (ι.allNctors other)) :
    E[Γ] ⊢ h.projectionCases η ls ps f maj
        (h.projectionMotives η ls ps f maj) other otherCtor :
    E.allCaseFnType η ls ps (h.projectionMotives η ls ps f maj) other otherCtor
  motive (other : ι.SortIdx) : E[Γ] ⊢ h.projectionMotives η ls ps f maj other :
      E.allMotiveType η ls ps (((E.get η).block.ctors s c).ordinary f).level{ls} other
  iota (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (heq : maj = .ctor η s c ls ps fds h.recursive)
      (hfields : ∀ current, E[Γ] ⊢ fds current :
      projTypeWith (E.get η).block ls ps current fun previous =>
        fds (previous.castLE current.isLt.le)) :
    E[Γ] ⊢ h.projTerm η ls ps f
        (.ctor η s c ls ps fds h.recursive) ≡
      fds f :
        h.projType η ls ps f
          (.ctor η s c ls ps fds h.recursive)

variable (h : (E.get η).block.IsStructure s c)
  (hB : InductiveWF E η)
  (f : Fin (ι.ctors s c).nfields)

include h

theorem indices_eq {α : Sort _} (g : Fin (ι.nindices s) → α) : g = h.indices :=
  funext h.no_indices.elim

theorem recursive_eq {α : Sort _} (g : Fin (ι.ctors s c).nrecFields → α) :
    g = h.recursive :=
  funext (h.no_recursive s c).elim

theorem indType :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ (.ind η s ls ps h.indices : Expr ζ ℓ n) :
      .sort (E.get η).block.level{ls} :=
  fun hps => .indDF hps h.no_indices.elim

theorem wkParams
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (p : Fin ι.nparams) :
    E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ (ps p).wk :
      (E.get η).block.paramType ls (fun p => (ps p).wk) p := by
  simpa [Expr.wk] using (hps p).wk (.ind η s ls ps h.indices)

theorem varMajor (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ .var (Fin.last n) :
      .ind η s ls (fun p => (ps p).wk) h.indices := by
  have hΓ' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ ok :=
    hΓ.snoc ⟨_, h.indType hps⟩
  have hv := hΓ'.var (Fin.last n)
  rw [Ctx.get_last, Expr.wk, Expr.wkFrom_ind,
    h.indices_eq fun i => Expr.wkFrom n (h.indices i)] at hv
  exact hv

include hB

theorem projection_spec {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {maj : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps h.indices)
    (f : Fin (ι.ctors s c).nfields) :
    Projection E Γ h η ls ps f maj := by
  have hni := Fin.eq_zero_of_isEmpty h.no_indices
  have hnr := Fin.eq_zero_of_isEmpty (h.no_recursive s c)
  let u := (((E.get η).block.ctors s c).ordinary f).level{ls}
  have himax : Level.imax u u = u := Level.ext fun ν => by simp [Level.eval_imax, Nat.imax_self]
  let ms := h.projectionMotives η ls ps f maj
  let mins := h.projectionCases η ls ps f maj ms
  have hmsDef : ms = h.projectionMotives η ls ps f maj := rfl
  have hminsDef : mins = h.projectionCases η ls ps f maj ms := rfl
  have hbody {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      {t : Expr ζ ℓ m} (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p)
      (ht : E[Δ] ⊢ t : .ind η s ls qs h.indices) :
      E[Δ] ⊢ h.projType η ls qs f t : .sort u := by
    rw [projType_eq_projTypeWith]
    refine projTypeWith_hasType hB hqs fun prior => ?_
    have hp := (projection_spec hΔ hqs ht (prior.castLT (prior.isLt.trans f.isLt))).term
    rw [projType_eq_projTypeWith] at hp
    exact hp
  have hsnoc {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p) :
      E[Δ.snoc (.ind η s ls qs h.indices)] ⊢
        h.projType η ls (fun p => (qs p).wk) f (.var (Fin.last m)) : .sort u :=
    hbody (hΔ.snoc ⟨_, h.indType hqs⟩) (h.wkParams hqs) (h.varMajor hΔ hqs)
  have hbeta {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      {maj' t : Expr ζ ℓ m} (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p)
      (ht : E[Δ] ⊢ t : .ind η s ls qs h.indices) :
      E[Δ] ⊢ .app (h.projectionMotives η ls qs f maj' (.inl s)) t ≡
        h.projType η ls qs f t : .sort u := by
    rw [h.projectionMotives_self]
    have hb := Defeq.beta (h.indType hqs) .sortDF (hsnoc hΔ hqs) ht
      (by simpa [Expr.inst] using Defeq.sortDF)
      ((hsnoc hΔ hqs).substitution (SubstWF.inst hΔ ht.left))
    convert hb using 1
    · simp [Expr.inst, Expr.wk_subst_extend]
    · simp [Expr.inst]
  have hiotaType {m : Nat} {Δ : Ctx ζ ℓ 0 m} {qs : Fin ι.nparams → Expr ζ ℓ m}
      {gds : Fin (ι.ctors s c).nfields → Expr ζ ℓ m} (hΔ : E[Δ] ⊢ ok)
      (hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p)
      (ht : E[Δ] ⊢ .ctor η s c ls qs gds h.recursive :
        .ind η s ls qs h.indices)
      (hgds : ∀ current, E[Δ] ⊢ gds current :
        projTypeWith ((E.get η).block) ls qs current fun previous =>
          gds (previous.castLE current.isLt.le)) :
      E[Δ] ⊢ h.projType η ls qs f (.ctor η s c ls qs gds h.recursive) ≡
        projTypeWith ((E.get η).block) ls qs f
          (fun prior => gds (prior.castLE f.isLt.le)) : .sort u := by
    rw [projType_eq_projTypeWith]
    refine projTypeWith_congr hB hqs fun prior => ?_
    have hp := (projection_spec hΔ hqs ht
      (prior.castLT (prior.isLt.trans f.isLt))).iota gds rfl hgds
    rw [projType_eq_projTypeWith] at hp
    exact hp
  have hT : E[Γ] ⊢ h.projType η ls ps f maj : .sort u := hbody hΓ hps hmaj
  have hmotive : E[Γ] ⊢ ms (.inl s) : E.allMotiveType η ls ps u (.inl s) := by
    rw [hmsDef, Env.allMotiveType_inl, h.projectionMotives_self, h.motiveType_self]
    exact .lamDF (h.indType hps) .sortDF .sortDF (hsnoc hΓ hps) (hsnoc hΓ hps)
  have hms : ∀ target, E[Γ] ⊢ ms target : E.allMotiveType η ls ps u target := fun target => by
    cases target with
    | inr a => exact Fin.elim0 (a.cast h.no_nested)
    | inl target =>
      by_cases ht : target = s
      · subst ht; exact hmotive
      · rw [hmsDef, h.projectionMotives_other η ls ps f maj ht, Env.allMotiveType_inl, Inductive.motiveType]
        have hΔm := hB.allMotiveTele (.inl target) hΓ hps
        have hTwk : E[Γ ++ (E.get η).block.motiveTele η ls ps target] ⊢
            (h.projType η ls ps f maj).wkN (ι.nindices target + 1) : .sort u := by
          simpa using hT.wkN (k := ι.nindices target + 1) (Δ := (E.get η).block.motiveTele η ls ps target)
        have hTwk2 : E[(Γ ++ (E.get η).block.motiveTele η ls ps target).snoc
            ((h.projType η ls ps f maj).wkN (ι.nindices target + 1))] ⊢
            ((h.projType η ls ps f maj).wkN (ι.nindices target + 1)).wk : .sort u :=
          hTwk.wk _
        have hArr : E[Γ ++ (E.get η).block.motiveTele η ls ps target] ⊢
            siblingMotiveBody (h.projType η ls ps f maj) (ι.nindices target + 1) : .sort u := by
          simpa [siblingMotiveBody, himax] using Defeq.forallEDF hTwk hTwk2 hTwk2
        exact Ctx.lam_congr (hΔm.appendCtxWF hΓ) hArr
  have hfieldsTele := hB.ordinaryFieldTele s c hps
  have hΓcase := (hB.allCaseTele (.inl s) c hΓ hps hms).appendCtxWF hΓ
  have hcaseParams := (InductiveWF.caseParams_congr s c (ms := ms) · hps)
  have hcaseOrdinary := (hB.caseOrdinary_typed s c (ms := ms) · hps)
  have hcaseIdx : ((E.get η).block.ctors s c).targetIndex ls
      ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary = h.indices :=
    h.indices_eq _
  have hcaseRec : ((ι.ctors s c).caseRecursive :
      Fin (ι.ctors s c).nrecFields → Expr ζ ℓ
        (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields +
          (ι.ctors s c).nrecFields)) = h.recursive :=
    h.recursive_eq _
  have hcaseMajor : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
      .ctor η s c ls ((ι.ctors s c).caseParams ps)
        (ι.ctors s c).caseOrdinary h.recursive :
      .ind η s ls ((ι.ctors s c).caseParams ps) h.indices := by
    rw [← hcaseRec, ← hcaseIdx]
    exact .ctorDF (recFieldLevels := fun _ => .zero)
      (fun p => (hcaseParams p).left)
      (fun current => (hcaseOrdinary current).left)
      (h.no_recursive s c).elim
      (fun current => hB.ordinaryFieldExpr s c current hcaseParams hcaseOrdinary)
      (h.no_recursive s c).elim
      (.indDF (fun p => (hcaseParams p).left) h.no_indices.elim)
  have hcaseMotive : (((ms (.inl s)).wkN (ι.ctors s c).nfields).wkN
        (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields =
      h.projectionMotives η ls ((ι.ctors s c).caseParams ps) f
        (((maj.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields)
        (.inl s) := by
    simp only [hmsDef, h.projectionMotives_wkN]
    rfl
  have hcaseBeta : E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
      (E.get η).block.caseType η ls ps ms s c ≡
        projTypeWith ((E.get η).block) ls ((ι.ctors s c).caseParams ps) f
          (fun prior => (ι.ctors s c).caseOrdinary (prior.castLE f.isLt.le)) :
        .sort u := by
    rw [Inductive.caseType, Inductive.motiveResult, hcaseMotive,
      Expr.apps_eq_self_of_zero hni, hcaseRec]
    exact (hbeta hΓcase hcaseParams hcaseMajor).trans
      (hiotaType hΓcase hcaseParams hcaseMajor hcaseOrdinary)
  have hcase : E[Γ] ⊢ mins (.inl s) c : E.allCaseFnType η ls ps ms (.inl s) c := by
    rw [hminsDef]
    simp only [projectionCases, ↓reduceDIte]
    exact Ctx.lam_congr hΓcase (.defeqDF hcaseBeta.symm (hcaseOrdinary f))
  have hmins : ∀ target targetCtor, E[Γ] ⊢ mins target targetCtor :
      E.allCaseFnType η ls ps ms target targetCtor :=
    fun target targetCtor => by
      cases target with
      | inr a => exact Fin.elim0 (a.cast h.no_nested)
      | inl target =>
        by_cases ht : target = s
        · subst ht
          obtain rfl := h.ctor_unique targetCtor
          exact hcase
        · rw [hminsDef, h.projectionCases_other η ls ps ms f maj ht targetCtor, Env.allCaseFnType_inl,
            Inductive.caseFnType]
          have hΔc := hB.allCaseTele (.inl target) targetCtor hΓ hps hms
          have hΓc := hΔc.appendCtxWF hΓ
          let nf := (ι.ctors target targetCtor).nfields
          let nr := (ι.ctors target targetCtor).nrecFields
          let Tc := (((h.projType η ls ps f maj).wkN nf).wkN nr).wkN nr
          have hTc : E[Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor] ⊢ Tc : .sort u := by
            have h1 := ((hT.wkN (Δ := ((E.get η).block.ctors target targetCtor).ordinaryFieldTele η ls ps)).wkN
              (Δ := ((E.get η).block.ctors target targetCtor).recursiveFieldTeleAux (E.get η).block η ls
                (fun i => (ps i).wkN nf) (Expr.boundVars n nf 0) nr (le_refl _))).wkN
              (Δ := ((E.get η).block.ctors target targetCtor).ihTele η ls ps ms)
            simpa [Inductive.caseTele, Ctor.fieldTele, Tele.append_assoc, Tc, nf, nr] using h1
          have hTcWk : E[(Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor).snoc Tc] ⊢
              Tc.wk : .sort u :=
            hTc.wk Tc
          have hvar : E[(Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor).snoc Tc] ⊢
              .var (Fin.last _) : Tc.wk := by
            have hΓc' : E[(Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor).snoc Tc] ⊢ ok :=
              hΓc.snoc ⟨_, hTc⟩
            simpa [Ctx.get_last, Expr.wk] using hΓc'.var (Fin.last _)
          have hid : E[Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor] ⊢
              siblingCaseBody (h.projType η ls ps f maj) nf nr : .forallE Tc Tc.wk :=
            Defeq.lamDF hTc hTcWk hTcWk hvar hvar
          have hcpT := (InductiveWF.caseParams_congr target targetCtor (ms := ms) · hps)
          have hcoT := (hB.caseOrdinary_typed target targetCtor (ms := ms) · hps)
          have hσord := Ctor.forall_ordinarySubst le_rfl hcpT hcoT
          have hidxT : ∀ i : Fin (ι.nindices target),
              E[Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor] ⊢
                ((E.get η).block.ctors target targetCtor).targetIndex ls
                  ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary i :
                (E.get η).block.indexType ls target ((ι.ctors target targetCtor).caseParams ps)
                  (((E.get η).block.ctors target targetCtor).targetIndex ls
                    ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary) i :=
            fun i => hB.targetIndex target targetCtor i hσord
          have hctorT : E[Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor] ⊢
              .ctor η target targetCtor ls ((ι.ctors target targetCtor).caseParams ps)
                (ι.ctors target targetCtor).caseOrdinary (ι.ctors target targetCtor).caseRecursive :
              .ind η target ls ((ι.ctors target targetCtor).caseParams ps)
                (((E.get η).block.ctors target targetCtor).targetIndex ls
                  ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary) :=
            .ctorDF (recFieldLevels := fun _ => .zero)
              (fun p => (hcpT p).left)
              (fun current => (hcoT current).left)
              (h.no_recursive target targetCtor).elim
              (fun current => hB.ordinaryFieldExpr target targetCtor current hcpT hcoT)
              (h.no_recursive target targetCtor).elim
              (.indDF (fun p => (hcpT p).left) hidxT)
          have hΔmT := hB.allMotiveTele (.inl target) hΓc hcpT
          have hTcM : E[(Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor) ++
              (E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target] ⊢
              siblingMotiveBody Tc (ι.nindices target + 1) : .sort u := by
            have hw1 : E[(Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor) ++
                (E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target] ⊢
                Tc.wkN (ι.nindices target + 1) : .sort u := by
              simpa using hTc.wkN (k := ι.nindices target + 1) (Δ := (E.get η).block.motiveTele η ls
                ((ι.ctors target targetCtor).caseParams ps) target)
            have hw2 : E[((Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor) ++
                (E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target).snoc
                (Tc.wkN (ι.nindices target + 1))] ⊢
                (Tc.wkN (ι.nindices target + 1)).wk : .sort u :=
              hw1.wk _
            simpa [siblingMotiveBody, himax] using Defeq.forallEDF hw1 hw2 hw2
          let xsT : Fin (ι.nindices target + 1) → Expr ζ ℓ (n + nf + nr + nr) :=
            Fin.snoc
              (((E.get η).block.ctors target targetCtor).targetIndex ls
                ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary)
              (.ctor η target targetCtor ls ((ι.ctors target targetCtor).caseParams ps)
                (ι.ctors target targetCtor).caseOrdinary (ι.ctors target targetCtor).caseRecursive)
          have hxsT : ∀ p : Fin (ι.nindices target + 1),
              E[Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor] ⊢ xsT p :
                (((E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target).entry
                  (by omega) (by omega)).subst
                  (Fin.append Subst.id fun prev : Fin p.val => xsT (prev.castLE p.isLt.le)) := by
            intro p
            refine Fin.lastCases ?_ ?_ p
            · simp only [Inductive.motiveTele, Ctx.entry, Fin.val_last, ↓reduceDIte]
              have hxsLast : xsT (Fin.last (ι.nindices target)) =
                  .ctor η target targetCtor ls ((ι.ctors target targetCtor).caseParams ps)
                    (ι.ctors target targetCtor).caseOrdinary (ι.ctors target targetCtor).caseRecursive :=
                Fin.snoc_last _ _
              rw [hxsLast]
              have hsubInd : (Expr.ind η target ls
                  (fun q => (((ι.ctors target targetCtor).caseParams ps) q).wkN (ι.nindices target))
                  (fun i => .var ⟨n + nf + nr + nr + i.val, by omega⟩)).subst
                  (Fin.append Subst.id fun prev : Fin (ι.nindices target) =>
                    xsT (prev.castLE (Nat.le_succ _))) =
                  .ind η target ls ((ι.ctors target targetCtor).caseParams ps)
                    (((E.get η).block.ctors target targetCtor).targetIndex ls
                      ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary) := by
                simp only [Expr.subst_ind, Expr.subst_var]
                congr 1
                · funext q
                  rw [Expr.wkN_eq_rename, Expr.rename_subst]
                  have hc : Subst.precomp (Fin.append Subst.id fun prev : Fin (ι.nindices target) =>
                      xsT (prev.castLE (Nat.le_succ _))) (Ren.wkN (ι.nindices target)) = Subst.id := by
                    funext v; simp [Subst.precomp, Ren.wkN, Fin.append_left]
                  rw [hc, Expr.subst_id]
                · funext i
                  have hv : (⟨n + nf + nr + nr + i.val, by omega⟩ : Fin (n + nf + nr + nr + ι.nindices target)) =
                      Fin.natAdd (n + nf + nr + nr) i := rfl
                  rw [hv, Fin.append_right]
                  change xsT i.castSucc = _
                  simp only [xsT, Fin.snoc_castSucc]
              rw [hsubInd]
              exact hctorT
            · intro i
              simp only [Inductive.motiveTele, Ctx.entry, Fin.val_castSucc,
                Nat.add_left_cancel_iff, i.isLt.ne, ↓reduceDIte]
              have hxsCast : xsT i.castSucc =
                  ((E.get η).block.ctors target targetCtor).targetIndex ls
                    ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary i :=
                Fin.snoc_castSucc _ _ i
              rw [hxsCast]
              have hidxEnt : ((E.get η).block.indexTele ls target ((ι.ctors target targetCtor).caseParams ps)).entry
                  (p := n + nf + nr + nr + i.val) (by omega) (by omega) =
                  (((E.get η).block.indices target).proj i){ls}.subst
                    (Fin.append (fun p => (((ι.ctors target targetCtor).caseParams ps) p).wkN i.val)
                      (Expr.boundVars (n + nf + nr + nr) i.val 0)) := by
                unfold Inductive.indexTele
                rw [Ctx.entry_substN _ _ _ i.val (by omega) (by omega) (by omega) (by omega),
                  ← Ctx.entry_instL, Subst.liftN_eq_append, Ctx.proj_eq_entry]
              rw [hidxEnt, Expr.subst_subst]
              have hsubIdx : Subst.comp
                  (Fin.append (fun p => (((ι.ctors target targetCtor).caseParams ps) p).wkN i.val)
                    (Expr.boundVars (n + nf + nr + nr) i.val 0))
                  (Fin.append Subst.id fun prev : Fin i.val => xsT (prev.castLE i.castSucc.isLt.le)) =
                  Fin.append ((ι.ctors target targetCtor).caseParams ps)
                    (fun prev : Fin i.val =>
                      ((E.get η).block.ctors target targetCtor).targetIndex ls
                        ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary
                        (prev.castLE i.isLt.le)) := by
                funext v
                cases v using Fin.addCases with
                | left p =>
                  simp only [Subst.comp, Fin.append_left]
                  rw [Expr.wkN_eq_rename, Expr.rename_subst]
                  have hc : Subst.precomp
                      (Fin.append Subst.id fun prev : Fin i.val => xsT (prev.castLE i.castSucc.isLt.le))
                      (Ren.wkN i.val) = Subst.id := by
                    funext w; simp [Subst.precomp, Ren.wkN, Fin.append_left]
                  rw [hc, Expr.subst_id]
                | right prev =>
                  simp only [Subst.comp, Fin.append_right, Expr.boundVars, Expr.subst_var,
                    Fin.castAdd_zero, Fin.cast_refl, id_eq]
                  rw [Fin.append_right]
                  change xsT (prev.castLE i.isLt.le).castSucc = _
                  simp only [xsT, Fin.snoc_castSucc]
              rw [hsubIdx]
              exact hidxT i
          have hcaseMotiveOther :
              (((ms (.inl target)).wkN nf).wkN nr).wkN nr =
                Ctx.lam (siblingMotiveBody Tc (ι.nindices target + 1))
                  ((E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target) := by
            rw [hmsDef, h.projectionMotives_wkN, h.projectionMotives_wkN, h.projectionMotives_wkN,
              h.projectionMotives_other η ls _ f _ ht]
            congr 1
            have hTcEq : h.projType η ls
                (fun param => (((ps param).wkN nf).wkN nr).wkN nr) f (((maj.wkN nf).wkN nr).wkN nr) = Tc := by
              simp only [Tc, Expr.wkN_eq_subst, projType_subst]
            rw [hTcEq]
          have hcaseBetaOther :
              E[Γ ++ (E.get η).block.caseTele η ls ps ms target targetCtor] ⊢
                (E.get η).block.caseType η ls ps ms target targetCtor ≡ .forallE Tc Tc.wk : .sort u := by
            rw [Inductive.caseType, Inductive.motiveResult, hcaseMotiveOther]
            have happs :
                ((Ctx.lam (siblingMotiveBody Tc (ι.nindices target + 1))
                  ((E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target)).apps
                  (((E.get η).block.ctors target targetCtor).targetIndex ls
                    ((ι.ctors target targetCtor).caseParams ps) (ι.ctors target targetCtor).caseOrdinary)).app
                  (.ctor η target targetCtor ls ((ι.ctors target targetCtor).caseParams ps)
                    (ι.ctors target targetCtor).caseOrdinary (ι.ctors target targetCtor).caseRecursive) =
                (Ctx.lam (siblingMotiveBody Tc (ι.nindices target + 1))
                  ((E.get η).block.motiveTele η ls ((ι.ctors target targetCtor).caseParams ps) target)).apps xsT := by
              rw [Expr.apps_last]
              simp [xsT]
            rw [happs]
            simpa [siblingMotiveBody_subst_append] using Ctx.lam_applyFamily hΓc hΔmT hxsT hTcM
          exact Ctx.lam_congr hΓc (.defeqDF hcaseBetaOther.symm hid)
  have hresult : E[Γ] ⊢ Inductive.motiveResult (ms (.inl s)) h.indices maj ≡
        h.projType η ls ps f maj : .sort u := by
    rw [Inductive.motiveResult, hmsDef, Expr.apps_eq_self_of_zero hni]
    exact hbeta hΓ hps hmaj
  have hresultTy : E[Γ] ⊢ Inductive.motiveResult (ms (.inl s)) h.indices maj : .sort u :=
    hB.motiveResult_congr (.inl s) hΓ (fun p => (hps p).left)
      (hms (.inl s)).left h.no_indices.elim hmaj.left
  have hterm : E[Γ] ⊢ h.projTerm η ls ps f maj :
      h.projType η ls ps f maj := by
    rw [h.projTerm_eq_recr]
    exact .defeqDF hresult (.recrDF (h.recAllowed_field ls f)
      (fun p => (hps p).left) (fun target => (hms target).left)
      (fun target targetCtor => (hmins target targetCtor).left)
      h.no_indices.elim hmaj.left hresultTy)
  refine ⟨hresult.right, hresult, hterm, hmins, hms, ?_⟩
  intro fds rfl hfields
  have htargetIdx : (fun i =>
      ((E.get η).block.ctors s c).targetIndex ls ps fds i) = h.indices :=
    h.indices_eq _
  have htypeIota : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds h.recursive ≡
        h.projType η ls ps f (.ctor η s c ls ps fds h.recursive) : .sort u := by
    simpa [Inductive.iotaType, htargetIdx] using hresult
  have hlhs : E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds h.recursive :
      (E.get η).block.iotaType η ls ps ms s c fds h.recursive := by
    have ht := Defeq.defeqDF htypeIota.symm hterm
    rw [h.projTerm_eq_recr, ← htargetIdx] at ht
    exact ht
  have hbodyOrd : E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps] ⊢
      Expr.boundVars n (ι.ctors s c).nfields 0 f :
        projTypeWith ((E.get η).block) ls
          (fun p => (ps p).wkN (ι.ctors s c).nfields) f
          (fun previous => Expr.boundVars n (ι.ctors s c).nfields 0
            (previous.castLE f.isLt.le)) := by
    have hv := hB.boundOrdinarySubstWF s c hps (Fin.natAdd ι.nparams f)
    rw [Ctx.get_subst _ _ _ _ (by omega) rfl, ← Ctx.entry_instL,
      Ctx.entry_append_right (E.get η).block.params _ (by omega) (by simp)
        (by omega)] at hv
    simpa [projTypeWith] using hv
  have hrhsEq : E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds h.recursive ≡ fds f :
      projTypeWith ((E.get η).block) ls ps f fun previous =>
        fds (previous.castLE f.isLt.le) := by
    have happly := Ctx.lam_applyFamily hΓ hfieldsTele
      (fun current => by
        unfold Ctor.ordinaryFieldTele Ctor.ordinaryFieldTeleAux
        rw [Ctx.entry_substN ps _ _ current.val (by omega) (by omega) (by omega)
            (by omega), ← Ctx.entry_instL]
        simpa [projTypeWith] using hfields current) hbodyOrd
    rw [Inductive.iotaRhs, hminsDef, h.projectionCases_self,
      Expr.apps_eq_self_of_zero hnr, Expr.apps_eq_self_of_zero hnr]
    simpa [Expr.boundVars] using happly
  have htypeToOrd := htypeIota.trans (hiotaType hΓ hps hmaj hfields)
  have hiota := Defeq.iota (h.recAllowed_field ls f) hps hms hmins
    (fun current => by simpa [projTypeWith] using hfields current)
    (h.no_recursive s c).elim htypeToOrd.left hlhs
    (.defeqDF htypeToOrd.symm hrhsEq.left)
  rw [h.projTerm_eq_recr, ← htargetIdx]
  exact .defeqDF htypeIota (hiota.trans (.defeqDF htypeToOrd.symm hrhsEq))
termination_by f.val

theorem projTerm_hasType :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps h.indices →
    E[Γ] ⊢ h.projTerm η ls ps f maj :
      h.projType η ls ps f maj :=
  fun hΓ hps hmaj => (h.projection_spec hB hΓ hps hmaj f).term

theorem projTerm_generic :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ.snoc (.ind η s ls ps h.indices)] ⊢
      h.projTerm η ls (fun p => (ps p).wk) f (.var (Fin.last n)) :
      h.projType η ls (fun p => (ps p).wk) f (.var (Fin.last n)) :=
  fun hΓ hps =>
    h.projTerm_hasType hB f (hΓ.snoc ⟨_, h.indType hps⟩) (h.wkParams hps) (h.varMajor hΓ hps)

theorem projTerm_substCongr {m : Nat} {Δ : Ctx ζ ℓ 0 m}
    {β₁ β₂ : Subst ζ ℓ n m} {maj₁ maj₂ : Expr ζ ℓ m} :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Δ] ⊢ β₁ ≡ β₂ ⊣ Γ →
    E[Δ] ⊢ maj₁ ≡ maj₂ :
      .ind η s ls (fun p => (ps p).subst β₁) h.indices →
    E[Δ] ⊢ h.projTerm η ls (fun p => (ps p).subst β₁) f maj₁ ≡
      h.projTerm η ls (fun p => (ps p).subst β₂) f maj₂ :
      h.projType η ls (fun p => (ps p).subst β₁) f maj₁ := by
  intro hΓ hps hβ hmaj
  have hΓ' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ ok :=
    hΓ.snoc ⟨_, h.indType hps⟩
  have hξ : E[Δ] ⊢ β₁.extend maj₁ ≡ β₂.extend maj₂ ⊣
      Γ.snoc (.ind η s ls ps h.indices) := by
    refine hβ.extend ?_
    rw [Expr.subst_ind, h.indices_eq fun i => Expr.subst β₁ (h.indices i)]
    exact hmaj
  simpa [Expr.wk_subst_extend] using
    Defeq.substitution_congr hΓ' hξ (h.projTerm_generic hB f hΓ hps)

theorem projTerm_congr :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ h.indices →
    E[Γ] ⊢ h.projTerm η ls ps₁ f maj₁ ≡ h.projTerm η ls ps₂ f maj₂ :
      h.projType η ls ps₁ f maj₁ := by
  intro hps hmaj
  have hparams := hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{ls}] ⊢ ok := by
    simpa using hparams.appendCtxWF (Γ := .nil) .nil
  have hgeneric : ∀ p : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ Expr.var p :
        (E.get η).block.paramType ls (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p := by
    intro p
    have hvar := hΓ₀.var p
    rw [← Ctx.get_instL] at hvar
    rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
    exact hvar
  exact h.projTerm_substCongr hB f hΓ₀ hgeneric (Inductive.paramSubstEq hps) hmaj

theorem projType_congr :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ h.indices →
    E[Γ] ⊢ h.projType η ls ps₁ f maj₁ ≡ h.projType η ls ps₂ f maj₂ typ := by
  intro hps hmaj
  have hfields : ∀ current : Fin (ι.ctors s c).nfields,
      E[Γ] ⊢ h.projTerm η ls ps₁ current maj₁ ≡ h.projTerm η ls ps₂ current maj₂ :
        (((E.get η).block.ctors s c).ordinary current).type{ls}.subst
          (Fin.append ps₁ fun prior : Fin current.val =>
            h.projTerm η ls ps₁ (prior.castLE current.isLt.le) maj₁) := by
    intro current
    have hcongr := h.projTerm_congr hB current hps hmaj
    rwa [projType_eq] at hcongr
  have heq := hB.ordinaryFieldExpr_congr s c f hps (fun g _ => hfields g)
  rw [projType_eq, projType_eq]
  exact .ofDefEq heq

theorem rebuildTerm_hasType (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps h.indices →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is := by
  intro hΓ hps hmaj
  have hfields : ∀ f, E[Γ] ⊢ h.projTerm η ls ps f maj :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val =>
          h.projTerm η ls ps (previous.castLE f.isLt.le) maj) := by
    intro f
    have hf := h.projTerm_hasType hB f hΓ hps hmaj
    rw [projType_eq_projTypeWith] at hf
    exact hf
  have hrebuild := Defeq.ctorDF
    (recFds₁ := h.recursive) (recFds₂ := h.recursive)
    (recFieldLevels := (h.no_recursive s c).elim)
    hps hfields (h.no_recursive s c).elim
    (fun f => hB.ordinaryFieldExpr s c f hps hfields)
    (h.no_recursive s c).elim
    (Defeq.indDF hps h.no_indices.elim)
  have hindices : ((E.get η).block.ctors s c).targetIndex ls ps
      (h.projTerm η ls ps · maj) = is :=
    funext h.no_indices.elim
  rw [hindices] at hrebuild
  exact hrebuild

theorem projTerm_ctor (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ .ctor η s c ls ps fds h.recursive :
      .ind η s ls ps h.indices →
    (∀ current, E[Γ] ⊢ fds current :
      projTypeWith ((E.get η).block) ls ps current fun previous =>
        fds (previous.castLE current.isLt.le)) →
    E[Γ] ⊢ h.projTerm η ls ps f (.ctor η s c ls ps fds h.recursive) ≡ fds f :
      h.projType η ls ps f (.ctor η s c ls ps fds h.recursive) :=
  fun hΓ hps hmaj => (h.projection_spec hB hΓ hps hmaj f).iota fds rfl

end Metalean.Inductive.IsStructure
