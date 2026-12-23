import LeapRefinement.Host.Twin.Bodies.L016_1
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD
import SessionTheory.ListLemmas

/-!
# Batch D: `projection_type_loop0_loop0`, `projection_type_loop0`, and `projection_type`

Proves step preservation on `Proof.Core` for all 3 `projection_type` components:
- `nbe.Engine.projection_type_loop0_loop0` (`ProjTypeLoop0Loop0Spec`),
- `nbe.Engine.projection_type_loop0` (`ProjTypeLoop0Spec`),
- `nbe.Engine.projection_type` (`ProjTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Models

namespace Layered.Nbe.Physical

private theorem range_next_u32_spec {iter iter' : core.ops.range.Range U32} {o : Option U32}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .U32)
    (cloneInst := core.clone.CloneU32)
    (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepU32 iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

private theorem piRep_lift_origin {W G} {Δ : Ctx} {R pi P o₁ o₂}
    (hpi : PiRep W G R pi P o₁) (href : o₁.Refines o₂) :
    PiRep W G R pi P o₂ := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    refine ⟨σ, henv, rfl, huE.trans href, ?_, ?_⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfd hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfb hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans href⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans href⟩

private theorem piRep_mono_post {W G1 G2 Δ en1 en2 pi P o}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hpi : PiRep W G1 (EngineRd en1) pi P o) :
    PiRep W G2 (EngineRd en2) pi P o := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    exact ⟨σ, henv.mono hp.ext, rfl, by rw [hp.ghost.envOrigin henv]; exact huE, hfd, hfb⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩

private theorem spineHandles_mono_pt {R R' : Rd} (hx : StoreExtends R R') {sp : U32} {vs : List nbe.V}
    (h : SpineHandles R sp vs) : SpineHandles R' sp vs := by
  obtain ⟨nd, hnd, hlen, hat⟩ := h
  exact ⟨nd, hx.spines _ _ hnd, hlen, fun k hk => hx.spine_args _ _ (hat k hk)⟩

private theorem spine_forall2_pt {R : Rd} {sp : U32} {args : List CVal} {vs : List nbe.V}
    (hsp : Reads R .spine sp args) (hbvs : SpineHandles R sp vs) :
    List.Forall₂ (ReadsVal R) vs args := by
  cases hsp with
  | @spine _ nd0 vs0 _ hnd0 hvs0 hlen0 hall0 hreads0 =>
    obtain ⟨nd1, hnd1, hlen1, ha1⟩ := hbvs
    have hndEq : nd1 = nd0 := Option.some.inj (hnd1.symm.trans hnd0)
    subst hndEq
    have hvsEq : vs = vs0 := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < vs.length
      · have hk0 : k < vs0.length := by omega
        have h1 := ha1 k hk
        have h2 := hall0 k hk0
        have hEq : vs[k]'hk = vs0[k]'hk0 := Option.some.inj (h1.symm.trans h2)
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk0, hEq]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [hvsEq]
    exact List.forall₂_iff_get.mpr ⟨by omega, fun k hk1 hk2 => hreads0 k hk1⟩

private theorem pi_uses_binder_avoids {W G Δ en en' pi P o uses}
    (hinv : Inv W G Δ en) (hpi : PiRep W G (EngineRd en) pi P o)
    (h : nbe.Engine.pi_uses_binder en pi = ok (uses, en')) :
    en' = en ∧ (uses = false → PiAvoids W P) := by
  obtain ⟨heq, hmatch⟩ := pi_uses_binder_spec hinv h
  refine ⟨heq, fun hf => ?_⟩
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, _, rfl, _, _, _⟩ := hpi
    exact hmatch hf
  | Closure p env1 b =>
    obtain ⟨d, σ, _, _, rfl, _, _⟩ := hpi
    exact hmatch hf
  | Value p =>
    obtain ⟨d, D, env1, σ, b, _, hpR, rfl, _, _⟩ := hpi
    exact hmatch _ hpR hf

private theorem projectionFields_prepend {W : World} {G₁ G₂ G₃ G₄ : Ghost} {Δ : Ctx}
    {self₁ self₂ self₃ out : nbe.Engine} {o : LocalOrigin} {field : nbe.V}
    {a P fieldVal T₀ T' T₂ : CVal} {n i : U32} {start next : Nat}
    {tcNext : TyCode}
    (advance : next = start + 1) (bound : start < i.val) (pi : IsPi P)
    (first : EnginePost W G₁ Δ self₁ self₂ G₂) (second : EnginePost W G₂ Δ self₂ self₃ G₃)
    (tail : EnginePost W G₃ Δ self₃ out G₄)
    (whnf : Evidence W G₁.locals o (.whnf T₀ P))
    (tyEv : TyEvalEv W G₄.locals o tcNext T')
    (bridge : ∀ T value, LocalTable.Grows G₃.locals T →
      TyEvalEv W T (o.join (G₂.handles.val field)) tcNext value →
      ∀ context, FrameCurrent context T → o.Allows context → Derives W context (.inst P fieldVal value))
    (fieldKind : Evidence W G₂.locals o (.project a n start fieldVal) ∨
      (fieldVal = .unused ∧ PiAvoids W P))
    (fields : Evidence W G₄.locals o (.projFields a n next i.val T' T₂)) :
    Evidence W G₄.locals o (.projFields a n start i.val T₀ T₂) := by
  have grow₂ := (second.ghost.trans tail.ghost second.ext).locals
  have grow₁ := (first.ghost.trans (second.ghost.trans tail.ghost second.ext) first.ext).locals
  have eval : TyEvalEv W G₄.locals (o.join (G₂.handles.val field)) tcNext T' :=
    tyEv.mono_origin (fun _ allows => LocalOrigin.join_allows_left allows)
  have instantiate := bridge G₄.locals T' tail.ghost.locals eval
  intro context current allows
  have startWhnf := Evidence.mono_locals grow₁ whnf context current allows
  have rest : Derives W context (.projFields a n (start + 1) i.val T' T₂) :=
    advance ▸ fields context current allows
  rcases fieldKind with project | ⟨rfl, avoids⟩
  · exact .projFieldsUses bound startWhnf pi
      (Evidence.mono_locals grow₂ project context current allows)
      (instantiate context current allows) rest
  · exact .projFieldsAvoids bound startWhnf pi avoids (instantiate context current allows) rest

/-- Batch D step theorem for `nbe.Engine.projection_type_loop0_loop0` on `Proof.Core`. -/
theorem projection_type_loop0_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Loop0Spec W (Proof.Core.projection_type_loop0_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type_loop0_loop0.eq_body]
  intro G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
    i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
    s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 s10 s11 s12 e3 c3
    a A tc o out hinv hsR hle hend htyR haBel hABel htcBel hoA hsUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.projection_type_loop0_loop0.body] at hcall
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_u32_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨b7, self2⟩, hpub, hcall⟩ := bind_eq_ok hcall
        have ⟨hself2, hpubFalse⟩ := pi_uses_binder_avoids hp1.inv hpiR_o hpub
        subst self2
        obtain ⟨s13, hs13, hcall⟩ := bind_eq_ok hcall
        obtain ⟨s14, hs14, hcall⟩ := bind_eq_ok hcall
        have hs13Spec :
            (∃ G2 self2' field fieldVal, s13 = .inl (self2', iter1, field) ∧
              EnginePost W G1 Δ self1 self2' G2 ∧
              ReadsVal (EngineRd self2') field fieldVal ∧
              ScopedBy (fun k => a.Below k ∧ A.Below k) fieldVal ∧
              UsableBy o (G2.handles.val field) ∧
              (Evidence W G2.locals o (.project a n iter.start.val fieldVal) ∨
               (fieldVal = .unused ∧ PiAvoids W P))) ∨
            (∃ G2 rErr self2', s13 = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2' err) := by
          cases b7 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs13
            cases Result.ok_injective hs13
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, hpubFalse rfl⟩⟩
          | true =>
            simp only [↓reduceIte] at hs13
            obtain ⟨⟨r1, self3⟩, hproj, hs13⟩ := bind_eq_ok hs13
            have hsUs1 : UsableBy o (G1.handles.val s) := by
              rw [hp1.ghost.valOrigin hsR]; exact hsUs
            obtain ⟨G2, hp2, hprojOut⟩ := hc.project hp1.inv hsR1
              (hp1.sameD ▸ haBel) (hsUs1 Δ hoA) hproj
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs13
              exact .inr ⟨G2, .Err e1, self3, rfl, hp2, e1, rfl, hprojOut⟩
            | Ok fvH =>
              cases Result.ok_injective hs13
              obtain ⟨fv, hfvR, hscFv, huFv, hevFv⟩ := hprojOut
              exact .inl ⟨G2, self3, fvH, fv, rfl, hp2, hfvR, fun k hk => hscFv k hk.1,
                huFv.trans hsUs1, .inl (fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs1 Δ' hΔ'))⟩
        rcases hs13Spec with ⟨G2, self2', field, fieldVal, rfl, hp2, hfvR, hscFv, huFv, hfieldKind⟩ |
            ⟨G2, rErr, self2', rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨r1, self4⟩, hpia, hs14⟩ := bind_eq_ok hs14
          have hpiR2 := piRep_mono_post hp2 hpiR_o
          obtain ⟨G3, hp3, hpiaOut⟩ := hc.pi_apply hp2.inv hpiR2 hfvR
            (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
            (hp12.sameD ▸ hscFv en.d.val ⟨haBel, hABel⟩) hoA (huFv Δ hoA) hpia
          have hp13 := hp12.trans hp3
          cases r1 with
          | Err e5 =>
            cases Result.ok_injective hs14
            cases Result.ok_injective hcall
            exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl, hpiaOut⟩,
                   fun _ _ heq => nomatch heq⟩
          | Ok tyNext =>
            cases Result.ok_injective hs14
            obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
            have hjoinRef : (o.join (G2.handles.val field)).Refines o := by
              intro Δ' hΔ'
              exact (LocalOrigin.join_allows_refines hΔ' (huFv Δ' hΔ')).1
            have hsUs3 : UsableBy o (G3.handles.val s) := by
              rw [hp13.ghost.valOrigin hsR]; exact hsUs
            have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
              htcNextBel k (hscP k (htcBel k haK hAK)) (hscFv k ⟨haK, hAK⟩)
            have hrec := hc.projection_type_loop0_0 hp3.inv (hsR.mono hp13.ext)
              (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend) htcNextR
              (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) htcNextBelFull hoA hsUs3
              (htyNextUs.trans hjoinRef) htyNextA hcall
            refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
            · obtain ⟨G4, hp4, err, herr⟩ := hrec.1 r en' heq
              exact ⟨G4, hp13.trans hp4, err, herr⟩
            · obtain ⟨G4, τ, T', T2, P2, hp4, hvalR, hscτ, huτ, htyEv', hpfEv, hwh2, hpi2, hdom2⟩ :=
                hrec.2 valOut enOut heq
              have hp14 := hp13.trans hp4
              have hg14 := ((hp2.trans hp3).ghost.trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
              have htyEv0_4 := htyEv0_o.mono_locals hg14
              exact ⟨G4, τ, T0, T2, P2, hp14, hvalR, hscτ, huτ, htyEv0_4,
                projectionFields_prepend hiter1Start (hend ▸ hlt) hpiR_o.isPi hp2 hp3 hp4
                  hwh0_o htyEv' (fun T value grow eval current frame allows =>
                    hinstBridge T value grow eval current frame (hjoinRef current allows)) hfieldKind hpfEv,
                hwh2, hpi2, hdom2⟩
        · cases Result.ok_injective hs14
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, err, rfl, hf_hp2⟩,
                 fun _ _ heq => nomatch heq⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    have hstartEq : iter.start.val = i.val := by rw [hend] at hge; omega
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, hdom, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA hdom
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e1, rfl, hdomOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok valT =>
          obtain ⟨τ, hτR, hscτ, huτ, hevDom⟩ := hdomOut
          cases Result.ok_injective hcall
          refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
          cases heq
          exact ⟨G2, τ, T0, T0, P, hp12, hτR,
            fun k hk => hscτ k (hscP k (htcBel k hk.1 hk.2)), huτ,
            htyEv0_o.mono_locals hp2.ghost.locals,
            fun _ _ _ => hstartEq ▸ .projFieldsDone,
            Evidence.mono_locals hp2.ghost.locals hwh0_o, hpiR_o.isPi, hevDom⟩

/-- Batch D step theorem for `nbe.Engine.projection_type_loop0` on `Proof.Core`. -/
theorem projection_type_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Spec W (Proof.Core.projection_type_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type_loop0.eq_body]
  intro G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
    i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
    s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2
    a A sargs vs tc o out hinv hsR hsp hbvs hspNd hle hend htyR haBel hABel hsargsBel htcBel
    hoA hsUs hargUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.projection_type_loop0.body] at hcall
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hparamsLen⟩ := hspNd
  have ⟨nd', hnd', hvsLen, hargsAt⟩ := hbvs
  have hndEq : nd' = nd := Option.some.inj (hnd'.symm.trans hnd)
  subst nd'
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs sargs := spine_forall2_pt hsp hbvs
  have hsargsLen : sargs.length = params.val := by
    rw [← hforAll.length_eq, hvsLen, hparamsLen]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i6, hi6, hcall⟩ := bind_eq_ok hcall
    obtain ⟨ap, hap, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    have hposVs : iter.start.val < vs.length := by rw [hvsLen, ← hparamsLen, ← hend]; exact hlt
    have hi6Val : i6.val = start.val + iter.start.val := by
      rw [← Result.ok_injective hi6]
      apply usize_wrapping_add_val
      have hentry := (List.getElem?_eq_some_iff.mp (hargsAt iter.start.val hposVs)).1
      change nd.start.val + iter.start.val < en.s.spine_args.val.length at hentry
      rw [hstart]
      exact (Nat.le_of_lt hentry).trans en.s.spine_args.slice.property
    have hposArgs : iter.start.val < sargs.length := by rw [hsargsLen, ← hend]; exact hlt
    have hapEq : ap = vs[iter.start.val]'hposVs := by
      have hget := vec_index_usize_eq hap
      rw [hi6Val, hstart, hargsAt iter.start.val hposVs] at hget
      exact Option.some.inj hget.symm
    have hapR : ReadsVal (EngineRd en) ap (sargs[iter.start.val]'hposArgs) := by
      rw [hapEq]
      exact List.Forall₂.getElem hforAll iter.start.val hposVs hposArgs
    have hapMem : ap ∈ vs := hapEq ▸ List.getElem_mem hposVs
    have hapBel : ScopedBy A.Below (sargs[iter.start.val]'hposArgs) :=
      hsargsBel _ (List.getElem_mem hposArgs)
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, hpia, hcall⟩ := bind_eq_ok hcall
        have hapUs1 : UsableBy o (G1.handles.val ap) := by
          rw [hp1.ghost.valOrigin hapR]; exact hargUs ap hapMem
        obtain ⟨G2, hp2, hpiaOut⟩ := hc.pi_apply hp1.inv hpiR_o (hapR.mono hp1.ext)
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
          (hp1.sameD ▸ hapBel en.d.val hABel) hoA (hapUs1 Δ hoA) hpia
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e4 =>
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e4, rfl, hpiaOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok tyNext =>
          obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
          have hjoinRef : (o.join (G1.handles.val ap)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines hΔ' (hapUs1 Δ' hΔ')).1
          have hsUs2 : UsableBy o (G2.handles.val s) := by
            rw [hp12.ghost.valOrigin hsR]; exact hsUs
          have hargUs2 : ∀ u ∈ vs, UsableBy o (G2.handles.val u) := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
            have hkA : k < sargs.length := hforAll.length_eq ▸ hk
            rw [hp12.ghost.valOrigin (List.Forall₂.getElem hforAll k hk hkA)]
            exact hargUs _ hu
          have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
            htcNextBel k (hscP k (htcBel k haK hAK)) (hapBel k hAK)
          have hrec := hc.projection_type_loop0 hp2.inv (hsR.mono hp12.ext)
            (hsp.mono hp12.ext) (spineHandles_mono_pt hp12.ext hbvs)
            ⟨nd, hp12.ext.spines _ _ hnd, hstart, hparamsLen⟩
            (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend)
            htcNextR (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel htcNextBelFull
            hoA hsUs2 hargUs2 (htyNextUs.trans hjoinRef) htyNextA hcall
          refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
          · obtain ⟨G3, hp3, err, herr⟩ := hrec.1 r en' heq
            exact ⟨G3, hp12.trans hp3, err, herr⟩
          · obtain ⟨G3, τ, T', T1, T2, P2, hp3, hvalR, hscτ, huτ, htyEv', himEv, hpfEv, hwh2, hpi2, hdom2⟩ :=
              hrec.2 valOut enOut heq
            have hp13 := hp12.trans hp3
            have htyEv'_join : TyEvalEv W G3.locals (o.join (G1.handles.val ap)) tcNext T' :=
              htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
            have hinstEv : Evidence W G3.locals o (.inst P (sargs[iter.start.val]'hposArgs) T') :=
              fun Δ' hcur hΔ' =>
                hinstBridge G3.locals T' hp3.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have htyEv0_3 : TyEvalEv W G3.locals o tc T0 := htyEv0_o.mono_locals hg13
            have hwh0_3 : Evidence W G3.locals o (.whnf T0 P) := Evidence.mono_locals hg13 hwh0_o
            have hdropEq : sargs.drop iter.start.val =
                (sargs[iter.start.val]'hposArgs) :: sargs.drop iter1.start.val := by
              rw [hiter1Start]; exact List.drop_eq_getElem_cons hposArgs
            refine ⟨G3, τ, T0, T1, T2, P2, hp13, hvalR, hscτ, huτ, htyEv0_3, ?_, hpfEv, hwh2, hpi2, hdom2⟩
            rw [hdropEq]
            intro Δ' hcur hΔ'
            exact .instManyCons (hwh0_3 Δ' hcur hΔ') hpiR_o.isPi (hinstEv Δ' hcur hΔ') (himEv Δ' hcur hΔ')
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨s10, hinner, hcall⟩ := bind_eq_ok hcall
    have hs10Eq : s10 = out := by
      cases s10 with
      | inl _ => exact Result.ok_injective hcall
      | inr _ => exact Result.ok_injective hcall
    subst hs10Eq
    have hrec := hc.projection_type_loop0_0 hinv hsR (Nat.zero_le _) rfl htyR
      haBel hABel htcBel hoA hsUs htyUs htyA hinner
    have hdropNil : sargs.drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by rw [hsargsLen, ← hend]; exact hge)
    refine ⟨hrec.1, fun valOut enOut heq => ?_⟩
    obtain ⟨G1, τ, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, hpfEv, hwh2, hpi2, hdom2⟩ :=
      hrec.2 valOut enOut heq
    refine ⟨G1, τ, T0, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, ?_, ?_, hwh2, hpi2, hdom2⟩
    · rw [hdropNil]; exact fun _ _ _ => .instManyNil
    · simpa [UScalar.ofNatCore_val_eq] using hpfEv

/-- Batch D step theorem for `nbe.Engine.projection_type` on `Proof.Core`. -/
theorem projection_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeSpec W (Proof.Core.projection_type (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type.eq_body]
  intro G Δ en en' s st n i check1 a A r hinv hsR hstR haBel hABel hsA hstA hcall
  core_opaque dsimp only [Proof.Core.projection_type.body] at hcall
  obtain ⟨⟨r0, self1⟩, hwh, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hstR hABel hstA hwh
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok stVal =>
    obtain ⟨B, hBR, hscB, huB, hevWh⟩ := hwhOut
    obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
    obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd sp =>
      cases hd with
      | Const sn ls cls =>
        cases hBR with
        | neutral hsv' hh hsp =>
          rw [hsv] at hsv'; cases hsv'
          cases hh with
          | const hl =>
            rename_i sargs us
            by_cases hsn : sn = n
            · subst hsn
              have hneF : (sn != sn) = false := by simp
              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨⟨r1, self2⟩, hdecl, hcall⟩ := bind_eq_ok hcall
              cases r1 with
              | Err e1 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp1.trans (Inv.of_decl hp1.inv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
              | Ok val1 =>
                obtain ⟨hself2, di, hwd, _, _, hdiKind, hdiUn, hdiPa⟩ := hp1.inv.of_decl_ok hdecl
                subst self2
                obtain ⟨s1Guard, hs1Guard, hcall⟩ := bind_eq_ok hcall
                have hs1GuardSpec :
                    (s1Guard = .inl (self1, val1) ∧
                      (check1 = true → self1.unsafe_ = false → val1.unsafe_ = false ∧ val1.partial = false)) ∨
                    (∃ err self', s1Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                      FailureIn W G1 Δ self' err) := by
                  cases check1 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                    exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun hc => by cases hc⟩
                  | true =>
                    simp only [↓reduceIte] at hs1Guard
                    obtain ⟨s2Guard, hs2Guard, hs1Guard⟩ := bind_eq_ok hs1Guard
                    have hs2Spec :
                        (s2Guard = .inl self1 ∧ (self1.unsafe_ = false → val1.unsafe_ = false)) ∨
                        ∃ err self', s2Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                          FailureIn W G1 Δ self' err := by
                      cases hUn : val1.unsafe_ with
                      | false =>
                        rw [hUn] at hs2Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs2Guard
                        exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun _ => rfl⟩
                      | true =>
                        rw [hUn] at hs2Guard; simp only [↓reduceIte] at hs2Guard
                        cases hSelfUn : self1.unsafe_ with
                        | true =>
                          rw [hSelfUn] at hs2Guard; simp only [↓reduceIte] at hs2Guard
                          exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun hf => by cases hf⟩
                        | false =>
                          rw [hSelfUn] at hs2Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨⟨f, self'⟩, hfl, hs2Guard⟩ := bind_eq_ok hs2Guard
                          exact .inr ⟨f, self', (Result.ok_injective hs2Guard).symm, EnginePost.of_fail hp1.inv hfl,
                            FailureIn.of_plain (fail_from_string_plain hfl)⟩
                    rcases hs2Spec with ⟨hs2Inl, hValUn⟩ | ⟨err, self', hs2Inr, hpG, hfG⟩
                    · rw [hs2Inl] at hs1Guard; dsimp only at hs1Guard
                      cases hPa : val1.partial with
                      | false =>
                        rw [hPa] at hs1Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                        exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hsu => ⟨hValUn hsu, rfl⟩⟩
                      | true =>
                        rw [hPa] at hs1Guard; simp only [↓reduceIte] at hs1Guard
                        cases hSelfUn : self1.unsafe_ with
                        | true =>
                          rw [hSelfUn] at hs1Guard; simp only [↓reduceIte] at hs1Guard
                          exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hf => by cases hf⟩
                        | false =>
                          rw [hSelfUn] at hs1Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨⟨f, self'⟩, hfl, hs1Guard⟩ := bind_eq_ok hs1Guard
                          exact .inr ⟨f, self', (Result.ok_injective hs1Guard).symm, EnginePost.of_fail hp1.inv hfl,
                            FailureIn.of_plain (fail_from_string_plain hfl)⟩
                    · rw [hs2Inr] at hs1Guard; dsimp only at hs1Guard
                      exact .inr ⟨err, self', (Result.ok_injective hs1Guard).symm, hpG, hfG⟩
                rcases hs1GuardSpec with ⟨rfl, hValSafe⟩ | ⟨err, self', rfl, hpG, hfG⟩
                swap
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G1, hp1.trans hpG, hfG⟩
                simp only [Aeneas.Std.uncurry_apply_pair] at hcall
                cases hkind : val1.kind with
                | Inductive params indices ctors rec nst all result idx isImp isK hasProj hasEta hasLarge =>
                  rw [hkind] at hcall
                  by_cases hind0 : indices = 0#usize
                  · subst hind0
                    have hindNe : (0#usize != 0#usize) = false := by simp
                    simp only [hindNe, Bool.false_eq_true, ↓reduceIte] at hcall
                    cases hasProj with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                      obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                      obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                      exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                        (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                    | true =>
                      simp only [↓reduceIte] at hcall
                      by_cases hct1 : alloc.vec.Vec.len ctors = 1#usize
                      · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = false := by simp [hct1]
                        simp only [hctNe, Bool.false_eq_true, ↓reduceIte] at hcall
                        obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd self1) sp vs := by
                          cases hsp with
                          | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
                        simp only [hvw, bind_ok] at hcall
                        obtain ⟨i5, hsplen, hcall⟩ := bind_eq_ok hcall
                        simp only [lift, bind_ok] at hcall
                        have hi5Val : i5.val = vs.length := view_spine_len_spec hvw hbvs hsplen
                        have hforAll := spine_forall2_pt hsp hbvs
                        have hsargsLen : sargs.length = i5.val := by rw [← hforAll.length_eq, hi5Val]
                        by_cases hspEq : UScalar.cast .Usize i5 = params
                        · have hspNe : (UScalar.cast .Usize i5 != params) = false := by simp [hspEq]
                          simp only [hspNe, Bool.false_eq_true, ↓reduceIte] at hcall
                          have hlenEq : sargs.length = params.val := by
                            rw [hsargsLen, ← cast_u32_usize_val i5, hspEq]
                          obtain ⟨hjoinA, hsUsJoin, hstUsJoin⟩ := LocalOrigin.join_allows_refines hsA hstA
                          have huBJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G1.handles.val stVal) :=
                            huB.trans hstUsJoin
                          obtain ⟨ctor, hctorIdx, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨⟨r2, self2⟩, hct, hcall⟩ := bind_eq_ok hcall
                          have hctLen1 : ctors.val.length = 1 := by
                            unfold alloc.vec.Vec.len at hct1
                            have := congrArg UScalar.val hct1
                            simpa using this
                          have hctorsList : ctors.val = [ctor] := by
                            have hg := vec_index_usize_eq hctorIdx
                            cases hcl : ctors.val with
                            | nil => simp [hcl] at hctLen1
                            | cons c0 cs =>
                              cases cs with
                              | nil =>
                                simp only [hcl, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.some.injEq] at hg
                                subst hg; rfl
                              | cons _ _ => simp [hcl] at hctLen1
                          obtain ⟨G2, hp2, hctOut⟩ := hc.const_type hp1.inv hl hct
                          have hp12 := hp1.trans hp2
                          cases r2 with
                          | Err e2 =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                            exact ⟨G2, hp12, hctOut⟩
                          | Ok val2 =>
                            obtain ⟨T0, hT0R, hclT0, hGval2, hevCT⟩ := hctOut
                            obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨s3, hloop, hcall⟩ := bind_eq_ok hcall
                            have hndGet : self2.s.spines.val[sp.val]? = some nd := by
                              have hg := vec_index_usize_eq hnd
                              rw [cast_u32_usize_val] at hg; exact hg
                            have hndLenEq : params.val = nd.len.val := by
                              obtain ⟨nd0, hnd0, hvsLen0, _⟩ := hbvs
                              have hnd02 := hp2.ext.spines _ _ hnd0
                              have hEq : nd0 = nd := Option.some.inj (hnd02.symm.trans hndGet)
                              subst hEq
                              rw [← hlenEq, ← hforAll.length_eq, hvsLen0]
                            have hsUs2 : UsableBy ((G.handles.val s).join (G.handles.val st)) (G2.handles.val s) := by
                              rw [hp12.ghost.valOrigin hsR]; exact hsUsJoin
                            have hargUs2 : ∀ u ∈ vs, UsableBy ((G.handles.val s).join (G.handles.val st)) (G2.handles.val u) := by
                              intro u hu
                              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
                              have hkA : k < sargs.length := hforAll.length_eq ▸ hk
                              have hru := List.Forall₂.getElem hforAll k hk hkA
                              rw [hp2.ghost.valOrigin hru]
                              exact ((hp1.inv.neuOrigin stVal (.Const sn ls cls) sp vs hsv hbvs).2.1 _ hu).trans huBJoin
                            have hsargsBel : ∀ x ∈ sargs, ScopedBy A.Below x := fun x hx k hAK => by
                              cases hscB k hAK with | neutral _ h2 => exact h2 x hx
                            have hrec := hc.projection_type_loop0 hp2.inv (hsR.mono hp12.ext)
                              (hsp.mono hp2.ext)
                              (spineHandles_mono_pt hp2.ext hbvs)
                              ⟨nd, hndGet, cast_u32_usize_val nd.start, hndLenEq⟩
                              (Nat.zero_le _) rfl (.val hT0R)
                              (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel
                              (fun k _ _ => hclT0 k) hjoinA hsUs2 hargUs2
                              (by rw [tyOrigin, hGval2]; exact LocalOrigin.Refines.independent _)
                              (by rw [tyAllows, hGval2]; trivial) hloop
                            cases s3 with
                            | inl p1 =>
                              cases Result.ok_injective hcall
                              obtain ⟨G3, hp3, err, rfl, hf3⟩ := hrec.1 r en' rfl
                              exact ⟨G3, hp12.trans hp3, hf3⟩
                            | inr p1 =>
                              rcases p1 with ⟨v3, e1⟩
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                              obtain ⟨G3, τ, T0', T1, T2, P2, hp3, hv3R, hscτ, huτ, htyEv0,
                                himEv, hpfEv, hwh2, hpi2, hdom2⟩ := hrec.2 v3 e1 rfl
                              change T0' = T0 at htyEv0
                              subst T0'
                              have hp13 := hp12.trans hp3
                              have hg13 : LocalTable.Grows G1.locals G3.locals :=
                                (hp2.ghost.trans hp3.ghost hp2.ext).locals
                              have hwh3 := Evidence.mono_locals hg13 hevWh
                              have hct3 := Evidence.mono_locals hp3.ghost.locals hevCT
                              have htakeEq : sargs.take params.val = sargs.drop 0 := by
                                rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlenEq)]
                              refine ⟨G3, hp13, τ, hv3R, hscτ, huτ, ?_⟩
                              cases check1 with
                              | false =>
                                intro Δ' hcur hΔ'
                                exact .projType (hwh3 Δ' hcur (hstUsJoin Δ' hΔ')) hwd
                                  (fun hg => by cases hg) (hdiKind.trans hkind)
                                  hctorsList ⟨rfl, hlenEq⟩ (hct3 Δ' hcur trivial)
                                  (by rw [htakeEq]; simpa [UScalar.ofNatCore_val_eq] using himEv Δ' hcur hΔ')
                                  (hpfEv Δ' hcur hΔ') (hwh2 Δ' hcur hΔ') hpi2 (hdom2 Δ' hcur hΔ')
                              | true =>
                                refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp13.inv.frame.scopeEntry,
                                  fun Δ' hcur _ _ hu' _ hΔ' => ?_⟩
                                have hdiSafe : Δ'.unsafe_ = false → di.Safe := fun huF => by
                                  have hsu : self1.unsafe_ = false := by
                                    rw [hp1.inv.frame.unsafe_]; exact hu'.symm.trans huF
                                  obtain ⟨hu1, hp1_⟩ := hValSafe rfl hsu
                                  exact ⟨hdiUn.trans hu1, hdiPa.trans hp1_⟩
                                exact .projType (hwh3 Δ' hcur (hstUsJoin Δ' hΔ')) hwd
                                  (fun _ => hdiSafe) (hdiKind.trans hkind)
                                  hctorsList ⟨rfl, hlenEq⟩ (hct3 Δ' hcur trivial)
                                  (by rw [htakeEq]; simpa [UScalar.ofNatCore_val_eq] using himEv Δ' hcur hΔ')
                                  (hpfEv Δ' hcur hΔ') (hwh2 Δ' hcur hΔ') hpi2 (hdom2 Δ' hcur hΔ')
                        · have hspNe : (UScalar.cast .Usize i5 != params) = true := by simp [hspEq]
                          simp only [hspNe, ↓reduceIte] at hcall
                          obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                          obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                          exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                            (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                      · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = true := by simp [hct1]
                        simp only [hctNe, ↓reduceIte] at hcall
                        obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                        exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                          (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                  · have hindNe : (indices != 0#usize) = true := by simp [hind0]
                    simp only [hindNe, ↓reduceIte] at hcall
                    obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                    obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                    exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                      (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                | _ =>
                  rw [hkind] at hcall
                  obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                  obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                  exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                    (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
            · have hneT : (sn != n) = true := by simp [hsn]
              simp only [hneT, ↓reduceIte] at hcall
              obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
              obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
              exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
        | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | byteArray hsv' _ | unused hsv' =>
          rw [hsv] at hsv'; cases hsv'
      | _ =>
        obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
          (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
    | _ =>
      obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
      obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
        (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev projectionFieldLoopMember :=
  Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.member

private def ProjectionResultPost (W : World) (G : Ghost) (Δ : Ctx) (out : nbe.Engine)
    (success : Ghost → nbe.V → Prop) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  match r with
  | .Err f => FailureIn W G Δ out f
  | .Ok v => success G v

private theorem projection_refused {W : World} {G G' : Ghost} {Δ : Ctx} {en mid out : nbe.Engine}
    {s : nbe.V} {n i : U32} {msg : Str} {r : core.result.Result nbe.V nbe.Fail}
    {success : Ghost → nbe.V → Prop}
    (post : EnginePost W G Δ en mid G') (subject : ValAt G Δ (EngineRd en) en.d s)
    (run : (Aeneas.Std.bind (mid.projection_error s n i msg) fun p =>
      let (f, e) := p
      Result.ok (.Err f, e)) = Result.ok (r, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ProjectionResultPost W G' Δ out success r := by
  obtain ⟨⟨f, stopped⟩, refusal, finish⟩ := bind_eq_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  obtain ⟨a, read, bound, allows⟩ := ValAt.post post subject
  obtain ⟨step, failure⟩ := projection_error_spec post.inv refusal
  exact ⟨G', post.trans step, failure a read bound allows⟩

private abbrev ProjectionIn := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev ProjectionOut := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private abbrev ProjectionCursor := Cursor pureSignature
private abbrev ProjectionCalls := ∀ i, ProjectionIn i → Core pureSignature (ProjectionOut i)
private abbrev ProjectionFailure := core.result.Result nbe.V nbe.Fail × nbe.Engine

-- The large argument tuple is projected through the recursive branch.
/-- Replay one round of the dependent projection field loop at a legal reply cursor. -/
theorem projection_type_loop0_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hTyPi : ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en ty => atCursor (cc Twin.Body.Kernel.nbe.Engine.ty_pi.index) q (en, ty)))
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hProject : ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v n i => atCursor (cc Twin.Body.Kernel.nbe.Engine.project.index) q (en, v, n, i)))
    (hPiApply : ∀ q, AllReplies (LegalReply cl own) q →
      PiApplySpec W (fun en pi v => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_apply.index) q (en, pi, v)))
    (hUsesSrc : ∀ {G Δ en pi q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi) q = ok out →
        nbe.Engine.pi_uses_binder en pi = ok out)
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Loop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
          i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
          s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 s10 s11 s12 e3 c3 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b,
          i3, v1, i4, i5, b1, b2, has_projections, b3, b4, b5, b6, opt, params1, indices1, has_projections1, ty, start,
          s1, s2, s3, e, c, s4, s5, s6, e1, c1, s7, s8, s9, e2, c2, s10, s11, s12, e3, c3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Loop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
          i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
          s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 s10 s11 s12 e3 c3 =>
        atCursor (fun arg => (projectionFieldLoopMember arg).evalWith cc (projectionFieldLoopMember arg).entry) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b,
          i3, v1, i4, i5, b1, b2, has_projections, b3, b4, b5, b6, opt, params1, indices1, has_projections1, ty, start,
          s1, s2, s3, e, c, s4, s5, s6, e1, c1, s7, s8, s9, e2, c2, s10, s11, s12, e3, c3)) := by
  intro q hq G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
    i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
    s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 s10 s11 s12 e3 c3
    a A tc o out hinv hsR hle hend htyR haBel hABel htcBel hoA hsUs htyUs htyA hcall
  obtain ⟨rest, hcall⟩ := of_atCursor hcall
  dsimp only [projectionFieldLoopMember] at hcall
  rw [Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_u32_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst o1
    obtain ⟨⟨r0, self1⟩, qTy, htypi, afterTy⟩ := bind_call_ok hcall
    have legalTy : AllReplies (LegalReply cl own) qTy := by
      obtain ⟨front, cut⟩ := hpre _ _ _ _ _ htypi
      exact allReplies_suffix (cut ▸ hq)
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hq hinv htyR (htcBel en.d.val haBel hABel) htyA (atCursor_of htypi)
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨b7, self2⟩, qUses, usesRun, afterUses⟩ := bind_body_ok afterTy
        have hpub := hUsesSrc hp1.inv legalTy (bodyAt_of usesRun)
        have legalUses : AllReplies (LegalReply cl own) qUses := by
          obtain ⟨front, cut⟩ := body_prefix _ _ usesRun
          exact allReplies_suffix (cut ▸ legalTy)
        have ⟨hself2, hpubFalse⟩ := pi_uses_binder_avoids hp1.inv hpiR_o hpub
        subst self2
        obtain ⟨s13, q13, hs13, hcall⟩ := MBody.evalWith_bind_ok afterUses
        have legal13 : AllReplies (LegalReply cl own) q13 := by
          obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs13
          exact allReplies_suffix (cut ▸ legalUses)
        obtain ⟨s14, q14, hs14, hcall⟩ := MBody.evalWith_bind_ok hcall
        have legal14 : AllReplies (LegalReply cl own) q14 := by
          obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs14
          exact allReplies_suffix (cut ▸ legal13)
        have hs13Spec :
            (∃ G2 self2' field fieldVal, s13 = .inl (self2', iter1, field) ∧
              EnginePost W G1 Δ self1 self2' G2 ∧
              ReadsVal (EngineRd self2') field fieldVal ∧
              ScopedBy (fun k => a.Below k ∧ A.Below k) fieldVal ∧
              UsableBy o (G2.handles.val field) ∧
              (Evidence W G2.locals o (.project a n iter.start.val fieldVal) ∨
               (fieldVal = .unused ∧ PiAvoids W P))) ∨
            (∃ G2 rErr self2', s13 = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2' err) := by
          cases b7 with
          | false =>
            replace hs13 := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hs13
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs13
            cases Result.ok_injective eq
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, hpubFalse rfl⟩⟩
          | true =>
            replace hs13 := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hs13
            obtain ⟨⟨r1, self3⟩, _, hproj, afterProj⟩ := bind_call_ok hs13
            obtain ⟨hs13, _⟩ := MBody.evalWith_lift_ok afterProj
            have hsUs1 : UsableBy o (G1.handles.val s) := by
              rw [hp1.ghost.valOrigin hsR]; exact hsUs
            obtain ⟨G2, hp2, hprojOut⟩ := hProject qUses legalUses hp1.inv hsR1
              (hp1.sameD ▸ haBel) (hsUs1 Δ hoA) (atCursor_of hproj)
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs13
              exact .inr ⟨G2, .Err e1, self3, rfl, hp2, e1, rfl, hprojOut⟩
            | Ok fvH =>
              cases Result.ok_injective hs13
              obtain ⟨fv, hfvR, hscFv, huFv, hevFv⟩ := hprojOut
              exact .inl ⟨G2, self3, fvH, fv, rfl, hp2, hfvR, fun k hk => hscFv k hk.1,
                huFv.trans hsUs1, .inl (fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs1 Δ' hΔ'))⟩
        rcases hs13Spec with ⟨G2, self2', field, fieldVal, rfl, hp2, hfvR, hscFv, huFv, hfieldKind⟩ |
            ⟨G2, rErr, self2', rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨r1, self4⟩, _, hpia, afterApply⟩ := bind_call_ok hs14
          obtain ⟨hs14, _⟩ := MBody.evalWith_lift_ok afterApply
          have hpiR2 := piRep_mono_post hp2 hpiR_o
          obtain ⟨G3, hp3, hpiaOut⟩ := hPiApply q13 legal13 hp2.inv hpiR2 hfvR
            (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
            (hp12.sameD ▸ hscFv en.d.val ⟨haBel, hABel⟩) hoA (huFv Δ hoA) (atCursor_of hpia)
          have hp13 := hp12.trans hp3
          cases r1 with
          | Err e5 =>
            cases Result.ok_injective hs14
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hcall
            cases Result.ok_injective eq
            exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl, hpiaOut⟩,
                   fun _ _ heq => nomatch heq⟩
          | Ok tyNext =>
            cases Result.ok_injective hs14
            obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
            have hjoinRef : (o.join (G2.handles.val field)).Refines o := by
              intro Δ' hΔ'
              exact (LocalOrigin.join_allows_refines hΔ' (huFv Δ' hΔ')).1
            have hsUs3 : UsableBy o (G3.handles.val s) := by
              rw [hp13.ghost.valOrigin hsR]; exact hsUs
            have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
              htcNextBel k (hscP k (htcBel k haK hAK)) (hscFv k ⟨haK, hAK⟩)
            have hrec := hLoop q14 legal14 hp3.inv (hsR.mono hp13.ext)
              (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend) htcNextR
              (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) htcNextBelFull hoA hsUs3
              (htyNextUs.trans hjoinRef) htyNextA (atCursor_of (MBody.evalWith_call_ok hcall))
            refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
            · obtain ⟨G4, hp4, err, herr⟩ := hrec.1 r en' heq
              exact ⟨G4, hp13.trans hp4, err, herr⟩
            · obtain ⟨G4, τ, T', T2, P2, hp4, hvalR, hscτ, huτ, htyEv', hpfEv, hwh2, hpi2, hdom2⟩ :=
                hrec.2 valOut enOut heq
              have hp14 := hp13.trans hp4
              have hg14 := ((hp2.trans hp3).ghost.trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
              have htyEv0_4 := htyEv0_o.mono_locals hg14
              exact ⟨G4, τ, T0, T2, P2, hp14, hvalR, hscτ, huτ, htyEv0_4,
                projectionFields_prepend hiter1Start (hend ▸ hlt) hpiR_o.isPi hp2 hp3 hp4
                  hwh0_o htyEv' (fun T value grow eval current frame allows =>
                    hinstBridge T value grow eval current frame (hjoinRef current allows)) hfieldKind hpfEv,
                hwh2, hpi2, hdom2⟩
        · obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs14
          cases Result.ok_injective eq
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective eq
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, err, rfl, hf_hp2⟩,
                 fun _ _ heq => nomatch heq⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst o1
    have hstartEq : iter.start.val = i.val := by rw [hend] at hge; omega
    obtain ⟨⟨r0, self1⟩, qTy, htypi, afterTy⟩ := bind_call_ok hcall
    have legalTy : AllReplies (LegalReply cl own) qTy := by
      obtain ⟨front, cut⟩ := hpre _ _ _ _ _ htypi
      exact allReplies_suffix (cut ▸ hq)
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hq hinv htyR (htcBel en.d.val haBel hABel) htyA (atCursor_of htypi)
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, _, hdom, afterDom⟩ := bind_call_ok afterTy
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterDom
        obtain ⟨G2, hp2, hdomOut⟩ := hDomain qTy legalTy hp1.inv hpiR_o
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA (atCursor_of hdom)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e1, rfl, hdomOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok valT =>
          obtain ⟨τ, hτR, hscτ, huτ, hevDom⟩ := hdomOut
          cases Result.ok_injective hcall
          refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
          cases heq
          exact ⟨G2, τ, T0, T0, P, hp12, hτR,
            fun k hk => hscτ k (hscP k (htcBel k hk.1 hk.2)), huτ,
            htyEv0_o.mono_locals hp2.ghost.locals,
            fun _ _ _ => hstartEq ▸ .projFieldsDone,
            Evidence.mono_locals hp2.ghost.locals hwh0_o, hpiR_o.isPi, hevDom⟩

private theorem projection_refusedP {W : World} {G G' : Ghost} {Δ : Ctx}
    {en mid out : nbe.Engine} {cc : ProjectionCalls} {q rest : ProjectionCursor}
    {s : nbe.V} {n i : U32} {msg : Str} {r : core.result.Result nbe.V nbe.Fail}
    {success : Ghost → nbe.V → Prop}
    (post : EnginePost W G Δ en mid G') (subject : ValAt G Δ (EngineRd en) en.d s)
    (run : let body : MBody pureSignature _ ProjectionIn ProjectionOut ProjectionFailure :=
      MBody.lift (Aeneas.Std.bind (mid.projection_error s n i msg) fun p =>
        let (f, e) := p
        Result.ok (.Err f, e))
      body.evalWith cc body.entry q = Result.ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ProjectionResultPost W G' Δ out success r :=
  projection_refused post subject (MBody.evalWith_lift_ok run).1

private theorem spineArgs_usable {R : Rd} {G G' : Ghost} {o : LocalOrigin}
    {handles : List nbe.V} {args : List CVal}
    (related : List.Forall₂ (ReadsVal R) handles args) (ghost : GhostExtends G G' R)
    (usable : ∀ u ∈ handles, UsableBy o (G.handles.val u)) :
    ∀ u ∈ handles, UsableBy o (G'.handles.val u) := by
  intro u mem
  obtain ⟨index, inside, rfl⟩ := List.getElem_of_mem mem
  have insideArgs : index < args.length := related.length_eq ▸ inside
  rw [ghost.valOrigin (List.Forall₂.getElem related index inside insideArgs)]
  exact usable _ mem

private theorem projection_constant_read {R : Rd} {value : nbe.V} {B : CVal} {n : U32}
    {ls : nbe.List} {cls : nbe.Class} {sp : U32}
    (reads : ReadsVal R value B) (slot : R.slotVal value = some (.Neutral (.Const n ls cls) sp)) :
    ∃ us args, B = .neutral (.const n us cls) args ∧ R.LvlsReads ls us ∧ Reads R .spine sp args := by
  cases reads with
  | neutral stored head spine =>
    rw [slot] at stored
    cases stored
    cases head with
    | const levels => exact ⟨_, _, rfl, levels, spine⟩
  | lam stored _ | pi stored _ | lamType stored _ _ | sort stored _ | nat stored _ | str stored | byteArray stored _ | unused stored =>
    rw [slot] at stored
    cases stored

private theorem projection_guard_error {α β γ η θ ξ : Type}
    {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {cc : ProjectionCalls} {q rest : ProjectionCursor}
    {view : Result β} {nameRead : β → Body pureSignature γ}
    {display : γ → Result η} {arguments : η → Result θ} {format : θ → Result ξ} {use : ξ → Result String}
    {out : α ⊕ ProjectionFailure}
    (inv : Inv W G Δ en)
    (run : let body : MBody pureSignature _ ProjectionIn ProjectionOut (α ⊕ ProjectionFailure) :=
      (MBody.lift view).bind fun v =>
        (MBody.ofBody (nameRead v)).bind fun named =>
          MBody.lift (
            Aeneas.Std.bind (display named) fun shown =>
              Aeneas.Std.bind (arguments shown) fun args =>
                Aeneas.Std.bind (format args) fun fmt =>
                  Aeneas.Std.bind (use fmt) fun msg =>
                    Aeneas.Std.bind (en.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromString) msg) fun p =>
                      let (err, stopped) := p
                      Result.ok (.inr (.Err err, stopped)))
      body.evalWith cc body.entry q = ok (out, rest)) :
    ∃ err stopped, out = .inr (.Err err, stopped) ∧ EnginePost W G Δ en stopped G ∧
      FailureIn W G Δ stopped err := by
  obtain ⟨observed, -, run⟩ := bind_lift_ok run
  obtain ⟨label, after, -, run⟩ := bind_body_ok run
  obtain ⟨finish, -⟩ := MBody.evalWith_lift_ok run
  obtain ⟨shown, -, finish⟩ := bind_eq_ok finish
  obtain ⟨args, -, finish⟩ := bind_eq_ok finish
  obtain ⟨fmt, -, finish⟩ := bind_eq_ok finish
  obtain ⟨msg, -, finish⟩ := bind_eq_ok finish
  obtain ⟨⟨err, stopped⟩, failRun, finish⟩ := bind_eq_ok finish
  exact ⟨err, stopped, (Result.ok_injective finish).symm, EnginePost.of_fail inv failRun,
    FailureIn.of_plain (fail_from_string_plain failRun)⟩

private noncomputable abbrev projectionTypeMember :=
  Twin.Body.Kernel.nbe.Engine.projection_type.member

private theorem projectionType_evidence {W : World} {G₁ G₂ G₃ : Ghost} {Δ : Ctx}
    {out : nbe.Engine} {n i ctor : U32} {di : DeclInfo} {params indices : Usize}
    {ctors all : alloc.vec.Vec U32} {rec : Bool} {nst : Usize} {res idx : U32}
    {isImp isK hasEta hasLarge : Bool}
    {a A τ T₀ T₁ T₂ P : CVal} {levels : List Lvl} {cls : nbe.Class} {args : List CVal}
    {check : Bool} {origin originType : LocalOrigin}
    (frame : Inv W G₃ Δ out)
    (growWh : LocalTable.Grows G₁.locals G₃.locals)
    (growType : LocalTable.Grows G₂.locals G₃.locals)
    (typeUsable : originType.Refines origin)
    (decl : W.decl n = some di) (safe : check = true → Δ.unsafe_ = false → di.Safe)
    (kind : di.kind = .Inductive params indices ctors rec nst all res idx isImp isK true hasEta hasLarge)
    (ctorsList : ctors.val = [ctor]) (zeroIndices : indices = 0#usize) (len : args.length = params.val)
    (whnf : Evidence W G₁.locals originType (.whnf A (.neutral (.const n levels cls) args)))
    (constType : Evidence W G₂.locals LocalOrigin.independent (.constType ctor levels T₀))
    (instantiate : Evidence W G₃.locals origin (.instMany T₀ (args.drop 0) T₁))
    (fields : Evidence W G₃.locals origin (.projFields a n 0 i.val T₁ T₂))
    (whnfResult : Evidence W G₃.locals origin (.whnf T₂ P)) (pi : IsPi P)
    (domain : Evidence W G₃.locals origin (.dom P τ)) :
    if check then ScopedEvidence W G₃ origin Δ.scope (.projType .full a A n i.val τ)
    else Evidence W G₃.locals origin (.projType .io a A n i.val τ) := by
  have whnf := Evidence.mono_locals growWh whnf
  have constType := Evidence.mono_locals growType constType
  have instantiate : Evidence W G₃.locals origin (.instMany T₀ (args.take params.val) T₁) := by
    rw [List.take_of_length_le (Nat.le_of_eq len), ← List.drop_zero (l := args)]
    exact instantiate
  cases check with
  | false =>
    intro context current allow
    exact .projType (whnf context current (typeUsable context allow)) decl
      (fun h => nomatch h) kind ctorsList ⟨zeroIndices, len⟩
      (constType context current trivial) (instantiate context current allow) (fields context current allow)
      (whnfResult context current allow) pi (domain context current allow)
  | true =>
    refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, frame.frame.scopeEntry, fun context current _ _ unsafeEq _ allow => ?_⟩
    exact .projType (whnf context current (typeUsable context allow)) decl
      (fun _ hu => safe rfl (unsafeEq.symm.trans hu)) kind ctorsList ⟨zeroIndices, len⟩
      (constType context current trivial) (instantiate context current allow) (fields context current allow)
      (whnfResult context current allow) pi (domain context current allow)

-- The member has nested declaration guards and a large loop argument tuple.
/-- Replay projection typing over a legal reply cursor. -/
theorem projection_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun en n levels => atCursor (cc Twin.Body.Kernel.nbe.Engine.const_type.index) q (en, n, levels)))
    (hDeclSrc : ∀ {G Δ en n q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.decl en n) q = ok out → nbe.Engine.decl en n = ok out)
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
          i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
          s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b,
          i3, v1, i4, i5, b1, b2, has_projections, b3, b4, b5, b6, opt, params1, indices1, has_projections1, ty, start,
          s1, s2, s3, e, c, s4, s5, s6, e1, c1, s7, s8, s9, e2, c2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s st n i check1 =>
        atCursor (fun arg => (projectionTypeMember arg).evalWith cc (projectionTypeMember arg).entry)
          q (en, s, st, n, i, check1)) := by
  intro q hq G Δ en en' s st n i check1 a A r hinv hsR hstR haBel hABel hsA hstA hcall
  obtain ⟨rest, hcall⟩ := of_atCursor hcall
  dsimp only [projectionTypeMember] at hcall
  rw [Twin.Body.Kernel.nbe.Engine.projection_type.member.eq_body] at hcall
  dsimp only at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsA⟩
  obtain ⟨⟨r0, self1⟩, qWh, hwh, afterWhnf⟩ := bind_call_ok hcall
  have legalWh : AllReplies (LegalReply cl own) qWh := by
    obtain ⟨front, cut⟩ := hpre _ _ _ _ _ hwh
    exact allReplies_suffix (cut ▸ hq)
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hq hinv hstR hABel hstA (atCursor_of hwh)
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterWhnf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok stVal =>
    obtain ⟨B, hBR, hscB, huB, hevWh⟩ := hwhOut
    obtain ⟨vw, hvw, afterWhnf⟩ := bind_lift_ok afterWhnf
    obtain ⟨v1, hv1, viewRun⟩ := bind_lift_ok afterWhnf
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd sp =>
      cases hd with
      | Const sn ls cls =>
        obtain ⟨us, sargs, rfl, hl, hsp⟩ := projection_constant_read hBR hsv
        by_cases hsn : sn = n
        · subst n
          have hneF : ¬ (sn != sn) = true := by simp
          replace viewRun := (evalWith_dite_neg hneF).symm.trans viewRun
          obtain ⟨⟨r1, self2⟩, qDecl, declRun, afterDecl⟩ := bind_body_ok viewRun
          have hdecl := hDeclSrc hp1.inv legalWh (bodyAt_of declRun)
          have legalDecl : AllReplies (LegalReply cl own) qDecl := by
            obtain ⟨front, cut⟩ := body_prefix _ _ declRun
            exact allReplies_suffix (cut ▸ legalWh)
          cases r1 with
          | Err e1 =>
            obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterDecl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G1, hp1.trans (Inv.of_decl hp1.inv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
          | Ok val1 =>
            obtain ⟨hself2, di, hwd, _, _, hdiKind, hdiUn, hdiPa⟩ := hp1.inv.of_decl_ok hdecl
            subst self2
            obtain ⟨s1Guard, qGuard, hs1Guard, hcall⟩ := MBody.evalWith_bind_ok afterDecl
            have legalGuard : AllReplies (LegalReply cl own) qGuard := by
              obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs1Guard
              exact allReplies_suffix (cut ▸ legalDecl)
            have hs1GuardSpec :
                (s1Guard = .inl (self1, val1) ∧
                  (check1 = true → self1.unsafe_ = false → val1.unsafe_ = false ∧ val1.partial = false)) ∨
                (∃ err self', s1Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                  FailureIn W G1 Δ self' err) := by
              cases check1 with
              | false =>
                replace hs1Guard := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hs1Guard
                obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun hc => by cases hc⟩
              | true =>
                replace hs1Guard := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hs1Guard
                obtain ⟨s2Guard, _, hs2Guard, hs1Guard⟩ := MBody.evalWith_bind_ok hs1Guard
                have hs2Spec :
                    (s2Guard = .inl self1 ∧ (self1.unsafe_ = false → val1.unsafe_ = false)) ∨
                    ∃ err self', s2Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                      FailureIn W G1 Δ self' err := by
                  cases hUn : val1.unsafe_ with
                  | false =>
                    replace hs2Guard := (evalWith_dite_neg (show ¬ val1.unsafe_ = true by simp [hUn])).symm.trans hs2Guard
                    obtain ⟨hs2Guard, _⟩ := MBody.evalWith_lift_ok hs2Guard
                    exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun _ => rfl⟩
                  | true =>
                    replace hs2Guard := (evalWith_dite_pos (hUn)).symm.trans hs2Guard
                    cases hSelfUn : self1.unsafe_ with
                    | true =>
                      replace hs2Guard := (evalWith_dite_pos hSelfUn).symm.trans hs2Guard
                      obtain ⟨hs2Guard, _⟩ := MBody.evalWith_lift_ok hs2Guard
                      exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun hf => by cases hf⟩
                    | false =>
                      replace hs2Guard := (evalWith_dite_neg (show ¬ self1.unsafe_ = true by simp [hSelfUn])).symm.trans hs2Guard
                      exact .inr (projection_guard_error hp1.inv hs2Guard)
                rcases hs2Spec with ⟨hs2Inl, hValUn⟩ | ⟨err, self', hs2Inr, hpG, hfG⟩
                · rw [hs2Inl] at hs1Guard; dsimp only at hs1Guard
                  cases hPa : val1.partial with
                  | false =>
                    replace hs1Guard := (evalWith_dite_neg (show ¬ val1.partial = true by simp [hPa])).symm.trans hs1Guard
                    obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                    exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hsu => ⟨hValUn hsu, rfl⟩⟩
                  | true =>
                    replace hs1Guard := (evalWith_dite_pos (hPa)).symm.trans hs1Guard
                    cases hSelfUn : self1.unsafe_ with
                    | true =>
                      replace hs1Guard := (evalWith_dite_pos hSelfUn).symm.trans hs1Guard
                      obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                      exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hf => by cases hf⟩
                    | false =>
                      replace hs1Guard := (evalWith_dite_neg (show ¬ self1.unsafe_ = true by simp [hSelfUn])).symm.trans hs1Guard
                      exact .inr (projection_guard_error hp1.inv hs1Guard)
                · rw [hs2Inr] at hs1Guard
                  obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                  exact .inr ⟨err, self', (Result.ok_injective hs1Guard).symm, hpG, hfG⟩
            rcases hs1GuardSpec with ⟨rfl, hValSafe⟩ | ⟨err, self', rfl, hpG, hfG⟩
            swap
            · obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G1, hp1.trans hpG, hfG⟩
            dsimp only at hcall
            generalize hkind : val1.kind = kind at hcall
            cases kind with
            | Inductive params indices ctors rec nst all result idx isImp isK hasProj hasEta hasLarge =>
              dsimp only at hcall
              by_cases hind0 : indices = 0#usize
              · have sameIndex : ¬ (indices != 0#usize) = true := fun h => bne_iff_ne.mp h hind0
                replace hcall := (evalWith_dite_neg sameIndex).symm.trans hcall
                cases hasProj with
                | false =>
                  replace hcall := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hcall
                  exact projection_refusedP (i := i) (msg := toStr "invalid structure projection") hp1 hsV hcall
                | true =>
                  replace hcall := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hcall
                  by_cases hct1 : alloc.vec.Vec.len ctors = 1#usize
                  · replace hcall := (evalWith_dite_neg (show ¬ (alloc.vec.Vec.len ctors != 1#usize) = true by simp [hct1])).symm.trans hcall
                    obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd self1) sp vs := by
                      cases hsp with
                      | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
                    obtain ⟨vw', hvw', hcall⟩ := bind_lift_ok hcall
                    obtain ⟨i5, hsplen, hcall⟩ := bind_lift_ok hcall
                    obtain ⟨count, castRun, hcall⟩ := bind_lift_ok hcall
                    cases Result.ok_injective castRun
                    have hi5Val : i5.val = vs.length := view_spine_len_spec hvw' hbvs hsplen
                    have hforAll := spine_forall2_pt hsp hbvs
                    have hsargsLen : sargs.length = i5.val := by rw [← hforAll.length_eq, hi5Val]
                    by_cases hspEq : UScalar.cast .Usize i5 = params
                    · replace hcall := (evalWith_dite_neg (show ¬ (UScalar.cast .Usize i5 != params) = true by simp [hspEq])).symm.trans hcall
                      have hlenEq : sargs.length = params.val := by
                        rw [hsargsLen, ← cast_u32_usize_val i5, hspEq]
                      obtain ⟨hjoinA, hsUsJoin, hstUsJoin⟩ := LocalOrigin.join_allows_refines hsA hstA
                      have huBJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G1.handles.val stVal) :=
                        huB.trans hstUsJoin
                      obtain ⟨ctor, hctorIdx, hcall⟩ := bind_lift_ok hcall
                      obtain ⟨⟨r2, self2⟩, qCt, hct, afterConst⟩ := bind_call_ok hcall
                      have legalCt : AllReplies (LegalReply cl own) qCt := by
                        obtain ⟨front, cut⟩ := hpre _ _ _ _ _ hct
                        exact allReplies_suffix (cut ▸ legalGuard)
                      have hctLen1 : ctors.val.length = 1 := by
                        unfold alloc.vec.Vec.len at hct1
                        have := congrArg UScalar.val hct1
                        simpa using this
                      have hctorsList : ctors.val = [ctor] := by
                        have hg := vec_index_usize_eq hctorIdx
                        cases hcl : ctors.val with
                        | nil => simp [hcl] at hctLen1
                        | cons c0 cs =>
                          cases cs with
                          | nil =>
                            simp only [hcl, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.some.injEq] at hg
                            subst hg; rfl
                          | cons _ _ => simp [hcl] at hctLen1
                      obtain ⟨G2, hp2, hctOut⟩ := hConstType qGuard legalGuard hp1.inv hl (atCursor_of hct)
                      have hp12 := hp1.trans hp2
                      cases r2 with
                      | Err e2 =>
                        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterConst
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                        exact ⟨G2, hp12, hctOut⟩
                      | Ok val2 =>
                        obtain ⟨T0, hT0R, hclT0, hGval2, hevCT⟩ := hctOut
                        obtain ⟨index, castRun, afterConst⟩ := bind_lift_ok afterConst
                        cases Result.ok_injective castRun
                        obtain ⟨nd, hnd, afterConst⟩ := bind_lift_ok afterConst
                        obtain ⟨base, baseRun, afterConst⟩ := bind_lift_ok afterConst
                        cases Result.ok_injective baseRun
                        obtain ⟨s3, _, hloop, hcall⟩ := bind_call_ok afterConst
                        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
                        have hndGet : self2.s.spines.val[sp.val]? = some nd := by
                          have hg := vec_index_usize_eq hnd
                          rw [cast_u32_usize_val] at hg; exact hg
                        have hndLenEq : params.val = nd.len.val := by
                          obtain ⟨nd0, hnd0, hvsLen0, _⟩ := hbvs
                          have hnd02 := hp2.ext.spines _ _ hnd0
                          have hEq : nd0 = nd := Option.some.inj (hnd02.symm.trans hndGet)
                          subst hEq
                          rw [← hlenEq, ← hforAll.length_eq, hvsLen0]
                        have hsUs2 : UsableBy ((G.handles.val s).join (G.handles.val st)) (G2.handles.val s) := by
                          rw [hp12.ghost.valOrigin hsR]; exact hsUsJoin
                        have hargUs2 := spineArgs_usable hforAll hp2.ghost
                          (fun u mem => ((hp1.inv.neuOrigin stVal (.Const sn ls cls) sp vs hsv hbvs).2.1 u mem).trans huBJoin)
                        have hsargsBel : ∀ x ∈ sargs, ScopedBy A.Below x := fun x hx k hAK => by
                          cases hscB k hAK with | neutral _ h2 => exact h2 x hx
                        have hrec := hLoop qCt legalCt hp2.inv (hsR.mono hp12.ext)
                          (hsp.mono hp2.ext)
                          (spineHandles_mono_pt hp2.ext hbvs)
                          ⟨nd, hndGet, cast_u32_usize_val nd.start, hndLenEq⟩
                          (Nat.zero_le _) rfl (.val hT0R)
                          (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel
                          (fun k _ _ => hclT0 k) hjoinA hsUs2 hargUs2
                          (by rw [tyOrigin, hGval2]; exact LocalOrigin.Refines.independent _)
                          (by rw [tyAllows, hGval2]; trivial) (atCursor_of hloop)
                        cases s3 with
                        | inl p1 =>
                          cases Result.ok_injective hcall
                          obtain ⟨G3, hp3, err, rfl, hf3⟩ := hrec.1 r en' rfl
                          exact ⟨G3, hp12.trans hp3, hf3⟩
                        | inr p1 =>
                          rcases p1 with ⟨v3, e1⟩
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                          obtain ⟨G3, τ, T0', T1, T2, P2, hp3, hv3R, hscτ, huτ, htyEv0,
                            himEv, hpfEv, hwh2, hpi2, hdom2⟩ := hrec.2 v3 e1 rfl
                          change T0' = T0 at htyEv0
                          subst T0'
                          have hp13 := hp12.trans hp3
                          have hg13 : LocalTable.Grows G1.locals G3.locals :=
                            (hp2.ghost.trans hp3.ghost hp2.ext).locals
                          have safe : check1 = true → Δ.unsafe_ = false → di.Safe := fun check hu => by
                            obtain ⟨hu1, hp1'⟩ := hValSafe check (hp1.inv.frame.unsafe_.symm ▸ hu)
                            exact ⟨hdiUn.trans hu1, hdiPa.trans hp1'⟩
                          exact ⟨G3, hp13, τ, hv3R, hscτ, huτ,
                            projectionType_evidence hp13.inv hg13 hp3.ghost.locals hstUsJoin hwd safe
                              (hdiKind.trans hkind) hctorsList hind0 hlenEq hevWh hevCT
                              himEv hpfEv hwh2 hpi2 hdom2⟩
                    · have hspNe : (UScalar.cast .Usize i5 != params) = true := by simp [hspEq]
                      replace hcall := (evalWith_dite_pos hspNe).symm.trans hcall
                      exact projection_refusedP (i := i) (msg := toStr "invalid structure projection") hp1 hsV hcall
                  · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = true := by simp [hct1]
                    replace hcall := (evalWith_dite_pos hctNe).symm.trans hcall
                    exact projection_refusedP (i := i) (msg := toStr "invalid structure projection") hp1 hsV hcall
              · have hindNe : (indices != 0#usize) = true := by simp [hind0]
                replace hcall := (evalWith_dite_pos hindNe).symm.trans hcall
                exact projection_refusedP (i := i) (msg := toStr "projection from an indexed family") hp1 hsV hcall
            | _ =>
              exact projection_refusedP (i := i) (msg := toStr "projection from non-inductive") hp1 hsV hcall
        · have hneT : (sn != n) = true := by simp [hsn]
          have hcall := (evalWith_dite_pos hneT).symm.trans viewRun
          exact projection_refusedP (i := i) (msg := toStr "projection structure name mismatch") hp1 hsV hcall
      | _ =>
        exact projection_refusedP (i := i) (msg := toStr "projection from non-structure") hp1 hsV viewRun
    | _ =>
      exact projection_refusedP (i := i) (msg := toStr "projection from non-structure") hp1 hsV viewRun

private noncomputable abbrev projectionParamLoopMember :=
  Twin.Body.Kernel.nbe.Engine.projection_type_loop0.member

-- The large argument tuple is projected through the recursive branch.
/-- Replay one round of the projection parameter instantiation loop at a legal reply cursor. -/
theorem projection_type_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hTyPi : ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en ty => atCursor (cc Twin.Body.Kernel.nbe.Engine.ty_pi.index) q (en, ty)))
    (hPiApply : ∀ q, AllReplies (LegalReply cl own) q →
      PiApplySpec W (fun en pi v => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_apply.index) q (en, pi, v)))
    (hLoop0 : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
          i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
          s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b,
          i3, v1, i4, i5, b1, b2, has_projections, b3, b4, b5, b6, opt, params1, indices1, has_projections1, ty, start,
          s1, s2, s3, e, c, s4, s5, s6, e1, c1, s7, s8, s9, e2, c2)))
    (hInner : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Loop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
          i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
          s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 s10 s11 s12 e3 c3 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b,
          i3, v1, i4, i5, b1, b2, has_projections, b3, b4, b5, b6, opt, params1, indices1, has_projections1, ty, start,
          s1, s2, s3, e, c, s4, s5, s6, e1, c1, s7, s8, s9, e2, c2, s10, s11, s12, e3, c3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
          i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
          s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2 =>
        atCursor (fun arg => (projectionParamLoopMember arg).evalWith cc (projectionParamLoopMember arg).entry) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b,
          i3, v1, i4, i5, b1, b2, has_projections, b3, b4, b5, b6, opt, params1, indices1, has_projections1, ty, start,
          s1, s2, s3, e, c, s4, s5, s6, e1, c1, s7, s8, s9, e2, c2)) := by
  intro q hq G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b
    i3 v1 i4 i5 b1 b2 has_projections b3 b4 b5 b6 opt params1 indices1 has_projections1 ty start
    s1 s2 s3 e c s4 s5 s6 e1 c1 s7 s8 s9 e2 c2
    a A sargs vs tc o out hinv hsR hsp hbvs hspNd hle hend htyR haBel hABel hsargsBel htcBel
    hoA hsUs hargUs htyUs htyA hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [projectionParamLoopMember] at hcall
  rw [Twin.Body.Kernel.nbe.Engine.projection_type_loop0.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hparamsLen⟩ := hspNd
  have ⟨nd', hnd', hvsLen, hargsAt⟩ := hbvs
  have hndEq : nd' = nd := Option.some.inj (hnd'.symm.trans hnd)
  subst nd'
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs sargs := spine_forall2_pt hsp hbvs
  have hsargsLen : sargs.length = params.val := by
    rw [← hforAll.length_eq, hvsLen, hparamsLen]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i6, hi6, hcall⟩ := bind_lift_ok hcall
    obtain ⟨ap, hap, hcall⟩ := bind_lift_ok hcall
    obtain ⟨⟨r0, self1⟩, q1, htypi, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htypi; exact allReplies_suffix hq
    have hposVs : iter.start.val < vs.length := by rw [hvsLen, ← hparamsLen, ← hend]; exact hlt
    have hi6Val : i6.val = start.val + iter.start.val := by
      rw [← Result.ok_injective hi6]
      apply usize_wrapping_add_val
      have hentry := (List.getElem?_eq_some_iff.mp (hargsAt iter.start.val hposVs)).1
      change nd.start.val + iter.start.val < en.s.spine_args.val.length at hentry
      rw [hstart]
      exact (Nat.le_of_lt hentry).trans en.s.spine_args.slice.property
    have hposArgs : iter.start.val < sargs.length := by rw [hsargsLen, ← hend]; exact hlt
    have hapEq : ap = vs[iter.start.val]'hposVs := by
      have hget := vec_index_usize_eq hap
      rw [hi6Val, hstart, hargsAt iter.start.val hposVs] at hget
      exact Option.some.inj hget.symm
    have hapR : ReadsVal (EngineRd en) ap (sargs[iter.start.val]'hposArgs) := by
      rw [hapEq]
      exact List.Forall₂.getElem hforAll iter.start.val hposVs hposArgs
    have hapMem : ap ∈ vs := hapEq ▸ List.getElem_mem hposVs
    have hapBel : ScopedBy A.Below (sargs[iter.start.val]'hposArgs) :=
      hsargsBel _ (List.getElem_mem hposArgs)
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hq hinv htyR (htcBel en.d.val haBel hABel) htyA (atCursor_of htypi)
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, q2, hpia, hcall⟩ := bind_call_ok hcall
        have hq2 : AllReplies (LegalReply cl own) q2 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hpia; exact allReplies_suffix hq1
        have hapUs1 : UsableBy o (G1.handles.val ap) := by
          rw [hp1.ghost.valOrigin hapR]; exact hargUs ap hapMem
        obtain ⟨G2, hp2, hpiaOut⟩ := hPiApply q1 hq1 hp1.inv hpiR_o (hapR.mono hp1.ext)
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
          (hp1.sameD ▸ hapBel en.d.val hABel) hoA (hapUs1 Δ hoA) (atCursor_of hpia)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e4 =>
          obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e4, rfl, hpiaOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok tyNext =>
          obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
          have hjoinRef : (o.join (G1.handles.val ap)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines hΔ' (hapUs1 Δ' hΔ')).1
          have hsUs2 : UsableBy o (G2.handles.val s) := by
            rw [hp12.ghost.valOrigin hsR]; exact hsUs
          have hargUs2 : ∀ u ∈ vs, UsableBy o (G2.handles.val u) := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
            have hkA : k < sargs.length := hforAll.length_eq ▸ hk
            rw [hp12.ghost.valOrigin (List.Forall₂.getElem hforAll k hk hkA)]
            exact hargUs _ hu
          have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
            htcNextBel k (hscP k (htcBel k haK hAK)) (hapBel k hAK)
          have hrec := hLoop0 q2 hq2 hp2.inv (hsR.mono hp12.ext)
            (hsp.mono hp12.ext) (spineHandles_mono_pt hp12.ext hbvs)
            ⟨nd, hp12.ext.spines _ _ hnd, hstart, hparamsLen⟩
            (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend)
            htcNextR (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel htcNextBelFull
            hoA hsUs2 hargUs2 (htyNextUs.trans hjoinRef) htyNextA (atCursor_of (MBody.evalWith_call_ok hcall))
          refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
          · obtain ⟨G3, hp3, err, herr⟩ := hrec.1 r en' heq
            exact ⟨G3, hp12.trans hp3, err, herr⟩
          · obtain ⟨G3, τ, T', T1, T2, P2, hp3, hvalR, hscτ, huτ, htyEv', himEv, hpfEv, hwh2, hpi2, hdom2⟩ :=
              hrec.2 valOut enOut heq
            have hp13 := hp12.trans hp3
            have htyEv'_join : TyEvalEv W G3.locals (o.join (G1.handles.val ap)) tcNext T' :=
              htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
            have hinstEv : Evidence W G3.locals o (.inst P (sargs[iter.start.val]'hposArgs) T') :=
              fun Δ' hcur hΔ' =>
                hinstBridge G3.locals T' hp3.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have htyEv0_3 : TyEvalEv W G3.locals o tc T0 := htyEv0_o.mono_locals hg13
            have hwh0_3 : Evidence W G3.locals o (.whnf T0 P) := Evidence.mono_locals hg13 hwh0_o
            have hdropEq : sargs.drop iter.start.val =
                (sargs[iter.start.val]'hposArgs) :: sargs.drop iter1.start.val := by
              rw [hiter1Start]; exact List.drop_eq_getElem_cons hposArgs
            refine ⟨G3, τ, T0, T1, T2, P2, hp13, hvalR, hscτ, huτ, htyEv0_3, ?_, hpfEv, hwh2, hpi2, hdom2⟩
            rw [hdropEq]
            intro Δ' hcur hΔ'
            exact .instManyCons (hwh0_3 Δ' hcur hΔ') hpiR_o.isPi (hinstEv Δ' hcur hΔ') (himEv Δ' hcur hΔ')
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨s10, q1, hinner, hcall⟩ := bind_call_ok hcall
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    have hs10Eq : s10 = out := by
      cases s10 with
      | inl _ => exact Result.ok_injective hcall
      | inr _ => exact Result.ok_injective hcall
    subst hs10Eq
    have hrec := hInner q hq hinv hsR (Nat.zero_le _) rfl htyR
      haBel hABel htcBel hoA hsUs htyUs htyA (atCursor_of hinner)
    have hdropNil : sargs.drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by rw [hsargsLen, ← hend]; exact hge)
    refine ⟨hrec.1, fun valOut enOut heq => ?_⟩
    obtain ⟨G1, τ, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, hpfEv, hwh2, hpi2, hdom2⟩ :=
      hrec.2 valOut enOut heq
    refine ⟨G1, τ, T0, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, ?_, ?_, hwh2, hpi2, hdom2⟩
    · rw [hdropNil]; exact fun _ _ _ => .instManyNil
    · simpa [UScalar.ofNatCore_val_eq] using hpfEv

end Layered.Nbe.Physical
