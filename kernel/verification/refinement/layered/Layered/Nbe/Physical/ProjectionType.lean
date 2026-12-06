import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD

/-!
# Batch D: `projection_type_loop0_loop0`, `projection_type_loop0`, and `projection_type`

Proves step preservation on `Proof.Core` for all 3 `projection_type` components:
- `nbe.Engine.projection_type_loop0_loop0` (`ProjTypeLoop0Loop0Spec`),
- `nbe.Engine.projection_type_loop0` (`ProjTypeLoop0Spec`),
- `nbe.Engine.projection_type` (`ProjTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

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

private theorem forall₂_getElem_pt {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) (k : Nat) (hx : k < xs.length) (hy : k < ys.length) :
    P (xs[k]'hx) (ys[k]'hy) := by
  induction h generalizing k with
  | nil => simp at hx
  | cons hp _ ih =>
    cases k with
    | zero => exact hp
    | succ k' => exact ih k' (by simpa using hx) (by simpa using hy)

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

/-- Batch D step theorem for `nbe.Engine.projection_type_loop0_loop0` on `Proof.Core`. -/
theorem projection_type_loop0_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Loop0Spec W (Proof.Core.projection_type_loop0_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type_loop0_loop0.eq_body]
  intro G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
    i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
    s1 s2 e c s3 s4 e1 c1 s5 s6 e2 c2 s7 s8 e3 c3 s9 s10 e4 c4
    a A tc o out hinv hsR hle hend htyR haBel hABel htcBel hoA hsUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.projection_type_loop0_loop0.body] at hcall
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_u32_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s11, hs11, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    cases r0 with
    | Err _ =>
      obtain ⟨⟨f1, self2⟩, hperr, hs11'⟩ := bind_eq_ok hs11
      rw [projection_error_spec hperr] at hs11'
      cases Result.ok_injective hs11'
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, f1, rfl⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
      have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
        hwh0 Δ' hcur (htyUs Δ' hΔ')
      obtain ⟨⟨b4, self2⟩, hpub, hs11⟩ := bind_eq_ok hs11
      have ⟨hself2, hpubFalse⟩ := pi_uses_binder_avoids hp1.inv hpiR_o hpub
      subst self2
      obtain ⟨s12, hs12, hs11⟩ := bind_eq_ok hs11
      obtain ⟨s13, hs13, hs11⟩ := bind_eq_ok hs11
      have hs12Spec :
          (∃ G2 self2' field fieldVal, s12 = .inl (self2', iter1, field) ∧
            EnginePost W G1 Δ self1 self2' G2 ∧
            ReadsVal (EngineRd self2') field fieldVal ∧
            ScopedBy (fun k => a.Below k ∧ A.Below k) fieldVal ∧
            UsableBy o (G2.handles.val field) ∧
            ((∃ D, (prop = true → Evidence W G2.locals o (.dom P D) ∧
                Evidence W G2.locals o (.propGuard prop D)) ∧
              Evidence W G2.locals o (.project a n iter.start.val fieldVal)) ∨
             (fieldVal = .unused ∧ PiAvoids W P))) ∨
          (∃ G2 rErr self2', s12 = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
            ∃ err, rErr = .Err err) := by
        cases b4 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs12
          cases Result.ok_injective hs12
          exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
            .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
            by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
            .inr ⟨rfl, hpubFalse rfl⟩⟩
        | true =>
          simp only [↓reduceIte] at hs12
          obtain ⟨s13a, hs13a, hs12⟩ := bind_eq_ok hs12
          obtain ⟨s14a, hs14a, hs12⟩ := bind_eq_ok hs12
          have hs13aSpec :
              (∃ G2 self2', s13a = .inl (self2', iter1) ∧ EnginePost W G1 Δ self1 self2' G2 ∧
                (prop = true → ∃ D, Evidence W G2.locals o (.dom P D) ∧
                  Evidence W G2.locals o (.propGuard prop D))) ∨
              (∃ G2 rErr self2', s13a = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
                ∃ err, rErr = .Err err) := by
            cases prop with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs13a
              cases Result.ok_injective hs13a
              exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => nomatch hc0⟩
            | true =>
              simp only [↓reduceIte] at hs13a
              obtain ⟨⟨r1, self3⟩, hdom, hs13a⟩ := bind_eq_ok hs13a
              obtain ⟨s14b, hs14b, hs13a⟩ := bind_eq_ok hs13a
              obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
                (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA hdom
              cases r1 with
              | Err e1 =>
                cases Result.ok_injective hs14b
                cases Result.ok_injective hs13a
                exact .inr ⟨G2, .Err e1, self3, rfl, hp2, e1, rfl⟩
              | Ok valD =>
                obtain ⟨D, hDR, hscD, huD, hevD⟩ := hdomOut
                obtain ⟨⟨r2, self4⟩, hisp, hs14b⟩ := bind_eq_ok hs14b
                obtain ⟨s15b, hs15b, hs14b⟩ := bind_eq_ok hs14b
                obtain ⟨G3, hp3, hispOut⟩ := hc.is_prop_type hp2.inv hDR
                  (hp2.sameD ▸ hp1.sameD ▸ hscD en.d.val (hscP en.d.val (htcBel en.d.val haBel hABel)))
                  (huD Δ hoA) hisp
                have hp23 := hp2.trans hp3
                cases r2 with
                | Err e2 =>
                  cases Result.ok_injective hs15b
                  cases Result.ok_injective hs14b
                  cases Result.ok_injective hs13a
                  exact .inr ⟨G3, .Err e2, self4, rfl, hp23, e2, rfl⟩
                | Ok isP =>
                  cases isP with
                  | true =>
                    simp only [↓reduceIte] at hs15b
                    cases Result.ok_injective hs15b
                    cases Result.ok_injective hs14b
                    cases Result.ok_injective hs13a
                    exact .inl ⟨G3, self4, rfl, hp23, fun _ => ⟨D,
                      Evidence.mono_locals hp3.ghost.locals hevD,
                      fun Δ' hcur hΔ' => .propGuardCheck (hispOut Δ' hcur (huD Δ' hΔ'))⟩⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs15b
                    obtain ⟨⟨f1, self5⟩, hperr, hs15b'⟩ := bind_eq_ok hs15b
                    rw [projection_error_spec hperr] at hs15b'
                    cases Result.ok_injective hs15b'
                    cases Result.ok_injective hs14b
                    cases Result.ok_injective hs13a
                    exact .inr ⟨G3, .Err f1, self4, rfl, hp23, f1, rfl⟩
          rcases hs13aSpec with ⟨G2, self2', rfl, hp2, hpropEv⟩ | ⟨G2, rErr, self2', rfl, hp2, err, rfl⟩
          · obtain ⟨⟨r2, self4⟩, hproj, hs14a⟩ := bind_eq_ok hs14a
            have hsUs2 : UsableBy o (G2.handles.val s) := by
              rw [(hp1.trans hp2).ghost.valOrigin hsR]; exact hsUs
            obtain ⟨G3, hp3, hprojOut⟩ := hc.project hp2.inv (hsR.mono (hp1.ext.trans hp2.ext))
              (hp2.sameD ▸ hp1.sameD ▸ haBel) (hsUs2 Δ hoA) hproj
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err e2 =>
              cases Result.ok_injective hs14a
              cases Result.ok_injective hs12
              exact .inr ⟨G3, .Err e2, self4, rfl, hp23, e2, rfl⟩
            | Ok fvH =>
              cases Result.ok_injective hs14a
              cases Result.ok_injective hs12
              obtain ⟨fv, hfvR, hscFv, huFv, hevFv⟩ := hprojOut
              refine .inl ⟨G3, self4, fvH, fv, rfl, hp23, hfvR, fun k hk => hscFv k hk.1,
                huFv.trans hsUs2, .inl ?_⟩
              cases prop with
              | false =>
                exact ⟨.unused, fun hc0 => (nomatch hc0),
                  fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs2 Δ' hΔ')⟩
              | true =>
                obtain ⟨D, hdomD, hpgD⟩ := hpropEv rfl
                exact ⟨D, fun _ => ⟨Evidence.mono_locals hp3.ghost.locals hdomD,
                  Evidence.mono_locals hp3.ghost.locals hpgD⟩,
                  fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs2 Δ' hΔ')⟩
          · cases Result.ok_injective hs14a
            cases Result.ok_injective hs12
            exact .inr ⟨G2, .Err err, self2', rfl, hp2, err, rfl⟩
      rcases hs12Spec with ⟨G2, self2', field, fieldVal, rfl, hp2, hfvR, hscFv, huFv, hfieldKind⟩ |
          ⟨G2, rErr, self2', rfl, hp2, err, rfl⟩
      · have hp12 := hp1.trans hp2
        obtain ⟨⟨r1, self4⟩, hpia, hs13⟩ := bind_eq_ok hs13
        have hpiR2 := piRep_mono_post hp2 hpiR_o
        obtain ⟨G3, hp3, hpiaOut⟩ := hc.pi_apply hp2.inv hpiR2 hfvR
          (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
          (hp12.sameD ▸ hscFv en.d.val ⟨haBel, hABel⟩) hoA (huFv Δ hoA) hpia
        have hp13 := hp12.trans hp3
        cases r1 with
        | Err e5 =>
          cases Result.ok_injective hs13
          cases Result.ok_injective hs11
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok tyNext =>
          cases Result.ok_injective hs13
          cases Result.ok_injective hs11
          obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
          have hjoinRef : (o.join (G2.handles.val field)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines hΔ' (huFv Δ' hΔ')).1
          have hsUs3 : UsableBy o (G3.handles.val s) := by
            rw [hp13.ghost.valOrigin hsR]; exact hsUs
          have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
            htcNextBel k (hscP k (htcBel k haK hAK)) (hscFv k ⟨haK, hAK⟩)
          have hrec := hc.projection_type_loop0_0 hp3.inv (hsR.mono hp13.ext)
            (by rw [hiter1Start]; rw [hend] at hlt; omega) (hiter1End.trans hend) htcNextR
            (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) htcNextBelFull hoA hsUs3
            (htyNextUs.trans hjoinRef) htyNextA hcall
          refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
          · obtain ⟨G4, hp4, err, herr⟩ := hrec.1 r en' heq
            exact ⟨G4, hp13.trans hp4, err, herr⟩
          · obtain ⟨G4, τ, T', T2, P2, hp4, hvalR, hscτ, huτ, htyEv', hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
              hrec.2 valOut enOut heq
            have hp14 := hp13.trans hp4
            have htyEv'_join : TyEvalEv W G4.locals (o.join (G2.handles.val field)) tcNext T' :=
              htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
            have hinstEv : Evidence W G4.locals o (.inst P fieldVal T') := fun Δ' hcur hΔ' =>
              hinstBridge G4.locals T' hp4.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
            have hg14 : LocalTable.Grows G1.locals G4.locals :=
              ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
            have hg24 : LocalTable.Grows G2.locals G4.locals :=
              (hp3.ghost.trans hp4.ghost hp3.ext).locals
            have htyEv0_4 : TyEvalEv W G4.locals o tc T0 := htyEv0_o.mono_locals hg14
            have hwh0_4 : Evidence W G4.locals o (.whnf T0 P) := Evidence.mono_locals hg14 hwh0_o
            refine ⟨G4, τ, T0, T2, P2, hp14, hvalR, hscτ, huτ, htyEv0_4, ?_, hwh2, hpi2, hdom2, hpg2⟩
            intro Δ' hcur hΔ'
            have hpfNext : Derives W Δ' (.projFields a n prop (iter.start.val + 1) i.val T' T2) :=
              hiter1Start ▸ hpfEv Δ' hcur hΔ'
            rcases hfieldKind with ⟨D, hpropD, hprojEv⟩ | ⟨rfl, havoids⟩
            · exact .projFieldsUses (hend ▸ hlt) (hwh0_4 Δ' hcur hΔ') hpiR_o.isPi
                (fun hp => Evidence.mono_locals hg24 (hpropD hp).1 Δ' hcur hΔ')
                (fun hp => Evidence.mono_locals hg24 (hpropD hp).2 Δ' hcur hΔ')
                (Evidence.mono_locals hg24 hprojEv Δ' hcur hΔ')
                (hinstEv Δ' hcur hΔ') hpfNext
            · exact .projFieldsAvoids (hend ▸ hlt) (hwh0_4 Δ' hcur hΔ') hpiR_o.isPi
                havoids (hinstEv Δ' hcur hΔ') hpfNext
      · cases Result.ok_injective hs13
        cases Result.ok_injective hs11
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, err, rfl⟩,
               fun _ _ heq => nomatch heq⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    have hstartEq : iter.start.val = i.val := by rw [hend] at hge; omega
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s11, hs11, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    cases r0 with
    | Err _ =>
      obtain ⟨⟨f1, self2⟩, hperr, hs11'⟩ := bind_eq_ok hs11
      rw [projection_error_spec hperr] at hs11'
      cases Result.ok_injective hs11'
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, f1, rfl⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
      have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
        hwh0 Δ' hcur (htyUs Δ' hΔ')
      obtain ⟨⟨r1, self2⟩, hdom, hs11⟩ := bind_eq_ok hs11
      obtain ⟨s12, hs12, hs11⟩ := bind_eq_ok hs11
      obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
        (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA hdom
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs12
        cases Result.ok_injective hs11
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e1, rfl⟩,
               fun _ _ heq => nomatch heq⟩
      | Ok valT =>
        obtain ⟨τ, hτR, hscτ, huτ, hevDom⟩ := hdomOut
        obtain ⟨s13, hs13, hs12⟩ := bind_eq_ok hs12
        cases prop with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs13
          cases Result.ok_injective hs13
          cases Result.ok_injective hs12
          cases Result.ok_injective hs11
          cases Result.ok_injective hcall
          refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
          cases heq
          refine ⟨G2, τ, T0, T0, P, hp12, hτR,
            fun k hk => hscτ k (hscP k (htcBel k hk.1 hk.2)), huτ,
            htyEv0_o.mono_locals hp2.ghost.locals,
            fun _ _ _ => hstartEq ▸ .projFieldsDone,
            Evidence.mono_locals hp2.ghost.locals hwh0_o, hpiR_o.isPi, hevDom,
            fun _ _ _ => .propGuardSkip⟩
        | true =>
          simp only [↓reduceIte] at hs13
          obtain ⟨⟨r2, self3⟩, hisp, hs13⟩ := bind_eq_ok hs13
          obtain ⟨s14, hs14, hs13⟩ := bind_eq_ok hs13
          obtain ⟨G3, hp3, hispOut⟩ := hc.is_prop_type hp2.inv hτR
            (hp12.sameD ▸ hscτ en.d.val (hscP en.d.val (htcBel en.d.val haBel hABel)))
            (huτ Δ hoA) hisp
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e5 =>
            cases Result.ok_injective hs14
            cases Result.ok_injective hs13
            cases Result.ok_injective hs12
            cases Result.ok_injective hs11
            cases Result.ok_injective hcall
            exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl⟩,
                   fun _ _ heq => nomatch heq⟩
          | Ok isP =>
            cases isP with
            | true =>
              simp only [↓reduceIte] at hs14
              cases Result.ok_injective hs14
              cases Result.ok_injective hs13
              cases Result.ok_injective hs12
              cases Result.ok_injective hs11
              cases Result.ok_injective hcall
              refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
              cases heq
              have hg13 : LocalTable.Grows G1.locals G3.locals :=
                (hp2.ghost.trans hp3.ghost hp2.ext).locals
              refine ⟨G3, τ, T0, T0, P, hp13, hτR.mono hp3.ext,
                fun k hk => hscτ k (hscP k (htcBel k hk.1 hk.2)),
                by rw [hp3.ghost.valOrigin hτR]; exact huτ,
                htyEv0_o.mono_locals hg13,
                fun _ _ _ => hstartEq ▸ .projFieldsDone,
                Evidence.mono_locals hg13 hwh0_o, hpiR_o.isPi,
                Evidence.mono_locals hp3.ghost.locals hevDom,
                fun Δ' hcur hΔ' => .propGuardCheck (hispOut Δ' hcur (huτ Δ' hΔ'))⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs14
              obtain ⟨⟨f1, self4⟩, hperr, hs14'⟩ := bind_eq_ok hs14
              rw [projection_error_spec hperr] at hs14'
              cases Result.ok_injective hs14'
              cases Result.ok_injective hs13
              cases Result.ok_injective hs12
              cases Result.ok_injective hs11
              cases Result.ok_injective hcall
              exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, f1, rfl⟩,
                     fun _ _ heq => (nomatch heq)⟩

/-- Batch D step theorem for `nbe.Engine.projection_type_loop0` on `Proof.Core`. -/
theorem projection_type_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Spec W (Proof.Core.projection_type_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type_loop0.eq_body]
  intro G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
    i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
    s1 s2 e c s3 s4 e1 c1 s5 s6 e2 c2 s7 s8 e3 c3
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
    obtain ⟨i5, hi5, hcall⟩ := bind_eq_ok hcall
    obtain ⟨ap, hap, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s9, hs9, hcall⟩ := bind_eq_ok hcall
    have hi5Val : i5.val = start.val + iter.start.val := by
      have hadd : UScalar.add start iter.start = ok i5 := hi5
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    have hposVs : iter.start.val < vs.length := by rw [hvsLen, ← hparamsLen, ← hend]; exact hlt
    have hposArgs : iter.start.val < sargs.length := by rw [hsargsLen, ← hend]; exact hlt
    have hapEq : ap = vs[iter.start.val]'hposVs := by
      have hget := vec_index_usize_eq hap
      rw [hi5Val, hstart, hargsAt iter.start.val hposVs] at hget
      exact Option.some.inj hget.symm
    have hapR : ReadsVal (EngineRd en) ap (sargs[iter.start.val]'hposArgs) := by
      rw [hapEq]
      exact forall₂_getElem_pt hforAll iter.start.val hposVs hposArgs
    have hapMem : ap ∈ vs := hapEq ▸ List.getElem_mem hposVs
    have hapBel : ScopedBy A.Below (sargs[iter.start.val]'hposArgs) :=
      hsargsBel _ (List.getElem_mem hposArgs)
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    cases r0 with
    | Err _ =>
      obtain ⟨⟨f1, self2⟩, hperr, hs9'⟩ := bind_eq_ok hs9
      rw [projection_error_spec hperr] at hs9'
      cases Result.ok_injective hs9'
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, f1, rfl⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
      have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
        hwh0 Δ' hcur (htyUs Δ' hΔ')
      obtain ⟨⟨r1, self2⟩, hpia, hs9⟩ := bind_eq_ok hs9
      have hapUs1 : UsableBy o (G1.handles.val ap) := by
        rw [hp1.ghost.valOrigin hapR]; exact hargUs ap hapMem
      obtain ⟨G2, hp2, hpiaOut⟩ := hc.pi_apply hp1.inv hpiR_o (hapR.mono hp1.ext)
        (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
        (hp1.sameD ▸ hapBel en.d.val hABel) hoA (hapUs1 Δ hoA) hpia
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e4 =>
        cases Result.ok_injective hs9
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e4, rfl⟩,
               fun _ _ heq => nomatch heq⟩
      | Ok tyNext =>
        cases Result.ok_injective hs9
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
          rw [hp12.ghost.valOrigin (forall₂_getElem_pt hforAll k hk hkA)]
          exact hargUs _ hu
        have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
          htcNextBel k (hscP k (htcBel k haK hAK)) (hapBel k hAK)
        have hrec := hc.projection_type_loop0 hp2.inv (hsR.mono hp12.ext)
          (hsp.mono hp12.ext) (spineHandles_mono_pt hp12.ext hbvs)
          ⟨nd, hp12.ext.spines _ _ hnd, hstart, hparamsLen⟩
          (by rw [hiter1Start]; rw [hend] at hlt; omega) (hiter1End.trans hend)
          htcNextR (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel htcNextBelFull
          hoA hsUs2 hargUs2 (htyNextUs.trans hjoinRef) htyNextA hcall
        refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
        · obtain ⟨G3, hp3, err, herr⟩ := hrec.1 r en' heq
          exact ⟨G3, hp12.trans hp3, err, herr⟩
        · obtain ⟨G3, τ, T', T1, T2, P2, hp3, hvalR, hscτ, huτ, htyEv', himEv, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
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
          refine ⟨G3, τ, T0, T1, T2, P2, hp13, hvalR, hscτ, huτ, htyEv0_3, ?_, hpfEv, hwh2, hpi2, hdom2, hpg2⟩
          rw [hdropEq]
          intro Δ' hcur hΔ'
          exact .instManyCons (hwh0_3 Δ' hcur hΔ') hpiR_o.isPi (hinstEv Δ' hcur hΔ') (himEv Δ' hcur hΔ')
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨s9, hinner, hcall⟩ := bind_eq_ok hcall
    have hs9Eq : s9 = out := by
      cases s9 with
      | inl _ => exact Result.ok_injective hcall
      | inr _ => exact Result.ok_injective hcall
    subst hs9Eq
    have hrec := hc.projection_type_loop0_0 hinv hsR (Nat.zero_le _) rfl htyR
      haBel hABel htcBel hoA hsUs htyUs htyA hinner
    have hdropNil : sargs.drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by rw [hsargsLen, ← hend]; exact hge)
    refine ⟨hrec.1, fun valOut enOut heq => ?_⟩
    obtain ⟨G1, τ, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
      hrec.2 valOut enOut heq
    refine ⟨G1, τ, T0, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, ?_, ?_, hwh2, hpi2, hdom2, hpg2⟩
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
    exact ⟨G1, hp1, trivial⟩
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
            have hneCheck : sn != n ↔ sn ≠ n := by simp
            by_cases hsn : sn = n
            · subst hsn
              have hneF : (sn != sn) = false := by simp
              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨r1, hdecl, hcall⟩ := bind_eq_ok hcall
              cases r1 with
              | Err e1 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp1, trivial⟩
              | Ok val1 =>
                dsimp only at hcall
                obtain ⟨s1Guard, hs1Guard, hcall⟩ := bind_eq_ok hcall
                have hs1GuardSpec :
                    (s1Guard = .inl val1 ∧
                      (check1 = true → self1.unsafe_ = false → val1.unsafe_ = false ∧ val1.partial = false)) ∨
                    (∃ err, s1Guard = .inr (.Err err, self1)) := by
                  cases check1 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                    exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun hc => by cases hc⟩
                  | true =>
                    simp only [↓reduceIte] at hs1Guard
                    obtain ⟨s2Guard, hs2Guard, hs1Guard⟩ := bind_eq_ok hs1Guard
                    have hs2Spec :
                        (s2Guard = .inl () ∧ (self1.unsafe_ = false → val1.unsafe_ = false)) ∨
                        ∃ err, s2Guard = .inr (.Err err, self1) := by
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
                          obtain ⟨f, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          exact .inr ⟨f, (Result.ok_injective hs2Guard).symm⟩
                    rcases hs2Spec with ⟨hs2Inl, hValUn⟩ | ⟨err, hs2Inr⟩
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
                          obtain ⟨f, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          exact .inr ⟨f, (Result.ok_injective hs1Guard).symm⟩
                    · rw [hs2Inr] at hs1Guard; dsimp only at hs1Guard
                      exact .inr ⟨err, (Result.ok_injective hs1Guard).symm⟩
                rcases hs1GuardSpec with ⟨rfl, hValSafe⟩ | ⟨err, rfl⟩
                swap
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G1, hp1, trivial⟩
                dsimp only at hcall
                obtain ⟨di, hwd, _, _, hdiKind, hdiUn, hdiPa⟩ := hp1.inv.world.decl vw sn val1 hvw hdecl
                cases hkind : val1.kind with
                | Inductive params indices ctors rec refl nst all result idx =>
                  rw [hkind] at hcall
                  by_cases hind0 : indices = 0#usize
                  · subst hind0
                    have hindNe : (0#usize != 0#usize) = false := by simp
                    simp only [hindNe, Bool.false_eq_true, ↓reduceIte] at hcall
                    by_cases hct1 : alloc.vec.Vec.len ctors = 1#usize
                    · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = false := by simp [hct1]
                      simp only [hctNe, Bool.false_eq_true, ↓reduceIte] at hcall
                      obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd self1) sp vs := by
                        cases hsp with
                        | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
                      obtain ⟨i4, hsplen, hcall⟩ := bind_eq_ok hcall
                      simp only [lift, bind_ok] at hcall
                      have hi4Val : i4.val = vs.length := view_spine_len_spec hvw hbvs hsplen
                      have hforAll := spine_forall2_pt hsp hbvs
                      have hsargsLen : sargs.length = i4.val := by rw [← hforAll.length_eq, hi4Val]
                      by_cases hspEq : UScalar.cast .Usize i4 = params
                      · have hspNe : (UScalar.cast .Usize i4 != params) = false := by simp [hspEq]
                        simp only [hspNe, Bool.false_eq_true, ↓reduceIte] at hcall
                        have hlenEq : sargs.length = params.val := by
                          rw [hsargsLen, ← cast_u32_usize_val i4, hspEq]
                        obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
                        have hjoinRef : ((G.handles.val s).join (G.handles.val st)).Refines
                            ((G.handles.val s).join (G.handles.val st)) := LocalOrigin.Refines.refl _
                        have hjoinA : ((G.handles.val s).join (G.handles.val st)).Allows Δ :=
                          (LocalOrigin.join_allows_refines hsA hstA).1
                        have hsUsJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G.handles.val s) :=
                          (LocalOrigin.join_allows_refines hsA hstA).2.1
                        have hstUsJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G.handles.val st) :=
                          (LocalOrigin.join_allows_refines hsA hstA).2.2
                        have huBJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G1.handles.val stVal) :=
                          huB.trans hstUsJoin
                        have hs1Spec :
                            (∃ G2 self2 prop, s1 = .inl (self2, prop) ∧
                              EnginePost W G1 Δ self1 self2 G2 ∧
                              Evidence W G2.locals ((G.handles.val s).join (G.handles.val st))
                                (.projProp (if check1 then .full else .io) (.neutral (.const sn us cls) sargs) prop)) ∨
                            (∃ G2 rErr self2, s1 = .inr (rErr, self2) ∧
                              EnginePost W G1 Δ self1 self2 G2 ∧ ∃ err, rErr = .Err err) := by
                          cases check1 with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
                            cases Result.ok_injective hs1
                            exact .inl ⟨G1, self1, false, rfl, EnginePost.refl hp1.inv, fun _ _ _ => .projPropIO⟩
                          | true =>
                            simp only [↓reduceIte] at hs1 ⊢
                            obtain ⟨b2, hb2, hs1⟩ := bind_eq_ok hs1
                            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                            have hpos := Inv.of_terms_level_eq_zero hp1.inv hwd (hdiKind.trans hkind) hb2
                            cases b2 with
                            | true =>
                              simp only [↓reduceIte] at hs2
                              cases Result.ok_injective hs2
                              cases Result.ok_injective hs1
                              exact .inl ⟨G1, self1, true, rfl, EnginePost.refl hp1.inv,
                                fun _ _ _ => .projPropDeclared hpos⟩
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                              obtain ⟨⟨r2, self2⟩, hisp, hs2⟩ := bind_eq_ok hs2
                              obtain ⟨G2, hp2, hispOut⟩ := hc.is_prop_type hp1.inv (.neutral hsv (.const hl) hsp)
                                (hp1.sameD ▸ hscB en.d.val hABel) (huBJoin Δ hjoinA) hisp
                              cases r2 with
                              | Err e2 =>
                                cases Result.ok_injective hs2
                                cases Result.ok_injective hs1
                                exact .inr ⟨G2, .Err e2, self2, rfl, hp2, e2, rfl⟩
                              | Ok val2 =>
                                cases Result.ok_injective hs2
                                cases Result.ok_injective hs1
                                exact .inl ⟨G2, self2, val2, rfl, hp2, fun Δ' hcur hΔ' =>
                                  .projPropCheck hpos (hispOut Δ' hcur (huBJoin Δ' hΔ'))⟩
                        rcases hs1Spec with ⟨G2, self2, prop, rfl, hp2, hppEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl⟩
                        · have hp12 := hp1.trans hp2
                          obtain ⟨ctor, hctorIdx, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨⟨r2, self3⟩, hct, hcall⟩ := bind_eq_ok hcall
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
                          obtain ⟨G3, hp3, hctOut⟩ := hc.const_type hp2.inv (hp2.ext.lvls hl) hct
                          have hp13 := hp12.trans hp3
                          cases r2 with
                          | Err e2 =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                            exact ⟨G3, hp13, trivial⟩
                          | Ok val2 =>
                            obtain ⟨T0, hT0R, hclT0, hGval2, hevCT⟩ := hctOut
                            obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨s3, hloop, hcall⟩ := bind_eq_ok hcall
                            have hndGet : self3.s.spines.val[sp.val]? = some nd := by
                              have hg := vec_index_usize_eq hnd
                              rw [cast_u32_usize_val] at hg; exact hg
                            have hndLenEq : params.val = nd.len.val := by
                              obtain ⟨nd0, hnd0, hvsLen0, _⟩ := hbvs
                              have hnd03 := (hp2.ext.trans hp3.ext).spines _ _ hnd0
                              have hEq : nd0 = nd := Option.some.inj (hnd03.symm.trans hndGet)
                              subst hEq
                              rw [← hlenEq, ← hforAll.length_eq, hvsLen0]
                            have hsUs3 : UsableBy ((G.handles.val s).join (G.handles.val st)) (G3.handles.val s) := by
                              rw [hp13.ghost.valOrigin hsR]; exact hsUsJoin
                            have hargUs3 : ∀ u ∈ vs, UsableBy ((G.handles.val s).join (G.handles.val st)) (G3.handles.val u) := by
                              intro u hu
                              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
                              have hkA : k < sargs.length := hforAll.length_eq ▸ hk
                              have hru := forall₂_getElem_pt hforAll k hk hkA
                              rw [(hp2.ghost.trans hp3.ghost hp2.ext).valOrigin hru]
                              exact ((hp1.inv.neuOrigin stVal (.Const sn ls cls) sp vs hsv hbvs).2 _ hu).trans huBJoin
                            have hsargsBel : ∀ x ∈ sargs, ScopedBy A.Below x := fun x hx k hAK => by
                              cases hscB k hAK with | neutral _ h2 => exact h2 x hx
                            have hrec := hc.projection_type_loop0 hp3.inv (hsR.mono hp13.ext)
                              (hsp.mono (hp2.ext.trans hp3.ext))
                              (spineHandles_mono_pt (hp2.ext.trans hp3.ext) hbvs)
                              ⟨nd, hndGet, cast_u32_usize_val nd.start, hndLenEq⟩
                              (Nat.zero_le _) rfl (.val hT0R)
                              (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) hsargsBel
                              (fun k _ _ => hclT0 k) hjoinA hsUs3 hargUs3
                              (by rw [tyOrigin, hGval2]; exact LocalOrigin.Refines.independent _)
                              (by rw [tyAllows, hGval2]; trivial) hloop
                            cases s3 with
                            | inl p1 =>
                              cases Result.ok_injective hcall
                              obtain ⟨G4, hp4, err, rfl⟩ := hrec.1 r en' rfl
                              exact ⟨G4, hp13.trans hp4, trivial⟩
                            | inr p1 =>
                              rcases p1 with ⟨v3, e1⟩
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                              obtain ⟨G4, τ, T0', T1, T2, P2, hp4, hv3R, hscτ, huτ, htyEv0,
                                himEv, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ := hrec.2 v3 e1 rfl
                              change T0' = T0 at htyEv0
                              subst T0'
                              have hp14 := hp13.trans hp4
                              have hg14 : LocalTable.Grows G1.locals G4.locals :=
                                ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
                              have hg24 : LocalTable.Grows G2.locals G4.locals :=
                                (hp3.ghost.trans hp4.ghost hp3.ext).locals
                              have hwh4 := Evidence.mono_locals hg14 hevWh
                              have hpp4 := Evidence.mono_locals hg24 hppEv
                              have hct4 := Evidence.mono_locals hp4.ghost.locals hevCT
                              have htakeEq : sargs.take params.val = sargs.drop 0 := by
                                rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlenEq)]
                              refine ⟨G4, hp14, τ, hv3R, hscτ, huτ, ?_⟩
                              cases check1 with
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hpp4 ⊢
                                intro Δ' hcur hΔ'
                                exact .projType (hwh4 Δ' hcur (hstUsJoin Δ' hΔ')) hwd
                                  (fun hg => by cases hg) (hdiKind.trans hkind)
                                  hctorsList ⟨rfl, hlenEq⟩ (hpp4 Δ' hcur hΔ') (hct4 Δ' hcur trivial)
                                  (by rw [htakeEq]; simpa [UScalar.ofNatCore_val_eq] using himEv Δ' hcur hΔ')
                                  (hpfEv Δ' hcur hΔ') (hwh2 Δ' hcur hΔ') hpi2 (hdom2 Δ' hcur hΔ')
                                  (hpg2 Δ' hcur hΔ')
                              | true =>
                                simp only [↓reduceIte] at hpp4 ⊢
                                refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp14.inv.frame.scopeEntry,
                                  fun Δ' hcur _ _ hu' _ hΔ' => ?_⟩
                                have hdiSafe : Δ'.unsafe_ = false → di.Safe := fun huF => by
                                  have hsu : self1.unsafe_ = false := by
                                    rw [hp1.inv.frame.unsafe_]; exact hu'.symm.trans huF
                                  obtain ⟨hu1, hp1_⟩ := hValSafe rfl hsu
                                  exact ⟨hdiUn.trans hu1, hdiPa.trans hp1_⟩
                                exact .projType (hwh4 Δ' hcur (hstUsJoin Δ' hΔ')) hwd
                                  (fun _ => hdiSafe) (hdiKind.trans hkind)
                                  hctorsList ⟨rfl, hlenEq⟩ (hpp4 Δ' hcur hΔ') (hct4 Δ' hcur trivial)
                                  (by rw [htakeEq]; simpa [UScalar.ofNatCore_val_eq] using himEv Δ' hcur hΔ')
                                  (hpfEv Δ' hcur hΔ') (hwh2 Δ' hcur hΔ') hpi2 (hdom2 Δ' hcur hΔ')
                                  (hpg2 Δ' hcur hΔ')
                        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                          exact ⟨G2, hp1.trans hp2, trivial⟩
                      · have hspNe : (UScalar.cast .Usize i4 != params) = true := by simp [hspEq]
                        simp only [hspNe, ↓reduceIte] at hcall
                        obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                        rw [projection_error_spec hperr] at hcall'
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                        exact ⟨G1, hp1, trivial⟩
                    · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = true := by simp [hct1]
                      simp only [hctNe, ↓reduceIte] at hcall
                      obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                      rw [projection_error_spec hperr] at hcall'
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                      exact ⟨G1, hp1, trivial⟩
                  · have hindNe : (indices != 0#usize) = true := by simp [hind0]
                    simp only [hindNe, ↓reduceIte] at hcall
                    obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                    rw [projection_error_spec hperr] at hcall'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                    exact ⟨G1, hp1, trivial⟩
                | _ =>
                  rw [hkind] at hcall
                  obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                  rw [projection_error_spec hperr] at hcall'
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                  exact ⟨G1, hp1, trivial⟩
            · have hneT : (sn != n) = true := by simp [hsn]
              simp only [hneT, ↓reduceIte] at hcall
              obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
              rw [projection_error_spec hperr] at hcall'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
              exact ⟨G1, hp1, trivial⟩
        | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
          rw [hsv] at hsv'; cases hsv'
      | _ =>
        obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
        rw [projection_error_spec hperr] at hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G1, hp1, trivial⟩
    | _ =>
      obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
      rw [projection_error_spec hperr] at hcall'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1, trivial⟩

end Layered.Nbe.Physical
