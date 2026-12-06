import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD

/-!
# Batch D: `checked_head_type`, `checked_type`, and Its Four Closures

Proves step preservation on `Proof.Core` for all 6 `checked_type` components:
- `nbe.Engine.checked_head_type` (`CheckedHeadTypeSpec`),
- `nbe.Engine.checked_type.closure.closure` (`UnderInferFullClosureSpec`),
- `nbe.Engine.checked_type.closure.closure_1` (`CheckedTypeClosure1Spec`),
- `nbe.Engine.checked_type.closure.closure_2` (`CheckedTypeClosure2Spec`),
- `nbe.Engine.checked_type.closure` (`CheckedTypeClosureSpec`),
- `nbe.Engine.checked_type` (`CheckedTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-- Batch D step theorem for `nbe.Engine.checked_head_type` on `Proof.Core`. -/
theorem checked_head_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedHeadTypeSpec W (Proof.Core.checked_head_type (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_head_type.eq_body]
  intro G Δ en en' h ch r hinv hh hbel hallow hcall
  core_opaque dsimp only [Proof.Core.checked_head_type.body] at hcall
  cases h with
  | Proj n i s =>
    cases hh with
    | proj hsR =>
      rename_i vs
      have hsBel : vs.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | proj h2 => exact h2
      obtain ⟨⟨r0, self1⟩, hct, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G1, hp1, hctOut⟩ := hc.checked_type hinv hsR hsBel hallow hct
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hctOut
        have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hsR
        have hallowS1 : (G1.handles.val s).Allows Δ := hsOrig1.symm ▸ hallow
        obtain ⟨G2, hp2, hptOut⟩ := hc.projection_type hp1.inv (hsR.mono hp1.ext) hstR
          (hp1.sameD ▸ hsBel) (hp1.sameD ▸ hscSt en.d.val hsBel)
          hallowS1 (huSt Δ hallow) hcall
        have hp12 := hp1.trans hp2
        refine ⟨G2, hp12, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hptOut
          simp only [↓reduceIte] at hevτ
          have hjoinRef : ((G1.handles.val s).join (G1.handles.val val)).Refines (G.handles.val s) := by
            intro Δ' hΔ'
            rw [hsOrig1]
            exact (LocalOrigin.join_allows_refines hΔ' (huSt Δ' hΔ')).1
          obtain ⟨info, hinfo, hderSt⟩ := hevSt.mono hp2.ghost.locals hp2.ghost.scopes
          obtain ⟨info2, hinfo2, hderPt⟩ := hevτ
          have hinfoEq : info2 = info := Option.some.inj (hinfo2.symm.trans hinfo)
          subst hinfoEq
          refine ⟨τ, htR, ?_, huτ.trans hjoinRef, info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
            .headProj (hderSt Δ' hcur hp' hsc' hu' hpa' hΔ')
              (hderPt Δ' hcur hp' hsc' hu' hpa' (hjoinRef Δ' hΔ'))⟩
          intro k hk
          have hsk : vs.Below k := by
            cases hk with | neutral h1 _ => cases h1 with | proj h2 => exact h2
          exact hscτ k ⟨hsk, hscSt k hsk⟩
  | Const n levels cls =>
    cases hh with
    | const hl =>
      rename_i us
      obtain ⟨⟨r0, self1⟩, hchk, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, hchkOk⟩ := Inv.of_check_constant hinv hl hchk
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      | Ok u0 =>
        obtain ⟨d, hd, hlen, hsafe, hallows, _⟩ := hchkOk rfl
        obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.const hl) hbel hallow hcall
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok t =>
          obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
          refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hp' _ hu' _ hΔ' => ?_⟩
          have hct := (Derives.headTy_const_inv (hevT Δ' hcur hΔ')).1
          exact .headConst hd hlen (fun _ => ⟨fun huF => hsafe (by simpa [hu'] using huF),
            fun u huMem => by simpa [Ctx.Allows, hp'] using hallows u huMem⟩) hct
  | Var lv ty =>
    cases hh with
    | rigid htyR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.rigid htyR) hbel hallow hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headRigid => exact .headRigid
  | Local lid =>
    cases hh with
    | loc hinfo htyR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.loc hinfo htyR) hbel hallow hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headLoc => exact .headLoc

/-- Batch D step theorem for `checked_type.closure.closure` on `Proof.Core`. -/
theorem checked_type_cc0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerR, huInner⟩ := hinv.of_extend hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hjoinRef : ((G.handles.env env1).join (G.handles.val x)).Refines o := by
    intro Δ' hΔ'
    exact (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1
  have huInnerO : UsableBy o (G1.handles.env inner) := huInner.trans hjoinRef
  have hallowInner : (G1.handles.env inner).Allows Δ := huInnerO Δ hoA
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerR
    (hp1.sameD ▸ CEnv.Below.push hσBel hxBel) hallowInner hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok t =>
    obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hinfOut
    simp only [↓reduceIte] at hevτ
    have hevOrigRef : (evalOrigin W Δ G1.handles inner body).Refines o := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfb
        obtain ⟨c0, rfl⟩ := hFreeB hfb
        have hEq : Δ'.context = Δ.context := by
          have hc0 : Δ.context = c0 := hoA
          have hc' : Δ'.context = c0 := hΔ'
          omega
        exact hEq
      · exact huInnerO Δ' hΔ'
    obtain ⟨info, hinfo, hder⟩ := hevτ
    refine ⟨τ, htR, fun k ⟨h1, h2⟩ => hscτ k (CEnv.Below.push h1 h2), huτ.trans hevOrigRef,
      info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
        hder Δ' hcur hp' hsc' hu' hpa' (hevOrigRef Δ' hΔ')⟩

/-- Batch D step theorem for `checked_type.closure.closure_1` on `Proof.Core`. -/
theorem checked_type_cc1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeClosure1Spec W
      (Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerR, huInner⟩ := hinv.of_extend hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hjoinRef : ((G.handles.env env1).join (G.handles.val x)).Refines o := by
    intro Δ' hΔ'
    exact (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1
  have huInnerO : UsableBy o (G1.handles.env inner) := huInner.trans hjoinRef
  have hallowInner : (G1.handles.env inner).Allows Δ := huInnerO Δ hoA
  obtain ⟨⟨r1, en2⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerR
    (hp1.sameD ▸ CEnv.Below.push hσBel hxBel) hallowInner hinf
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp12, trivial⟩
  | Ok val =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    simp only [↓reduceIte] at hevBt
    have hevOrigRef : (evalOrigin W Δ G1.handles inner body).Refines o := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfb
        obtain ⟨c0, rfl⟩ := hFreeB hfb
        have hc0 : Δ.context = c0 := hoA
        have hc' : Δ'.context = c0 := hΔ'
        change Δ'.context = Δ.context; omega
      · exact huInnerO Δ' hΔ'
    have huValO : UsableBy o (G2.handles.val val) := huBt.trans hevOrigRef
    obtain ⟨G3, hp3, hsslOut⟩ := hc.source_sort_level hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hxBel)) (huValO Δ hoA) hcall
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok l =>
      obtain ⟨u, hl, hwh⟩ := hsslOut
      obtain ⟨info, hinfo, hderBt⟩ := hevBt.mono hp3.ghost.locals hp3.ghost.scopes
      exact ⟨u, bt, hl,
        ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          hderBt Δ' hcur hp' hsc' hu' hpa' (hevOrigRef Δ' hΔ')⟩,
        fun Δ' hcur hΔ' => hwh Δ' hcur (huValO Δ' hΔ')⟩

/-- Batch D step theorem for `checked_type.closure.closure_2` on `Proof.Core`. -/
theorem checked_type_cc2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeClosure2Spec W
      (Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.eq_body]
  intro G Δ en en' p x vp vx r hinv hpR hpi hxR hpBel hxBel hallowP hallowX hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.body] at hcall
  obtain ⟨⟨r0, en1⟩, hinst, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hpR hpi hxR hpBel hxBel hallowP hallowX hinst
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, trivial⟩
  | Ok valB =>
    obtain ⟨B, hBR, hscB, huB, hevB⟩ := hinstOut
    have hjoinA : ((G.handles.val p).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowP hallowX).1
    obtain ⟨⟨r1, en2⟩, hct, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hctOut⟩ := hc.checked_type hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hpBel, hxBel⟩) (huB Δ hjoinA) hct
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, trivial⟩
    | Ok valBt =>
      obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hctOut
      have huBtJoin : UsableBy ((G.handles.val p).join (G.handles.val x)) (G2.handles.val valBt) :=
        huBt.trans huB
      obtain ⟨G3, hp3, hvslOut⟩ := hc.value_sort_level hp2.inv hbtR
        (hp12.sameD ▸ hscBt en.d.val (hscB en.d.val ⟨hpBel, hxBel⟩)) (huBtJoin Δ hjoinA) hcall
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok l =>
        obtain ⟨u, hl, hwh⟩ := hvslOut
        obtain ⟨info, hinfo, hderBt⟩ := hevBt.mono hp3.ghost.locals hp3.ghost.scopes
        exact ⟨u, B, bt, hl,
          Evidence.mono_locals (hp2.ghost.trans hp3.ghost hp2.ext).locals hevB,
          ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
            hderBt Δ' hcur hp' hsc' hu' hpa' (huB Δ' hΔ')⟩,
          fun Δ' hcur hΔ' => hwh Δ' hcur (huBtJoin Δ' hΔ')⟩

/-- Batch D step theorem for `nbe.Engine.checked_type.closure` on `Proof.Core`. -/
theorem checked_type_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeClosureSpec W
      (Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hread with
    | neutral hsv' hh hsp =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd en) sp vs := by
        cases hsp with
        | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
      have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
      have hargUs := (hinv.neuOrigin v hd sp vs hsv hbvs).2
      obtain ⟨G1, hp1, hspOut⟩ := hc.spine_type hinv hh
        (fun n ls cls heq => hinv.valsClass v hd sp n ls cls hsv heq)
        hsp hbvs hbel hallow hheadUs hargUs hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hspOut
        simp only [↓reduceIte] at hevτ
        exact ⟨τ, htR, hscτ, huτ, hevτ⟩
    | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Lam dom env1 body =>
    cases hread with
    | lam hsv' hrep =>
      rw [hsv] at hsv'; cases hsv'
      rename_i σ
      have hσBel : σ.Below en.d.val := by cases hbel with | lam h1 => exact h1
      obtain ⟨hEnvUs, hFreeD, hFreeB⟩ := hinv.closureOrigin.1 v dom env1 body (.inl hsv)
      have hdomOrigRef : (evalOrigin W Δ G.handles env1 dom).Refines (G.handles.val v) := by
        intro Δ' hΔ'
        unfold evalOrigin
        split
        · rename_i hfd
          obtain ⟨c0, hvc⟩ := hFreeD hfd
          rw [hvc] at hallow hΔ'
          change Δ.context = c0 at hallow
          change Δ'.context = c0 at hΔ'
          change Δ'.context = Δ.context; omega
        · exact hEnvUs Δ' hΔ'
      obtain ⟨⟨r0, en1⟩, hinfD, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G1, hp1, hinfDOut⟩ := hc.infer hinv hrep hσBel (hEnvUs Δ hallow) hinfD
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, trivial⟩
      | Ok valDt =>
        obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDOut
        simp only [↓reduceIte] at hevDt
        have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hdomOrigRef
        obtain ⟨⟨r1, en2⟩, hssl, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
          (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtV Δ hallow) hssl
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp12, trivial⟩
        | Ok l1 =>
          obtain ⟨u1, _, hwhDt⟩ := hsslOut
          obtain ⟨⟨r2, en3⟩, hldom, hcall⟩ := bind_eq_ok hcall
          have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.lam hsv hrep)
          obtain ⟨G3, hp3, hldomOut⟩ := hc.lam_domain hp2.inv ((Reads.lam hsv hrep).mono hp12.ext)
            (.inl ⟨dom, σ, body, rfl⟩) (hp12.sameD ▸ hbel) (hvOrig2.symm ▸ hallow) hldom
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e2 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G3, hp13, trivial⟩
          | Ok valD =>
            obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldomOut
            have huDV : UsableBy (G.handles.val v) (G3.handles.val valD) := hvOrig2 ▸ huD
            have hDBel3 : D.Below en3.d.val := hp13.sameD ▸ hscD en.d.val hbel
            obtain ⟨⟨r3, en4⟩, hund, hcall⟩ := bind_eq_ok hcall
            obtain ⟨G4, en3', x, d1, r3', en4', hp4, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
              under_spec hp3.inv hDR hund
            have hp14 := hp13.trans hp4
            have hEnvUs4 : UsableBy (G.handles.val v) (G4.handles.env env1) := by
              rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
            have hxUs4 : UsableBy (G.handles.val v) (G4.handles.val x) := hGx.symm ▸ huDV
            have hσBelD1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
            have hxBelD1 : (CVal.rigidVar en3.d.val D).Below d1.val :=
              .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val]; omega) hDBel3))
                (fun _ hm => nomatch hm)
            obtain ⟨G5, hp5, hccOut⟩ := hc.checked_type_cc0 hinvD1 (hrep.mono hp14.ext) hxR
              hσBelD1 hxBelD1 hallow hEnvUs4 hxUs4 hFreeB hcc
            obtain ⟨hpUnd, hrdEq, hr3Spec⟩ := hfin G5 hp5
            have hp15 := hp13.trans hpUnd
            cases r3' with
            | Err e3 =>
              obtain ⟨e3', rfl⟩ := hr3Spec
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G5, hp15, trivial⟩
            | Ok valBt =>
              subst hr3Spec
              obtain ⟨bt, _, _, _, hevBt⟩ := hccOut
              obtain ⟨⟨v2, en5⟩, hpush, hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              have hDR5 : ReadsVal (EngineRd en4) valD D := hDR.mono (hpUnd.ext)
              have hrep5 : EnvRep (EngineRd en4) env1 σ := hrep.mono hp15.ext
              have huD5 : UsableBy (G.handles.val v) (G5.handles.val valD) := by
                rw [hpUnd.ghost.valOrigin hDR]; exact huDV
              have huEnv5 : UsableBy (G.handles.val v) (G5.handles.env env1) := by
                rw [hp15.ghost.envOrigin hrep]; exact hEnvUs
              obtain ⟨G6, hp6, hv2R, hGv2⟩ := Inv.of_push_lamType hpUnd.inv hDR5 hrep5 hpush huD5 huEnv5 hFreeB
                (hinv.closureOrigin.2.2.1 v dom env1 body (.inl hsv)).2
              have hp16 := hp15.trans hp6
              have hg16 := ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpUnd.ghost (hp2.ext.trans hp3.ext)).trans
                hp6.ghost (hp2.ext.trans hp3.ext |>.trans hpUnd.ext)
              have hg26 := (hp3.ghost.trans hpUnd.ghost hp3.ext).trans hp6.ghost (hp3.ext.trans hpUnd.ext)
              have hg36 := hpUnd.ghost.trans hp6.ghost hpUnd.ext
              obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg16.locals hg16.scopes
              obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp6.ghost.locals hp6.ghost.scopes
              have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
              subst info1
              have hwhDt6 := Evidence.mono_locals hg26.locals hwhDt
              have hdom6 := Evidence.mono_locals hg36.locals hevD
              refine ⟨G6, hp16, .lamType D σ body, hv2R,
                fun k hk => .lamType (hscD k hk) (by cases hk with | lam h1 => exact h1),
                by rw [hGv2]; exact LocalOrigin.Refines.refl _,
                info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
              exact .vLamFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hdomOrigRef Δ' hΔ'))
                (hwhDt6 Δ' hcur (huDtV Δ' hΔ'))
                (hdom6 Δ' hcur (hvOrig2.symm ▸ hΔ'))
                (hp13.sameD.symm ▸ hσBel) hDBel3
                (hderBt Δ' hcur hp' hsc' hu' hpa' hΔ')
    | neutral hsv' _ _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Pi dom env1 body =>
    cases hread with
    | pi hsv' hrep =>
      rw [hsv] at hsv'; cases hsv'
      rename_i σ
      have hσBel : σ.Below en.d.val := by cases hbel with | pi h1 => exact h1
      obtain ⟨hEnvUs, hFreeD, hFreeB⟩ := hinv.closureOrigin.1 v dom env1 body (.inr hsv)
      have hdomOrigRef : (evalOrigin W Δ G.handles env1 dom).Refines (G.handles.val v) := by
        intro Δ' hΔ'
        unfold evalOrigin
        split
        · rename_i hfd
          obtain ⟨c0, hvc⟩ := hFreeD hfd
          rw [hvc] at hallow hΔ'
          change Δ.context = c0 at hallow
          change Δ'.context = c0 at hΔ'
          change Δ'.context = Δ.context; omega
        · exact hEnvUs Δ' hΔ'
      obtain ⟨⟨r0, en1⟩, hinfD, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G1, hp1, hinfDOut⟩ := hc.infer hinv hrep hσBel (hEnvUs Δ hallow) hinfD
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, trivial⟩
      | Ok valDt =>
        obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDOut
        simp only [↓reduceIte] at hevDt
        have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hdomOrigRef
        obtain ⟨⟨r1, en2⟩, hssl, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
          (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtV Δ hallow) hssl
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp12, trivial⟩
        | Ok l1 =>
          obtain ⟨u1, hl1, hwhDt⟩ := hsslOut
          obtain ⟨⟨r2, en3⟩, hldom, hcall⟩ := bind_eq_ok hcall
          have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.pi hsv hrep)
          obtain ⟨G3, hp3, hldomOut⟩ := hc.lam_domain hp2.inv ((Reads.pi hsv hrep).mono hp12.ext)
            (.inr trivial) (hp12.sameD ▸ hbel) (hvOrig2.symm ▸ hallow) hldom
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e2 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G3, hp13, trivial⟩
          | Ok valD =>
            obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldomOut
            have huDV : UsableBy (G.handles.val v) (G3.handles.val valD) := hvOrig2 ▸ huD
            have hDBel3 : D.Below en3.d.val := hp13.sameD ▸ hscD en.d.val hbel
            obtain ⟨⟨r3, en4⟩, hund, hcall⟩ := bind_eq_ok hcall
            obtain ⟨G4, en3', x, d1, r3', en4', hp4, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
              under_spec hp3.inv hDR hund
            have hp14 := hp13.trans hp4
            have hEnvUs4 : UsableBy (G.handles.val v) (G4.handles.env env1) := by
              rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
            have hxUs4 : UsableBy (G.handles.val v) (G4.handles.val x) := hGx.symm ▸ huDV
            have hσBelD1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
            have hxBelD1 : (CVal.rigidVar en3.d.val D).Below d1.val :=
              .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val]; omega) hDBel3))
                (fun _ hm => nomatch hm)
            obtain ⟨G5, hp5, hccOut⟩ := hc.checked_type_cc1 hinvD1 (hrep.mono hp14.ext) hxR
              hσBelD1 hxBelD1 hallow hEnvUs4 hxUs4 hFreeB hcc
            obtain ⟨hpUnd, hrdEq, hr3Spec⟩ := hfin G5 hp5
            have hp15 := hp13.trans hpUnd
            cases r3' with
            | Err e3 =>
              obtain ⟨e3', rfl⟩ := hr3Spec
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G5, hp15, trivial⟩
            | Ok l2 =>
              subst hr3Spec
              obtain ⟨u2, bt, hl2, hevBt, hwhBt⟩ := hccOut
              obtain ⟨⟨lImax, uImax⟩, himax, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨v2, en5⟩, hsort, hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              have hl2' : (EngineRd en4).LvlReads l2 u2 := hrdEq ▸ hl2
              obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hpUnd.inv
                ((hp3.ext.trans hpUnd.ext).lvl hl1) hl2' himax
              obtain ⟨G6, hpSort, hv2R, hGv2⟩ := Inv.of_sort hpImax.inv hlImax hsort
              have hp56 := hpImax.trans hpSort
              have hp16 := hp15.trans hp56
              have hg16 := ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpUnd.ghost (hp2.ext.trans hp3.ext)).trans
                hp56.ghost ((hp2.ext.trans hp3.ext).trans hpUnd.ext)
              have hg26 := (hp3.ghost.trans hpUnd.ghost hp3.ext).trans hp56.ghost (hp3.ext.trans hpUnd.ext)
              have hg36 := hpUnd.ghost.trans hp56.ghost hpUnd.ext
              obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg16.locals hg16.scopes
              obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp56.ghost.locals hp56.ghost.scopes
              have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
              subst info1
              have hwhDt6 := Evidence.mono_locals hg26.locals hwhDt
              have hdom6 := Evidence.mono_locals hg36.locals hevD
              have hwhBt6 := Evidence.mono_locals hp56.ghost.locals hwhBt
              refine ⟨G6, hp16, .sort (u1.imax u2), hv2R, fun _ _ => .sort,
                by rw [hGv2]; exact LocalOrigin.Refines.independent _,
                info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
              exact .vPiFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hdomOrigRef Δ' hΔ'))
                (hwhDt6 Δ' hcur (huDtV Δ' hΔ'))
                (hdom6 Δ' hcur (hvOrig2.symm ▸ hΔ'))
                (hp13.sameD.symm ▸ hσBel) hDBel3
                (hderBt Δ' hcur hp' hsc' hu' hpa' hΔ')
                (hwhBt6 Δ' hcur hΔ')
    | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | LamType dom env1 body =>
    cases hread with
    | lamType hsv' hDR hrep =>
      rw [hsv] at hsv'; cases hsv'
      rename_i D σ
      have hDBel : D.Below en.d.val := by cases hbel with | lamType h1 _ => exact h1
      have hσBel : σ.Below en.d.val := by cases hbel with | lamType _ h2 => exact h2
      obtain ⟨hDomUs, _, _⟩ := hinv.closureOrigin.2.1 v dom env1 body hsv
      obtain ⟨⟨r0, en1⟩, hctD, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G1, hp1, hctDOut⟩ := hc.checked_type hinv hDR hDBel (hDomUs Δ hallow) hctD
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, trivial⟩
      | Ok valDt =>
        obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hctDOut
        have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hDomUs
        obtain ⟨⟨r1, en2⟩, hvsl, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hvslOut⟩ := hc.value_sort_level hp1.inv hdtR
          (hp1.sameD ▸ hscDt en.d.val hDBel) (huDtV Δ hallow) hvsl
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp12, trivial⟩
        | Ok l1 =>
          obtain ⟨u1, hl1, hwhDt⟩ := hvslOut
          have hDomUs2 : UsableBy (G.handles.val v) (G2.handles.val dom) := by
            rw [hp12.ghost.valOrigin hDR]; exact hDomUs
          have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.lamType hsv hDR hrep)
          obtain ⟨⟨r2, en3⟩, hund, hcall⟩ := bind_eq_ok hcall
          obtain ⟨G3, en2', x, d1, r2', en3', hp3, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
            under_spec hp2.inv (hDR.mono hp12.ext) hund
          have hp13 := hp12.trans hp3
          have hvOrig3 : G3.handles.val v = G.handles.val v := hp13.ghost.valOrigin (.lamType hsv hDR hrep)
          have hxUs3 : UsableBy (G.handles.val v) (G3.handles.val x) := hGx.symm ▸ hDomUs2
          have hltBelD1 : (CVal.lamType D σ body).Below d1.val :=
            CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hbel
          have hxBelD1 : (CVal.rigidVar en2.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hDBel))
              (fun _ hm => nomatch hm)
          obtain ⟨G4, hp4, hccOut⟩ := hc.checked_type_cc2 hinvD1
            ((Reads.lamType hsv hDR hrep).mono hp13.ext) trivial hxR
            hltBelD1 hxBelD1 (hvOrig3.symm ▸ hallow) (hxUs3 Δ hallow) hcc
          obtain ⟨hpUnd, hrdEq, hr2Spec⟩ := hfin G4 hp4
          have hp14 := hp12.trans hpUnd
          cases r2' with
          | Err e2 =>
            obtain ⟨e2', rfl⟩ := hr2Spec
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G4, hp14, trivial⟩
          | Ok l2 =>
            subst hr2Spec
            obtain ⟨u2, B, bt, hl2, hevInst, hevBt, hwhBt⟩ := hccOut
            obtain ⟨⟨lImax, uImax⟩, himax, hcall⟩ := bind_eq_ok hcall
            obtain ⟨⟨v2, en4⟩, hsort, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hl2' : (EngineRd en3).LvlReads l2 u2 := hrdEq ▸ hl2
            obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hpUnd.inv (hpUnd.ext.lvl hl1) hl2' himax
            obtain ⟨G5, hpSort, hv2R, hGv2⟩ := Inv.of_sort hpImax.inv hlImax hsort
            have hp45 := hpImax.trans hpSort
            have hp15 := hp14.trans hp45
            have hjoinRef : ((G3.handles.val v).join (G3.handles.val x)).Refines (G.handles.val v) := by
              intro Δ' hΔ'
              rw [hvOrig3]
              exact (LocalOrigin.join_allows_refines hΔ' (hxUs3 Δ' hΔ')).1
            have hg15 := (hp2.ghost.trans hpUnd.ghost hp2.ext).trans hp45.ghost (hp2.ext.trans hpUnd.ext)
            have hg25 := hpUnd.ghost.trans hp45.ghost hpUnd.ext
            obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg15.locals hg15.scopes
            obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp45.ghost.locals hp45.ghost.scopes
            have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
            subst info1
            have hwhDt5 := Evidence.mono_locals hg25.locals hwhDt
            have hinst5 := Evidence.mono_locals hp45.ghost.locals hevInst
            have hwhBt5 := Evidence.mono_locals hp45.ghost.locals hwhBt
            refine ⟨G5, hp15, .sort (u1.imax u2), hv2R, fun _ _ => .sort,
              by rw [hGv2]; exact LocalOrigin.Refines.independent _,
              info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
            exact .vLamTypeFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hDomUs Δ' hΔ'))
              (hwhDt5 Δ' hcur (huDtV Δ' hΔ'))
              (hp12.sameD.symm ▸ hDBel) (hp12.sameD.symm ▸ hσBel)
              (hinst5 Δ' hcur (hjoinRef Δ' hΔ'))
              (hderBt Δ' hcur hp' hsc' hu' hpa' (hjoinRef Δ' hΔ'))
              (hwhBt5 Δ' hcur (hjoinRef Δ' hΔ'))
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | «Sort» l =>
    cases hread with
    | sort hsv' hl =>
      rw [hsv] at hsv'; cases hsv'
      rename_i u
      obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      | true =>
        simp only [↓reduceIte] at hcall
        have hallowU := (Inv.of_level_allowed hinv hl hb).1
        obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv (.sort hsv hl) hbel hallow hcall
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
          refine ⟨τ, htR, hscτ, huτ, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hp' _ _ _ hΔ' => ?_⟩
          exact Derives.vtype_sort_full (hevτ Δ' hcur hΔ') (by simpa [Ctx.Allows, hp'] using hallowU)
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Nat idx =>
    cases hread with
    | nat hsv' hnat =>
      rw [hsv] at hsv'; cases hsv'
      rename_i k
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv (.nat hsv hnat) hbel hallow hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        refine ⟨τ, htR, hscτ, huτ, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        exact Derives.vtype_nat_full (hevτ Δ' hcur hΔ')
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Str e =>
    cases hread with
    | str hsv' =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨G1, hp1, hstOut⟩ := hc.string_type hinv (.str hsv) hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨τ, htR, hclτ, hGt, hevSt⟩ := hstOut
        simp only [↓reduceIte] at hevSt
        obtain ⟨info, hinfo, hderSt⟩ := hevSt
        exact ⟨τ, htR, hclτ.scopedBy, by rw [hGt]; exact LocalOrigin.Refines.independent _,
          info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' _ =>
            .vStr (hderSt Δ' hcur hp' hsc' hu' hpa' trivial)⟩
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Unused =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.refl hinv, trivial⟩

/-- Batch D step theorem for `nbe.Engine.checked_type` on `Proof.Core`. -/
theorem checked_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeSpec W (Proof.Core.checked_type (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow hcall
  core_opaque dsimp only [Proof.Core.checked_type.body] at hcall
  obtain ⟨key, hpack, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some t =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have hhas := table_get_has' ho
    obtain ⟨sc, v', a', τ, hkVal, hv'R, htR, hsc, hu, hev⟩ := hinv.cache.checked key t hhas
    have hpackVal := pack_val hpack
    rw [hpackVal] at hkVal
    have hvEq : v' = v := UScalar.eq_of_val_eq (by
      have hvLt : v.val < 2 ^ 32 := v.hBounds
      have hv'Lt : v'.val < 2 ^ 32 := v'.hBounds
      have hscLt : sc.val < 2 ^ 32 := sc.hBounds
      have hescLt : en.scope.val < 2 ^ 32 := en.scope.hBounds
      omega)
    have hscEq : sc.val = Δ.scope := by
      have hscLt : sc.val < 2 ^ 32 := sc.hBounds
      have hescLt : en.scope.val < 2 ^ 32 := en.scope.hBounds
      rw [← hinv.frame.scope]
      omega
    subst hvEq
    have haEq : a' = a := Reads.functional hv'R hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, τ, htR, hsc, hu, hscEq ▸ hev⟩
  | none =>
    obtain ⟨⟨r0, self1⟩, hguard, hcall⟩ := bind_eq_ok hcall
    have hres : ∃ G1, EnginePost W G Δ en self1 G1 ∧
        match r0 with
        | .Err _ => True
        | .Ok val =>
          ∃ τ, ReadsVal (EngineRd self1) val τ ∧ ScopedBy a.Below τ ∧
            UsableBy (G.handles.val v) (G1.handles.val val) ∧
            ScopedEvidence W G1 (G.handles.val v) Δ.scope (.vtype .full a τ) := by
      rcases guarded_spec hinv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcc, rfl, hinv1⟩
      · exact ⟨G, hp, trivial⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hccOut⟩ := hc.checked_type_c hinv1 hread hbel hallow hcc
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r0 with
        | Err _ => trivial
        | Ok val => exact hccOut
    obtain ⟨G1, hp1, hok1⟩ := hres
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨key1, hpack1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hok1
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := Inv.setChecked hp1.inv ht' (pack_val hpack1)
        (hread.mono hp1.ext) hvalR hscτ (hvOrig1.symm ▸ huτ)
        (by rw [hp1.inv.frame.scope, hvOrig1]; exact hevτ)
      exact ⟨G1, hp1.trans hp2, τ, hvalR.mono hp2.ext, hscτ, huτ, hevτ⟩

end Layered.Nbe.Physical
