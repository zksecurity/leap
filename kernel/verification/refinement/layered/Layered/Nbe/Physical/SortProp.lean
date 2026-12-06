import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesB

/-!
# Batch B Group 3: Sort-Level, Type-Level, and Prop-Test Step Theorems (`SortProp`)

Proves the `Proof.Core` step theorems for the 9 sort/level/is_prop_type components:
- `sort_level_step`, `value_sort_level_step`, `source_sort_level_step`
- `type_level_inner_closure_step`, `type_level_closure_step`, `type_level_step`
- `is_prop_type_inner_closure_step`, `is_prop_type_closure_step`, `is_prop_type_step`
  (wiring `Inv.setProps` for both `true` and `false` polarities)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-- Batch B step theorem for `nbe.Engine.sort_level` on `Proof.Core`. -/
theorem sort_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SortLevelSpec W (Proof.Core.sort_level (Proof.Core.body fs)) := by
  rw [Proof.Core.sort_level.eq_body]
  intro G Δ en en' t a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.sort_level.body] at h
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨b, hvalR, _, _, hwhEv⟩ := hwhOut
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | «Sort» l =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hvalR with
      | sort hsv' hl =>
        rw [hsv] at hsv'; cases hsv'
        exact ⟨G1, hp1, _, hl, hwhEv⟩
      | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
    | _ =>
      obtain ⟨f, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩

/-- Batch B step theorem for `nbe.Engine.value_sort_level` on `Proof.Core`. -/
theorem value_sort_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ValueSortLevelSpec W (Proof.Core.value_sort_level (Proof.Core.body fs)) := by
  rw [Proof.Core.value_sort_level.eq_body]
  intro G Δ en en' ty source a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.value_sort_level.body] at h
  obtain ⟨⟨r0, self1⟩, hsl, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hslOut⟩ := hc.sort_level hinv hread hbel hallow hsl
  cases r0 with
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hslOut⟩
  | Err f =>
    cases f with
    | Diagnostic d =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Error err =>
      obtain ⟨ke, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨f1, self2⟩, hvte, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rw [value_type_expected_spec hvte]
        exact ⟨G1, hp1, trivial⟩

/-- Batch B step theorem for `nbe.Engine.source_sort_level` on `Proof.Core`. -/
theorem source_sort_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SourceSortLevelSpec W (Proof.Core.source_sort_level (Proof.Core.body fs)) := by
  rw [Proof.Core.source_sort_level.eq_body]
  intro G Δ en en' t env1 source a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.source_sort_level.body] at h
  obtain ⟨⟨r0, self1⟩, hsl, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hslOut⟩ := hc.sort_level hinv hread hbel hallow hsl
  cases r0 with
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hslOut⟩
  | Err f =>
    cases f with
    | Diagnostic d =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Error err =>
      obtain ⟨ke, _, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨f1, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩

/-- Batch B step theorem for `nbe.Engine.type_level.closure.closure` on `Proof.Core`. -/
theorem type_level_inner_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TypeLevelInnerClosureSpec W
      (Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.eq_body]
  intro G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h
  core_opaque dsimp only [Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hcR hpi hxR hPBel hxBel hallowC hallowX hinst
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, htlOut⟩ := hc.type_level hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok l =>
      obtain ⟨u, hl, hevLv⟩ := htlOut
      exact ⟨B, u, Evidence.mono_locals hp2.ghost.locals hevInst, hl,
        fun Δ' hcur hΔ' => hevLv Δ' hcur (huB Δ' hΔ')⟩

private theorem type_level_pi_branch {W G G1 Δ} {en en1 en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {ty val : nbe.V} {a P : CVal} {r : core.result.Result U32 nbe.Failure}
    (hp1 : EnginePost W G Δ en en1 G1)
    (hvalR : ReadsVal (EngineRd en1) val P)
    (hpi : IsPi P)
    (hPBel : P.Below en1.d.val)
    (hallowTy : (G.handles.val ty).Allows Δ)
    (huVal : UsableBy (G.handles.val ty) (G1.handles.val val))
    (hwhEv : Evidence W G1.locals (G.handles.val ty) (.whnf a P))
    (h : (do
      let (r1, en2) ← Proof.Core.lam_domain fs en1 val
      match r1 with
      | core.result.Result.Ok val1 =>
        let (r2, en3) ← Proof.Core.type_level fs en2 val1
        match r2 with
        | core.result.Result.Ok val2 =>
          let (r3, en4) ← nbe.Engine.under
            ({ call_once := Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs } :
              core.ops.function.FnOnce nbe.Engine.type_level.closure.closure (nbe.Engine × nbe.V)
                ((core.result.Result U32 nbe.Failure) × nbe.Engine)) en3 val1 val
          match r3 with
          | core.result.Result.Ok val3 =>
            let (i, u) ← term.Universes.imax en4.s.u val2 val3
            ok (core.result.Result.Ok i, { en4 with s := { en4.s with u } })
          | core.result.Result.Err _ => ok (r3, en4)
        | core.result.Result.Err _ => ok (r2, en3)
      | core.result.Result.Err e => ok (core.result.Result.Err e, en2)) = ok (r, en')) :
    TypeLevelResult W G Δ en en' ty a r := by
  obtain ⟨⟨r1, en2⟩, hdom, h⟩ := bind_eq_ok h
  obtain ⟨G2, hp2, hdomOut⟩ := hc.lam_domain hp1.inv hvalR (.inr hpi) hPBel (huVal Δ hallowTy) hdom
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12, trivial⟩
  | Ok val1 =>
    obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
    have hDBel2 : D.Below en2.d.val := hp2.sameD ▸ hscD en1.d.val hPBel
    have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huD.trans huVal
    obtain ⟨⟨r2, en3⟩, htl1, h⟩ := bind_eq_ok h
    obtain ⟨G3, hp3, htl1Out⟩ := hc.type_level hp2.inv hDR hDBel2 (huVal1 Δ hallowTy) htl1
    have hp13 := hp12.trans hp3
    cases r2 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G3, hp13, trivial⟩
    | Ok val2 =>
      obtain ⟨u1, hl1, hevLv1⟩ := htl1Out
      obtain ⟨⟨r3, en4⟩, hunder, h⟩ := bind_eq_ok h
      obtain ⟨G4, en3', x, d1, r0, en3'', hpU1, hxR, hGx, hd1Val, hinv3d, hcall, hfinish⟩ :=
        under_spec hp3.inv (hDR.mono hp3.ext) hunder
      have hPBel3 : P.Below en3.d.val := hp3.sameD ▸ hp2.sameD ▸ hPBel
      have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
      have hvalR4 : ReadsVal (EngineRd { en3' with d := d1 }) val P :=
        hvalR.mono ((hp2.ext.trans hp3.ext).trans hpU1.ext)
      have hxR4 : ReadsVal (EngineRd { en3' with d := d1 }) x (.rigidVar en3.d.val D) := hxR
      have hvalOrig4 : G4.handles.val val = G1.handles.val val :=
        ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpU1.ghost (hp2.ext.trans hp3.ext)).valOrigin hvalR
      have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
      have hxOrig4 : G4.handles.val x = G2.handles.val val1 := hGx.trans hval1Orig3
      have hallowVal4 : (G4.handles.val val).Allows Δ := hvalOrig4.symm ▸ huVal Δ hallowTy
      have hallowX4 : (G4.handles.val x).Allows Δ := hxOrig4.symm ▸ huVal1 Δ hallowTy
      obtain ⟨G5, hp5, hccOut⟩ := hc.type_level_cc hinv3d hvalR4 hpi hxR4
        (by change P.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel3)
        (by change (CVal.rigidVar en3.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel3)
        hallowVal4 hallowX4 hcall
      obtain ⟨hp35, hRdEq, hr0Match⟩ := hfinish G5 hp5
      have hp15 := hp13.trans hp35
      cases r0 with
      | Err e0 =>
        obtain ⟨e', rfl⟩ := hr0Match
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G5, hp15, trivial⟩
      | Ok val3 =>
        subst hr0Match
        obtain ⟨B, u2, hevInst, hl2, hevLv2⟩ := hccOut
        obtain ⟨⟨l', u'⟩, himax, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hl1_5 : (EngineRd en4).LvlReads val2 u1 := hp35.ext.lvl hl1
        have hl2_5 : (EngineRd en4).LvlReads val3 u2 := hRdEq ▸ hl2
        obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hp35.inv hl1_5 hl2_5 himax
        have hjoinRef : ((G4.handles.val val).join (G4.handles.val x)).Refines (G.handles.val ty) := by
          intro Δ' hΔ'
          rw [hvalOrig4, hxOrig4]
          exact (LocalOrigin.join_allows_refines (huVal Δ' hΔ') (huVal1 Δ' hΔ')).1
        have hp25 : GhostExtends G2 G5 (EngineRd en2) := hp3.ghost.trans hp35.ghost hp3.ext
        have hp15g : GhostExtends G1 G5 (EngineRd en1) := hp2.ghost.trans hp25 hp2.ext
        refine ⟨G5, hp15.trans hpImax, u1.imax u2, hlImax, fun Δ' hcur hΔ' => ?_⟩
        exact .levelPi
          (Evidence.mono_locals hp15g.locals hwhEv Δ' hcur hΔ')
          hpi
          (Evidence.mono_locals hp25.locals hevDom Δ' hcur (huVal Δ' hΔ'))
          (Evidence.mono_locals hp35.ghost.locals hevLv1 Δ' hcur (huVal1 Δ' hΔ'))
          hPBel3 hDBel3
          (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
          (hevLv2 Δ' hcur (hjoinRef Δ' hΔ'))

/-- Batch B step theorem for `nbe.Engine.type_level.closure` on `Proof.Core`. -/
theorem type_level_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TypeLevelClosureSpec W
      (Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    have hBBel1 : b.Below en1.d.val := hp1.sameD ▸ hscB en.d.val hbel
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral _ _ =>
      cases hvalR with
      | neutral hsv' hh hsp =>
        rw [hsv] at hsv'; cases hsv'
        obtain ⟨⟨r1, en2⟩, hvt, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hvtOut⟩ := hc.value_type hp1.inv (.neutral hsv hh hsp) hBBel1
          (huVal Δ hallow) hvt
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok val1 =>
          obtain ⟨S, hSR, hscS, huS, hevVt⟩ := hvtOut
          have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huS.trans huVal
          obtain ⟨G3, hp3, hvslOut⟩ := hc.value_sort_level hp2.inv hSR
            (hp2.sameD ▸ hscS en1.d.val hBBel1) (huVal1 Δ hallow) h
          have hp13 := hp12.trans hp3
          refine ⟨G3, hp13, ?_⟩
          cases r with
          | Err _ => trivial
          | Ok l =>
            obtain ⟨u, hl, hevWs⟩ := hvslOut
            have hp13g : GhostExtends G1 G3 (EngineRd en1) := hp2.ghost.trans hp3.ghost hp2.ext
            exact ⟨u, hl, fun Δ' hcur hΔ' =>
              .levelNeutral
                (Evidence.mono_locals hp13g.locals hwhEv Δ' hcur hΔ')
                (Evidence.mono_locals hp3.ghost.locals hevVt Δ' hcur (huVal Δ' hΔ'))
                (hevWs Δ' hcur (huVal1 Δ' hΔ'))⟩
      | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
    | Pi _ _ _ =>
      have hpi : IsPi b := by
        cases hvalR <;> first | trivial | simp only [hsv, Option.some.injEq, reduceCtorEq] at *
      exact type_level_pi_branch hc hp1 hvalR hpi hBBel1 hallow huVal hwhEv h
    | LamType _ _ _ =>
      have hpi : IsPi b := by
        cases hvalR <;> first | trivial | simp only [hsv, Option.some.injEq, reduceCtorEq] at *
      exact type_level_pi_branch hc hp1 hvalR hpi hBBel1 hallow huVal hwhEv h
    | «Sort» l =>
      cases hvalR with
      | sort hsv' hl =>
        rw [hsv] at hsv'; cases hsv'
        obtain ⟨⟨i, u'⟩, hsucc, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hp2, hl'⟩ := Inv.of_univ_succ hp1.inv hl hsucc
        exact ⟨G1, hp1.trans hp2, _, hl', fun Δ' hcur hΔ' => .levelSort (hwhEv Δ' hcur hΔ')⟩
      | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
    | _ =>
      obtain ⟨⟨f, en2⟩, hvte, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [value_type_expected_spec hvte]
      exact ⟨G1, hp1, trivial⟩

/-- Batch B step theorem for `nbe.Engine.type_level` on `Proof.Core`. -/
theorem type_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TypeLevelSpec W (Proof.Core.type_level (Proof.Core.body fs)) := by
  rw [Proof.Core.type_level.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.type_level.body] at h
  rcases guarded_spec hinv h with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, trivial⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hc.type_level_c hinv1 hread hbel hallow hcall
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok l => exact hcallOut

/-- Batch B step theorem for `nbe.Engine.is_prop_type.closure.closure` on `Proof.Core`. -/
theorem is_prop_type_inner_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IsPropTypeInnerClosureSpec W
      (Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.eq_body]
  intro G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h
  core_opaque dsimp only [Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hcR hpi hxR hPBel hxBel hallowC hallowX hinst
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hipOut⟩ := hc.is_prop_type hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok b =>
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hipOut Δ' hcur (huB Δ' hΔ')⟩

private theorem is_prop_pi_branch {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {c : nbe.V} {P : CVal} {r : core.result.Result Bool nbe.Failure}
    (hinv : Inv W G Δ en)
    (hcR : ReadsVal (EngineRd en) c P)
    (hpi : IsPi P)
    (hPBel : P.Below en.d.val)
    (hallowC : (G.handles.val c).Allows Δ)
    (h : (do
      let (r0, en1) ← Proof.Core.lam_domain fs en c
      match r0 with
      | core.result.Result.Ok val =>
        nbe.Engine.under
          ({ call_once := Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs } :
            core.ops.function.FnOnce nbe.Engine.is_prop_type.closure.closure (nbe.Engine × nbe.V)
              ((core.result.Result Bool nbe.Failure) × nbe.Engine)) en1 val c
      | core.result.Result.Err e => ok (core.result.Result.Err e, en1)) = ok (r, en')) :
    IsPropResult W G Δ en en' c P r := by
  obtain ⟨⟨r0, en1⟩, hdom, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv hcR (.inr hpi) hPBel hallowC hdom
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
    have hPBel1 : P.Below en1.d.val := hp1.sameD ▸ hPBel
    have hDBel1 : D.Below en1.d.val := hp1.sameD ▸ hscD en.d.val hPBel
    obtain ⟨G2, en1', x, d1, r1, en1'', hpU1, hxR, hGx, hd1Val, hinv1d, hcall, hfinish⟩ :=
      under_spec hp1.inv hDR h
    have hcR2 : ReadsVal (EngineRd { en1' with d := d1 }) c P := hcR.mono (hp1.ext.trans hpU1.ext)
    have hxR2 : ReadsVal (EngineRd { en1' with d := d1 }) x (.rigidVar en1.d.val D) := hxR
    have hcOrig2 : G2.handles.val c = G.handles.val c :=
      (hp1.ghost.trans hpU1.ghost hp1.ext).valOrigin hcR
    have hallowC2 : (G2.handles.val c).Allows Δ := hcOrig2.symm ▸ hallowC
    have hallowX2 : (G2.handles.val x).Allows Δ := hGx.symm ▸ huD Δ hallowC
    obtain ⟨G3, hp3, hccOut⟩ := hc.is_prop_type_cc hinv1d hcR2 hpi hxR2
      (by change P.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel1)
      (by change (CVal.rigidVar en1.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel1)
      hallowC2 hallowX2 hcall
    obtain ⟨hp13, _, hr1Match⟩ := hfinish G3 hp3
    have hp03 := hp1.trans hp13
    cases r1 with
    | Err e1 =>
      obtain ⟨e', rfl⟩ := hr1Match
      exact ⟨G3, hp03, trivial⟩
    | Ok b =>
      subst hr1Match
      obtain ⟨B, hevInst, hevProp⟩ := hccOut
      have hjoinRef : ((G2.handles.val c).join (G2.handles.val x)).Refines (G.handles.val c) := by
        intro Δ' hΔ'
        rw [hcOrig2, hGx]
        exact (LocalOrigin.join_allows_refines hΔ' (huD Δ' hΔ')).1
      refine ⟨G3, hp03, fun Δ' hcur hΔ' => ?_⟩
      exact .propPi .whnfRefl hpi
        (Evidence.mono_locals hp13.ghost.locals hevDom Δ' hcur hΔ')
        hPBel1 hDBel1
        (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
        (hevProp Δ' hcur (hjoinRef Δ' hΔ'))

/-- Batch B step theorem for `nbe.Engine.is_prop_type.closure` on `Proof.Core`. -/
theorem is_prop_type_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IsPropTypeClosureSpec W
      (Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once.eq_body]
  intro G Δ en en' c a r hinv hcR hbel hallow h
  core_opaque dsimp only [Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral _ _ =>
    cases hcR with
    | neutral hsv' hh hsp =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨⟨r0, en1⟩, hvt, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv (.neutral hsv hh hsp) hbel hallow hvt
      cases r0 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨S, hSR, hscS, huS, hevVt⟩ := hvtOut
        obtain ⟨⟨r1, en2⟩, hvsl, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hvslOut⟩ := hc.value_sort_level hp1.inv hSR
          (hp1.sameD ▸ hscS en.d.val hbel) (huS Δ hallow) hvsl
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok val1 =>
          obtain ⟨l, hl, hevWs⟩ := hvslOut
          obtain ⟨⟨b, en3⟩, hleq, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hzero : (EngineRd en2).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hp2.inv.levels
          obtain ⟨hp3, hsound, hzeroComp⟩ := Inv.of_level_eq hp2.inv hl hzero hleq
          refine ⟨G2, hp12.trans hp3, fun Δ' hcur hΔ' => ?_⟩
          cases b with
          | true =>
            exact .propYes .whnfRefl
              (Evidence.mono_locals hp2.ghost.locals hevVt Δ' hcur hΔ')
              (hevWs Δ' hcur (huS Δ' hΔ'))
              (hsound rfl)
          | false =>
            exact .propNo .whnfRefl
              (Evidence.mono_locals hp2.ghost.locals hevVt Δ' hcur hΔ')
              (hevWs Δ' hcur (huS Δ' hΔ'))
              (hzeroComp rfl (.inr rfl))
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | Pi _ _ _ =>
    have hpi : IsPi a := by
      cases hcR <;> first | trivial | simp only [hsv, Option.some.injEq, reduceCtorEq] at *
    exact is_prop_pi_branch hc hinv hcR hpi hbel hallow h
  | LamType _ _ _ =>
    have hpi : IsPi a := by
      cases hcR <;> first | trivial | simp only [hsv, Option.some.injEq, reduceCtorEq] at *
    exact is_prop_pi_branch hc hinv hcR hpi hbel hallow h
  | «Sort» _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hcR with
    | sort hsv' _ =>
      rw [hsv] at hsv'; cases hsv'
      exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .propSort .whnfRefl⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | _ =>
    obtain ⟨⟨f, en1⟩, hvte, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [value_type_expected_spec hvte]
    exact ⟨G, EnginePost.refl hinv, trivial⟩

/-- Batch B step theorem for `nbe.Engine.is_prop_type` on `Proof.Core`:
caches both `true` and `false` polarities into `s.props` via `Inv.setProps` and lifts
`isProp` back across the initial `whnf` via `Derives.isProp_of_whnf`. -/
theorem is_prop_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IsPropTypeSpec W (Proof.Core.is_prop_type (Proof.Core.body fs)) := by
  rw [Proof.Core.is_prop_type.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.is_prop_type.body] at h
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some r1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨b0, hb0, hevProp⟩ := hp1.inv.cache.props val r1 (hashmap_get_mem_v ho)
      have hbEq : b0 = b := Reads.functional hb0 hvalR
      subst hbEq
      exact ⟨G1, hp1, fun Δ' hcur hΔ' =>
        Derives.isProp_of_whnf (hwhEv Δ' hcur hΔ') (hevProp Δ' hcur (huVal Δ' hΔ'))⟩
    | none =>
      obtain ⟨⟨r1, self2⟩, hguard, h⟩ := bind_eq_ok h
      have hres : IsPropResult W G1 Δ self1 self2 val b r1 := by
        rcases guarded_spec hp1.inv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
        · exact ⟨G1, hp, trivial⟩
        · have hpA : EnginePost W G1 Δ self1 { self1 with depth := d1 } G1 :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hpB, hcallOut⟩ := hc.is_prop_type_c hinv1 hvalR
            (hp1.sameD ▸ hscB en.d.val hbel) (huVal Δ hallow) hcall
          have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
          refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
          cases r1 with
          | Err _ => trivial
          | Ok res => exact hcallOut
      obtain ⟨G2, hp2, hok2⟩ := hres
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩
      | Ok val1 =>
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hvalOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvalR
        have hp3 := Inv.setProps hp2.inv (hashmap_insert_mem_v hins)
          (hvalR.mono hp2.ext) (hvalOrig2.symm ▸ hok2)
        exact ⟨G2, hp12.trans hp3, fun Δ' hcur hΔ' =>
          Derives.isProp_of_whnf
            (Evidence.mono_locals hp2.ghost.locals hwhEv Δ' hcur hΔ')
            (hok2 Δ' hcur (huVal Δ' hΔ'))⟩

end Layered.Nbe.Physical
