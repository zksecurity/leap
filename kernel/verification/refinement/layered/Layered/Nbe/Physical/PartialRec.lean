import Layered.Nbe.Physical.SlotShapes
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.ContractsP3
import Layered.Nbe.Physical.PureHelpers
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L016_1

/-!
# Physical-Half Step Theorems for Partial Recursor Eta-Iota

Proves both the `Proof.Core.body` step theorems and the Twin pure-member replays (`*stepP`)
for all 4 evaluator components of partial recursor eta-iota:
1. `conv_partial_recursor_step.closure.closure'` (`ConvPartialRecStepInnerClosureSpec`)
2. `conv_partial_recursor_step.closure` (`ConvPartialRecStepClosureSpec`)
3. `conv_partial_recursor_step` (`ConvPartialRecStepSpec`)
4. `conv_partial_recursor` (`ConvTypesSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

open Kernel.nbe
open Layered.Nbe

/-! ### Local Helpers -/

private theorem conv_ev_mono_pr {W} {L1 L2 : LocalTable} {o : LocalOrigin} {a b : CVal}
    (hL : LocalTable.Grows L1 L2) (hev : ConversionEvidence W L1 o a b) :
    ConversionEvidence W L2 o a b := fun Δ hcur hal => by
  have h0 := hev { Δ with locals := L1 Δ.context } (fun _ => rfl) (by cases o <;> exact hal)
  have hExt : LocalsExtends (L1 Δ.context) Δ.locals := fun i l hl => by
    rw [hcur i]; exact hL Δ.context i l hl
  exact h0.imp (fun d => d.mono_locals hExt) (fun d => d.mono_locals hExt)

private theorem usize_wrapping_sub_one_val {i i' : Usize} (hpos : 1 ≤ i.val)
    (h : lift (Std.Usize.wrapping_sub i 1#usize) = ok i') :
    i'.val = i.val - 1 := by
  simp only [lift] at h
  cases Result.ok_injective h
  exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos

private theorem LocalTable.Grows.trans' {T T' T'' : LocalTable}
    (h1 : LocalTable.Grows T T') (h2 : LocalTable.Grows T' T'') : LocalTable.Grows T T'' :=
  fun k b c hc => h2 k b c (h1 k b c hc)

private theorem list_ne_false_eq {a b : nbe.List}
    (h : core.cmp.PartialEq.ne.trait_default nbe.List.Insts.CoreCmpPartialEqList a b = ok false) :
    a = b := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨eqb, heqb, h⟩ := bind_eq_ok h
  have heqt : eqb = true := by
    cases eqb with
    | true => rfl
    | false => cases Result.ok_injective h
  subst heqt
  change ok (Decidable.decide (a = b)) = ok true at heqb
  exact of_decide_eq_true (Result.ok_injective heqb)

private theorem u32_ne_false_eq {a b : U32} (h : ¬ (a != b) = true) : a = b := by
  by_contra hne
  exact h (bne_iff_ne.mpr hne)

private theorem neu_recursor_info_pr {W G Δ} {en : nbe.Engine} {s : nbe.V}
    {sn sp : U32} {sls : nbe.List} {aS : CVal}
    (hinv : Inv W G Δ en) (hslot : (EngineRd en).slotVal s = some (.Neutral (.Const sn sls .Recursor) sp))
    (hr : ReadsVal (EngineRd en) s aS) :
    ∃ us spArgs spVs,
      aS = .neutral (.const sn us .Recursor) spArgs ∧
      (EngineRd en).LvlsReads sls us ∧
      Reads (EngineRd en) .spine sp spArgs ∧
      SpineHandles (EngineRd en) sp spVs ∧
      G.handles.val s = LocalOrigin.joinList (spVs.map G.handles.val) ∧
      (∀ u ∈ spVs, UsableBy (G.handles.val s) (G.handles.val u)) ∧
      (aS.Below en.d.val → ∀ x ∈ spArgs, x.Below en.d.val) ∧
      W.ClassIs sn .Recursor := by
  cases hr with
  | neutral hsv hhd hspR =>
    rw [hslot] at hsv; cases hsv
    cases hhd with
    | const hlsR =>
      obtain ⟨spVs, hspH, _⟩ := SpineHandles.of_reads hspR
      obtain ⟨hno, huVs, _⟩ := hinv.neuOrigin s (.Const sn sls .Recursor) sp spVs hslot hspH
      have hfits := hinv.valsClass s _ sp sn sls .Recursor hslot rfl
      have hclsIs : W.ClassIs sn .Recursor :=
        ⟨(hfits.resolve_right (by intro hc; cases hc)).symm, by intro hc; cases hc⟩
      refine ⟨_, _, spVs, rfl, hlsR, hspR, hspH, hno, huVs, fun hB x hx => ?_, hclsIs⟩
      cases hB with | neutral _ hargs => exact hargs x hx
  | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | byteArray hsv _ | unused hsv =>
    rw [hslot] at hsv; cases hsv

/-! ### 1. `Proof.Core` Step Theorems -/

theorem conv_partial_recursor_step_inner_closure_step {W : World} {fs : Proof.Core.Functions}
    (hApply : ApplySpec W (Proof.Core.apply fs))
    (hInst : InstantiateSpec W (Proof.Core.instantiate fs))
    (hWhnf : WhnfSpec W (Proof.Core.whnf fs))
    (hStep : ConvPartialRecStepSpec W (Proof.Core.conv_partial_recursor_step fs)) :
    ConvPartialRecStepInnerClosureSpec W
      (Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.eq_body]
  intro G Δ en en' s other Ps Po x remaining n ls aS aO aPs aPo vx o r
    hinv hremPos hsR hoR hPsR hPoR hxR hpiS hpiO hsB hoB hPsB hPoB hxB hoA hsUs hoUs hPsUs hPoUs hxUs h
  core_opaque dsimp only
    [Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, happS, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, happSOut⟩ := hApply hinv hsR hxR hsB hxB (hsUs Δ hoA) (hxUs Δ hoA) happS
  cases r0 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok sV =>
    obtain ⟨s', hs'R, hs'Sc, hs'Us, hs'Ev⟩ := happSOut
    have hoR1 : ReadsVal (EngineRd en1) other aO := hoR.mono hp1.ext
    have hxR1 : ReadsVal (EngineRd en1) x vx := hxR.mono hp1.ext
    have hG1o : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hoR
    have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
    obtain ⟨⟨r1, en2⟩, happO, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, happOOut⟩ := hApply hp1.inv hoR1 hxR1
      (hp1.sameD ▸ hoB) (hp1.sameD ▸ hxB) (hG1o.symm ▸ hoUs Δ hoA) (hG1x.symm ▸ hxUs Δ hoA) happO
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, (by receipt)⟩
    | Ok oV =>
      obtain ⟨o', ho'R, ho'Sc, ho'Us, ho'Ev⟩ := happOOut
      have hPsR2 : ReadsVal (EngineRd en2) Ps aPs := hPsR.mono hp12.ext
      have hxR2 : ReadsVal (EngineRd en2) x vx := hxR.mono hp12.ext
      have hG2Ps : G2.handles.val Ps = G.handles.val Ps := hp12.ghost.valOrigin hPsR
      have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
      obtain ⟨⟨r2, en3⟩, hinstS, h⟩ := bind_eq_ok h
      obtain ⟨G3, hp3, hinstSOut⟩ := hInst hp2.inv hPsR2 hpiS hxR2
        (hp12.sameD ▸ hPsB) (hp12.sameD ▸ hxB) (hG2Ps.symm ▸ hPsUs Δ hoA) (hG2x.symm ▸ hxUs Δ hoA) hinstS
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G3, hp13, (by receipt)⟩
      | Ok sTy0V =>
        obtain ⟨sTy0, hsTy0R, hsTy0Sc, hsTy0Us, hsTy0Ev⟩ := hinstSOut
        have hsTy0UsO : UsableBy o (G3.handles.val sTy0V) := fun Δ' hΔ' =>
          hsTy0Us Δ' (LocalOrigin.join_allows_refines
            (hG2Ps.symm ▸ hPsUs Δ' hΔ') (hG2x.symm ▸ hxUs Δ' hΔ')).1
        obtain ⟨⟨r3, en4⟩, hwhS, h⟩ := bind_eq_ok h
        obtain ⟨G4, hp4, hwhSOut⟩ := hWhnf hp3.inv hsTy0R
          (hp3.sameD ▸ hsTy0Sc en2.d.val ⟨hp12.sameD ▸ hPsB, hp12.sameD ▸ hxB⟩)
          (hsTy0UsO Δ hoA) hwhS
        have hp14 := hp13.trans hp4
        cases r3 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G4, hp14, (by receipt)⟩
        | Ok sTyV =>
          obtain ⟨sTy', hsTyR, hsTySc, hsTyUs, hsTyEv⟩ := hwhSOut
          have hPoR4 : ReadsVal (EngineRd en4) Po aPo := hPoR.mono hp14.ext
          have hxR4 : ReadsVal (EngineRd en4) x vx := hxR.mono hp14.ext
          have hG4Po : G4.handles.val Po = G.handles.val Po := hp14.ghost.valOrigin hPoR
          have hG4x : G4.handles.val x = G.handles.val x := hp14.ghost.valOrigin hxR
          obtain ⟨⟨r4, en5⟩, hinstO, h⟩ := bind_eq_ok h
          obtain ⟨G5, hp5, hinstOOut⟩ := hInst hp4.inv hPoR4 hpiO hxR4
            (hp14.sameD ▸ hPoB) (hp14.sameD ▸ hxB) (hG4Po.symm ▸ hPoUs Δ hoA) (hG4x.symm ▸ hxUs Δ hoA) hinstO
          have hp15 := hp14.trans hp5
          cases r4 with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G5, hp15, (by receipt)⟩
          | Ok oTy0V =>
            obtain ⟨oTy0, hoTy0R, hoTy0Sc, hoTy0Us, hoTy0Ev⟩ := hinstOOut
            have hoTy0UsO : UsableBy o (G5.handles.val oTy0V) := fun Δ' hΔ' =>
              hoTy0Us Δ' (LocalOrigin.join_allows_refines
                (hG4Po.symm ▸ hPoUs Δ' hΔ') (hG4x.symm ▸ hxUs Δ' hΔ')).1
            obtain ⟨⟨r5, en6⟩, hwhO, h⟩ := bind_eq_ok h
            obtain ⟨G6, hp6, hwhOOut⟩ := hWhnf hp5.inv hoTy0R
              (hp5.sameD ▸ hoTy0Sc en4.d.val ⟨hp14.sameD ▸ hPoB, hp14.sameD ▸ hxB⟩)
              (hoTy0UsO Δ hoA) hwhO
            have hp16 := hp15.trans hp6
            cases r5 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G6, hp16, (by receipt)⟩
            | Ok oTyV =>
              obtain ⟨oTy', hoTyR, hoTySc, hoTyUs, hoTyEv⟩ := hwhOOut
              obtain ⟨rem', hrem', h⟩ := bind_eq_ok h
              have hrem'Val : rem'.val = remaining.val - 1 := usize_wrapping_sub_one_val hremPos hrem'
              have hp26 := hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))
              have hp36 := hp3.trans (hp4.trans (hp5.trans hp6))
              have hp56 := hp5.trans hp6
              have hs'R6 : ReadsVal (EngineRd en6) sV s' := hs'R.mono hp26.ext
              have ho'R6 : ReadsVal (EngineRd en6) oV o' := ho'R.mono hp36.ext
              have hsTyR6 : ReadsVal (EngineRd en6) sTyV sTy' := hsTyR.mono hp56.ext
              have hs'UsO : UsableBy o (G6.handles.val sV) := by
                rw [hp26.ghost.valOrigin hs'R]
                intro Δ' hΔ'
                exact hs'Us Δ' (LocalOrigin.join_allows_refines (hsUs Δ' hΔ') (hxUs Δ' hΔ')).1
              have ho'UsO : UsableBy o (G6.handles.val oV) := by
                rw [hp36.ghost.valOrigin ho'R]
                intro Δ' hΔ'
                exact ho'Us Δ' (LocalOrigin.join_allows_refines (hG1o.symm ▸ hoUs Δ' hΔ') (hG1x.symm ▸ hxUs Δ' hΔ')).1
              have hsTyUsO : UsableBy o (G6.handles.val sTyV) := by
                rw [hp56.ghost.valOrigin hsTyR]
                exact hsTyUs.trans hsTy0UsO
              have hoTyUsO : UsableBy o (G6.handles.val oTyV) := hoTyUs.trans hoTy0UsO
              obtain ⟨G7, hp7, hstepOut⟩ := hStep hp6.inv ho'R6 hoTyR hs'R6 hsTyR6
                (hp16.sameD ▸ hp1.sameD ▸ ho'Sc en1.d.val ⟨hp1.sameD ▸ hoB, hp1.sameD ▸ hxB⟩)
                (hp6.sameD ▸ hoTySc en5.d.val (hp5.sameD ▸ hoTy0Sc en4.d.val ⟨hp14.sameD ▸ hPoB, hp14.sameD ▸ hxB⟩))
                (hp16.sameD ▸ hs'Sc en.d.val ⟨hsB, hxB⟩)
                (hp56.sameD ▸ hp4.sameD ▸ hsTySc en3.d.val (hp3.sameD ▸ hsTy0Sc en2.d.val ⟨hp12.sameD ▸ hPsB, hp12.sameD ▸ hxB⟩))
                hoA ho'UsO hoTyUsO hs'UsO hsTyUsO h
              refine ⟨G7, hp16.trans hp7, ?_⟩
              cases r with
              | Err _ => exact hstepOut
              | Ok bRes =>
                intro hb
                have hprEv := hstepOut hb
                rw [hrem'Val] at hprEv
                refine ⟨s', o', sTy0, sTy', oTy0, oTy', ?_, ?_, ?_, ?_, ?_, ?_, hprEv⟩
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp26.ghost.locals hp7.ghost.locals) hs'Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hsUs Δ' hΔ') (hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp36.ghost.locals hp7.ghost.locals) ho'Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hG1o.symm ▸ hoUs Δ' hΔ') (hG1x.symm ▸ hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' (hp4.trans hp56).ghost.locals hp7.ghost.locals) hsTy0Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hG2Ps.symm ▸ hPsUs Δ' hΔ') (hG2x.symm ▸ hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp56.ghost.locals hp7.ghost.locals) hsTyEv Δ' hcur
                      (hsTy0UsO Δ' hΔ')
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp6.ghost.locals hp7.ghost.locals) hoTy0Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hG4Po.symm ▸ hPoUs Δ' hΔ') (hG4x.symm ▸ hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals hp7.ghost.locals hoTyEv Δ' hcur (hoTy0UsO Δ' hΔ')

private theorem conv_partial_recursor_step_open_under {W G G1 G2 G3 G4 Δ}
    {en en1 en2 en3 en4 en' : nbe.Engine}
    {fs : Proof.Core.Functions}
    (hConv : ConvTypesSpec W (Proof.Core.conv fs))
    (hCC : ConvPartialRecStepInnerClosureSpec W
      (Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once fs))
    {remaining : Usize} {s other s_ty o_ty PsV PoV DsV DoV : nbe.V} {n : U32} {ls : nbe.List}
    {aO aOTy aS aSTy Ps Po Ds Do : CVal} {o : LocalOrigin} {r : core.result.Result Bool nbe.Fail}
    (hp1 : EnginePost W G Δ en en1 G1)
    (hp2 : EnginePost W G1 Δ en1 en2 G2)
    (hp3 : EnginePost W G2 Δ en2 en3 G3)
    (hp4 : EnginePost W G3 Δ en3 en4 G4)
    (hremPos : 1 ≤ remaining.val)
    (hoR : ReadsVal (EngineRd en) other aO) (hsR : ReadsVal (EngineRd en) s aS)
    (hPsR : ReadsVal (EngineRd en1) PsV Ps) (hPoR : ReadsVal (EngineRd en2) PoV Po)
    (hDsR : ReadsVal (EngineRd en3) DsV Ds) (hDoR : ReadsVal (EngineRd en4) DoV Do)
    (hpiS : IsPi Ps) (hpiO : IsPi Po)
    (hoB : aO.Below en.d.val) (hoTyB : aOTy.Below en.d.val)
    (hsB : aS.Below en.d.val) (hsTyB : aSTy.Below en.d.val)
    (hPsB0 : Ps.Below en.d.val) (hPoB0 : Po.Below en.d.val)
    (hDsB0 : Ds.Below en.d.val) (hDoB0 : Do.Below en.d.val)
    (hoA : o.Allows Δ)
    (hoUs : UsableBy o (G.handles.val other)) (hoTyUs : UsableBy o (G.handles.val o_ty))
    (hsUs : UsableBy o (G.handles.val s)) (hsTyUs : UsableBy o (G.handles.val s_ty))
    (hG1oTy : G1.handles.val o_ty = G.handles.val o_ty)
    (hG2Ps : G2.handles.val PsV = G1.handles.val PsV)
    (hG3Po : G3.handles.val PoV = G2.handles.val PoV)
    (hPsUsO : UsableBy o (G1.handles.val PsV))
    (hPoUsO : UsableBy o (G2.handles.val PoV))
    (hDsUsO : UsableBy o (G3.handles.val DsV))
    (hDoUsO : UsableBy o (G4.handles.val DoV))
    (hPsEv : Evidence W G1.locals (G.handles.val s_ty) (.whnf aSTy Ps))
    (hPoEv : Evidence W G2.locals (G1.handles.val o_ty) (.whnf aOTy Po))
    (hDsEv : Evidence W G3.locals (G2.handles.val PsV) (.dom Ps Ds))
    (hDoEv : Evidence W G4.locals (G3.handles.val PoV) (.dom Po Do))
    (h : (do
      let (r4, en5) ← Proof.Core.conv fs en4 DoV DsV
      match r4 with
      | .Ok val4 =>
        if val4 = true then
          nbe.Engine.under
            ({ call_once := Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once fs } :
              core.ops.function.FnOnce nbe.Engine.conv_partial_recursor_step.closure.closure' (nbe.Engine × nbe.V)
                ((core.result.Result Bool nbe.Fail) × nbe.Engine))
            en5 DsV (s, other, PsV, PoV, remaining, n, ls)
        else ok (r4, en5)
      | .Err _ => ok (r4, en5)) = ok (r, en')) :
    PartialRecResult W G Δ en en' o aO aOTy aS aSTy remaining.val r := by
  have hp14 := ((hp1.trans hp2).trans hp3).trans hp4
  have hDsR4 : ReadsVal (EngineRd en4) DsV Ds := hDsR.mono hp4.ext
  have hG4Ds : G4.handles.val DsV = G3.handles.val DsV := hp4.ghost.valOrigin hDsR
  obtain ⟨⟨r4, en5⟩, hcvD, h⟩ := bind_eq_ok h
  obtain ⟨G5, hp5, hcvDOut⟩ := hConv hp4.inv hDoR hDsR4
    (hp14.sameD ▸ hDoB0) (hp14.sameD ▸ hDsB0)
    (hDoUsO Δ hoA) (hG4Ds.symm ▸ hDsUsO Δ hoA) hcvD
  have hp15 := hp14.trans hp5
  cases r4 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G5, hp15, (by receipt)⟩
  | Ok bDom =>
    cases bDom with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G5, hp15, fun hc => by cases hc⟩
    | true =>
      have hdomConv := hcvDOut rfl
      have hDsR5 : ReadsVal (EngineRd en5) DsV Ds := hDsR4.mono hp5.ext
      have hG5Ds : G5.handles.val DsV = G3.handles.val DsV :=
        (hp5.ghost.valOrigin hDsR4).trans hG4Ds
      have hdomV : ValAt G5 Δ (EngineRd en5) en5.d DsV :=
        ⟨Ds, hDsR5, hp15.sameD ▸ hDsB0, hG5Ds.symm ▸ hDsUsO Δ hoA⟩
      obtain ⟨G6, en5', x, d1, r0', en5'', hpU, hxR, hGx, hd1Val, hinv5d, hcall, hfinish⟩ :=
        under_spec hp5.inv hDsR5 h
      have hp16 := hp15.trans hpU
      have hp26 := hp2.trans (hp3.trans (hp4.trans (hp5.trans hpU)))
      have hp36 := hp3.trans (hp4.trans (hp5.trans hpU))
      have hle : en.d.val ≤ d1.val := by rw [hd1Val, hp15.sameD]; omega
      have hxR' : ReadsVal (EngineRd { en5' with d := d1 }) x (.rigidVar en.d.val Ds) := by
        simpa [hp15.sameD] using hxR
      have hG6s : G6.handles.val s = G.handles.val s := hp16.ghost.valOrigin hsR
      have hG6o : G6.handles.val other = G.handles.val other := hp16.ghost.valOrigin hoR
      have hG6Ps : G6.handles.val PsV = G1.handles.val PsV := hp26.ghost.valOrigin hPsR
      have hG6Po : G6.handles.val PoV = G2.handles.val PoV := hp36.ghost.valOrigin hPoR
      have hG6x : G6.handles.val x = G3.handles.val DsV := hGx.trans hG5Ds
      obtain ⟨G7, hp7, hccOut⟩ := hCC hinv5d hremPos
        (hsR.mono hp16.ext) (hoR.mono hp16.ext) (hPsR.mono hp26.ext) (hPoR.mono hp36.ext) hxR'
        hpiS hpiO
        (CVal.Below.mono hle hsB) (CVal.Below.mono hle hoB)
        (CVal.Below.mono hle hPsB0) (CVal.Below.mono hle hPoB0)
        (by change (CVal.rigidVar en.d.val Ds).Below d1.val; rw [hd1Val, hp15.sameD]; exact CVal.Below.rigidVar hDsB0)
        hoA (hG6s.symm ▸ hsUs) (hG6o.symm ▸ hoUs) (hG6Ps.symm ▸ hPsUsO) (hG6Po.symm ▸ hPoUsO) (hG6x.symm ▸ hDsUsO)
        hcall
      obtain ⟨hp57, _, hr0Match⟩ := hfinish G7 hp7
      have hp07 := hp15.trans hp57
      cases r0' with
      | Err e0 =>
        obtain ⟨e', rfl, hbf⟩ := hr0Match
        have hdom7 : ValAt G7 Δ (EngineRd en5'') en5.d DsV := by
          have h6 := ValAt.post hpU hdomV
          rw [hpU.sameD] at h6
          exact ValAt.mono hp7.ext hp7.ghost h6
        exact ⟨G7, hp07, binder_failure_failureIn (en := { en5'' with d := en5.d }) (u0 := ())
          (FailureIn.of_rd_failure (en := en5'') (u := ()) (u' := ()) rfl rfl hccOut) hdom7 hbf⟩
      | Ok bRes =>
        subst hr0Match
        refine ⟨G7, hp07, fun hb => ?_⟩
        obtain ⟨s', o', sTy0, sTy', oTy0, oTy', hs'Ev, ho'Ev, hsTy0Ev, hsTy'Ev, hoTy0Ev, hoTy'Ev, hprEv⟩ :=
          hccOut hb
        intro Δ' hcur hΔ'
        have hG57 := hp57.ghost.locals
        have hG47 := LocalTable.Grows.trans hp5.ghost.locals hG57
        have hG37 := LocalTable.Grows.trans hp4.ghost.locals hG47
        have hG27 := LocalTable.Grows.trans hp3.ghost.locals hG37
        have hG17 := LocalTable.Grows.trans hp2.ghost.locals hG27
        have hwhS' := Evidence.mono_locals hG17 hPsEv Δ' hcur (hsTyUs Δ' hΔ')
        have hwhO' := Evidence.mono_locals hG27 hPoEv Δ' hcur (hG1oTy.symm ▸ hoTyUs Δ' hΔ')
        have hdomS' := Evidence.mono_locals hG37 hDsEv Δ' hcur (hG2Ps.symm ▸ hPsUsO Δ' hΔ')
        have hdomO' := Evidence.mono_locals hG47 hDoEv Δ' hcur (hG3Po.symm ▸ hPoUsO Δ' hΔ')
        have hdomC' := conv_ev_mono_pr hG57 hdomConv Δ' hcur
          (LocalOrigin.join_allows_refines (hDoUsO Δ' hΔ') (hG4Ds.symm ▸ hDsUsO Δ' hΔ')).1
        have hremEq : remaining.val = (remaining.val - 1) + 1 := by omega
        rw [hremEq]
        rcases hdomC' with hDF | hDR'
        · exact .partialRecStep (dirD := true) hwhS' hpiS hwhO' hpiO hdomS' hdomO'
            (fun _ => hDF) (fun hc => by cases hc)
            hoB hoTyB hsB hsTyB hPsB0 hPoB0 hDsB0 hDoB0
            (hs'Ev Δ' hcur hΔ') (ho'Ev Δ' hcur hΔ')
            (hsTy0Ev Δ' hcur hΔ') (hsTy'Ev Δ' hcur hΔ')
            (hoTy0Ev Δ' hcur hΔ') (hoTy'Ev Δ' hcur hΔ')
            (hprEv Δ' hcur hΔ')
        · exact .partialRecStep (dirD := false) hwhS' hpiS hwhO' hpiO hdomS' hdomO'
            (fun hc => by cases hc) (fun _ => hDR')
            hoB hoTyB hsB hsTyB hPsB0 hPoB0 hDsB0 hDoB0
            (hs'Ev Δ' hcur hΔ') (ho'Ev Δ' hcur hΔ')
            (hsTy0Ev Δ' hcur hΔ') (hsTy'Ev Δ' hcur hΔ')
            (hoTy0Ev Δ' hcur hΔ') (hoTy'Ev Δ' hcur hΔ')
            (hprEv Δ' hcur hΔ')

private theorem conv_partial_recursor_step_open_branch {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions}
    (hLamDom : LamDomainSpec W (Proof.Core.lam_domain fs))
    (hWhnf : WhnfSpec W (Proof.Core.whnf fs))
    (hConv : ConvTypesSpec W (Proof.Core.conv fs))
    (hCC : ConvPartialRecStepInnerClosureSpec W
      (Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once fs))
    {remaining : Usize} {s other s_ty o_ty : nbe.V} {n : U32} {ls : nbe.List}
    {aO aOTy aS aSTy : CVal} {o : LocalOrigin} {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hremPos : 1 ≤ remaining.val)
    (hoR : ReadsVal (EngineRd en) other aO) (hoTyR : ReadsVal (EngineRd en) o_ty aOTy)
    (hsR : ReadsVal (EngineRd en) s aS) (hsTyR : ReadsVal (EngineRd en) s_ty aSTy)
    (hoB : aO.Below en.d.val) (hoTyB : aOTy.Below en.d.val)
    (hsB : aS.Below en.d.val) (hsTyB : aSTy.Below en.d.val)
    (hoA : o.Allows Δ)
    (hoUs : UsableBy o (G.handles.val other)) (hoTyUs : UsableBy o (G.handles.val o_ty))
    (hsUs : UsableBy o (G.handles.val s)) (hsTyUs : UsableBy o (G.handles.val s_ty))
    (h : (do
      let (r0, en1) ← Proof.Core.whnf fs en s_ty
      match r0 with
      | .Ok val => do
        let v4 ← en1.view
        let b ← v4.is_pi val
        if b = true then do
          let (r1, en2) ← Proof.Core.whnf fs en1 o_ty
          match r1 with
          | .Ok val1 => do
            let v5 ← en2.view
            let b1 ← v5.is_pi val1
            if b1 = true then do
              let (r2, en3) ← Proof.Core.lam_domain fs en2 val
              match r2 with
              | .Ok val2 => do
                let (r3, en4) ← Proof.Core.lam_domain fs en3 val1
                match r3 with
                | .Ok val3 => do
                  let (r4, en5) ← Proof.Core.conv fs en4 val3 val2
                  match r4 with
                  | .Ok val4 =>
                    if val4 = true then
                      nbe.Engine.under
                        ({ call_once := Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once fs } :
                          core.ops.function.FnOnce nbe.Engine.conv_partial_recursor_step.closure.closure' (nbe.Engine × nbe.V)
                            ((core.result.Result Bool nbe.Fail) × nbe.Engine))
                        en5 val2 (s, other, val, val1, remaining, n, ls)
                    else ok (r4, en5)
                  | .Err _ => ok (r4, en5)
                | .Err a => ok (.Err a, en4)
              | .Err a => ok (.Err a, en3)
            else ok (.Ok false, en2)
          | .Err a => ok (.Err a, en2)
        else ok (.Ok false, en1)
      | .Err a => ok (.Err a, en1)) = ok (r, en')) :
    PartialRecResult W G Δ en en' o aO aOTy aS aSTy remaining.val r := by
  obtain ⟨⟨r0, en1⟩, hwhS, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhSOut⟩ := hWhnf hinv hsTyR hsTyB (hsTyUs Δ hoA) hwhS
  cases r0 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok PsV =>
    obtain ⟨Ps, hPsR, hPsSc, hPsUs, hPsEv⟩ := hwhSOut
    obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
    obtain ⟨bPiS, hbPiS, h⟩ := bind_eq_ok h
    cases bPiS with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, fun hc => by cases hc⟩
    | true =>
      have hpiS : IsPi Ps := (view_is_pi_spec hvw1 hPsR hbPiS).mp rfl
      have hoTyR1 : ReadsVal (EngineRd en1) o_ty aOTy := hoTyR.mono hp1.ext
      have hG1oTy : G1.handles.val o_ty = G.handles.val o_ty := hp1.ghost.valOrigin hoTyR
      obtain ⟨⟨r1, en2⟩, hwhO, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hwhOOut⟩ := hWhnf hp1.inv hoTyR1 (hp1.sameD ▸ hoTyB) (hG1oTy.symm ▸ hoTyUs Δ hoA) hwhO
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok PoV =>
        obtain ⟨Po, hPoR, hPoSc, hPoUs, hPoEv⟩ := hwhOOut
        obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
        obtain ⟨bPiO, hbPiO, h⟩ := bind_eq_ok h
        cases bPiO with
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, fun hc => by cases hc⟩
        | true =>
          have hpiO : IsPi Po := (view_is_pi_spec hvw2 hPoR hbPiO).mp rfl
          have hPsR2 : ReadsVal (EngineRd en2) PsV Ps := hPsR.mono hp2.ext
          have hG2Ps : G2.handles.val PsV = G1.handles.val PsV := hp2.ghost.valOrigin hPsR
          have hPsUsO : UsableBy o (G1.handles.val PsV) := hPsUs.trans hsTyUs
          have hPoUsO : UsableBy o (G2.handles.val PoV) := hPoUs.trans (hG1oTy.symm ▸ hoTyUs)
          have hPsB0 : Ps.Below en.d.val := hPsSc en.d.val hsTyB
          have hPoB0 : Po.Below en.d.val := hPoSc en.d.val hoTyB
          obtain ⟨⟨r2, en3⟩, hdomS, h⟩ := bind_eq_ok h
          obtain ⟨G3, hp3, hdomSOut⟩ := hLamDom hp2.inv hPsR2 (.inr hpiS)
            (hp12.sameD ▸ hPsB0) (hG2Ps.symm ▸ hPsUsO Δ hoA) hdomS
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, (by receipt)⟩
          | Ok DsV =>
            obtain ⟨Ds, hDsR, hDsSc, hDsUs, hDsEv⟩ := hdomSOut
            have hPoR3 : ReadsVal (EngineRd en3) PoV Po := hPoR.mono hp3.ext
            have hG3Po : G3.handles.val PoV = G2.handles.val PoV := hp3.ghost.valOrigin hPoR
            obtain ⟨⟨r3, en4⟩, hdomO, h⟩ := bind_eq_ok h
            obtain ⟨G4, hp4, hdomOOut⟩ := hLamDom hp3.inv hPoR3 (.inr hpiO)
              (hp13.sameD ▸ hPoB0) (hG3Po.symm ▸ hPoUsO Δ hoA) hdomO
            have hp14 := hp13.trans hp4
            cases r3 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G4, hp14, (by receipt)⟩
            | Ok DoV =>
              obtain ⟨Do, hDoR, hDoSc, hDoUs, hDoEv⟩ := hdomOOut
              have hDsUsO : UsableBy o (G3.handles.val DsV) := hDsUs.trans (hG2Ps.symm ▸ hPsUsO)
              have hDoUsO : UsableBy o (G4.handles.val DoV) := hDoUs.trans (hG3Po.symm ▸ hPoUsO)
              have hDsB0 : Ds.Below en.d.val := hDsSc en.d.val hPsB0
              have hDoB0 : Do.Below en.d.val := hDoSc en.d.val hPoB0
              exact conv_partial_recursor_step_open_under hConv hCC hp1 hp2 hp3 hp4 hremPos
                hoR hsR hPsR hPoR hDsR hDoR hpiS hpiO hoB hoTyB hsB hsTyB hPsB0 hPoB0 hDsB0 hDoB0
                hoA hoUs hoTyUs hsUs hsTyUs hG1oTy hG2Ps hG3Po hPsUsO hPoUsO hDsUsO hDoUsO
                hPsEv hPoEv hDsEv hDoEv h

theorem conv_partial_recursor_step_closure_step {W : World} {fs : Proof.Core.Functions}
    (hLamDom : LamDomainSpec W (Proof.Core.lam_domain fs))
    (hWhnf : WhnfSpec W (Proof.Core.whnf fs))
    (hIota : IotaSpec W (Proof.Core.iota fs))
    (hConv : ConvTypesSpec W (Proof.Core.conv fs))
    (hCC : ConvPartialRecStepInnerClosureSpec W
      (Proof.Core.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once fs)) :
    ConvPartialRecStepClosureSpec W
      (Proof.Core.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.eq_body]
  intro G Δ en en' remaining s n ls other s_ty o_ty aO aOTy aS aSTy o r
    hinv hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs h
  core_opaque dsimp only
    [Proof.Core.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.body] at h
  change (if remaining = 0#usize then _ else _) = ok (r, en') at h
  split at h
  · rename_i hzero
    subst hzero
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
    have hslot := view_val_slot hvw hv5
    cases v5 with
    | Neutral hd sp =>
      cases hd with
      | Const sn sls cls =>
        cases cls with
        | Recursor =>
          by_cases hsn : (sn != n) = true
          · simp only [hsn, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
          · simp only [hsn, Bool.false_eq_true, ↓reduceIte] at h
            have hsnEq : sn = n := u32_ne_false_eq hsn
            subst hsnEq
            obtain ⟨bneL, hbneL, h⟩ := bind_eq_ok h
            cases bneL with
            | true =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | false =>
              have hslsEq : sls = ls := list_ne_false_eq hbneL
              subst hslsEq
              obtain ⟨us, spArgs, spVs, haSEq, hlsR, hspR, hspH, hsJoin, huSp, hargsB, hclsIs⟩ :=
                neu_recursor_info_pr hinv hslot hsR
              obtain ⟨⟨rIota, en1⟩, hiota, h⟩ := bind_eq_ok h
              obtain ⟨G1, hp1, hiotaOut⟩ := hIota hinv hlsR hspR hspH (hargsB hsB) hclsIs
                (fun u hu => huSp u hu Δ (hsUs Δ hoA)) hiota
              cases rIota with
              | Err _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G1, hp1, (by receipt)⟩
              | Ok optR =>
                cases optR with
                | none =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G1, hp1, fun hc => by cases hc⟩
                | some r1 =>
                  obtain ⟨bR, hbRR, hbRSc, hbRUs, hstepEv⟩ := hiotaOut
                  rw [← hsJoin] at hbRUs hstepEv
                  have hoR1 : ReadsVal (EngineRd en1) other aO := hoR.mono hp1.ext
                  have hG1o : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hoR
                  obtain ⟨G2, hp2, hconvOut⟩ := hConv hp1.inv hoR1 hbRR
                    (hp1.sameD ▸ hoB) (hp1.sameD ▸ hbRSc en.d.val (haSEq ▸ hsB))
                    (hG1o.symm ▸ hoUs Δ hoA) ((hbRUs.trans hsUs) Δ hoA) h
                  refine ⟨G2, hp1.trans hp2, ?_⟩
                  cases r with
                  | Err _ => exact hconvOut
                  | Ok bRes =>
                    intro hb Δ' hcur hΔ'
                    have hst' := Evidence.mono_locals hp2.ghost.locals hstepEv Δ' hcur (hsUs Δ' hΔ')
                    have hc' := hconvOut hb Δ' hcur
                      (LocalOrigin.join_allows_refines (hG1o.symm ▸ hoUs Δ' hΔ') ((hbRUs.trans hsUs) Δ' hΔ')).1
                    rcases hc' with hF | hR
                    · exact .partialRecBase (dirB := true) haSEq (haSEq ▸ hst') (fun _ => hF) (fun hc => by cases hc)
                    · exact .partialRecBase (dirB := false) haSEq (haSEq ▸ hst') (fun hc => by cases hc) (fun _ => hR)
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  · rename_i hzero
    have hremPos : 1 ≤ remaining.val := by
      have hne : remaining.val ≠ 0 := fun h0 => hzero (UScalar.eq_of_val_eq h0)
      omega
    exact conv_partial_recursor_step_open_branch hLamDom hWhnf hConv hCC hinv hremPos
      hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs h

theorem conv_partial_recursor_step_step {W : World} {fs : Proof.Core.Functions}
    (hC : ConvPartialRecStepClosureSpec W
      (Proof.Core.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once fs)) :
    ConvPartialRecStepSpec W (Proof.Core.conv_partial_recursor_step (Proof.Core.body fs)) := by
  rw [Proof.Core.conv_partial_recursor_step.eq_body]
  intro G Δ en en' other o_ty s s_ty remaining n ls aO aOTy aS aSTy o r
    hinv hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs h
  core_opaque dsimp only [Proof.Core.conv_partial_recursor_step.body] at h
  rcases guarded_spec hinv h with ⟨rfl, hp, hfi⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, hfi⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hC hinv1 hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs hcall
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok _ => exact hcallOut

theorem conv_partial_recursor_step {W : World} {fs : Proof.Core.Functions}
    (hValType : ValueTypeSpec W (Proof.Core.value_type fs))
    (hStep : ConvPartialRecStepSpec W (Proof.Core.conv_partial_recursor_step fs)) :
    ConvTypesSpec W (Proof.Core.conv_partial_recursor (Proof.Core.body fs)) := by
  rw [Proof.Core.conv_partial_recursor.eq_body]
  intro G Δ en en' other s aO aS r hinv hoR hsR hoB hsB hoA hsA h
  core_opaque dsimp only [Proof.Core.conv_partial_recursor.body] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨v1, _, h⟩ := bind_eq_ok h
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const n ls cls =>
      cases cls with
      | Recursor =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨bTy, _, h⟩ := bind_eq_ok h
        cases bTy with
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
        | false =>
          obtain ⟨⟨rDecl1, self1⟩, hrDecl1, h⟩ := bind_eq_ok h
          obtain ⟨hpD1, hokD1⟩ := hinv.of_decl hrDecl1
          cases rDecl1 with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hpD1, FailureIn.of_plain (engine_decl_err hrDecl1)⟩
          | Ok dRec =>
            obtain ⟨hself1, _⟩ := hokD1 dRec rfl
            subst self1
            change (match dRec.kind with
              | .Recursor _ _ _ _ _ _ _ => _ | _ => _) = ok (r, en') at h
            cases hkRec : dRec.kind with
            | Recursor params indices motives minors rules k induct =>
              rw [hkRec] at h
              obtain ⟨bEmpty, _, h⟩ := bind_eq_ok h
              cases bEmpty with
              | true =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
              | false =>
                obtain ⟨⟨rDecl2, self2⟩, hrDecl2, h⟩ := bind_eq_ok h
                obtain ⟨hpD2, hokD2⟩ := hinv.of_decl hrDecl2
                cases rDecl2 with
                | Err _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, hpD2, FailureIn.of_plain (engine_decl_err hrDecl2)⟩
                | Ok dInd =>
                  obtain ⟨hself2, _⟩ := hokD2 dInd rfl
                  subst self2
                  change (match dInd.kind with
                    | .Inductive _ _ _ _ _ _ _ _ _ _ _ _ _ => _ | _ => _) = ok (r, en') at h
                  cases hkInd : dInd.kind with
                  | Inductive _ _ _ _ _ _ _ _ _ _ _ _ has_large_elim =>
                    rw [hkInd] at h
                    cases has_large_elim with
                    | false =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                    | true =>
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      obtain ⟨_, _, h⟩ := bind_eq_ok h
                      split at h
                      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                      · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                        cases s1 with
                        | inr p =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          have hpFalse : p = (.Ok false, en) := by
                            cases k with
                            | true => cases Result.ok_injective hs1
                            | false =>
                              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                              obtain ⟨b2, _, hs1⟩ := bind_eq_ok hs1
                              cases b2 <;> cases Result.ok_injective hs1; rfl
                          cases hpFalse
                          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                        | inl _ =>
                          obtain ⟨_, _, h⟩ := bind_eq_ok h
                          obtain ⟨remaining, _, h⟩ := bind_eq_ok h
                          obtain ⟨⟨r2, self3⟩, hvtS, h⟩ := bind_eq_ok h
                          obtain ⟨G1, hp1, hvtSOut⟩ := hValType hinv hsR hsB hsA hvtS
                          cases r2 with
                          | Err _ =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G1, hp1, hvtSOut⟩
                          | Ok sTyV =>
                            obtain ⟨aSTy, hsTyR, hsTySc, hsTyUs, hsTyEv⟩ := hvtSOut
                            have hoR1 : ReadsVal (EngineRd self3) other aO := hoR.mono hp1.ext
                            have hG1o : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hoR
                            obtain ⟨⟨r3, self4⟩, hvtO, h⟩ := bind_eq_ok h
                            obtain ⟨G2, hp2, hvtOOut⟩ := hValType hp1.inv hoR1 (hp1.sameD ▸ hoB) (hG1o.symm ▸ hoA) hvtO
                            have hp12 := hp1.trans hp2
                            cases r3 with
                            | Err _ =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G2, hp12, hvtOOut⟩
                            | Ok oTyV =>
                              obtain ⟨aOTy, hoTyR, hoTySc, hoTyUs, hoTyEv⟩ := hvtOOut
                              let oJoin := (G.handles.val other).join (G.handles.val s)
                              obtain ⟨hoJoinA, huO, huS⟩ := LocalOrigin.join_allows_refines hoA hsA
                              have hoR2 : ReadsVal (EngineRd self4) other aO := hoR.mono hp12.ext
                              have hsR2 : ReadsVal (EngineRd self4) s aS := hsR.mono hp12.ext
                              have hsTyR2 : ReadsVal (EngineRd self4) sTyV aSTy := hsTyR.mono hp2.ext
                              have hG2o : G2.handles.val other = G.handles.val other := hp12.ghost.valOrigin hoR
                              have hG2s : G2.handles.val s = G.handles.val s := hp12.ghost.valOrigin hsR
                              have hG2sTy : G2.handles.val sTyV = G1.handles.val sTyV := hp2.ghost.valOrigin hsTyR
                              obtain ⟨G3, hp3, hstepOut⟩ := hStep hp2.inv hoR2 hoTyR hsR2 hsTyR2
                                (hp12.sameD ▸ hoB) (hp2.sameD ▸ hoTySc self3.d.val (hp1.sameD ▸ hoB))
                                (hp12.sameD ▸ hsB) (hp12.sameD ▸ hsTySc en.d.val hsB)
                                hoJoinA (hG2o.symm ▸ huO) (hoTyUs.trans (hG1o.symm ▸ huO))
                                (hG2s.symm ▸ huS) (hG2sTy.symm ▸ hsTyUs.trans huS) h
                              refine ⟨G3, hp12.trans hp3, ?_⟩
                              cases r with
                              | Err _ => exact hstepOut
                              | Ok bRes =>
                                intro hb Δ' hcur hΔ'
                                exact .inl (.convPartialRec (dirOuter := true)
                                  (Evidence.mono_locals hp3.ghost.locals hoTyEv Δ' hcur (hG1o.symm ▸ huO Δ' hΔ'))
                                  (Evidence.mono_locals (LocalTable.Grows.trans' hp2.ghost.locals hp3.ghost.locals) hsTyEv Δ' hcur (huS Δ' hΔ'))
                                  (fun _ => hstepOut hb Δ' hcur hΔ')
                                  (fun hc => by cases hc))
                  | _ =>
                    rw [hkInd] at h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | _ =>
              rw [hkRec] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

/-! ### 2. Twin Replays of All 4 Partial Recursor Members -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private abbrev PrIn := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev PrOut := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private abbrev PrOracle := ∀ i, PrIn i → Core pureSignature (PrOut i)

private noncomputable abbrev convPartialRecStepCCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.member
private noncomputable abbrev convPartialRecStepCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.member
private noncomputable abbrev convPartialRecStepMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.member
private noncomputable abbrev convPartialRecMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor.member

theorem conv_partial_recursor_step_inner_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : PrOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.index) q (x1, x2, x3, x4, x5, x6, x7, x8))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepInnerClosureSpec W (fun c p =>
        atCursor (fun x => (convPartialRecStepCCMember x).evalWith cc (convPartialRecStepCCMember x).entry) q (c, p.1, p.2)) := by
  intro q hleg G Δ en en' s other Ps Po x remaining n ls aS aO aPs aPo vx o r
    hinv hremPos hsR hoR hPsR hPoR hxR hpiS hpiO hsB hoB hPsB hPoB hxB hoA hsUs hoUs hPsUs hPoUs hxUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPartialRecStepCCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, happST, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happST; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, happSOut⟩ := hApply q hleg hinv hsR hxR hsB hxB (hsUs Δ hoA) (hxUs Δ hoA) (atCursor_of happST)
  cases r0 with
  | Err _ =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok sV =>
    dsimp only at h
    obtain ⟨s', hs'R, hs'Sc, hs'Us, hs'Ev⟩ := happSOut
    have hoR1 : ReadsVal (EngineRd en1) other aO := hoR.mono hp1.ext
    have hxR1 : ReadsVal (EngineRd en1) x vx := hxR.mono hp1.ext
    have hG1o : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hoR
    have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
    obtain ⟨⟨r1, en2⟩, q2, happOT, h⟩ := bind_call_ok h
    have hleg2 : AllReplies (LegalReply cl own) q2 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happOT; exact allReplies_suffix hleg1
    obtain ⟨G2, hp2, happOOut⟩ := hApply q1 hleg1 hp1.inv hoR1 hxR1
      (hp1.sameD ▸ hoB) (hp1.sameD ▸ hxB) (hG1o.symm ▸ hoUs Δ hoA) (hG1x.symm ▸ hxUs Δ hoA) (atCursor_of happOT)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err _ =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, (by receipt)⟩
    | Ok oV =>
      dsimp only at h
      obtain ⟨o', ho'R, ho'Sc, ho'Us, ho'Ev⟩ := happOOut
      have hPsR2 : ReadsVal (EngineRd en2) Ps aPs := hPsR.mono hp12.ext
      have hxR2 : ReadsVal (EngineRd en2) x vx := hxR.mono hp12.ext
      have hG2Ps : G2.handles.val Ps = G.handles.val Ps := hp12.ghost.valOrigin hPsR
      have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
      obtain ⟨⟨r2, en3⟩, q3, hinstST, h⟩ := bind_call_ok h
      have hleg3 : AllReplies (LegalReply cl own) q3 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstST; exact allReplies_suffix hleg2
      obtain ⟨G3, hp3, hinstSOut⟩ := hInst q2 hleg2 hp2.inv hPsR2 hpiS hxR2
        (hp12.sameD ▸ hPsB) (hp12.sameD ▸ hxB) (hG2Ps.symm ▸ hPsUs Δ hoA) (hG2x.symm ▸ hxUs Δ hoA) (atCursor_of hinstST)
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err _ =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G3, hp13, (by receipt)⟩
      | Ok sTy0V =>
        dsimp only at h
        obtain ⟨sTy0, hsTy0R, hsTy0Sc, hsTy0Us, hsTy0Ev⟩ := hinstSOut
        have hsTy0UsO : UsableBy o (G3.handles.val sTy0V) := fun Δ' hΔ' =>
          hsTy0Us Δ' (LocalOrigin.join_allows_refines
            (hG2Ps.symm ▸ hPsUs Δ' hΔ') (hG2x.symm ▸ hxUs Δ' hΔ')).1
        obtain ⟨⟨r3, en4⟩, q4, hwhST, h⟩ := bind_call_ok h
        have hleg4 : AllReplies (LegalReply cl own) q4 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhST; exact allReplies_suffix hleg3
        obtain ⟨G4, hp4, hwhSOut⟩ := hWhnf q3 hleg3 hp3.inv hsTy0R
          (hp3.sameD ▸ hsTy0Sc en2.d.val ⟨hp12.sameD ▸ hPsB, hp12.sameD ▸ hxB⟩)
          (hsTy0UsO Δ hoA) (atCursor_of hwhST)
        have hp14 := hp13.trans hp4
        cases r3 with
        | Err _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G4, hp14, (by receipt)⟩
        | Ok sTyV =>
          dsimp only at h
          obtain ⟨sTy', hsTyR, hsTySc, hsTyUs, hsTyEv⟩ := hwhSOut
          have hPoR4 : ReadsVal (EngineRd en4) Po aPo := hPoR.mono hp14.ext
          have hxR4 : ReadsVal (EngineRd en4) x vx := hxR.mono hp14.ext
          have hG4Po : G4.handles.val Po = G.handles.val Po := hp14.ghost.valOrigin hPoR
          have hG4x : G4.handles.val x = G.handles.val x := hp14.ghost.valOrigin hxR
          obtain ⟨⟨r4, en5⟩, q5, hinstOT, h⟩ := bind_call_ok h
          have hleg5 : AllReplies (LegalReply cl own) q5 := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstOT; exact allReplies_suffix hleg4
          obtain ⟨G5, hp5, hinstOOut⟩ := hInst q4 hleg4 hp4.inv hPoR4 hpiO hxR4
            (hp14.sameD ▸ hPoB) (hp14.sameD ▸ hxB) (hG4Po.symm ▸ hPoUs Δ hoA) (hG4x.symm ▸ hxUs Δ hoA) (atCursor_of hinstOT)
          have hp15 := hp14.trans hp5
          cases r4 with
          | Err _ =>
            dsimp only at h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G5, hp15, (by receipt)⟩
          | Ok oTy0V =>
            dsimp only at h
            obtain ⟨oTy0, hoTy0R, hoTy0Sc, hoTy0Us, hoTy0Ev⟩ := hinstOOut
            have hoTy0UsO : UsableBy o (G5.handles.val oTy0V) := fun Δ' hΔ' =>
              hoTy0Us Δ' (LocalOrigin.join_allows_refines
                (hG4Po.symm ▸ hPoUs Δ' hΔ') (hG4x.symm ▸ hxUs Δ' hΔ')).1
            obtain ⟨⟨r5, en6⟩, q6, hwhOT, h⟩ := bind_call_ok h
            have hleg6 : AllReplies (LegalReply cl own) q6 := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhOT; exact allReplies_suffix hleg5
            obtain ⟨G6, hp6, hwhOOut⟩ := hWhnf q5 hleg5 hp5.inv hoTy0R
              (hp5.sameD ▸ hoTy0Sc en4.d.val ⟨hp14.sameD ▸ hPoB, hp14.sameD ▸ hxB⟩)
              (hoTy0UsO Δ hoA) (atCursor_of hwhOT)
            have hp16 := hp15.trans hp6
            cases r5 with
            | Err _ =>
              dsimp only at h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G6, hp16, (by receipt)⟩
            | Ok oTyV =>
              dsimp only at h
              obtain ⟨oTy', hoTyR, hoTySc, hoTyUs, hoTyEv⟩ := hwhOOut
              obtain ⟨rem', hrem', h⟩ := bind_lift_ok h
              have hrem'Val : rem'.val = remaining.val - 1 := usize_wrapping_sub_one_val hremPos hrem'
              have hp26 := hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))
              have hp36 := hp3.trans (hp4.trans (hp5.trans hp6))
              have hp56 := hp5.trans hp6
              have hs'R6 : ReadsVal (EngineRd en6) sV s' := hs'R.mono hp26.ext
              have ho'R6 : ReadsVal (EngineRd en6) oV o' := ho'R.mono hp36.ext
              have hsTyR6 : ReadsVal (EngineRd en6) sTyV sTy' := hsTyR.mono hp56.ext
              have hs'UsO : UsableBy o (G6.handles.val sV) := by
                rw [hp26.ghost.valOrigin hs'R]
                intro Δ' hΔ'
                exact hs'Us Δ' (LocalOrigin.join_allows_refines (hsUs Δ' hΔ') (hxUs Δ' hΔ')).1
              have ho'UsO : UsableBy o (G6.handles.val oV) := by
                rw [hp36.ghost.valOrigin ho'R]
                intro Δ' hΔ'
                exact ho'Us Δ' (LocalOrigin.join_allows_refines (hG1o.symm ▸ hoUs Δ' hΔ') (hG1x.symm ▸ hxUs Δ' hΔ')).1
              have hsTyUsO : UsableBy o (G6.handles.val sTyV) := by
                rw [hp56.ghost.valOrigin hsTyR]
                exact hsTyUs.trans hsTy0UsO
              have hoTyUsO : UsableBy o (G6.handles.val oTyV) := hoTyUs.trans hoTy0UsO
              obtain ⟨G7, hp7, hstepOut⟩ := hStep q6 hleg6 hp6.inv ho'R6 hoTyR hs'R6 hsTyR6
                (hp16.sameD ▸ hp1.sameD ▸ ho'Sc en1.d.val ⟨hp1.sameD ▸ hoB, hp1.sameD ▸ hxB⟩)
                (hp6.sameD ▸ hoTySc en5.d.val (hp5.sameD ▸ hoTy0Sc en4.d.val ⟨hp14.sameD ▸ hPoB, hp14.sameD ▸ hxB⟩))
                (hp16.sameD ▸ hs'Sc en.d.val ⟨hsB, hxB⟩)
                (hp56.sameD ▸ hp4.sameD ▸ hsTySc en3.d.val (hp3.sameD ▸ hsTy0Sc en2.d.val ⟨hp12.sameD ▸ hPsB, hp12.sameD ▸ hxB⟩))
                hoA ho'UsO hoTyUsO hs'UsO hsTyUsO (atCursor_of (MBody.evalWith_call_ok h))
              refine ⟨G7, hp16.trans hp7, ?_⟩
              cases r with
              | Err _ => exact hstepOut
              | Ok bRes =>
                intro hb
                have hprEv := hstepOut hb
                rw [hrem'Val] at hprEv
                refine ⟨s', o', sTy0, sTy', oTy0, oTy', ?_, ?_, ?_, ?_, ?_, ?_, hprEv⟩
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp26.ghost.locals hp7.ghost.locals) hs'Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hsUs Δ' hΔ') (hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp36.ghost.locals hp7.ghost.locals) ho'Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hG1o.symm ▸ hoUs Δ' hΔ') (hG1x.symm ▸ hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' (hp4.trans hp56).ghost.locals hp7.ghost.locals) hsTy0Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hG2Ps.symm ▸ hPsUs Δ' hΔ') (hG2x.symm ▸ hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp56.ghost.locals hp7.ghost.locals) hsTyEv Δ' hcur
                      (hsTy0UsO Δ' hΔ')
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals (LocalTable.Grows.trans' hp6.ghost.locals hp7.ghost.locals) hoTy0Ev Δ' hcur
                      (LocalOrigin.join_allows_refines (hG4Po.symm ▸ hPoUs Δ' hΔ') (hG4x.symm ▸ hxUs Δ' hΔ')).1
                · exact fun Δ' hcur hΔ' =>
                    Evidence.mono_locals hp7.ghost.locals hoTyEv Δ' hcur (hoTy0UsO Δ' hΔ')

theorem conv_partial_recursor_step_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : PrOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hIota : ∀ q, AllReplies (LegalReply cl own) q →
      IotaSpec W (fun x1 x2 x3 x4 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.iota.index) q (x1, x2, x3, x4)))
    (hConv : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv.index) q (x1, x2, x3)))
    (hCC : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepInnerClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index) q (x1, x2.1, x2.2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepClosureSpec W (fun c en =>
        atCursor (fun x => (convPartialRecStepCMember x).evalWith cc (convPartialRecStepCMember x).entry) q (c, en)) := by
  intro q hleg G Δ en en' remaining s n ls other s_ty o_ty aO aOTy aS aSTy o r
    hinv hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPartialRecStepCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.member.eq_body] at h
  by_cases hzero : remaining = 0#usize
  · subst hzero
    replace h := (evalWith_dite_pos (rfl : (0#usize : Usize) = 0#usize)).symm.trans h
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨v5, hv5, h⟩ := bind_lift_ok h
    have hslot := view_val_slot hvw hv5
    cases v5 with
    | Neutral hd sp =>
      cases hd with
      | Const sn sls cls =>
        cases cls with
        | Recursor =>
          dsimp only at h
          by_cases hsn : (sn != n) = true
          · replace h := (evalWith_dite_pos hsn).symm.trans h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
          · replace h := (evalWith_dite_neg hsn).symm.trans h
            have hsnEq : sn = n := u32_ne_false_eq hsn
            subst hsnEq
            obtain ⟨bneL, hbneL, h⟩ := bind_lift_ok h
            cases bneL with
            | true =>
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | false =>
              have hslsEq : sls = ls := list_ne_false_eq hbneL
              subst hslsEq
              obtain ⟨us, spArgs, spVs, haSEq, hlsR, hspR, hspH, hsJoin, huSp, hargsB, hclsIs⟩ :=
                neu_recursor_info_pr hinv hslot hsR
              obtain ⟨⟨rIota, en1⟩, q1, hiotaT, h⟩ := bind_call_ok h
              have hleg1 : AllReplies (LegalReply cl own) q1 := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hiotaT; exact allReplies_suffix hleg
              obtain ⟨G1, hp1, hiotaOut⟩ := hIota q hleg hinv hlsR hspR hspH (hargsB hsB) hclsIs
                (fun u hu => huSp u hu Δ (hsUs Δ hoA)) (atCursor_of hiotaT)
              cases rIota with
              | Err _ =>
                dsimp only at h
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G1, hp1, (by receipt)⟩
              | Ok optR =>
                dsimp only at h
                cases optR with
                | none =>
                  dsimp only at h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G1, hp1, fun hc => by cases hc⟩
                | some r1 =>
                  dsimp only at h
                  obtain ⟨bR, hbRR, hbRSc, hbRUs, hstepEv⟩ := hiotaOut
                  rw [← hsJoin] at hbRUs hstepEv
                  have hoR1 : ReadsVal (EngineRd en1) other aO := hoR.mono hp1.ext
                  have hG1o : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hoR
                  obtain ⟨G2, hp2, hconvOut⟩ := hConv q1 hleg1 hp1.inv hoR1 hbRR
                    (hp1.sameD ▸ hoB) (hp1.sameD ▸ hbRSc en.d.val (haSEq ▸ hsB))
                    (hG1o.symm ▸ hoUs Δ hoA) ((hbRUs.trans hsUs) Δ hoA) (atCursor_of (MBody.evalWith_call_ok h))
                  refine ⟨G2, hp1.trans hp2, ?_⟩
                  cases r with
                  | Err _ => exact hconvOut
                  | Ok bRes =>
                    intro hb Δ' hcur hΔ'
                    have hst' := Evidence.mono_locals hp2.ghost.locals hstepEv Δ' hcur (hsUs Δ' hΔ')
                    have hc' := hconvOut hb Δ' hcur
                      (LocalOrigin.join_allows_refines (hG1o.symm ▸ hoUs Δ' hΔ') ((hbRUs.trans hsUs) Δ' hΔ')).1
                    rcases hc' with hF | hR
                    · exact .partialRecBase (dirB := true) haSEq (haSEq ▸ hst') (fun _ => hF) (fun hc => by cases hc)
                    · exact .partialRecBase (dirB := false) haSEq (haSEq ▸ hst') (fun hc => by cases hc) (fun _ => hR)
        | _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | _ =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  · replace h := (evalWith_dite_neg hzero).symm.trans h
    have hremPos : 1 ≤ remaining.val := by
      have hne : remaining.val ≠ 0 := fun h0 => hzero (UScalar.eq_of_val_eq h0)
      omega
    obtain ⟨⟨r0, en1⟩, q1, hwhST, h⟩ := bind_call_ok h
    have hleg1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhST; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hwhSOut⟩ := hWhnf q hleg hinv hsTyR hsTyB (hsTyUs Δ hoA) (atCursor_of hwhST)
    cases r0 with
    | Err _ =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok PsV =>
      dsimp only at h
      obtain ⟨Ps, hPsR, hPsSc, hPsUs, hPsEv⟩ := hwhSOut
      obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
      obtain ⟨bPiS, hbPiS, h⟩ := bind_lift_ok h
      cases bPiS with
      | false =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, fun hc => by cases hc⟩
      | true =>
        have hpiS : IsPi Ps := (view_is_pi_spec hvw1 hPsR hbPiS).mp rfl
        have hoTyR1 : ReadsVal (EngineRd en1) o_ty aOTy := hoTyR.mono hp1.ext
        have hG1oTy : G1.handles.val o_ty = G.handles.val o_ty := hp1.ghost.valOrigin hoTyR
        obtain ⟨⟨r1, en2⟩, q2, hwhOT, h⟩ := bind_call_ok h
        have hleg2 : AllReplies (LegalReply cl own) q2 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhOT; exact allReplies_suffix hleg1
        obtain ⟨G2, hp2, hwhOOut⟩ := hWhnf q1 hleg1 hp1.inv hoTyR1 (hp1.sameD ▸ hoTyB)
          (hG1oTy.symm ▸ hoTyUs Δ hoA) (atCursor_of hwhOT)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, (by receipt)⟩
        | Ok PoV =>
          dsimp only at h
          obtain ⟨Po, hPoR, hPoSc, hPoUs, hPoEv⟩ := hwhOOut
          obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
          obtain ⟨bPiO, hbPiO, h⟩ := bind_lift_ok h
          cases bPiO with
          | false =>
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, fun hc => by cases hc⟩
          | true =>
            have hpiO : IsPi Po := (view_is_pi_spec hvw2 hPoR hbPiO).mp rfl
            have hPsR2 : ReadsVal (EngineRd en2) PsV Ps := hPsR.mono hp2.ext
            have hG2Ps : G2.handles.val PsV = G1.handles.val PsV := hp2.ghost.valOrigin hPsR
            have hPsUsO : UsableBy o (G1.handles.val PsV) := hPsUs.trans hsTyUs
            have hPoUsO : UsableBy o (G2.handles.val PoV) := hPoUs.trans (hG1oTy.symm ▸ hoTyUs)
            have hPsB0 : Ps.Below en.d.val := hPsSc en.d.val hsTyB
            have hPoB0 : Po.Below en.d.val := hPoSc en.d.val hoTyB
            obtain ⟨⟨r2, en3⟩, q3, hdomST, h⟩ := bind_call_ok h
            have hleg3 : AllReplies (LegalReply cl own) q3 := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomST; exact allReplies_suffix hleg2
            obtain ⟨G3, hp3, hdomSOut⟩ := hLamDom q2 hleg2 hp2.inv hPsR2 (.inr hpiS)
              (hp12.sameD ▸ hPsB0) (hG2Ps.symm ▸ hPsUsO Δ hoA) (atCursor_of hdomST)
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err _ =>
              dsimp only at h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G3, hp13, (by receipt)⟩
            | Ok DsV =>
              dsimp only at h
              obtain ⟨Ds, hDsR, hDsSc, hDsUs, hDsEv⟩ := hdomSOut
              have hPoR3 : ReadsVal (EngineRd en3) PoV Po := hPoR.mono hp3.ext
              have hG3Po : G3.handles.val PoV = G2.handles.val PoV := hp3.ghost.valOrigin hPoR
              obtain ⟨⟨r3, en4⟩, q4, hdomOT, h⟩ := bind_call_ok h
              have hleg4 : AllReplies (LegalReply cl own) q4 := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomOT; exact allReplies_suffix hleg3
              obtain ⟨G4, hp4, hdomOOut⟩ := hLamDom q3 hleg3 hp3.inv hPoR3 (.inr hpiO)
                (hp13.sameD ▸ hPoB0) (hG3Po.symm ▸ hPoUsO Δ hoA) (atCursor_of hdomOT)
              have hp14 := hp13.trans hp4
              cases r3 with
              | Err _ =>
                dsimp only at h
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G4, hp14, (by receipt)⟩
              | Ok DoV =>
                dsimp only at h
                obtain ⟨Do, hDoR, hDoSc, hDoUs, hDoEv⟩ := hdomOOut
                have hDsR4 : ReadsVal (EngineRd en4) DsV Ds := hDsR.mono hp4.ext
                have hG4Ds : G4.handles.val DsV = G3.handles.val DsV := hp4.ghost.valOrigin hDsR
                have hDsUsO : UsableBy o (G3.handles.val DsV) := hDsUs.trans (hG2Ps.symm ▸ hPsUsO)
                have hDoUsO : UsableBy o (G4.handles.val DoV) := hDoUs.trans (hG3Po.symm ▸ hPoUsO)
                have hDsB0 : Ds.Below en.d.val := hDsSc en.d.val hPsB0
                have hDoB0 : Do.Below en.d.val := hDoSc en.d.val hPoB0
                obtain ⟨⟨r4, en5⟩, q5, hcvDT, h⟩ := bind_call_ok h
                have hleg5 : AllReplies (LegalReply cl own) q5 := by
                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcvDT; exact allReplies_suffix hleg4
                obtain ⟨G5, hp5, hcvDOut⟩ := hConv q4 hleg4 hp4.inv hDoR hDsR4
                  (hp14.sameD ▸ hDoB0) (hp14.sameD ▸ hDsB0)
                  (hDoUsO Δ hoA) (hG4Ds.symm ▸ hDsUsO Δ hoA) (atCursor_of hcvDT)
                have hp15 := hp14.trans hp5
                cases r4 with
                | Err _ =>
                  dsimp only at h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G5, hp15, (by receipt)⟩
                | Ok bDom =>
                  dsimp only at h
                  cases bDom with
                  | false =>
                    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G5, hp15, fun hc => by cases hc⟩
                  | true =>
                    have hdomConv := hcvDOut rfl
                    have hDsR5 : ReadsVal (EngineRd en5) DsV Ds := hDsR4.mono hp5.ext
                    have hG5Ds : G5.handles.val DsV = G3.handles.val DsV :=
                      (hp5.ghost.valOrigin hDsR4).trans hG4Ds
                    have hdomV : ValAt G5 Δ (EngineRd en5) en5.d DsV :=
                      ⟨Ds, hDsR5, hp15.sameD ▸ hDsB0, hG5Ds.symm ▸ hDsUsO Δ hoA⟩
                    obtain ⟨G6, en5', x, d1, r0', en5'', _, hpU, hxR, hGx, hd1Val, hinv5d, hcall, hfinish⟩ :=
                      under_evalWith_spec (cc := cc)
                        (call := fun e d x => MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut9EngineVResultBoolFail.call_once.index
                          ((s, other, PsV, PoV, remaining, n, ls), { e with d := d }, x)) hp5.inv hDsR5 h
                    have hp16 := hp15.trans hpU
                    have hp26 := hp2.trans (hp3.trans (hp4.trans (hp5.trans hpU)))
                    have hp36 := hp3.trans (hp4.trans (hp5.trans hpU))
                    have hle : en.d.val ≤ d1.val := by rw [hd1Val, hp15.sameD]; omega
                    have hxR' : ReadsVal (EngineRd { en5' with d := d1 }) x (.rigidVar en.d.val Ds) := by
                      simpa [hp15.sameD] using hxR
                    have hG6s : G6.handles.val s = G.handles.val s := hp16.ghost.valOrigin hsR
                    have hG6o : G6.handles.val other = G.handles.val other := hp16.ghost.valOrigin hoR
                    have hG6Ps : G6.handles.val PsV = G1.handles.val PsV := hp26.ghost.valOrigin hPsR
                    have hG6Po : G6.handles.val PoV = G2.handles.val PoV := hp36.ghost.valOrigin hPoR
                    have hG6x : G6.handles.val x = G3.handles.val DsV := hGx.trans hG5Ds
                    obtain ⟨G7, hp7, hccOut⟩ := hCC q5 hleg5 hinv5d hremPos
                      (hsR.mono hp16.ext) (hoR.mono hp16.ext) (hPsR.mono hp26.ext) (hPoR.mono hp36.ext) hxR'
                      hpiS hpiO
                      (CVal.Below.mono hle hsB) (CVal.Below.mono hle hoB)
                      (CVal.Below.mono hle hPsB0) (CVal.Below.mono hle hPoB0)
                      (by change (CVal.rigidVar en.d.val Ds).Below d1.val; rw [hd1Val, hp15.sameD]; exact CVal.Below.rigidVar hDsB0)
                      hoA (hG6s.symm ▸ hsUs) (hG6o.symm ▸ hoUs) (hG6Ps.symm ▸ hPsUsO) (hG6Po.symm ▸ hPoUsO) (hG6x.symm ▸ hDsUsO)
                      (atCursor_of (MBody.evalWith_call_ok hcall))
                    obtain ⟨hp57, _, hr0Match⟩ := hfinish G7 hp7
                    have hp07 := hp15.trans hp57
                    cases r0' with
                    | Err e0 =>
                      obtain ⟨e', rfl, hbf⟩ := hr0Match
                      have hdom7 : ValAt G7 Δ (EngineRd en5'') en5.d DsV := by
                        have h6 := ValAt.post hpU hdomV
                        rw [hpU.sameD] at h6
                        exact ValAt.mono hp7.ext hp7.ghost h6
                      exact ⟨G7, hp07, binder_failure_failureIn (en := { en5'' with d := en5.d }) (u0 := ())
                        (FailureIn.of_rd_failure (en := en5'') (u := ()) (u' := ()) rfl rfl hccOut) hdom7 hbf⟩
                    | Ok bRes =>
                      subst hr0Match
                      refine ⟨G7, hp07, fun hb => ?_⟩
                      obtain ⟨s', o', sTy0, sTy', oTy0, oTy', hs'Ev, ho'Ev, hsTy0Ev, hsTy'Ev, hoTy0Ev, hoTy'Ev, hprEv⟩ :=
                        hccOut hb
                      intro Δ' hcur hΔ'
                      have hG57 := hp57.ghost.locals
                      have hG47 := LocalTable.Grows.trans hp5.ghost.locals hG57
                      have hG37 := LocalTable.Grows.trans hp4.ghost.locals hG47
                      have hG27 := LocalTable.Grows.trans hp3.ghost.locals hG37
                      have hG17 := LocalTable.Grows.trans hp2.ghost.locals hG27
                      have hwhS' := Evidence.mono_locals hG17 hPsEv Δ' hcur (hsTyUs Δ' hΔ')
                      have hwhO' := Evidence.mono_locals hG27 hPoEv Δ' hcur (hG1oTy.symm ▸ hoTyUs Δ' hΔ')
                      have hdomS' := Evidence.mono_locals hG37 hDsEv Δ' hcur (hG2Ps.symm ▸ hPsUsO Δ' hΔ')
                      have hdomO' := Evidence.mono_locals hG47 hDoEv Δ' hcur (hG3Po.symm ▸ hPoUsO Δ' hΔ')
                      have hdomC' := conv_ev_mono_pr hG57 hdomConv Δ' hcur
                        (LocalOrigin.join_allows_refines (hDoUsO Δ' hΔ') (hG4Ds.symm ▸ hDsUsO Δ' hΔ')).1
                      have hremEq : remaining.val = (remaining.val - 1) + 1 := by omega
                      rw [hremEq]
                      rcases hdomC' with hDF | hDR'
                      · exact .partialRecStep (dirD := true) hwhS' hpiS hwhO' hpiO hdomS' hdomO'
                          (fun _ => hDF) (fun hc => by cases hc)
                          hoB hoTyB hsB hsTyB hPsB0 hPoB0 hDsB0 hDoB0
                          (hs'Ev Δ' hcur hΔ') (ho'Ev Δ' hcur hΔ')
                          (hsTy0Ev Δ' hcur hΔ') (hsTy'Ev Δ' hcur hΔ')
                          (hoTy0Ev Δ' hcur hΔ') (hoTy'Ev Δ' hcur hΔ')
                          (hprEv Δ' hcur hΔ')
                      · exact .partialRecStep (dirD := false) hwhS' hpiS hwhO' hpiO hdomS' hdomO'
                          (fun hc => by cases hc) (fun _ => hDR')
                          hoB hoTyB hsB hsTyB hPsB0 hPoB0 hDsB0 hDoB0
                          (hs'Ev Δ' hcur hΔ') (ho'Ev Δ' hcur hΔ')
                          (hsTy0Ev Δ' hcur hΔ') (hsTy'Ev Δ' hcur hΔ')
                          (hoTy0Ev Δ' hcur hΔ') (hoTy'Ev Δ' hcur hΔ')
                          (hprEv Δ' hcur hΔ')

theorem conv_partial_recursor_step_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : PrOracle}
    (hC : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultBoolFail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepSpec W (fun en other o_ty s s_ty remaining n ls =>
        atCursor (fun x => (convPartialRecStepMember x).evalWith cc (convPartialRecStepMember x).entry) q
          (en, other, o_ty, s, s_ty, remaining, n, ls)) := by
  intro q hleg G Δ en en' other o_ty s s_ty remaining n ls aO aOTy aS aSTy o r
    hinv hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPartialRecStepMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.member.eq_body] at h
  rcases guarded_evalWith_spec hinv h with ⟨_, rfl, hp, hfi⟩ | ⟨d1, d2, en2, _, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, hfi⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hC q hleg hinv1 hoR hoTyR hsR hsTyR hoB hoTyB hsB hsTyB hoA hoUs hoTyUs hsUs hsTyUs
      (atCursor_of (MBody.evalWith_call_ok hcall))
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok _ => exact hcallOut

theorem conv_partial_recursor_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : PrOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hNonrecSrc : ∀ {G Δ en} q vw ind, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).entry q = ok (v, mid) →
        nbe.View.nonrec_structure vw ind = ok v)
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (x1, x2)))
    (hStep : ∀ q, AllReplies (LegalReply cl own) q →
      ConvPartialRecStepSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor_step.index) q (x1, x2, x3, x4, x5, x6, x7, x8))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en other s =>
        atCursor (fun x => (convPartialRecMember x).evalWith cc (convPartialRecMember x).entry) q (en, other, s)) := by
  intro q hleg G Δ en en' other s aO aS r hinv hoR hsR hoB hsB hoA hsA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convPartialRecMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_partial_recursor.member.eq_body] at h
  obtain ⟨_, _, h⟩ := bind_lift_ok h
  obtain ⟨v1, _, h⟩ := bind_lift_ok h
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const n ls cls =>
      cases cls with
      | Recursor =>
        dsimp only at h
        obtain ⟨_, _, h⟩ := bind_lift_ok h
        obtain ⟨bTy, _, h⟩ := bind_lift_ok h
        cases bTy with
        | true =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
        | false =>
          obtain ⟨⟨rDecl1, self1⟩, q1, hrDecl1B, h⟩ := bind_body_ok h
          have hleg1 : AllReplies (LegalReply cl own) q1 := by
            obtain ⟨u, cut⟩ := body_prefix _ _ hrDecl1B; exact allReplies_suffix (cut ▸ hleg)
          have hrDecl1 := hDeclSrc q en n hinv hleg _ _ hrDecl1B
          obtain ⟨hpD1, hokD1⟩ := hinv.of_decl hrDecl1
          cases rDecl1 with
          | Err _ =>
            dsimp only at h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hpD1, FailureIn.of_plain (engine_decl_err hrDecl1)⟩
          | Ok dRec =>
            obtain ⟨hself1, _⟩ := hokD1 dRec rfl
            subst self1
            dsimp only at h
            cases hkRec : dRec.kind with
            | Recursor params indices motives minors rules k induct =>
              rw [hkRec] at h
              obtain ⟨bEmpty, _, h⟩ := bind_lift_ok h
              cases bEmpty with
              | true =>
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
              | false =>
                obtain ⟨⟨rDecl2, self2⟩, q2, hrDecl2B, h⟩ := bind_body_ok h
                have hleg2 : AllReplies (LegalReply cl own) q2 := by
                  obtain ⟨u, cut⟩ := body_prefix _ _ hrDecl2B; exact allReplies_suffix (cut ▸ hleg1)
                have hrDecl2 := hDeclSrc q1 en induct hinv hleg1 _ _ hrDecl2B
                obtain ⟨hpD2, hokD2⟩ := hinv.of_decl hrDecl2
                cases rDecl2 with
                | Err _ =>
                  dsimp only at h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, hpD2, FailureIn.of_plain (engine_decl_err hrDecl2)⟩
                | Ok dInd =>
                  dsimp only at h
                  obtain ⟨hself2, _⟩ := hokD2 dInd rfl
                  subst self2
                  cases hkInd : dInd.kind with
                  | Inductive _ _ _ _ _ _ _ _ _ _ _ _ has_large_elim =>
                    rw [hkInd] at h
                    dsimp only at h
                    cases has_large_elim with
                    | false =>
                      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                    | true =>
                      obtain ⟨_, _, h⟩ := bind_lift_ok h
                      obtain ⟨_, _, h⟩ := bind_lift_ok h
                      obtain ⟨major_idx, _, h⟩ := bind_lift_ok h
                      obtain ⟨_, _, h⟩ := bind_lift_ok h
                      obtain ⟨_, _, h⟩ := bind_lift_ok h
                      obtain ⟨applied, _, h⟩ := bind_lift_ok h
                      by_cases hgt : applied > major_idx
                      · replace h := (evalWith_dite_pos hgt).symm.trans h
                        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                      · replace h := (evalWith_dite_neg hgt).symm.trans h
                        obtain ⟨s1, q3, hs1, h⟩ := MBody.evalWith_bind_ok h
                        have hleg3_and_inr :
                            AllReplies (LegalReply cl own) q3 ∧
                            (∀ p, s1 = .inr p → p = (.Ok false, en)) := by
                          cases k with
                          | true =>
                            replace hs1 := (evalWith_dite_pos rfl).symm.trans hs1
                            obtain ⟨hs1', hqEq⟩ := MBody.evalWith_lift_ok hs1
                            subst hqEq
                            cases Result.ok_injective hs1'
                            exact ⟨hleg2, fun _ hc => by cases hc⟩
                          | false =>
                            replace hs1 := (evalWith_dite_neg (by decide)).symm.trans hs1
                            obtain ⟨vw4, hvw4, hs1⟩ := bind_lift_ok hs1
                            obtain ⟨b2, q3', hb2B, hs1⟩ := bind_body_ok hs1
                            have hleg3' : AllReplies (LegalReply cl own) q3' := by
                              obtain ⟨u, cut⟩ := body_prefix _ _ hb2B; exact allReplies_suffix (cut ▸ hleg2)
                            have _ := hNonrecSrc q2 vw4 induct hinv hvw4 hleg2 _ _ hb2B
                            obtain ⟨hs1', hqEq⟩ := MBody.evalWith_lift_ok hs1
                            subst hqEq
                            cases b2 with
                            | true =>
                              cases Result.ok_injective hs1'
                              exact ⟨hleg3', fun _ hc => by cases hc⟩
                            | false =>
                              cases Result.ok_injective hs1'
                              exact ⟨hleg3', fun _ heq => Sum.inr.inj heq |>.symm⟩
                        obtain ⟨hleg3, hinr⟩ := hleg3_and_inr
                        cases s1 with
                        | inr p =>
                          dsimp only at h
                          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          cases hinr p rfl
                          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                        | inl _ =>
                          dsimp only at h
                          obtain ⟨_, _, h⟩ := bind_lift_ok h
                          obtain ⟨remaining, _, h⟩ := bind_lift_ok h
                          obtain ⟨⟨r2, self3⟩, q4, hvtST, h⟩ := bind_call_ok h
                          have hleg4 : AllReplies (LegalReply cl own) q4 := by
                            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtST; exact allReplies_suffix hleg3
                          obtain ⟨G1, hp1, hvtSOut⟩ := hValType q3 hleg3 hinv hsR hsB hsA (atCursor_of hvtST)
                          cases r2 with
                          | Err _ =>
                            dsimp only at h
                            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G1, hp1, hvtSOut⟩
                          | Ok sTyV =>
                            dsimp only at h
                            obtain ⟨aSTy, hsTyR, hsTySc, hsTyUs, hsTyEv⟩ := hvtSOut
                            have hoR1 : ReadsVal (EngineRd self3) other aO := hoR.mono hp1.ext
                            have hG1o : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hoR
                            obtain ⟨⟨r3, self4⟩, q5, hvtOT, h⟩ := bind_call_ok h
                            have hleg5 : AllReplies (LegalReply cl own) q5 := by
                              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtOT; exact allReplies_suffix hleg4
                            obtain ⟨G2, hp2, hvtOOut⟩ := hValType q4 hleg4 hp1.inv hoR1 (hp1.sameD ▸ hoB)
                              (hG1o.symm ▸ hoA) (atCursor_of hvtOT)
                            have hp12 := hp1.trans hp2
                            cases r3 with
                            | Err _ =>
                              dsimp only at h
                              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G2, hp12, hvtOOut⟩
                            | Ok oTyV =>
                              dsimp only at h
                              obtain ⟨aOTy, hoTyR, hoTySc, hoTyUs, hoTyEv⟩ := hvtOOut
                              let oJoin := (G.handles.val other).join (G.handles.val s)
                              obtain ⟨hoJoinA, huO, huS⟩ := LocalOrigin.join_allows_refines hoA hsA
                              have hoR2 : ReadsVal (EngineRd self4) other aO := hoR.mono hp12.ext
                              have hsR2 : ReadsVal (EngineRd self4) s aS := hsR.mono hp12.ext
                              have hsTyR2 : ReadsVal (EngineRd self4) sTyV aSTy := hsTyR.mono hp2.ext
                              have hG2o : G2.handles.val other = G.handles.val other := hp12.ghost.valOrigin hoR
                              have hG2s : G2.handles.val s = G.handles.val s := hp12.ghost.valOrigin hsR
                              have hG2sTy : G2.handles.val sTyV = G1.handles.val sTyV := hp2.ghost.valOrigin hsTyR
                              obtain ⟨G3, hp3, hstepOut⟩ := hStep q5 hleg5 hp2.inv hoR2 hoTyR hsR2 hsTyR2
                                (hp12.sameD ▸ hoB) (hp2.sameD ▸ hoTySc self3.d.val (hp1.sameD ▸ hoB))
                                (hp12.sameD ▸ hsB) (hp12.sameD ▸ hsTySc en.d.val hsB)
                                hoJoinA (hG2o.symm ▸ huO) (hoTyUs.trans (hG1o.symm ▸ huO))
                                (hG2s.symm ▸ huS) (hG2sTy.symm ▸ hsTyUs.trans huS)
                                (atCursor_of (MBody.evalWith_call_ok h))
                              refine ⟨G3, hp12.trans hp3, ?_⟩
                              cases r with
                              | Err _ => exact hstepOut
                              | Ok bRes =>
                                intro hb Δ' hcur hΔ'
                                exact .inl (.convPartialRec (dirOuter := true)
                                  (Evidence.mono_locals hp3.ghost.locals hoTyEv Δ' hcur (hG1o.symm ▸ huO Δ' hΔ'))
                                  (Evidence.mono_locals (LocalTable.Grows.trans hp2.ghost.locals hp3.ghost.locals) hsTyEv Δ' hcur (huS Δ' hΔ'))
                                  (fun _ => hstepOut hb Δ' hcur hΔ')
                                  (fun hc => by cases hc))
                  | _ =>
                    rw [hkInd] at h
                    dsimp only at h
                    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | _ =>
              rw [hkRec] at h
              dsimp only at h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | _ =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | _ =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

end Layered.Nbe.Physical
