import Layered.Nbe.Physical.SlotShapes
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.ContractsP3
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.PureHelpers
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L016_1

/-!
# Physical-Half Step Theorems for Dependent Unit-Like Types

Proves both the `Proof.Core.body` step theorems and the Twin pure-member replays (`*stepP`)
for all 8 evaluator components of generalized dependent unit-like checking:
1. `unit_like_fields.closure.closure'` (`UnitLikeFieldsInnerClosureSpec`)
2. `unit_like_fields.closure` (`UnitLikeFieldsClosureSpec`)
3. `unit_like_fields` (`UnitLikeFieldsSpec`)
4. `is_unit_like_core.closure` (`IsUnitLikeCoreClosureSpec`)
5. `is_unit_like_core_loop` (`IsUnitLikeCoreLoopSpec`)
6. `is_unit_like_core` (`IsUnitLikeSpec`)
7. `is_unit_like.closure` (`IsUnitLikeClosureSpec`)
8. `is_unit_like` (`IsUnitLikeSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

open Kernel.nbe
open Layered.Nbe

/-! ### Local Helpers -/

private theorem usize_cast_u32_val_ul (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem neu_spine_info_ul {W G Δ} {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head}
    {sp : U32} {ch : CHead} {args : List CVal}
    (hinv : Inv W G Δ en) (hslot : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (hr : ReadsVal (EngineRd en) v (.neutral ch args)) :
    ∃ vs, SpineHandles (EngineRd en) sp vs ∧
      List.Forall₂ (ReadsVal (EngineRd en)) vs args ∧
      (∀ u ∈ vs, UsableBy (G.handles.val v) (G.handles.val u)) ∧
      (∀ k, (CVal.neutral ch args).Below k → ∀ a ∈ args, a.Below k) := by
  cases hr with
  | neutral hsv _ hspR =>
    rw [hslot] at hsv; cases hsv
    obtain ⟨vs, hvsH, hfor⟩ := SpineHandles.of_reads hspR
    obtain ⟨_, huVs, _⟩ := hinv.neuOrigin v hd sp vs hslot hvsH
    refine ⟨vs, hvsH, hfor, huVs, fun k hB a ha => ?_⟩
    cases hB with | neutral _ hargs => exact hargs a ha

private theorem pi_shape_ul {R v a d env body} (reading : ReadsVal R v a)
    (slot : R.slotVal v = some (.Pi d env body)) : IsPi a := by
  cases reading with
  | pi sv _ => exact trivial
  | _ => rename_i sv; rw [slot] at sv; cases sv

private theorem lam_type_shape_ul {R v a d env body} (reading : ReadsVal R v a)
    (slot : R.slotVal v = some (.LamType d env body)) : IsPi a := by
  cases reading with
  | lamType sv _ _ => exact trivial
  | _ => rename_i sv; rw [slot] at sv; cases sv

private theorem forall₂_mem_left {α β : Type _} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y, R x y := by
  induction h with
  | nil => cases hx
  | cons hab hrest ih =>
    cases hx with
    | head => exact ⟨_, hab⟩
    | tail _ hx' => exact ih hx'

private theorem smallvec_into_iter_next_spec {α : Type} {A : Type}
    {arr : smallvec.Array A α}
    {it it' : smallvec.IntoIter A α} {opt : Option α}
    (h : smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next arr it = ok (opt, it')) :
    (opt = none ∧ it.remaining = []) ∨
    (∃ a rest, opt = some a ∧ it.remaining = a :: rest ∧ it'.remaining = rest) := by
  unfold smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at h
  cases hrem : it.remaining with
  | nil =>
    rw [hrem] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, rfl⟩
  | cons a rest =>
    rw [hrem] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨a, rest, rfl, rfl, rfl⟩

private theorem singleton_list_of_len_one {α : Type} {l : List α} {x : α}
    (hlen : l.length = 1) (hget : l[0]? = some x) : l = [x] := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      rw [hget]
    | cons _ _ => simp at hlen

private theorem unit_like_structure_of_nonrec {W : World} {induct ctor : U32}
    {di : DeclInfo} {np ni : Usize} {ctors : alloc.vec.Vec U32}
    {rec : Bool} {nst : Usize} {all : alloc.vec.Vec U32} {res idx : U32}
    {imp k proj eta large : Bool}
    (hNonrec : NonrecStructure W induct)
    (hdiW : W.decl induct = some di)
    (hdiKind : di.kind = .Inductive np ni ctors rec nst all res idx imp k proj eta large)
    (hctors : ctors.val = [ctor]) :
    UnitLikeStructure W induct np.val ctor := by
  obtain ⟨d', np', ni', ctors', rec', nst', all', res', idx', imp', k', proj', large',
    hd'W, hd'Kind⟩ := hNonrec
  have hdeq : di = d' := Option.some.inj (hdiW.symm.trans hd'W)
  subst hdeq
  rw [hdiKind] at hd'Kind
  injection hd'Kind with _ _ _ _ _ _ _ _ _ _ _ heta _
  subst heta
  exact ⟨⟨di, np, ni, ctors, rec, nst, all, res, idx, imp, k, proj, large, hdiW, hdiKind⟩,
    di, np, ni, ctors, rec, nst, all, res, idx, imp, k, proj, large, hdiW, hdiKind, rfl, hctors⟩

/-! ### 1. `Proof.Core` Step Theorems -/

theorem unit_like_fields_inner_closure_step {W : World} {fs : Proof.Core.Functions}
    (hInst : InstantiateSpec W (Proof.Core.instantiate fs))
    (hFields : UnitLikeFieldsSpec W (Proof.Core.unit_like_fields fs)) :
    UnitLikeFieldsInnerClosureSpec W
      (Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.eq_body]
  intro G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h
  core_opaque dsimp only
    [Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstOut⟩ := hInst hinv hcR hpi hxR hPBel hxBel hallowC hallowX hinst
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hfOut⟩ := hFields hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok b =>
      intro hb
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hfOut hb Δ' hcur (huB Δ' hΔ')⟩

private theorem unit_like_fields_under_branch {W G G1 G2 Δ} {en en1 en2 en' : nbe.Engine}
    {fs : Proof.Core.Functions}
    (hCC : UnitLikeFieldsInnerClosureSpec W
      (Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs))
    {ty val val1 : nbe.V} {a P D : CVal} {r : core.result.Result Bool nbe.Fail}
    (hp1 : EnginePost W G Δ en en1 G1)
    (hp2 : EnginePost W G1 Δ en1 en2 G2)
    (hvalR : ReadsVal (EngineRd en1) val P) (hpi : IsPi P) (hPBel1 : P.Below en1.d.val)
    (hDR : ReadsVal (EngineRd en2) val1 D) (hDBel2 : D.Below en2.d.val)
    (hallow : (G.handles.val ty).Allows Δ)
    (huVal : UsableBy (G.handles.val ty) (G1.handles.val val))
    (huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1))
    (hcond : ∀ (G' : Ghost) (_hg : LocalTable.Grows G2.locals G'.locals) (Δ' : Ctx),
      FrameCurrent Δ' G'.locals → (G.handles.val ty).Allows Δ' →
      ∀ B, Derives W Δ' (.inst P (.rigidVar en2.d.val D) B) →
        Derives W Δ' (.unitFields B) → Derives W Δ' (.unitFields a))
    (h : nbe.Engine.under
      ({ call_once := Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs } :
        core.ops.function.FnOnce nbe.Engine.unit_like_fields.closure.closure' (nbe.Engine × nbe.V)
          ((core.result.Result Bool nbe.Fail) × nbe.Engine)) en2 val1 val = ok (r, en')) :
    UnitFieldsResult W G Δ en en' ty a r := by
  have hp12 := hp1.trans hp2
  have hPBel2 : P.Below en2.d.val := hp2.sameD ▸ hPBel1
  have hdomV : ValAt G2 Δ (EngineRd en2) en2.d val1 := ⟨D, hDR, hDBel2, huVal1 Δ hallow⟩
  obtain ⟨G3, en2', x, d1, r0, en2'', hpU, hxR, hGx, hd1Val, hinv2d, hcall, hfinish⟩ :=
    under_spec hp2.inv hDR h
  have hp23 := hp2.trans hpU
  have hvalR3 : ReadsVal (EngineRd { en2' with d := d1 }) val P :=
    (hvalR.mono hp2.ext).mono hpU.ext
  have hvalOrig3 : G3.handles.val val = G1.handles.val val :=
    hp23.ghost.valOrigin hvalR
  have hallowVal3 : (G3.handles.val val).Allows Δ := hvalOrig3.symm ▸ huVal Δ hallow
  have hallowX3 : (G3.handles.val x).Allows Δ := hGx.symm ▸ huVal1 Δ hallow
  obtain ⟨G4, hp4, hccOut⟩ := hCC hinv2d hvalR3 hpi hxR
    (by change P.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel2)
    (by change (CVal.rigidVar en2.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel2)
    hallowVal3 hallowX3 hcall
  obtain ⟨hp24, _, hr0Match⟩ := hfinish G4 hp4
  have hp04 := hp12.trans hp24
  cases r0 with
  | Err e0 =>
    obtain ⟨e', rfl, hbf⟩ := hr0Match
    have hdom4 : ValAt G4 Δ (EngineRd en2'') en2.d val1 := by
      have h3 := ValAt.post hpU hdomV
      rw [hpU.sameD] at h3
      exact ValAt.mono hp4.ext hp4.ghost h3
    exact ⟨G4, hp04, binder_failure_failureIn (en := { en2'' with d := en2.d }) (u0 := ())
      (FailureIn.of_rd_failure (en := en2'') (u := ()) (u' := ()) rfl rfl hccOut) hdom4 hbf⟩
  | Ok b =>
    subst hr0Match
    refine ⟨G4, hp04, fun hb => ?_⟩
    obtain ⟨B, hevInst, hevFields⟩ := hccOut hb
    have hjoinRef : ((G3.handles.val val).join (G3.handles.val x)).Refines (G.handles.val ty) := by
      intro Δ' hΔ'
      rw [hvalOrig3, hGx]
      exact (LocalOrigin.join_allows_refines (huVal Δ' hΔ') (huVal1 Δ' hΔ')).1
    intro Δ' hcur hΔ'
    exact hcond G4 hp24.ghost.locals Δ' hcur hΔ' B
      (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
      (hevFields Δ' hcur (hjoinRef Δ' hΔ'))

private theorem unit_like_fields_nonprop_branch {W G G1 G2 G3 Δ} {en en1 en2 en3 en' : nbe.Engine}
    {fs : Proof.Core.Functions}
    (hIsUnit : IsUnitLikeSpec W (Proof.Core.is_unit_like fs))
    (hCC : UnitLikeFieldsInnerClosureSpec W
      (Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs))
    {ty val val1 : nbe.V} {a b D : CVal} {r : core.result.Result Bool nbe.Fail}
    (hp1 : EnginePost W G Δ en en1 G1)
    (hp2 : EnginePost W G1 Δ en1 en2 G2)
    (hp3 : EnginePost W G2 Δ en2 en3 G3)
    (hvalR : ReadsVal (EngineRd en1) val b) (hpi : IsPi b) (hBBel1 : b.Below en1.d.val)
    (hDR : ReadsVal (EngineRd en2) val1 D) (hDBel2 : D.Below en2.d.val)
    (hallow : (G.handles.val ty).Allows Δ)
    (huVal : UsableBy (G.handles.val ty) (G1.handles.val val))
    (huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1))
    (hwhEv : Evidence W G1.locals (G.handles.val ty) (.whnf a b))
    (hevDom : Evidence W G2.locals (G1.handles.val val) (.dom b D))
    (h : (do
      let (r3, en4) ← Proof.Core.is_unit_like fs en3 val1
      match r3 with
      | .Ok isU =>
        if isU = true then
          nbe.Engine.under
            ({ call_once := Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs } :
              core.ops.function.FnOnce nbe.Engine.unit_like_fields.closure.closure' (nbe.Engine × nbe.V)
                ((core.result.Result Bool nbe.Fail) × nbe.Engine)) en4 val1 val
        else ok (.Ok false, en4)
      | .Err _ => ok (r3, en4)) = ok (r, en')) :
    UnitFieldsResult W G Δ en en' ty a r := by
  have hDR3 : ReadsVal (EngineRd en3) val1 D := hDR.mono hp3.ext
  have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
  have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
  obtain ⟨⟨r3, en4⟩, hul, h⟩ := bind_eq_ok h
  obtain ⟨G4, hp4, hulOut⟩ := hIsUnit hp3.inv hDR3 hDBel3 (hval1Orig3.symm ▸ huVal1 Δ hallow) hul
  have hp13 := (hp1.trans hp2).trans hp3
  have hp14 := hp13.trans hp4
  cases r3 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G4, hp14, (by receipt)⟩
  | Ok isU =>
    cases isU with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G4, hp14, fun hc => by cases hc⟩
    | true =>
      have hPBel4 : b.Below en4.d.val := hp4.sameD ▸ hp3.sameD ▸ hp2.sameD ▸ hBBel1
      have hDBel4 : D.Below en4.d.val := hp4.sameD ▸ hDBel3
      have hval1Orig4 : G4.handles.val val1 = G2.handles.val val1 :=
        (hp4.ghost.valOrigin hDR3).trans hval1Orig3
      have hp34 := hp3.trans hp4
      have hp24 := hp2.trans hp34
      have hDR4 : ReadsVal (EngineRd en4) val1 D := hDR3.mono hp4.ext
      exact unit_like_fields_under_branch hCC hp1 hp24 hvalR hpi hBBel1
        hDR4 hDBel4 hallow huVal (hval1Orig4.symm ▸ huVal1)
        (fun G' hg Δ' hcur hΔ' B hinstD hfieldsD =>
          .unitFieldsUnit
            (Evidence.mono_locals (LocalTable.Grows.trans hp24.ghost.locals hg) hwhEv Δ' hcur hΔ')
            hpi
            (Evidence.mono_locals (LocalTable.Grows.trans hp34.ghost.locals hg) hevDom Δ' hcur (huVal Δ' hΔ'))
            (Evidence.mono_locals hg (hulOut rfl) Δ' hcur (hval1Orig3.symm ▸ huVal1 Δ' hΔ'))
            hPBel4 hDBel4 hinstD hfieldsD) h

theorem unit_like_fields_closure_step {W : World} {fs : Proof.Core.Functions}
    (hWhnf : WhnfSpec W (Proof.Core.whnf fs))
    (hLamDom : LamDomainSpec W (Proof.Core.lam_domain fs))
    (hIsProp : IsPropTypeSpec W (Proof.Core.is_prop_type fs))
    (hIsUnit : IsUnitLikeSpec W (Proof.Core.is_unit_like fs))
    (hCC : UnitLikeFieldsInnerClosureSpec W
      (Proof.Core.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs)) :
    UnitLikeFieldsClosureSpec W
      (Proof.Core.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only
    [Proof.Core.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    have hBBel1 : b.Below en1.d.val := hp1.sameD ▸ hscB en.d.val hbel
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
    cases bPi with
    | false =>
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      have hslot := view_val_slot hvw1 hv2
      cases v2 with
      | Neutral hd sp =>
        cases hd with
        | Const cn ls cls =>
          cases cls with
          | Inductive =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hfits : W.ClassFits cn .Inductive := hp1.inv.valsClass val _ sp cn ls .Inductive hslot rfl
            have hclsIs : W.ClassIs cn .Inductive :=
              ⟨(hfits.resolve_right (by intro hc; cases hc)).symm, by intro hc; cases hc⟩
            obtain ⟨us, spArgs, rfl⟩ : ∃ us spArgs, b = .neutral (.const cn us .Inductive) spArgs := by
              cases hvalR with
              | neutral hsv hhd _ => rw [hslot] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | byteArray hsv _ | unused hsv =>
                rw [hslot] at hsv; cases hsv
            exact ⟨G1, hp1, fun _ Δ' hcur hΔ' => .unitFieldsEnd (hwhEv Δ' hcur hΔ') hclsIs⟩
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, fun hc => by cases hc⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, fun hc => by cases hc⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, fun hc => by cases hc⟩
    | true =>
      have hpi : IsPi b := (view_is_pi_spec hvw hvalR hbPi).mp rfl
      obtain ⟨⟨r1, en2⟩, hdom, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hdomOut⟩ := hLamDom hp1.inv hvalR (.inr hpi) hBBel1 (huVal Δ hallow) hdom
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
        have hDBel2 : D.Below en2.d.val := hp2.sameD ▸ hscD en1.d.val hBBel1
        have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huD.trans huVal
        obtain ⟨⟨r2, en3⟩, hip, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hipOut⟩ := hIsProp hp2.inv hDR hDBel2 (huVal1 Δ hallow) hip
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by receipt)⟩
        | Ok isP =>
          cases isP with
          | true =>
            have hPBel3 : b.Below en3.d.val := hp3.sameD ▸ hp2.sameD ▸ hBBel1
            have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
            have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
            exact unit_like_fields_under_branch hCC hp1 (hp2.trans hp3) hvalR hpi hBBel1
              (hDR.mono hp3.ext) hDBel3 hallow huVal (hval1Orig3.symm ▸ huVal1)
              (fun G' hg Δ' hcur hΔ' B hinstD hfieldsD =>
                .unitFieldsProp
                  (Evidence.mono_locals (LocalTable.Grows.trans (hp2.trans hp3).ghost.locals hg) hwhEv Δ' hcur hΔ')
                  hpi
                  (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hg) hevDom Δ' hcur (huVal Δ' hΔ'))
                  (Evidence.mono_locals hg hipOut Δ' hcur (huVal1 Δ' hΔ'))
                  hPBel3 hDBel3 hinstD hfieldsD) h
          | false =>
            exact unit_like_fields_nonprop_branch hIsUnit hCC hp1 hp2 hp3 hvalR hpi hBBel1
              hDR hDBel2 hallow huVal huVal1 hwhEv hevDom h

theorem unit_like_fields_step {W : World} {fs : Proof.Core.Functions}
    (hC : UnitLikeFieldsClosureSpec W
      (Proof.Core.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once fs)) :
    UnitLikeFieldsSpec W (Proof.Core.unit_like_fields (Proof.Core.body fs)) := by
  rw [Proof.Core.unit_like_fields.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.unit_like_fields.body] at h
  rcases guarded_spec hinv h with ⟨rfl, hp, hfi⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, hfi⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hC hinv1 hread hbel hallow hcall
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok _ => exact hcallOut

theorem is_unit_like_core_closure_step {W : World} {fs : Proof.Core.Functions}
    (hInst : InstantiateSpec W (Proof.Core.instantiate fs))
    (hIsUnit : IsUnitLikeSpec W (Proof.Core.is_unit_like fs)) :
    IsUnitLikeCoreClosureSpec W
      (Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.eq_body]
  intro G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h
  core_opaque dsimp only
    [Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstOut⟩ := hInst hinv hcR hpi hxR hPBel hxBel hallowC hallowX hinst
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hulOut⟩ := hIsUnit hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok b =>
      intro hb
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hulOut hb Δ' hcur (huB Δ' hΔ')⟩

theorem is_unit_like_core_loop_step {W : World} {fs : Proof.Core.Functions}
    (hWhnf : WhnfSpec W (Proof.Core.whnf fs))
    (hInst : InstantiateSpec W (Proof.Core.instantiate fs))
    (hFields : UnitLikeFieldsSpec W (Proof.Core.unit_like_fields fs))
    (hLoop : IsUnitLikeCoreLoopSpec W (Proof.Core.is_unit_like_core_loop fs)) :
    IsUnitLikeCoreLoopSpec W (Proof.Core.is_unit_like_core_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.is_unit_like_core_loop.eq_body]
  intro G Δ iter en ty induct ls c sp induct1 ls1 sp1 params ctors i v i1 params1 i2 b i3 v1 i4 i5
    b1 b2 b3 b4 b5 b6 b7 opt ctor cty e c1 s s1 s2 e1 c2 s3 s4 s5 e2 c3 ctyV args o out
    hinv hctyR hctyB hfor hargsB hoA hctyUs hremUs h
  core_opaque dsimp only [Proof.Core.is_unit_like_core_loop.body] at h
  obtain ⟨⟨o1, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases smallvec_into_iter_next_spec hnext with ⟨rfl, hnil⟩ | ⟨a, restVs, rfl, hcons, hrem1⟩
  · rw [hnil] at hfor
    cases hfor
    obtain ⟨⟨r, self1⟩, hf, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, hp1, hfOut⟩ := hFields hinv hctyR hctyB (hctyUs Δ hoA) hf
    refine ⟨fun r' en' heq => ?_, fun _ _ heq => by cases heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => exact hfOut
    | Ok bRes =>
      intro hb
      exact ⟨ctyV, fun _ _ _ => .instManyNil,
        fun Δ' hcur hΔ' => hfOut hb Δ' hcur (hctyUs Δ' hΔ')⟩
  · rw [hcons] at hfor
    cases hfor with
    | cons haR hrestFor =>
      rename_i aV restArgs
      obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hwhOut⟩ := hWhnf hinv hctyR hctyB (hctyUs Δ hoA) hwh
      obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
      cases r0 with
      | Err e3 =>
        cases Result.ok_injective hs6
        cases Result.ok_injective h
        refine ⟨fun _ _ heq => (by cases heq), fun r' en' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
        exact ⟨G1, hp1, hwhOut⟩
      | Ok val =>
        obtain ⟨P, hPR, hPSc, hPUs, hwhEv⟩ := hwhOut
        obtain ⟨vw1, hvw1, hs6⟩ := bind_eq_ok hs6
        obtain ⟨bPi, hbPi, hs6⟩ := bind_eq_ok hs6
        cases bPi with
        | false =>
          cases Result.ok_injective hs6
          cases Result.ok_injective h
          refine ⟨fun _ _ heq => (by cases heq), fun r' en' heq => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
          exact ⟨G1, hp1, rfl⟩
        | true =>
          have hpi : IsPi P := (view_is_pi_spec hvw1 hPR hbPi).mp rfl
          have haUs : UsableBy o (G.handles.val a) := hremUs a (by rw [hcons]; exact .head _)
          have hG1a : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
          have haR1 : ReadsVal (EngineRd self1) a aV := haR.mono hp1.ext
          have hPBel1 : P.Below self1.d.val := hp1.sameD ▸ hPSc en.d.val hctyB
          have haBel1 : aV.Below self1.d.val := hp1.sameD ▸ hargsB aV (.head _)
          obtain ⟨⟨r1, self2⟩, hinst, hs6⟩ := bind_eq_ok hs6
          obtain ⟨G2, hp2, hinstOut⟩ := hInst hp1.inv hPR hpi haR1 hPBel1 haBel1
            ((hPUs.trans hctyUs) Δ hoA) (hG1a.symm ▸ haUs Δ hoA) hinst
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e3 =>
            cases Result.ok_injective hs6
            cases Result.ok_injective h
            refine ⟨fun _ _ heq => (by cases heq), fun r' en' heq => ?_⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
            exact ⟨G2, hp12, hinstOut⟩
          | Ok val1 =>
            cases Result.ok_injective hs6
            obtain ⟨T1, hT1R, hT1Sc, hT1Us, hinstEv⟩ := hinstOut
            have hT1UsO : UsableBy o (G2.handles.val val1) := fun Δ' hΔ' =>
              hT1Us Δ' (LocalOrigin.join_allows_refines
                ((hPUs.trans hctyUs) Δ' hΔ') (hG1a.symm ▸ haUs Δ' hΔ')).1
            have hrestFor2 : List.Forall₂ (ReadsVal (EngineRd self2)) iter1.remaining restArgs := by
              rw [hrem1]
              exact hrestFor.imp (fun _ _ hr => hr.mono hp12.ext)
            have hrestUs2 : ∀ u ∈ iter1.remaining, UsableBy o (G2.handles.val u) := by
              intro u hu
              rw [hrem1] at hu
              obtain ⟨x, hxR⟩ := forall₂_mem_left hrestFor hu
              rw [hp12.ghost.valOrigin hxR]
              exact hremUs u (by rw [hcons]; exact .tail _ hu)
            obtain ⟨hinl, hinr⟩ := hLoop hp2.inv hT1R
              (hp2.sameD ▸ hT1Sc self1.d.val ⟨hPBel1, haBel1⟩)
              hrestFor2
              (fun x hx => hp12.sameD ▸ hargsB x (.tail _ hx))
              hoA hT1UsO hrestUs2 h
            refine ⟨fun r' en' heq => ?_, fun r' en' heq => ?_⟩
            · obtain ⟨G3, hp3, hrecOut⟩ := hinl r' en' heq
              refine ⟨G3, hp12.trans hp3, ?_⟩
              cases r' with
              | Err _ => exact hrecOut
              | Ok bRes =>
                intro hb
                obtain ⟨T0, himEv, hufEv⟩ := hrecOut hb
                refine ⟨T0, fun Δ' hcur hΔ' => ?_, hufEv⟩
                exact .instManyCons
                  (Evidence.mono_locals (LocalTable.Grows.trans hp2.ghost.locals hp3.ghost.locals) hwhEv Δ' hcur (hctyUs Δ' hΔ'))
                  hpi
                  (Evidence.mono_locals hp3.ghost.locals hinstEv Δ' hcur
                    (LocalOrigin.join_allows_refines ((hPUs.trans hctyUs) Δ' hΔ') (hG1a.symm ▸ haUs Δ' hΔ')).1)
                  (himEv Δ' hcur hΔ')
            · obtain ⟨G3, hp3, hrecOut⟩ := hinr r' en' heq
              exact ⟨G3, hp12.trans hp3, hrecOut⟩

private theorem is_unit_like_pi_branch {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions}
    (hLamDom : LamDomainSpec W (Proof.Core.lam_domain fs))
    (hCoreC : IsUnitLikeCoreClosureSpec W
      (Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs))
    {ty : nbe.V} {P : CVal} {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (htyR : ReadsVal (EngineRd en) ty P) (hpi : IsPi P)
    (hPBel : P.Below en.d.val) (hallow : (G.handles.val ty).Allows Δ)
    (h : (do
      let (r0, self1) ← Proof.Core.lam_domain fs en ty
      match r0 with
      | core.result.Result.Ok val =>
        nbe.Engine.under
          ({ call_once := Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs } :
            core.ops.function.FnOnce nbe.Engine.is_unit_like_core.closure (nbe.Engine × nbe.V)
              ((core.result.Result Bool nbe.Fail) × nbe.Engine)) self1 val ty
      | core.result.Result.Err e => ok (core.result.Result.Err e, self1)) = ok (r, en')) :
    UnitLikeResult W G Δ en en' ty P r := by
  obtain ⟨⟨r0, self1⟩, hdom, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hdomOut⟩ := hLamDom hinv htyR (.inr hpi) hPBel hallow hdom
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
    have hPBel1 : P.Below self1.d.val := hp1.sameD ▸ hPBel
    have hDBel1 : D.Below self1.d.val := hp1.sameD ▸ hscD en.d.val hPBel
    have hdomV : ValAt G1 Δ (EngineRd self1) self1.d val := ⟨D, hDR, hDBel1, huD Δ hallow⟩
    obtain ⟨G2, self1', x, d1, r1, self1'', hpU, hxR, hGx, hd1Val, hinv1d, hcall, hfinish⟩ :=
      under_spec hp1.inv hDR h
    have htyR2 : ReadsVal (EngineRd { self1' with d := d1 }) ty P := htyR.mono (hp1.ext.trans hpU.ext)
    have htyOrig2 : G2.handles.val ty = G.handles.val ty :=
      (hp1.ghost.trans hpU.ghost hp1.ext).valOrigin htyR
    have hallowTy2 : (G2.handles.val ty).Allows Δ := htyOrig2.symm ▸ hallow
    have hallowX2 : (G2.handles.val x).Allows Δ := hGx.symm ▸ huD Δ hallow
    obtain ⟨G3, hp3, hccOut⟩ := hCoreC hinv1d htyR2 hpi hxR
      (by change P.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel1)
      (by change (CVal.rigidVar self1.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel1)
      hallowTy2 hallowX2 hcall
    obtain ⟨hp13, _, hr1Match⟩ := hfinish G3 hp3
    have hp03 := hp1.trans hp13
    cases r1 with
    | Err e1 =>
      obtain ⟨e', rfl, hbf⟩ := hr1Match
      have hdom3 : ValAt G3 Δ (EngineRd self1'') self1.d val := by
        have h2 := ValAt.post hpU hdomV
        rw [hpU.sameD] at h2
        exact ValAt.mono hp3.ext hp3.ghost h2
      exact ⟨G3, hp03, binder_failure_failureIn (en := { self1'' with d := self1.d }) (u0 := ())
        (FailureIn.of_rd_failure (en := self1'') (u := ()) (u' := ()) rfl rfl hccOut) hdom3 hbf⟩
    | Ok b =>
      subst hr1Match
      refine ⟨G3, hp03, fun hb => ?_⟩
      obtain ⟨B, hevInst, hevUL⟩ := hccOut hb
      have hjoinRef : ((G2.handles.val ty).join (G2.handles.val x)).Refines (G.handles.val ty) := by
        intro Δ' hΔ'
        rw [htyOrig2, hGx]
        exact (LocalOrigin.join_allows_refines hΔ' (huD Δ' hΔ')).1
      intro Δ' hcur hΔ'
      exact .unitLikePi .whnfRefl hpi
        (Evidence.mono_locals hp13.ghost.locals hevDom Δ' hcur hΔ')
        hPBel1 hDBel1
        (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
        (hevUL Δ' hcur (hjoinRef Δ' hΔ'))

theorem is_unit_like_core_step {W : World} {fs : Proof.Core.Functions}
    (hLamDom : LamDomainSpec W (Proof.Core.lam_domain fs))
    (hConstType : ConstTypeSpec W (Proof.Core.const_type fs))
    (hLoop : IsUnitLikeCoreLoopSpec W (Proof.Core.is_unit_like_core_loop fs))
    (hCoreC : IsUnitLikeCoreClosureSpec W
      (Proof.Core.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs)) :
    IsUnitLikeSpec W (Proof.Core.is_unit_like_core (Proof.Core.body fs)) := by
  rw [Proof.Core.is_unit_like_core.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.is_unit_like_core.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hslot := view_val_slot hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const induct ls cls =>
      obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
      obtain ⟨bNr, hbNr, h⟩ := bind_eq_ok h
      cases bNr with
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | true =>
        have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw2 induct hvw2 hbNr
        obtain ⟨⟨rDecl, self1⟩, hrDecl, h⟩ := bind_eq_ok h
        obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
        cases rDecl with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
        | Ok declI =>
          obtain ⟨hself1, hgetDecl⟩ := hokD declI rfl
          subst self1
          obtain ⟨di, hdiW, _, _, hdiKind, _, _⟩ := hinv.world.decl vw induct declI hvw
            (by unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hgetDecl)
          change (match declI.kind with
            | .Inductive _ _ _ _ _ _ _ _ _ _ _ _ _ => _ | _ => _) = ok (r, en') at h
          cases hkI : declI.kind with
          | Inductive params ni ctors rec nst all res idx imp k proj eta large =>
            rw [hkI] at hdiKind h
            dsimp only at h
            split at h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            · rename_i hctorsNe
              have hctorsLen : ctors.val.length = 1 := by
                have heq : alloc.vec.Vec.len ctors = 1#usize := by
                  by_contra hne; exact hctorsNe (bne_iff_ne.mpr hne)
                simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
              obtain ⟨vw4, hvw4, h⟩ := bind_eq_ok h
              obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
              obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
              split at h
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
              · rename_i hparamsNe
                have hparamsEq : i6 = params := by
                  by_contra hne; exact hparamsNe (bne_iff_ne.mpr hne)
                obtain ⟨us, spArgs, hlsR, rfl⟩ :
                    ∃ us spArgs, (EngineRd en).LvlsReads ls us ∧ a = .neutral (.const induct us cls) spArgs := by
                  cases hread with
                  | neutral hsv hhd _ =>
                    rw [hslot] at hsv; cases hsv
                    cases hhd with
                    | const hlsR => exact ⟨_, _, hlsR, rfl⟩
                  | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | byteArray hsv _ | unused hsv =>
                    rw [hslot] at hsv; cases hsv
                obtain ⟨spVs, hspH, hforSp, huSp, hargsBel⟩ := neu_spine_info_ul hinv hslot hread
                have hi5Val : i5.val = spVs.length := view_spine_len_spec hvw4 hspH hi5
                have hi6Val : i6.val = i5.val := by
                  simp only [lift] at hi6; cases Result.ok_injective hi6; exact usize_cast_u32_val_ul i5
                have hspLen : spArgs.length = params.val := by
                  rw [← hforSp.length_eq, ← hi5Val, ← hi6Val, hparamsEq]
                obtain ⟨ctor, hctorIdx, h⟩ := bind_eq_ok h
                have hctorGet : ctors.val[0]? = some ctor := vec_index_usize_eq hctorIdx
                have hctorsVal : ctors.val = [ctor] := singleton_list_of_len_one hctorsLen hctorGet
                have hULS : UnitLikeStructure W induct params.val ctor :=
                  unit_like_structure_of_nonrec hNonrec hdiW hdiKind hctorsVal
                obtain ⟨⟨r1, self2⟩, hct, h⟩ := bind_eq_ok h
                obtain ⟨G2, hp2, hctOut⟩ := hConstType hinv hlsR hct
                cases r1 with
                | Err _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp2, hctOut⟩
                | Ok ctyV =>
                  obtain ⟨ctyVal, hctyR, hctyClosed, hctyOrig, hctyEv⟩ := hctOut
                  obtain ⟨vw5, hvw5, h⟩ := bind_eq_ok h
                  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
                  obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
                  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
                  have hslVal : sl.val = spVs := view_args_spec hvw5 (hspH.mono hp2.ext) hsl
                  have hiterRem : iter.remaining = spVs := by
                    unfold smallvec.SmallVec.from_slice at hsv
                    cases Result.ok_injective hsv
                    unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter at hiter
                    cases Result.ok_injective hiter
                    exact hslVal
                  have hforSp2 : List.Forall₂ (ReadsVal (EngineRd self2)) iter.remaining spArgs := by
                    rw [hiterRem]
                    exact hforSp.imp (fun _ _ hr => hr.mono hp2.ext)
                  have huSp2 : ∀ u ∈ iter.remaining, UsableBy (G.handles.val ty) (G2.handles.val u) := by
                    intro u hu
                    rw [hiterRem] at hu
                    obtain ⟨x, hxR⟩ := forall₂_mem_left hforSp hu
                    rw [hp2.ghost.valOrigin hxR]
                    exact huSp u hu
                  have hctyUs : UsableBy (G.handles.val ty) (G2.handles.val ctyV) := by
                    rw [hctyOrig]; intro _ _; trivial
                  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                  obtain ⟨hinl, hinr⟩ := hLoop hp2.inv hctyR (hctyClosed self2.d.val) hforSp2
                    (fun x hx => hp2.sameD ▸ hargsBel en.d.val hbel x hx)
                    hallow hctyUs huSp2 hs1
                  cases s1 with
                  | inr p =>
                    rcases p with ⟨r', en''⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hOut⟩ := hinr r' en'' rfl
                    refine ⟨G3, hp2.trans hp3, ?_⟩
                    cases r' with
                    | Err _ => exact hOut
                    | Ok bRes => intro hb; exact absurd (hOut.symm.trans hb) (by decide)
                  | inl p =>
                    rcases p with ⟨r', en''⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hOut⟩ := hinl r' en'' rfl
                    refine ⟨G3, hp2.trans hp3, ?_⟩
                    cases r' with
                    | Err _ => exact hOut
                    | Ok bRes =>
                      intro hb
                      obtain ⟨T0, himEv, hufEv⟩ := hOut hb
                      intro Δ' hcur hΔ'
                      exact .unitLikeStruct .whnfRefl hULS hspLen
                        (Evidence.mono_locals hp3.ghost.locals hctyEv Δ' hcur trivial)
                        (himEv Δ' hcur hΔ') (hufEv Δ' hcur hΔ')
          | _ =>
            rw [hkI] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | Pi _ _ _ =>
    exact is_unit_like_pi_branch hLamDom hCoreC hinv hread (pi_shape_ul hread hslot) hbel hallow h
  | LamType _ _ _ =>
    exact is_unit_like_pi_branch hLamDom hCoreC hinv hread (lam_type_shape_ul hread hslot) hbel hallow h
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

theorem is_unit_like_closure_step {W : World} {fs : Proof.Core.Functions}
    (hCore : IsUnitLikeSpec W (Proof.Core.is_unit_like_core fs)) :
    IsUnitLikeClosureSpec W
      (Proof.Core.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only
    [Proof.Core.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.body] at h
  exact hCore hinv hread hbel hallow h

theorem is_unit_like_step {W : World} {fs : Proof.Core.Functions}
    (hWhnf : WhnfSpec W (Proof.Core.whnf fs))
    (hC : IsUnitLikeClosureSpec W
      (Proof.Core.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once fs)) :
    IsUnitLikeSpec W (Proof.Core.is_unit_like (Proof.Core.body fs)) := by
  rw [Proof.Core.is_unit_like.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.is_unit_like.body] at h
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some r1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨b0, hb0, hevUL⟩ := hp1.inv.lookupUnitLike ho
      have hbEq : b0 = b := Reads.functional hb0 hvalR
      subst hbEq
      exact ⟨G1, hp1, fun hr1 Δ' hcur hΔ' =>
        Derives.unitLike_of_whnf (hwhEv Δ' hcur hΔ') (hevUL hr1 Δ' hcur (huVal Δ' hΔ'))⟩
    | none =>
      obtain ⟨⟨r1, self2⟩, hguard, h⟩ := bind_eq_ok h
      have hres : UnitLikeResult W G1 Δ self1 self2 val b r1 := by
        rcases guarded_spec hp1.inv hguard with ⟨rfl, hp, hfi⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
        · exact ⟨G1, hp, hfi⟩
        · have hpA : EnginePost W G1 Δ self1 { self1 with depth := d1 } G1 :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hpB, hcallOut⟩ := hC hinv1 hvalR
            (hp1.sameD ▸ hscB en.d.val hbel) (huVal Δ hallow) hcall
          have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
          refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
          cases r1 with
          | Err _ => receipt
          | Ok _ => exact hcallOut
      obtain ⟨G2, hp2, hok2⟩ := hres
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨_, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hvalOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvalR
        have hp3 := hp2.inv.insertUnitLike hins ⟨b, hvalR.mono hp2.ext, fun h1 => hvalOrig2.symm ▸ hok2 h1⟩
        exact ⟨G2, hp12.trans hp3, fun h1 Δ' hcur hΔ' =>
          Derives.unitLike_of_whnf
            (Evidence.mono_locals hp2.ghost.locals hwhEv Δ' hcur hΔ')
            (hok2 h1 Δ' hcur (huVal Δ' hΔ'))⟩

/-! ### 2. Twin Replays of All 8 Unit-Like Members -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private abbrev UlIn := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev UlOut := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private abbrev UlOracle := ∀ i, UlIn i → Core pureSignature (UlOut i)

private noncomputable abbrev unitLikeFieldsCCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
private noncomputable abbrev unitLikeFieldsCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member
private noncomputable abbrev unitLikeFieldsMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.member
private noncomputable abbrev isUnitLikeCoreCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
private noncomputable abbrev isUnitLikeCoreLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core_loop.member
private noncomputable abbrev isUnitLikeCoreMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.member
private noncomputable abbrev isUnitLikeCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member
private noncomputable abbrev isUnitLikeMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.member

theorem unit_like_fields_inner_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hFields : ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsInnerClosureSpec W (fun c p =>
        atCursor (fun x => (unitLikeFieldsCCMember x).evalWith cc (unitLikeFieldsCCMember x).entry) q (c, p.1, p.2)) := by
  intro q hleg G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [unitLikeFieldsCCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, hinstT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinstOut⟩ := hInst q hleg hinv hcR hpi hxR hPBel hxBel hallowC hallowX (atCursor_of hinstT)
  cases r0 with
  | Err e1 =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hfOut⟩ := hFields q1 hleg1 hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) (atCursor_of (MBody.evalWith_call_ok h))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok b =>
      intro hb
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hfOut hb Δ' hcur (huB Δ' hΔ')⟩

theorem unit_like_fields_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (x1, x2)))
    (hIsUnit : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.index) q (x1, x2)))
    (hCC : ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsInnerClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) q (x1, x2.1, x2.2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsClosureSpec W (fun ty en =>
        atCursor (fun x => (unitLikeFieldsCMember x).evalWith cc (unitLikeFieldsCMember x).entry) q (ty, en)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [unitLikeFieldsCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, hwhT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hleg hinv hread hbel hallow (atCursor_of hwhT)
  cases r0 with
  | Err e =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    have hBBel1 : b.Below en1.d.val := hp1.sameD ▸ hscB en.d.val hbel
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨bPi, hbPi, h⟩ := bind_lift_ok h
    cases bPi with
    | false =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      have hslot := view_val_slot hvw1 hv2
      cases v2 with
      | Neutral hd sp =>
        cases hd with
        | Const cn ls cls =>
          cases cls with
          | Inductive =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hfits : W.ClassFits cn .Inductive := hp1.inv.valsClass val _ sp cn ls .Inductive hslot rfl
            have hclsIs : W.ClassIs cn .Inductive :=
              ⟨(hfits.resolve_right (by intro hc; cases hc)).symm, by intro hc; cases hc⟩
            obtain ⟨us, spArgs, rfl⟩ : ∃ us spArgs, b = .neutral (.const cn us .Inductive) spArgs := by
              cases hvalR with
              | neutral hsv hhd _ => rw [hslot] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | byteArray hsv _ | unused hsv =>
                rw [hslot] at hsv; cases hsv
            exact ⟨G1, hp1, fun _ Δ' hcur hΔ' => .unitFieldsEnd (hwhEv Δ' hcur hΔ') hclsIs⟩
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, fun hc => by cases hc⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, fun hc => by cases hc⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, fun hc => by cases hc⟩
    | true =>
      have hpi : IsPi b := (view_is_pi_spec hvw hvalR hbPi).mp rfl
      obtain ⟨⟨r1, en2⟩, q2, hdomT, h⟩ := bind_call_ok h
      have hleg2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomT; exact allReplies_suffix hleg1
      obtain ⟨G2, hp2, hdomOut⟩ := hLamDom q1 hleg1 hp1.inv hvalR (.inr hpi) hBBel1 (huVal Δ hallow) (atCursor_of hdomT)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        dsimp only at h
        obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
        have hDBel2 : D.Below en2.d.val := hp2.sameD ▸ hscD en1.d.val hBBel1
        have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huD.trans huVal
        obtain ⟨⟨r2, en3⟩, q3, hipT, h⟩ := bind_call_ok h
        have hleg3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hipT; exact allReplies_suffix hleg2
        obtain ⟨G3, hp3, hipOut⟩ := hIsProp q2 hleg2 hp2.inv hDR hDBel2 (huVal1 Δ hallow) (atCursor_of hipT)
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by receipt)⟩
        | Ok isP =>
          dsimp only at h
          cases isP with
          | true =>
            have hPBel3 : b.Below en3.d.val := hp3.sameD ▸ hp2.sameD ▸ hBBel1
            have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
            have hDR3 : ReadsVal (EngineRd en3) val1 D := hDR.mono hp3.ext
            have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
            have hdomV3 : ValAt G3 Δ (EngineRd en3) en3.d val1 := ⟨D, hDR3, hDBel3, hval1Orig3.symm ▸ huVal1 Δ hallow⟩
            obtain ⟨G4, en3', x, d1, r0', en3'', _, hpU, hxR, hGx, hd1Val, hinv3d, hcall, hfinish⟩ :=
              under_evalWith_spec (cc := cc)
                (call := fun e d x => MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
                  (val, { e with d := d }, x)) hp3.inv hDR3 h
            have hvalR4 : ReadsVal (EngineRd { en3' with d := d1 }) val b :=
              hvalR.mono ((hp2.ext.trans hp3.ext).trans hpU.ext)
            have hvalOrig4 : G4.handles.val val = G1.handles.val val :=
              ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpU.ghost (hp2.ext.trans hp3.ext)).valOrigin hvalR
            have hallowVal4 : (G4.handles.val val).Allows Δ := hvalOrig4.symm ▸ huVal Δ hallow
            have hallowX4 : (G4.handles.val x).Allows Δ := hGx.symm ▸ hval1Orig3.symm ▸ huVal1 Δ hallow
            obtain ⟨G5, hp5, hccOut⟩ := hCC q3 hleg3 hinv3d hvalR4 hpi hxR
              (by change b.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel3)
              (by change (CVal.rigidVar en3.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel3)
              hallowVal4 hallowX4 (atCursor_of (MBody.evalWith_call_ok hcall))
            obtain ⟨hp35, _, hr0Match⟩ := hfinish G5 hp5
            have hp05 := hp13.trans hp35
            cases r0' with
            | Err e0 =>
              obtain ⟨e', rfl, hbf⟩ := hr0Match
              have hdom5 : ValAt G5 Δ (EngineRd en3'') en3.d val1 := by
                have h4 := ValAt.post hpU hdomV3
                rw [hpU.sameD] at h4
                exact ValAt.mono hp5.ext hp5.ghost h4
              exact ⟨G5, hp05, binder_failure_failureIn (en := { en3'' with d := en3.d }) (u0 := ())
                (FailureIn.of_rd_failure (en := en3'') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
            | Ok bRes =>
              subst hr0Match
              refine ⟨G5, hp05, fun hb => ?_⟩
              obtain ⟨B, hevInst, hevFields⟩ := hccOut hb
              have hjoinRef : ((G4.handles.val val).join (G4.handles.val x)).Refines (G.handles.val ty) := by
                intro Δ' hΔ'
                rw [hvalOrig4, hGx, hval1Orig3]
                exact (LocalOrigin.join_allows_refines (huVal Δ' hΔ') (huVal1 Δ' hΔ')).1
              intro Δ' hcur hΔ'
              exact .unitFieldsProp
                (Evidence.mono_locals (LocalTable.Grows.trans (hp2.trans hp3).ghost.locals hp35.ghost.locals) hwhEv Δ' hcur hΔ')
                hpi
                (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp35.ghost.locals) hevDom Δ' hcur (huVal Δ' hΔ'))
                (Evidence.mono_locals hp35.ghost.locals hipOut Δ' hcur (huVal1 Δ' hΔ'))
                hPBel3 hDBel3
                (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
                (hevFields Δ' hcur (hjoinRef Δ' hΔ'))
          | false =>
            have hDR3 : ReadsVal (EngineRd en3) val1 D := hDR.mono hp3.ext
            have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
            have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
            obtain ⟨⟨r3, en4⟩, q4, hulT, h⟩ := bind_call_ok h
            have hleg4 : AllReplies (LegalReply cl own) q4 := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hulT; exact allReplies_suffix hleg3
            obtain ⟨G4, hp4, hulOut⟩ := hIsUnit q3 hleg3 hp3.inv hDR3 hDBel3 (hval1Orig3.symm ▸ huVal1 Δ hallow) (atCursor_of hulT)
            have hp14 := hp13.trans hp4
            cases r3 with
            | Err _ =>
              dsimp only at h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G4, hp14, (by receipt)⟩
            | Ok isU =>
              dsimp only at h
              cases isU with
              | false =>
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G4, hp14, fun hc => by cases hc⟩
              | true =>
                have hPBel4 : b.Below en4.d.val := hp4.sameD ▸ hp3.sameD ▸ hp2.sameD ▸ hBBel1
                have hDBel4 : D.Below en4.d.val := hp4.sameD ▸ hDBel3
                have hDR4 : ReadsVal (EngineRd en4) val1 D := hDR3.mono hp4.ext
                have hval1Orig4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hDR3).trans hval1Orig3
                have hdomV4 : ValAt G4 Δ (EngineRd en4) en4.d val1 := ⟨D, hDR4, hDBel4, hval1Orig4.symm ▸ huVal1 Δ hallow⟩
                have hp24 := hp2.trans (hp3.trans hp4)
                obtain ⟨G5, en4', x, d1, r0', en4'', _, hpU, hxR, hGx, hd1Val, hinv4d, hcall, hfinish⟩ :=
                  under_evalWith_spec (cc := cc)
                    (call := fun e d x => MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
                      (val, { e with d := d }, x)) hp4.inv hDR4 h
                have hvalR5 : ReadsVal (EngineRd { en4' with d := d1 }) val b :=
                  hvalR.mono (hp24.ext.trans hpU.ext)
                have hvalOrig5 : G5.handles.val val = G1.handles.val val :=
                  (hp24.ghost.trans hpU.ghost hp24.ext).valOrigin hvalR
                have hallowVal5 : (G5.handles.val val).Allows Δ := hvalOrig5.symm ▸ huVal Δ hallow
                have hallowX5 : (G5.handles.val x).Allows Δ := hGx.symm ▸ hval1Orig4.symm ▸ huVal1 Δ hallow
                obtain ⟨G6, hp6, hccOut⟩ := hCC q4 hleg4 hinv4d hvalR5 hpi hxR
                  (by change b.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel4)
                  (by change (CVal.rigidVar en4.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel4)
                  hallowVal5 hallowX5 (atCursor_of (MBody.evalWith_call_ok hcall))
                obtain ⟨hp46, _, hr0Match⟩ := hfinish G6 hp6
                have hp06 := hp14.trans hp46
                cases r0' with
                | Err e0 =>
                  obtain ⟨e', rfl, hbf⟩ := hr0Match
                  have hdom6 : ValAt G6 Δ (EngineRd en4'') en4.d val1 := by
                    have h5 := ValAt.post hpU hdomV4
                    rw [hpU.sameD] at h5
                    exact ValAt.mono hp6.ext hp6.ghost h5
                  exact ⟨G6, hp06, binder_failure_failureIn (en := { en4'' with d := en4.d }) (u0 := ())
                    (FailureIn.of_rd_failure (en := en4'') (u := ()) (u' := ()) rfl rfl hccOut) hdom6 hbf⟩
                | Ok bRes =>
                  subst hr0Match
                  refine ⟨G6, hp06, fun hb => ?_⟩
                  obtain ⟨B, hevInst, hevFields⟩ := hccOut hb
                  have hjoinRef : ((G5.handles.val val).join (G5.handles.val x)).Refines (G.handles.val ty) := by
                    intro Δ' hΔ'
                    rw [hvalOrig5, hGx, hval1Orig4]
                    exact (LocalOrigin.join_allows_refines (huVal Δ' hΔ') (huVal1 Δ' hΔ')).1
                  intro Δ' hcur hΔ'
                  exact .unitFieldsUnit
                    (Evidence.mono_locals (LocalTable.Grows.trans hp24.ghost.locals hp46.ghost.locals) hwhEv Δ' hcur hΔ')
                    hpi
                    (Evidence.mono_locals (LocalTable.Grows.trans (hp3.trans hp4).ghost.locals hp46.ghost.locals) hevDom Δ' hcur (huVal Δ' hΔ'))
                    (Evidence.mono_locals hp46.ghost.locals (hulOut rfl) Δ' hcur (hval1Orig3.symm ▸ huVal1 Δ' hΔ'))
                    hPBel4 hDBel4
                    (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
                    (hevFields Δ' hcur (hjoinRef Δ' hΔ'))

theorem unit_like_fields_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hC : ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsSpec W (fun en ty =>
        atCursor (fun x => (unitLikeFieldsMember x).evalWith cc (unitLikeFieldsMember x).entry) q (en, ty)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [unitLikeFieldsMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.member.eq_body] at h
  rcases guarded_evalWith_spec hinv h with ⟨_, rfl, hp, hfi⟩ | ⟨d1, d2, en2, _, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, hfi⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hC q hleg hinv1 hread hbel hallow (atCursor_of (MBody.evalWith_call_ok hcall))
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok _ => exact hcallOut

theorem is_unit_like_core_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hIsUnit : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeCoreClosureSpec W (fun c p =>
        atCursor (fun x => (isUnitLikeCoreCMember x).evalWith cc (isUnitLikeCoreCMember x).entry) q (c, p.1, p.2)) := by
  intro q hleg G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isUnitLikeCoreCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, hinstT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinstOut⟩ := hInst q hleg hinv hcR hpi hxR hPBel hxBel hallowC hallowX (atCursor_of hinstT)
  cases r0 with
  | Err e1 =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hulOut⟩ := hIsUnit q1 hleg1 hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) (atCursor_of (MBody.evalWith_call_ok h))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok b =>
      intro hb
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hulOut hb Δ' hcur (huB Δ' hΔ')⟩

theorem is_unit_like_core_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hFields : ∀ q, AllReplies (LegalReply cl own) q →
      UnitLikeFieldsSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.unit_like_fields.index) q (x1, x2)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeCoreLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core_loop.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
           a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40,
           a41, a42, a43, a44))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeCoreLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 =>
        atCursor (fun x => (isUnitLikeCoreLoopMember x).evalWith cc (isUnitLikeCoreLoopMember x).entry) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
           a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40,
           a41, a42, a43, a44)) := by
  intro q hleg G Δ iter en ty induct ls c sp induct1 ls1 sp1 params ctors i v i1 params1 i2 b i3 v1 i4 i5
    b1 b2 b3 b4 b5 b6 b7 opt ctor cty e c1 s s1 s2 e1 c2 s3 s4 s5 e2 c3 ctyV args o out
    hinv hctyR hctyB hfor hargsB hoA hctyUs hremUs h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isUnitLikeCoreLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core_loop.member.eq_body] at h
  obtain ⟨⟨o1, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases smallvec_into_iter_next_spec hnext with ⟨rfl, hnil⟩ | ⟨a, restVs, rfl, hcons, hrem1⟩
  · rw [hnil] at hfor
    cases hfor
    dsimp only at h
    obtain ⟨⟨r, self1⟩, _, hfT, h⟩ := bind_call_ok h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    obtain ⟨G1, hp1, hfOut⟩ := hFields q hleg hinv hctyR hctyB (hctyUs Δ hoA) (atCursor_of hfT)
    refine ⟨fun r' en' heq => ?_, fun _ _ heq => by cases heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => exact hfOut
    | Ok bRes =>
      intro hb
      exact ⟨ctyV, fun _ _ _ => .instManyNil,
        fun Δ' hcur hΔ' => hfOut hb Δ' hcur (hctyUs Δ' hΔ')⟩
  · rw [hcons] at hfor
    cases hfor with
    | cons haR hrestFor =>
      rename_i aV restArgs
      dsimp only at h
      obtain ⟨⟨r0, self1⟩, q1, hwhT, h⟩ := bind_call_ok h
      have hleg1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hleg hinv hctyR hctyB (hctyUs Δ hoA) (atCursor_of hwhT)
      obtain ⟨s6, q2, hs6, h⟩ := MBody.evalWith_bind_ok h
      cases r0 with
      | Err e3 =>
        dsimp only at hs6
        obtain ⟨hs6', -⟩ := MBody.evalWith_lift_ok hs6
        cases Result.ok_injective hs6'
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        refine ⟨fun _ _ heq => (by cases heq), fun r' en' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
        exact ⟨G1, hp1, hwhOut⟩
      | Ok val =>
        dsimp only at hs6
        obtain ⟨P, hPR, hPSc, hPUs, hwhEv⟩ := hwhOut
        obtain ⟨vw1, hvw1, hs6⟩ := bind_lift_ok hs6
        obtain ⟨bPi, hbPi, hs6⟩ := bind_lift_ok hs6
        cases bPi with
        | false =>
          obtain ⟨hs6', -⟩ := MBody.evalWith_lift_ok hs6
          cases Result.ok_injective hs6'
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          cases Result.ok_injective h
          refine ⟨fun _ _ heq => (by cases heq), fun r' en' heq => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
          exact ⟨G1, hp1, rfl⟩
        | true =>
          have hpi : IsPi P := (view_is_pi_spec hvw1 hPR hbPi).mp rfl
          have haUs : UsableBy o (G.handles.val a) := hremUs a (by rw [hcons]; exact .head _)
          have hG1a : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
          have haR1 : ReadsVal (EngineRd self1) a aV := haR.mono hp1.ext
          have hPBel1 : P.Below self1.d.val := hp1.sameD ▸ hPSc en.d.val hctyB
          have haBel1 : aV.Below self1.d.val := hp1.sameD ▸ hargsB aV (.head _)
          obtain ⟨⟨r1, self2⟩, q1b, hinstT, hs6⟩ := bind_call_ok hs6
          have hleg1b : AllReplies (LegalReply cl own) q1b := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstT; exact allReplies_suffix hleg1
          obtain ⟨G2, hp2, hinstOut⟩ := hInst q1 hleg1 hp1.inv hPR hpi haR1 hPBel1 haBel1
            ((hPUs.trans hctyUs) Δ hoA) (hG1a.symm ▸ haUs Δ hoA) (atCursor_of hinstT)
          have hp12 := hp1.trans hp2
          obtain ⟨hs6', hq2Eq⟩ := MBody.evalWith_lift_ok hs6
          subst hq2Eq
          cases r1 with
          | Err e3 =>
            cases Result.ok_injective hs6'
            dsimp only at h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            cases Result.ok_injective h
            refine ⟨fun _ _ heq => (by cases heq), fun r' en' heq => ?_⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
            exact ⟨G2, hp12, hinstOut⟩
          | Ok val1 =>
            cases Result.ok_injective hs6'
            dsimp only at h
            obtain ⟨T1, hT1R, hT1Sc, hT1Us, hinstEv⟩ := hinstOut
            have hT1UsO : UsableBy o (G2.handles.val val1) := fun Δ' hΔ' =>
              hT1Us Δ' (LocalOrigin.join_allows_refines
                ((hPUs.trans hctyUs) Δ' hΔ') (hG1a.symm ▸ haUs Δ' hΔ')).1
            have hrestFor2 : List.Forall₂ (ReadsVal (EngineRd self2)) iter1.remaining restArgs := by
              rw [hrem1]
              exact hrestFor.imp (fun _ _ hr => hr.mono hp12.ext)
            have hrestUs2 : ∀ u ∈ iter1.remaining, UsableBy o (G2.handles.val u) := by
              intro u hu
              rw [hrem1] at hu
              obtain ⟨x, hxR⟩ := forall₂_mem_left hrestFor hu
              rw [hp12.ghost.valOrigin hxR]
              exact hremUs u (by rw [hcons]; exact .tail _ hu)
            obtain ⟨hinl, hinr⟩ := hLoop q2 hleg1b hp2.inv hT1R
              (hp2.sameD ▸ hT1Sc self1.d.val ⟨hPBel1, haBel1⟩)
              hrestFor2
              (fun x hx => hp12.sameD ▸ hargsB x (.tail _ hx))
              hoA hT1UsO hrestUs2 (atCursor_of (MBody.evalWith_call_ok h))
            refine ⟨fun r' en' heq => ?_, fun r' en' heq => ?_⟩
            · obtain ⟨G3, hp3, hrecOut⟩ := hinl r' en' heq
              refine ⟨G3, hp12.trans hp3, ?_⟩
              cases r' with
              | Err _ => exact hrecOut
              | Ok bRes =>
                intro hb
                obtain ⟨T0, himEv, hufEv⟩ := hrecOut hb
                refine ⟨T0, fun Δ' hcur hΔ' => ?_, hufEv⟩
                exact .instManyCons
                  (Evidence.mono_locals (LocalTable.Grows.trans hp2.ghost.locals hp3.ghost.locals) hwhEv Δ' hcur (hctyUs Δ' hΔ'))
                  hpi
                  (Evidence.mono_locals hp3.ghost.locals hinstEv Δ' hcur
                    (LocalOrigin.join_allows_refines ((hPUs.trans hctyUs) Δ' hΔ') (hG1a.symm ▸ haUs Δ' hΔ')).1)
                  (himEv Δ' hcur hΔ')
            · obtain ⟨G3, hp3, hrecOut⟩ := hinr r' en' heq
              exact ⟨G3, hp12.trans hp3, hrecOut⟩

theorem is_unit_like_core_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hDeclSrc : ∀ {G Δ} q en n, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (v, mid) →
        nbe.Engine.decl en n = ok v)
    (hNonrecSrc : ∀ {G Δ en} q vw ind, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      ∀ v mid, (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).eval
        (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure vw ind).entry q = ok (v, mid) →
        nbe.View.nonrec_structure vw ind = ok v)
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeCoreLoopSpec W (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core_loop.index) q
          (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
           a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40,
           a41, a42, a43, a44)))
    (hCoreC : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeCoreClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) q (x1, x2.1, x2.2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeSpec W (fun en ty =>
        atCursor (fun x => (isUnitLikeCoreMember x).evalWith cc (isUnitLikeCoreMember x).entry) q (en, ty)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isUnitLikeCoreMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  have hslot := view_val_slot hvw hv1
  let piBody : MBody pureSignature _ UlIn UlOut (core.result.Result Bool nbe.Fail × nbe.Engine) :=
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index (en, ty)).bind fun a =>
      core.result.Result.casesOn a.1
        (fun val =>
          (MBody.lift (a.2.fresh a.2.d val)).bind fun p =>
          (MBody.lift (lift (p.2.d.wrapping_add 1#u32))).bind fun d1 =>
          (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
            (ty, { p.2 with d := d1 }, p.1)).bind fun q0 =>
          MBody.lift (do
            let d2 ← lift (q0.2.d.wrapping_sub 1#u32)
            let b0 ← core.result.Result.is_err q0.1
            if b0 = true then do
              let (_, self3) ← nbe.diagnostic.Engine.binder_failure { q0.2 with d := d2 } val
              ok (q0.1, self3)
            else ok (q0.1, { q0.2 with d := d2 })))
        (fun e => MBody.lift (ok (core.result.Result.Err e, a.2)))
  have hpiBranch : ∀ (hpi : IsPi a),
      piBody.evalWith cc piBody.entry q = ok ((r, en'), rest) →
      UnitLikeResult W G Δ en en' ty a r := by
    intro hpi hb
    obtain ⟨⟨r0, self1⟩, q1, hdomT, hb⟩ := bind_call_ok hb
    have hleg1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomT; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hdomOut⟩ := hLamDom q hleg hinv hread (.inr hpi) hbel hallow (atCursor_of hdomT)
    cases r0 with
    | Err e =>
      dsimp only at hb
      obtain ⟨hb, -⟩ := MBody.evalWith_lift_ok hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      dsimp only at hb
      obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
      have hPBel1 : a.Below self1.d.val := hp1.sameD ▸ hbel
      have hDBel1 : D.Below self1.d.val := hp1.sameD ▸ hscD en.d.val hbel
      have hdomV : ValAt G1 Δ (EngineRd self1) self1.d val := ⟨D, hDR, hDBel1, huD Δ hallow⟩
      obtain ⟨G2, self1', x, d1, r1, self1'', _, hpU, hxR, hGx, hd1Val, hinv1d, hcall, hfinish⟩ :=
        under_evalWith_spec (cc := cc)
          (call := fun e d x => MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
            (ty, { e with d := d }, x)) hp1.inv hDR hb
      have htyR2 : ReadsVal (EngineRd { self1' with d := d1 }) ty a := hread.mono (hp1.ext.trans hpU.ext)
      have htyOrig2 : G2.handles.val ty = G.handles.val ty :=
        (hp1.ghost.trans hpU.ghost hp1.ext).valOrigin hread
      have hallowTy2 : (G2.handles.val ty).Allows Δ := htyOrig2.symm ▸ hallow
      have hallowX2 : (G2.handles.val x).Allows Δ := hGx.symm ▸ huD Δ hallow
      obtain ⟨G3, hp3, hccOut⟩ := hCoreC q1 hleg1 hinv1d htyR2 hpi hxR
        (by change a.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel1)
        (by change (CVal.rigidVar self1.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel1)
        hallowTy2 hallowX2 (atCursor_of (MBody.evalWith_call_ok hcall))
      obtain ⟨hp13, _, hr1Match⟩ := hfinish G3 hp3
      have hp03 := hp1.trans hp13
      cases r1 with
      | Err e1 =>
        obtain ⟨e', rfl, hbf⟩ := hr1Match
        have hdom3 : ValAt G3 Δ (EngineRd self1'') self1.d val := by
          have h2 := ValAt.post hpU hdomV
          rw [hpU.sameD] at h2
          exact ValAt.mono hp3.ext hp3.ghost h2
        exact ⟨G3, hp03, binder_failure_failureIn (en := { self1'' with d := self1.d }) (u0 := ())
          (FailureIn.of_rd_failure (en := self1'') (u := ()) (u' := ()) rfl rfl hccOut) hdom3 hbf⟩
      | Ok b =>
        subst hr1Match
        refine ⟨G3, hp03, fun hb => ?_⟩
        obtain ⟨B, hevInst, hevUL⟩ := hccOut hb
        have hjoinRef : ((G2.handles.val ty).join (G2.handles.val x)).Refines (G.handles.val ty) := by
          intro Δ' hΔ'
          rw [htyOrig2, hGx]
          exact (LocalOrigin.join_allows_refines hΔ' (huD Δ' hΔ')).1
        intro Δ' hcur hΔ'
        exact .unitLikePi .whnfRefl hpi
          (Evidence.mono_locals hp13.ghost.locals hevDom Δ' hcur hΔ')
          hPBel1 hDBel1
          (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
          (hevUL Δ' hcur (hjoinRef Δ' hΔ'))
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const induct ls cls =>
      dsimp only at h
      obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
      obtain ⟨bNr, q1, hbNrB, h⟩ := bind_body_ok h
      have hleg1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, cut⟩ := body_prefix _ _ hbNrB; exact allReplies_suffix (cut ▸ hleg)
      have hbNr := hNonrecSrc q vw2 induct hinv hvw2 hleg _ _ hbNrB
      cases bNr with
      | false =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      | true =>
        have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw2 induct hvw2 hbNr
        obtain ⟨⟨rDecl, self1⟩, q2, hrDeclB, h⟩ := bind_body_ok h
        have hleg2 : AllReplies (LegalReply cl own) q2 := by
          obtain ⟨u, cut⟩ := body_prefix _ _ hrDeclB; exact allReplies_suffix (cut ▸ hleg1)
        have hrDecl := hDeclSrc q1 en induct hinv hleg1 _ _ hrDeclB
        obtain ⟨hpD, hokD⟩ := hinv.of_decl hrDecl
        cases rDecl with
        | Err _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
        | Ok declI =>
          dsimp only at h
          obtain ⟨hself1, hgetDecl⟩ := hokD declI rfl
          subst self1
          obtain ⟨di, hdiW, _, _, hdiKind, _, _⟩ := hinv.world.decl vw induct declI hvw
            (by unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hgetDecl)
          cases hkI : declI.kind with
          | Inductive params ni ctors rec nst all res idx imp k proj eta large =>
            rw [hkI] at hdiKind h
            by_cases hctorsNe : (alloc.vec.Vec.len ctors != 1#usize) = true
            · replace h := (evalWith_dite_pos hctorsNe).symm.trans h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            · replace h := (evalWith_dite_neg hctorsNe).symm.trans h
              have hctorsLen : ctors.val.length = 1 := by
                have heq : alloc.vec.Vec.len ctors = 1#usize := by
                  by_contra hne; exact hctorsNe (bne_iff_ne.mpr hne)
                simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
              obtain ⟨vw4, hvw4, h⟩ := bind_lift_ok h
              obtain ⟨i5, hi5, h⟩ := bind_lift_ok h
              obtain ⟨i6, hi6, h⟩ := bind_lift_ok h
              by_cases hparamsNe : (i6 != params) = true
              · replace h := (evalWith_dite_pos hparamsNe).symm.trans h
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
              · replace h := (evalWith_dite_neg hparamsNe).symm.trans h
                have hparamsEq : i6 = params := by
                  by_contra hne; exact hparamsNe (bne_iff_ne.mpr hne)
                obtain ⟨us, spArgs, hlsR, rfl⟩ :
                    ∃ us spArgs, (EngineRd en).LvlsReads ls us ∧ a = .neutral (.const induct us cls) spArgs := by
                  cases hread with
                  | neutral hsv hhd _ =>
                    rw [hslot] at hsv; cases hsv
                    cases hhd with
                    | const hlsR => exact ⟨_, _, hlsR, rfl⟩
                  | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | byteArray hsv _ | unused hsv =>
                    rw [hslot] at hsv; cases hsv
                obtain ⟨spVs, hspH, hforSp, huSp, hargsBel⟩ := neu_spine_info_ul hinv hslot hread
                have hi5Val : i5.val = spVs.length := view_spine_len_spec hvw4 hspH hi5
                have hi6Val : i6.val = i5.val := by
                  simp only [lift] at hi6; cases Result.ok_injective hi6; exact usize_cast_u32_val_ul i5
                have hspLen : spArgs.length = params.val := by
                  rw [← hforSp.length_eq, ← hi5Val, ← hi6Val, hparamsEq]
                obtain ⟨ctor, hctorIdx, h⟩ := bind_lift_ok h
                have hctorGet : ctors.val[0]? = some ctor := vec_index_usize_eq hctorIdx
                have hctorsVal : ctors.val = [ctor] := singleton_list_of_len_one hctorsLen hctorGet
                have hULS : UnitLikeStructure W induct params.val ctor :=
                  unit_like_structure_of_nonrec hNonrec hdiW hdiKind hctorsVal
                obtain ⟨⟨r1, self2⟩, q3, hctT, h⟩ := bind_call_ok h
                have hleg3 : AllReplies (LegalReply cl own) q3 := by
                  obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hctT; exact allReplies_suffix hleg2
                obtain ⟨G2, hp2, hctOut⟩ := hConstType q2 hleg2 hinv hlsR (atCursor_of hctT)
                cases r1 with
                | Err _ =>
                  dsimp only at h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp2, hctOut⟩
                | Ok ctyV =>
                  dsimp only at h
                  obtain ⟨ctyVal, hctyR, hctyClosed, hctyOrig, hctyEv⟩ := hctOut
                  obtain ⟨vw5, hvw5, h⟩ := bind_lift_ok h
                  obtain ⟨sl, hsl, h⟩ := bind_lift_ok h
                  obtain ⟨sv, hsv, h⟩ := bind_lift_ok h
                  obtain ⟨iter, hiter, h⟩ := bind_lift_ok h
                  have hslVal : sl.val = spVs := view_args_spec hvw5 (hspH.mono hp2.ext) hsl
                  have hiterRem : iter.remaining = spVs := by
                    unfold smallvec.SmallVec.from_slice at hsv
                    cases Result.ok_injective hsv
                    unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter at hiter
                    cases Result.ok_injective hiter
                    exact hslVal
                  have hforSp2 : List.Forall₂ (ReadsVal (EngineRd self2)) iter.remaining spArgs := by
                    rw [hiterRem]
                    exact hforSp.imp (fun _ _ hr => hr.mono hp2.ext)
                  have huSp2 : ∀ u ∈ iter.remaining, UsableBy (G.handles.val ty) (G2.handles.val u) := by
                    intro u hu
                    rw [hiterRem] at hu
                    obtain ⟨x, hxR⟩ := forall₂_mem_left hforSp hu
                    rw [hp2.ghost.valOrigin hxR]
                    exact huSp u hu
                  have hctyUs : UsableBy (G.handles.val ty) (G2.handles.val ctyV) := by
                    rw [hctyOrig]; intro _ _; trivial
                  obtain ⟨s1, _, hs1T, h⟩ := bind_call_ok h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨hinl, hinr⟩ := hLoop q3 hleg3 hp2.inv hctyR (hctyClosed self2.d.val) hforSp2
                    (fun x hx => hp2.sameD ▸ hargsBel en.d.val hbel x hx)
                    hallow hctyUs huSp2 (atCursor_of hs1T)
                  cases s1 with
                  | inr p =>
                    rcases p with ⟨r', en''⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hOut⟩ := hinr r' en'' rfl
                    refine ⟨G3, hp2.trans hp3, ?_⟩
                    cases r' with
                    | Err _ => exact hOut
                    | Ok bRes => intro hb; exact absurd (hOut.symm.trans hb) (by decide)
                  | inl p =>
                    rcases p with ⟨r', en''⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hOut⟩ := hinl r' en'' rfl
                    refine ⟨G3, hp2.trans hp3, ?_⟩
                    cases r' with
                    | Err _ => exact hOut
                    | Ok bRes =>
                      intro hb
                      obtain ⟨T0, himEv, hufEv⟩ := hOut hb
                      intro Δ' hcur hΔ'
                      exact .unitLikeStruct .whnfRefl hULS hspLen
                        (Evidence.mono_locals hp3.ghost.locals hctyEv Δ' hcur trivial)
                        (himEv Δ' hcur hΔ') (hufEv Δ' hcur hΔ')
          | _ =>
            rw [hkI] at h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | _ =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | Pi _ _ _ =>
    dsimp only at h
    exact hpiBranch (pi_shape_ul hread hslot) h
  | LamType _ _ _ =>
    dsimp only at h
    exact hpiBranch (lam_type_shape_ul hread hslot) h
  | _ =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

theorem is_unit_like_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hCore : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like_core.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeClosureSpec W (fun ty en =>
        atCursor (fun x => (isUnitLikeCMember x).evalWith cc (isUnitLikeCMember x).entry) q (ty, en)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isUnitLikeCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member.eq_body] at h
  exact hCore q hleg hinv hread hbel hallow (atCursor_of (MBody.evalWith_call_ok h))

theorem is_unit_like_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hC : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeSpec W (fun en ty =>
        atCursor (fun x => (isUnitLikeMember x).evalWith cc (isUnitLikeMember x).entry) q (en, ty)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isUnitLikeMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.member.eq_body] at h
  obtain ⟨⟨r0, self1⟩, q1, hwhT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hleg hinv hread hbel hallow (atCursor_of hwhT)
  cases r0 with
  | Err e =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    obtain ⟨o, ho, h⟩ := bind_lift_ok h
    cases o with
    | some r1 =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨b0, hb0, hevUL⟩ := hp1.inv.lookupUnitLike ho
      have hbEq : b0 = b := Reads.functional hb0 hvalR
      subst hbEq
      exact ⟨G1, hp1, fun hr1 Δ' hcur hΔ' =>
        Derives.unitLike_of_whnf (hwhEv Δ' hcur hΔ') (hevUL hr1 Δ' hcur (huVal Δ' hΔ'))⟩
    | none =>
      dsimp only at h
      obtain ⟨⟨r1, self2⟩, _, hguard, h⟩ := MBody.evalWith_bind_ok h
      have hres : UnitLikeResult W G1 Δ self1 self2 val b r1 := by
        rcases guarded_evalWith_spec hp1.inv hguard with ⟨_, rfl, hp, hfi⟩ | ⟨d1, d2, en2, _, hcall, rfl, hinv1⟩
        · exact ⟨G1, hp, hfi⟩
        · have hpA : EnginePost W G1 Δ self1 { self1 with depth := d1 } G1 :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hpB, hcallOut⟩ := hC q1 hleg1 hinv1 hvalR
            (hp1.sameD ▸ hscB en.d.val hbel) (huVal Δ hallow) (atCursor_of (MBody.evalWith_call_ok hcall))
          have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
          refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
          cases r1 with
          | Err _ => receipt
          | Ok _ => exact hcallOut
      obtain ⟨G2, hp2, hok2⟩ := hres
      have hp12 := hp1.trans hp2
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨_, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hvalOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvalR
        have hp3 := hp2.inv.insertUnitLike hins ⟨b, hvalR.mono hp2.ext, fun h1 => hvalOrig2.symm ▸ hok2 h1⟩
        exact ⟨G2, hp12.trans hp3, fun h1 Δ' hcur hΔ' =>
          Derives.unitLike_of_whnf
            (Evidence.mono_locals hp2.ghost.locals hwhEv Δ' hcur hΔ')
            (hok2 h1 Δ' hcur (huVal Δ' hΔ'))⟩

/-! ### 3. `conv_unit` (`Proof.Core` and Twin) -/

private theorem view_is_type_spec_ul {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_type vw v = ok false) : ¬ IsTypeV a := by
  unfold nbe.View.is_type at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hslot := view_val_slot hvw hv1
  cases hr with
  | pi hsv _ => rw [hslot] at hsv; cases hsv; cases Result.ok_injective h
  | lamType hsv _ _ => rw [hslot] at hsv; cases hsv; cases Result.ok_injective h
  | sort hsv _ => rw [hslot] at hsv; cases hsv; cases Result.ok_injective h
  | lam hsv _ | neutral hsv _ _ | nat hsv | str hsv | byteArray hsv _ | unused hsv =>
    intro ht; cases ht

theorem conv_unit_p3_step {W : World} {fs : Proof.Core.Functions}
    (hValType : ValueTypeSpec W (Proof.Core.value_type fs))
    (hIsUnit : IsUnitLikeSpec W (Proof.Core.is_unit_like fs))
    (hConvTypes : ConvTypesSpec W (Proof.Core.conv_types fs)) :
    ConvTypesSpec W (Proof.Core.conv_unit (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_unit.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_unit.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨bX, hbX, h⟩ := bind_eq_ok h
  cases bX with
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | false =>
    have hNotTyX : ¬ IsTypeV ax := view_is_type_spec_ul hvw hxR hbX
    obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
    obtain ⟨bY, hbY, h⟩ := bind_eq_ok h
    cases bY with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | false =>
      have hNotTyY : ¬ IsTypeV ay := view_is_type_spec_ul hvw1 hyR hbY
      obtain ⟨⟨r0, self1⟩, hvt1, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hvt1Out⟩ := hValType hinv hxR haxB hxA hvt1
      cases r0 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, hvt1Out⟩
      | Ok txV =>
        obtain ⟨tx, htxR, htxSc, htxUs, htxEv⟩ := hvt1Out
        obtain ⟨⟨r1, self2⟩, hul, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hulOut⟩ := hIsUnit hp1.inv htxR (hp1.sameD ▸ htxSc en.d.val haxB) (htxUs Δ hxA) hul
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, hulOut⟩
        | Ok isU =>
          cases isU with
          | false =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, fun hc => by cases hc⟩
          | true =>
            have hyR2 : ReadsVal (EngineRd self2) y ay := hyR.mono hp12.ext
            have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
            obtain ⟨⟨r2, self3⟩, hvt2, h⟩ := bind_eq_ok h
            obtain ⟨G3, hp3, hvt2Out⟩ := hValType hp2.inv hyR2 (hp12.sameD ▸ hayB) (hG2y.symm ▸ hyA) hvt2
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G3, hp13, hvt2Out⟩
            | Ok tyV =>
              obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Out
              have htxR3 : ReadsVal (EngineRd self3) txV tx := htxR.mono (hp2.ext.trans hp3.ext)
              have hG3tx : G3.handles.val txV = G1.handles.val txV :=
                (hp2.ghost.trans hp3.ghost hp2.ext).valOrigin htxR
              obtain ⟨G4, hp4, hctOut⟩ := hConvTypes hp3.inv htxR3 htyR
                (hp13.sameD ▸ htxSc en.d.val haxB) (hp3.sameD ▸ htySc self2.d.val (hp12.sameD ▸ hayB))
                (hG3tx.symm ▸ htxUs Δ hxA) (htyUs Δ (hG2y.symm ▸ hyA)) h
              refine ⟨G4, hp13.trans hp4, ?_⟩
              cases r with
              | Err _ => exact hctOut
              | Ok bRes =>
                intro hb Δ' hcur hΔ'
                obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                have htx' := Evidence.mono_locals
                  (LocalTable.Grows.trans (hp2.trans hp3).ghost.locals hp4.ghost.locals)
                  htxEv Δ' hcur (huX Δ' hΔ')
                have hul' := Evidence.mono_locals
                  (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)
                  (hulOut rfl) Δ' hcur (htxUs Δ' (huX Δ' hΔ'))
                have hty' := Evidence.mono_locals hp4.ghost.locals htyEv Δ' hcur (hG2y.symm ▸ huY Δ' hΔ')
                have hct' := hctOut hb Δ' hcur
                  (LocalOrigin.join_allows_refines
                    (hG3tx.symm ▸ htxUs Δ' (huX Δ' hΔ'))
                    (htyUs Δ' (hG2y.symm ▸ huY Δ' hΔ'))).1
                rcases hct' with hF | hR
                · exact .inl (.convUnitLike (dir := true) hNotTyX hNotTyY htx' hul' hty' (fun _ => hF) (fun hc => by cases hc))
                · exact .inl (.convUnitLike (dir := false) hNotTyX hNotTyY htx' hul' hty' (fun hc => by cases hc) (fun _ => hR))

private noncomputable abbrev convUnitP3Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.member

theorem conv_unit_p3_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : UlOracle}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hValType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (x1, x2)))
    (hIsUnit : ∀ q, AllReplies (LegalReply cl own) q →
      IsUnitLikeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_unit_like.index) q (x1, x2)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en x y =>
        atCursor (fun arg => (convUnitP3Member arg).evalWith cc (convUnitP3Member arg).entry) q (en, x, y)) := by
  unfold ConvTypesSpec
  intro q hleg G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [convUnitP3Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_unit.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨bX, hbX, h⟩ := bind_lift_ok h
  cases bX with
  | true =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | false =>
    dsimp only at h
    have hNotTyX : ¬ IsTypeV ax := view_is_type_spec_ul hvw hxR hbX
    obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
    obtain ⟨bY, hbY, h⟩ := bind_lift_ok h
    cases bY with
    | true =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | false =>
      have hNotTyY : ¬ IsTypeV ay := view_is_type_spec_ul hvw1 hyR hbY
      obtain ⟨⟨r0, self1⟩, q1, hvt1T, h⟩ := bind_call_ok h
      have hleg1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvt1T; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hvt1Out⟩ := hValType q hleg hinv hxR haxB hxA (atCursor_of hvt1T)
      cases r0 with
      | Err _ =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, hvt1Out⟩
      | Ok txV =>
        dsimp only at h
        obtain ⟨tx, htxR, htxSc, htxUs, htxEv⟩ := hvt1Out
        obtain ⟨⟨r1, self2⟩, q2, hulT, h⟩ := bind_call_ok h
        have hleg2 : AllReplies (LegalReply cl own) q2 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hulT; exact allReplies_suffix hleg1
        obtain ⟨G2, hp2, hulOut⟩ := hIsUnit q1 hleg1 hp1.inv htxR (hp1.sameD ▸ htxSc en.d.val haxB)
          (htxUs Δ hxA) (atCursor_of hulT)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, hulOut⟩
        | Ok isU =>
          dsimp only at h
          cases isU with
          | false =>
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, fun hc => by cases hc⟩
          | true =>
            have hyR2 : ReadsVal (EngineRd self2) y ay := hyR.mono hp12.ext
            have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
            obtain ⟨⟨r2, self3⟩, q3, hvt2T, h⟩ := bind_call_ok h
            have hleg3 : AllReplies (LegalReply cl own) q3 := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvt2T; exact allReplies_suffix hleg2
            obtain ⟨G3, hp3, hvt2Out⟩ := hValType q2 hleg2 hp2.inv hyR2 (hp12.sameD ▸ hayB)
              (hG2y.symm ▸ hyA) (atCursor_of hvt2T)
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err _ =>
              dsimp only at h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G3, hp13, hvt2Out⟩
            | Ok tyV =>
              dsimp only at h
              obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Out
              have htxR3 : ReadsVal (EngineRd self3) txV tx := htxR.mono (hp2.ext.trans hp3.ext)
              have hG3tx : G3.handles.val txV = G1.handles.val txV :=
                (hp2.ghost.trans hp3.ghost hp2.ext).valOrigin htxR
              obtain ⟨G4, hp4, hctOut⟩ := hConvTypes q3 hleg3 hp3.inv htxR3 htyR
                (hp13.sameD ▸ htxSc en.d.val haxB) (hp3.sameD ▸ htySc self2.d.val (hp12.sameD ▸ hayB))
                (hG3tx.symm ▸ htxUs Δ hxA) (htyUs Δ (hG2y.symm ▸ hyA)) (atCursor_of (MBody.evalWith_call_ok h))
              refine ⟨G4, hp13.trans hp4, ?_⟩
              cases r with
              | Err _ => exact hctOut
              | Ok bRes =>
                intro hb Δ' hcur hΔ'
                obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                have htx' := Evidence.mono_locals
                  (LocalTable.Grows.trans (hp2.trans hp3).ghost.locals hp4.ghost.locals)
                  htxEv Δ' hcur (huX Δ' hΔ')
                have hul' := Evidence.mono_locals
                  (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)
                  (hulOut rfl) Δ' hcur (htxUs Δ' (huX Δ' hΔ'))
                have hty' := Evidence.mono_locals hp4.ghost.locals htyEv Δ' hcur (hG2y.symm ▸ huY Δ' hΔ')
                have hct' := hctOut hb Δ' hcur
                  (LocalOrigin.join_allows_refines
                    (hG3tx.symm ▸ htxUs Δ' (huX Δ' hΔ'))
                    (htyUs Δ' (hG2y.symm ▸ huY Δ' hΔ'))).1
                rcases hct' with hF | hR
                · exact .inl (.convUnitLike (dir := true) hNotTyX hNotTyY htx' hul' hty' (fun _ => hF) (fun hc => by cases hc))
                · exact .inl (.convUnitLike (dir := false) hNotTyX hNotTyY htx' hul' hty' (fun hc => by cases hc) (fun _ => hR))

end Layered.Nbe.Physical
