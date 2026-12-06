import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC1

/-!
# Batch C1 (`StringsNats`): String Expansion, `string_type`, and `as_nat` / `nat_from_whnf`

Proves the `Proof.Core` step theorems for all 7 string & numeral components:
- `string_list_loop_step`
- `string_list_step`
- `string_constructor_step`
- `string_type_step` (discharging `String` zero-arity and safety directly from Rust's `string_type(true)` checks)
- `as_nat_step`
- `nat_from_whnf_loop_step`
- `nat_from_whnf_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Small Pure Helpers -/

private theorem closed_of_named {W : World} {n : U32} {us : List Lvl} {c : CVal}
    (h : W.Named n us c) : Closed c := by
  obtain ⟨cls, _, rfl⟩ := h
  intro k
  exact .neutral .const (by simp)

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h0 := h (Δ := ⟨0, [], 0, false, false, fun _ => none, c + 1⟩) trivial
    change c + 1 = c at h0
    omega

private theorem scopedBy_closed {a b : CVal} (ha : Closed a) (hb : ScopedBy a.Below b) :
    Closed b := fun k => hb k (ha k)

private theorem scopedBy_closed2 {a b c : CVal} (ha : Closed a) (hb : Closed b)
    (hc : ScopedBy (fun k => a.Below k ∧ b.Below k) c) : Closed c :=
  fun k => hc k ⟨ha k, hb k⟩

private theorem array_empty_to_slice_val :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem array_one_zero_to_slice_val :
    (Array.to_slice (Array.make 1#usize [0#u32])).val = [0#u32] := by
  simp [Array.to_slice, Array.make]

private theorem evidence_of_usable {W L o₁ o₂ f}
    (hu : UsableBy o₁ o₂) (h : Evidence W L o₂ f) : Evidence W L o₁ f :=
  fun Δ hcur hal => h Δ hcur (hu Δ hal)

private theorem node_clone_str {nd : expr_ast.Node} {text : alloc.sync.Arc String}
    (h : expr_ast.Node.Insts.CoreCloneClone.clone nd = ok (.Str text)) :
    nd = .Str text := by
  unfold expr_ast.Node.Insts.CoreCloneClone.clone at h
  cases nd with
  | Str txt =>
    simp only [lift, bind_ok, alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    rfl
  | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat _ =>
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
  | Const _ _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

private theorem named_empty_cls_eq {W G Δ} {en en' : nbe.Engine} {n : U32} {s : Slice U32}
    {v : nbe.V} {c : nbe.Class}
    (hinv : Inv W G Δ en) (hs : s.val = [])
    (h : nbe.Engine.named en n s = ok (v, en'))
    (hr : ReadsVal (EngineRd en') v (.neutral (.const n [] c) [])) :
    c = W.cls n := by
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, e1⟩, hl, hc⟩ := bind_eq_ok h
  have hle : l = 0#u32 ∧ e1 = en := by
    unfold nbe.Engine.list at hl
    have hlen : Slice.len s = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hs])
    rw [hlen] at hl
    simp only [↓reduceIte] at hl
    exact Prod.mk.inj (Result.ok_injective hl.symm)
  obtain ⟨rfl, rfl⟩ := hle
  obtain ⟨⟨c0, hslot, hcCls⟩, _, _, _, _, _, _, _⟩ :=
    constant_spec hinv.clearable hinv.cache.heads hc
  have hvw0 : nbe.Engine.view e1 = ok (nbe.View.mk e1.t e1.s e1.nodes e1.«meta»
      e1.env e1.context e1.known) := rfl
  have hc0W : c0 = W.cls n := hinv.world.cls _ n c0 hvw0 (hcCls _ rfl)
  cases hr with
  | neutral hsv hhd _ =>
    rw [hslot] at hsv
    cases hsv
    cases hhd
    exact hc0W

/-! ### 2. `string_list_loop` and `string_list` -/

theorem string_list_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListLoopSpec W (Proof.Core.string_list_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.string_list_loop.eq_body]
  intro G Δ iter en s check1 e text char_ nil cons of_nat char_ty nil1 cons1 of_nat1 list cons2
    s1 s2 a a1 a2 a3 e1 c s3 s4 e2 c1 s5 s6 e3 c2 s7 s8 e4 c3 s9 s10 e5 c4 s11 s12 e6 c5 s13 s14
    e7 c6 rem suf chC coC cnC c1Val lVal out hinv hrem hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
    hOfR hOfO hCo2R hCo2Cl hCo2O hCo2Ev hListR hListCl hListO hListEv hcall
  core_opaque dsimp only [Proof.Core.string_list_loop.body] at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  have hnextSpec := rev_chars_next_spec hrem hnext
  cases o with
  | none =>
    subst hnextSpec
    cases Result.ok_injective hcall
    exact ⟨G, lVal, EnginePost.refl hinv, hListR, hListCl, hListO, by simpa using hListEv⟩
  | some c7 =>
    obtain ⟨rem', rfl, hrem1⟩ := hnextSpec
    simp only [lift, bind_ok] at hcall
    obtain ⟨bu, hbu, hcall⟩ := bind_eq_ok hcall
    have hbuVal : bu.val = c7.toNat := by
      simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec, Result.ok.injEq] at hbu
      rw [← hbu, cast_fromChar_u32_val]
    obtain ⟨⟨code, self1⟩, hnat, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hCodeR, hCodeO⟩ := Inv.of_nat hinv hnat
    rw [hbuVal] at hCodeR
    have hOfR1 : ReadsVal (EngineRd self1) of_nat1 cnC := hOfR.mono hp1.ext
    have hOfO1 : G1.handles.val of_nat1 = .independent := (hp1.ghost.valOrigin hOfR).trans hOfO
    have hCnCl : Closed cnC := closed_of_named hNmCn
    obtain ⟨⟨r1, self2⟩, happ1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, happ1Post⟩ := hc.apply hp1.inv hOfR1 hCodeR (hCnCl _) .nat
      (by rw [hOfO1]; trivial) (by rw [hCodeO]; trivial) happ1
    cases r1 with
    | Err err =>
      obtain ⟨s15, hs15, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hs15
      cases Result.ok_injective hcall
      exact ⟨G2, err, rfl, hp1.trans hp2⟩
    | Ok val =>
      obtain ⟨Ch, hChR, hChSc, hChU, hChEv⟩ := happ1Post
      rw [hOfO1, hCodeO, LocalOrigin.join_independent_left] at hChU hChEv
      have hChO : G2.handles.val val = .independent := usableBy_indep_eq hChU
      have hChCl : Closed Ch := scopedBy_closed2 hCnCl (fun _ => .nat) hChSc
      have hp02 := hp1.trans hp2
      have hCo2R2 : ReadsVal (EngineRd self2) cons2 c1Val := hCo2R.mono hp02.ext
      have hCo2O2 : G2.handles.val cons2 = .independent := (hp02.ghost.valOrigin hCo2R).trans hCo2O
      obtain ⟨s15, hs15, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨r2, self3⟩, happ2, hs15⟩ := bind_eq_ok hs15
      obtain ⟨G3, hp3, happ2Post⟩ := hc.apply hp2.inv hCo2R2 hChR (hCo2Cl _) (hChCl _)
        (by rw [hCo2O2]; trivial) (by rw [hChO]; trivial) happ2
      have hp03 := hp02.trans hp3
      cases r2 with
      | Err err =>
        obtain ⟨s16, hs16, hs15⟩ := bind_eq_ok hs15
        cases Result.ok_injective hs16
        cases Result.ok_injective hs15
        cases Result.ok_injective hcall
        exact ⟨G3, err, rfl, hp03⟩
      | Ok val1 =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := happ2Post
        rw [hCo2O2, hChO, LocalOrigin.join_independent_left] at hPU hPEv
        have hPO : G3.handles.val val1 = .independent := usableBy_indep_eq hPU
        have hPCl : Closed P := scopedBy_closed2 hCo2Cl hChCl hPSc
        have hListR3 : ReadsVal (EngineRd self3) list lVal := hListR.mono hp03.ext
        have hListO3 : G3.handles.val list = .independent := (hp03.ghost.valOrigin hListR).trans hListO
        obtain ⟨s16, hs16, hs15⟩ := bind_eq_ok hs15
        obtain ⟨⟨r3, self4⟩, happ3, hs16⟩ := bind_eq_ok hs16
        obtain ⟨G4, hp4, happ3Post⟩ := hc.apply hp3.inv hPR hListR3 (hPCl _) (hListCl _)
          (by rw [hPO]; trivial) (by rw [hListO3]; trivial) happ3
        have hp04 := hp03.trans hp4
        cases r3 with
        | Err err =>
          cases Result.ok_injective hs16
          cases Result.ok_injective hs15
          cases Result.ok_injective hcall
          exact ⟨G4, err, rfl, hp04⟩
        | Ok val2 =>
          obtain ⟨rVal', hR'R, hR'Sc, hR'U, hR'Ev⟩ := happ3Post
          rw [hPO, hListO3, LocalOrigin.join_independent_left] at hR'U hR'Ev
          have hR'O : G4.handles.val val2 = .independent := usableBy_indep_eq hR'U
          have hR'Cl : Closed rVal' := scopedBy_closed2 hPCl hListCl hR'Sc
          cases check1 with
          | true =>
            simp only [↓reduceIte] at hs16
            obtain ⟨⟨r4, self5⟩, hchk, hs16⟩ := bind_eq_ok hs16
            obtain ⟨G5, hp5, hchkPost⟩ := hc.checked_type hp4.inv hR'R (hR'Cl _)
              (by rw [hR'O]; trivial) hchk
            have hp05 := hp04.trans hp5
            cases r4 with
            | Err err =>
              cases Result.ok_injective hs16
              cases Result.ok_injective hs15
              cases Result.ok_injective hcall
              exact ⟨G5, err, rfl, hp05⟩
            | Ok tyV =>
              obtain ⟨T, _, _, _, hTEv⟩ := hchkPost
              rw [hR'O] at hTEv
              cases Result.ok_injective hs16
              cases Result.ok_injective hs15
              have hStrEv5 : ScopedEvidence W G5 .independent Δ.scope (.strList true (c7 :: suf) rVal') := by
                simp only [↓reduceIte] at hListEv
                obtain ⟨info, hinfo, hListDer⟩ :=
                  hListEv.mono hp05.ghost.locals hp05.ghost.scopes
                obtain ⟨info2, hinfo2, hTDer⟩ := hTEv
                have hinfoEq : info2 = info := Option.some.inj (hinfo2.symm.trans hinfo)
                subst hinfoEq
                refine ⟨info2, hinfo2, fun Δ' hcur hp hsc hu hpa hal => ?_⟩
                have hL5 := hListDer Δ' hcur hp hsc hu hpa hal
                have hCo25 := Evidence.mono_locals hp05.ghost.locals hCo2Ev Δ' hcur trivial
                have hCh5 := Evidence.mono_locals (hp3.trans (hp4.trans hp5)).ghost.locals hChEv Δ' hcur trivial
                have hP5 := Evidence.mono_locals (hp4.trans hp5).ghost.locals hPEv Δ' hcur trivial
                have hR5 := Evidence.mono_locals hp5.ghost.locals hR'Ev Δ' hcur trivial
                have hT5 := hTDer Δ' hcur hp hsc hu hpa hal
                exact .strCons hL5 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn hCo25 hCh5 hP5 hR5 (fun _ => hT5)
              have hrec := hc.string_list_loop hp5.inv hrem1 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
                (hOfR.mono hp05.ext) ((hp05.ghost.valOrigin hOfR).trans hOfO)
                (hCo2R.mono hp05.ext) hCo2Cl ((hp05.ghost.valOrigin hCo2R).trans hCo2O)
                (Evidence.mono_locals hp05.ghost.locals hCo2Ev)
                (hR'R.mono hp5.ext) hR'Cl ((hp5.ghost.valOrigin hR'R).trans hR'O)
                (by simpa using hStrEv5) hcall
              cases out with
              | inl p =>
                rcases p with ⟨vOut, en'⟩
                obtain ⟨G', rVal, hpRest, hOutR, hOutCl, hOutO, hOutEv⟩ := hrec
                refine ⟨G', rVal, hp05.trans hpRest, hOutR, hOutCl, hOutO, ?_⟩
                simpa [List.append_assoc] using hOutEv
              | inr p =>
                rcases p with ⟨rFin, en'⟩
                obtain ⟨G', err, rfl, hpRest⟩ := hrec
                exact ⟨G', err, rfl, hp05.trans hpRest⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs16
            cases Result.ok_injective hs16
            cases Result.ok_injective hs15
            have hStrEv4 : Evidence W G4.locals .independent (.strList false (c7 :: suf) rVal') := by
              simp only [Bool.false_eq_true, ↓reduceIte] at hListEv
              intro Δ' hcur _
              have hL4 := Evidence.mono_locals hp04.ghost.locals hListEv Δ' hcur trivial
              have hCo24 := Evidence.mono_locals hp04.ghost.locals hCo2Ev Δ' hcur trivial
              have hCh4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hChEv Δ' hcur trivial
              have hP4 := Evidence.mono_locals hp4.ghost.locals hPEv Δ' hcur trivial
              have hR4 := hR'Ev Δ' hcur trivial
              exact .strCons (T := .sort Lvl.zero) hL4 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
                hCo24 hCh4 hP4 hR4 (fun h => by cases h)
            have hrec := hc.string_list_loop hp4.inv hrem1 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
              (hOfR.mono hp04.ext) ((hp04.ghost.valOrigin hOfR).trans hOfO)
              (hCo2R.mono hp04.ext) hCo2Cl ((hp04.ghost.valOrigin hCo2R).trans hCo2O)
              (Evidence.mono_locals hp04.ghost.locals hCo2Ev)
              hR'R hR'Cl hR'O (by simpa using hStrEv4) hcall
            cases out with
            | inl p =>
              rcases p with ⟨vOut, en'⟩
              obtain ⟨G', rVal, hpRest, hOutR, hOutCl, hOutO, hOutEv⟩ := hrec
              refine ⟨G', rVal, hp04.trans hpRest, hOutR, hOutCl, hOutO, ?_⟩
              simpa [List.append_assoc] using hOutEv
            | inr p =>
              rcases p with ⟨rFin, en'⟩
              obtain ⟨G', err, rfl, hpRest⟩ := hrec
              exact ⟨G', err, rfl, hp04.trans hpRest⟩

theorem string_list_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListSpec W (Proof.Core.string_list (Proof.Core.body fs)) := by
  rw [Proof.Core.string_list.eq_body]
  intro G Δ en en' s check1 e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_list.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have hStrEq : v1 = .Str e := by
    cases hReadS with
    | str hsv0 => rw [hsv] at hsv0; exact Option.some.inj hsv0
  subst hStrEq
  obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd1, hnd1, hcall⟩ := bind_eq_ok hcall
  cases nd1 with
  | Str text =>
    have hndEq : nd = .Str text := node_clone_str hnd1
    rw [hndEq] at hnd
    have hWNode : W.node e = some (.Str text) := hinv.world.node vw e (.Str text) hvw hnd
    obtain ⟨⟨rParts, self1⟩, hparts, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hself1Eq, hpartsPost⟩ := Inv.of_string_parts hinv hparts
    subst hself1Eq
    cases rParts with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | Ok parts =>
      rcases parts with ⟨char_, nil, cons, of_nat, of_list⟩
      obtain ⟨hKnCh, hKnNi, hKnCo, hKnCn, hKnOl⟩ := hpartsPost
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨char_ty, self2⟩, hnm1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G2, cCh, hp2, hFitsCh, hChR, hChO⟩ :=
        Inv.of_named_empty hinv array_empty_to_slice_val hnm1
      obtain ⟨⟨nil1, self3⟩, hnm2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G3, cNi, hp3, hFitsNi, hNiR, hNiO⟩ :=
        Inv.of_named_one_zero hp2.inv array_one_zero_to_slice_val hnm2
      obtain ⟨⟨cons1, self4⟩, hnm3, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G4, cCo, hp4, hFitsCo, hCoR, hCoO⟩ :=
        Inv.of_named_one_zero hp3.inv array_one_zero_to_slice_val hnm3
      obtain ⟨⟨of_nat1, self5⟩, hnm4, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G5, cCn, hp5, hFitsCn, hCnR, hCnO⟩ :=
        Inv.of_named_empty hp4.inv array_empty_to_slice_val hnm4
      have hp05 := hp2.trans (hp3.trans (hp4.trans hp5))
      have hNmCh : W.Named char_ [] (.neutral (.const char_ [] cCh) []) := ⟨cCh, hFitsCh, rfl⟩
      have hNmNi : W.Named nil [Lvl.zero] (.neutral (.const nil [Lvl.zero] cNi) []) := ⟨cNi, hFitsNi, rfl⟩
      have hNmCo : W.Named cons [Lvl.zero] (.neutral (.const cons [Lvl.zero] cCo) []) := ⟨cCo, hFitsCo, rfl⟩
      have hNmCn : W.Named of_nat [] (.neutral (.const of_nat [] cCn) []) := ⟨cCn, hFitsCn, rfl⟩
      have hChCl : Closed (.neutral (.const char_ [] cCh) []) := closed_of_named hNmCh
      have hNiCl : Closed (.neutral (.const nil [Lvl.zero] cNi) []) := closed_of_named hNmNi
      have hCoCl : Closed (.neutral (.const cons [Lvl.zero] cCo) []) := closed_of_named hNmCo
      have hChR5 := hChR.mono (hp3.trans (hp4.trans hp5)).ext
      have hChO5 := ((hp3.trans (hp4.trans hp5)).ghost.valOrigin hChR).trans hChO
      have hNiR5 := hNiR.mono (hp4.trans hp5).ext
      have hNiO5 := ((hp4.trans hp5).ghost.valOrigin hNiR).trans hNiO
      obtain ⟨⟨r1, self6⟩, happ1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G6, hp6, happ1Post⟩ := hc.apply hp5.inv hNiR5 hChR5 (hNiCl _) (hChCl _)
        (by rw [hNiO5]; trivial) (by rw [hChO5]; trivial) happ1
      have hp06 := hp05.trans hp6
      cases r1 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G6, hp06, trivial⟩
      | Ok val1 =>
        obtain ⟨l0, hl0R, hl0Sc, hl0U, hl0Ev⟩ := happ1Post
        rw [hNiO5, hChO5, LocalOrigin.join_independent_left] at hl0U hl0Ev
        have hl0O : G6.handles.val val1 = .independent := usableBy_indep_eq hl0U
        have hl0Cl : Closed l0 := scopedBy_closed2 hNiCl hChCl hl0Sc
        obtain ⟨s5, hs5, hcall⟩ := bind_eq_ok hcall
        -- Unify the `check1` branch before `cons1` application
        have hAfterCheck :
            (∃ G7 self7, s5 = .inl self7 ∧ EnginePost W G6 Δ self6 self7 G7 ∧
              (if check1 then ScopedEvidence W G7 .independent Δ.scope (.strList true [] l0)
               else Evidence W G7.locals .independent (.strList false [] l0))) ∨
            (∃ G7 rErr enErr, s5 = .inr (rErr, enErr) ∧ (∃ e', rErr = .Err e') ∧
              EnginePost W G6 Δ self6 enErr G7) := by
          cases check1 with
          | true =>
            simp only [↓reduceIte] at hs5
            obtain ⟨⟨r2, self7⟩, hchk, hs5⟩ := bind_eq_ok hs5
            obtain ⟨G7, hp7, hchkPost⟩ := hc.checked_type hp6.inv hl0R (hl0Cl _)
              (by rw [hl0O]; trivial) hchk
            cases r2 with
            | Err err =>
              cases Result.ok_injective hs5
              exact .inr ⟨G7, .Err err, self7, rfl, ⟨err, rfl⟩, hp7⟩
            | Ok tyV =>
              obtain ⟨T, _, _, _, hTEv⟩ := hchkPost
              rw [hl0O] at hTEv
              cases Result.ok_injective hs5
              refine .inl ⟨G7, self7, rfl, hp7, ?_⟩
              simp only [↓reduceIte]
              obtain ⟨info, hinfo, hTDer⟩ := hTEv
              refine ⟨info, hinfo, fun Δ' hcur hp hsc hu hpa hal => ?_⟩
              exact .strNil hKnCh hKnNi hKnCo.1 hKnCn.1 hKnOl hNmCh hNmNi
                (Evidence.mono_locals hp7.ghost.locals hl0Ev Δ' hcur trivial)
                (fun _ => hTDer Δ' hcur hp hsc hu hpa hal)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs5
            cases Result.ok_injective hs5
            refine .inl ⟨G6, self6, rfl, EnginePost.refl hp6.inv, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            intro Δ' hcur _
            exact .strNil (T := .sort Lvl.zero) hKnCh hKnNi hKnCo.1 hKnCn.1 hKnOl hNmCh hNmNi
              (hl0Ev Δ' hcur trivial) (fun h => by cases h)
        rcases hAfterCheck with ⟨G7, self7, rfl, hp67, hStr0⟩ | ⟨G7, rErr, enErr, rfl, ⟨err, rfl⟩, hp67⟩
        · have hp07 := hp06.trans hp67
          have hp47 := hp5.trans (hp6.trans hp67)
          have hCoR7 := hCoR.mono hp47.ext
          have hCoO7 := (hp47.ghost.valOrigin hCoR).trans hCoO
          have hChR7 := hChR.mono (hp3.trans (hp4.trans hp47)).ext
          have hChO7 := ((hp3.trans (hp4.trans hp47)).ghost.valOrigin hChR).trans hChO
          obtain ⟨⟨r2, self8⟩, happ2, hcall⟩ := bind_eq_ok hcall
          obtain ⟨G8, hp8, happ2Post⟩ := hc.apply hp67.inv hCoR7 hChR7 (hCoCl _) (hChCl _)
            (by rw [hCoO7]; trivial) (by rw [hChO7]; trivial) happ2
          have hp08 := hp07.trans hp8
          cases r2 with
          | Err err =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G8, hp08, trivial⟩
          | Ok val2 =>
            obtain ⟨c1Val, hc1R, hc1Sc, hc1U, hc1Ev⟩ := happ2Post
            rw [hCoO7, hChO7, LocalOrigin.join_independent_left] at hc1U hc1Ev
            have hc1O : G8.handles.val val2 = .independent := usableBy_indep_eq hc1U
            have hc1Cl : Closed c1Val := scopedBy_closed2 hCoCl hChCl hc1Sc
            obtain ⟨s7, hs7, hcall⟩ := bind_eq_ok hcall
            obtain ⟨chIt, hchIt, hcall⟩ := bind_eq_ok hcall
            obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
            have hrem : RevCharsRem iter text.toList := rev_chars_init hs7 hchIt hiter
            obtain ⟨s8, hs8, hcall⟩ := bind_eq_ok hcall
            have hp58 := hp6.trans (hp67.trans hp8)
            have hStr08 : (if check1 then ScopedEvidence W G8 .independent Δ.scope (.strList true [] l0)
                else Evidence W G8.locals .independent (.strList false [] l0)) := by
              cases check1 with
              | true =>
                simp only [↓reduceIte] at hStr0 ⊢
                exact hStr0.mono hp8.ghost.locals hp8.ghost.scopes
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hStr0 ⊢
                exact Evidence.mono_locals hp8.ghost.locals hStr0
            have hloop := hc.string_list_loop hp8.inv hrem hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
              (hCnR.mono hp58.ext) ((hp58.ghost.valOrigin hCnR).trans hCnO)
              hc1R hc1Cl hc1O hc1Ev
              (hl0R.mono (hp67.trans hp8).ext) hl0Cl
              (((hp67.trans hp8).ghost.valOrigin hl0R).trans hl0O)
              hStr08 hs8
            cases s8 with
            | inl p =>
              rcases p with ⟨v2, e1⟩
              obtain ⟨G9, rVal, hp9, hOutR, hOutCl, hOutO, hOutEv⟩ := hloop
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              refine ⟨G9, hp08.trans hp9, text, rVal, hWNode, hOutR, hOutCl, hOutO, ?_⟩
              simpa using hOutEv
            | inr p =>
              rcases p with ⟨rErr, e1⟩
              obtain ⟨G9, err, rfl, hp9⟩ := hloop
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G9, hp08.trans hp9, trivial⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G7, hp06.trans hp67, trivial⟩
  | _ => simp at hcall

/-! ### 3. `string_constructor` and `string_type` -/

theorem string_constructor_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringCtorSpec W (Proof.Core.string_constructor (Proof.Core.body fs)) := by
  rw [Proof.Core.string_constructor.eq_body]
  intro G Δ en en' s e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_constructor.body] at hcall
  obtain ⟨⟨b, self1⟩, hsup, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp1, hsupPost⟩ := Inv.of_string_expansion_supported hinv hsup
  cases b with
  | false =>
    change ok (core.result.Result.Ok none, self1) = ok (r, en') at hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hp1, trivial⟩
  | true =>
    have hWrap := (hsupPost rfl).2
    obtain ⟨⟨r1, self2⟩, hlist, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hlistPost⟩ := hc.string_list hp1.inv (hReadS.mono hp1.ext) hlist
    have hp02 := hp1.trans hp2
    cases r1 with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02, trivial⟩
    | Ok val =>
      obtain ⟨text, vOut, hWNode, hOutR, hOutCl, hOutO, hOutEv⟩ := hlistPost
      simp only [Bool.false_eq_true, ↓reduceIte] at hOutEv
      obtain ⟨⟨r2, self3⟩, hparts, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, hpartsPost⟩ := Inv.of_string_parts hp2.inv hparts
      cases r2 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp02, trivial⟩
      | Ok parts =>
        rcases parts with ⟨_, _, _, _, of_list⟩
        have hKnOl := hpartsPost.2.2.2.2
        have hWrapOl : W.StringWrapper of_list := hWrap of_list hKnOl.1
        simp only [lift, bind_ok] at hcall
        obtain ⟨⟨of_list1, self4⟩, hnm, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G4, cOl, hp4, hFitsOl, hOlR, hOlO⟩ :=
          Inv.of_named_empty hp2.inv array_empty_to_slice_val hnm
        have hp04 := hp02.trans hp4
        have hNmOl : W.Named of_list [] (.neutral (.const of_list [] cOl) []) := ⟨cOl, hFitsOl, rfl⟩
        have hOlCl : Closed (.neutral (.const of_list [] cOl) []) := closed_of_named hNmOl
        obtain ⟨⟨r3, self5⟩, happ, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G5, hp5, happPost⟩ := hc.apply hp4.inv hOlR (hOutR.mono hp4.ext) (hOlCl _) (hOutCl _)
          (by rw [hOlO]; trivial) (by rw [(hp4.ghost.valOrigin hOutR).trans hOutO]; trivial) happ
        have hp05 := hp04.trans hp5
        obtain ⟨r4, hr4, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        cases r3 with
        | Err err =>
          unfold core.result.Result.map at hr4
          cases Result.ok_injective hr4
          exact ⟨G5, hp05, trivial⟩
        | Ok vCtor =>
          unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
            core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr4
          simp only [bind_ok] at hr4
          cases Result.ok_injective hr4
          obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := happPost
          rw [hOlO, (hp4.ghost.valOrigin hOutR).trans hOutO, LocalOrigin.join_independent_left] at hvcU hvcEv
          refine ⟨G5, hp05, vc, hvcR, scopedBy_closed2 hOlCl hOutCl hvcSc, usableBy_indep_eq hvcU, ?_⟩
          intro Δ' hcur _
          have hL5 := Evidence.mono_locals (hp4.trans hp5).ghost.locals hOutEv Δ' hcur trivial
          have hApp5 := hvcEv Δ' hcur trivial
          exact .strCtor hWNode hL5 hWrapOl hNmOl hApp5

theorem string_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringTypeSpec W (Proof.Core.string_type (Proof.Core.body fs)) := by
  rw [Proof.Core.string_type.eq_body]
  intro G Δ en en' s check1 e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_type.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨r0, hr0, hcall⟩ := bind_eq_ok hcall
  cases r0 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  | Ok strName =>
    have hKnStr : W.Known W.known.string strName :=
      hinv.world.known ▸ hinv.world.knownDecl vw en.known.string _ strName hvw (by simp) hr0
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨strV, self1⟩, hnm, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, cStr, hp1, hFitsStr, hStrR, hStrO⟩ :=
      Inv.of_named_empty hinv array_empty_to_slice_val hnm
    have hcStrW : cStr = W.cls strName :=
      named_empty_cls_eq hinv array_empty_to_slice_val hnm hStrR
    have hNmStr : W.Named strName [] (.neutral (.const strName [] cStr) []) := ⟨cStr, hFitsStr, rfl⟩
    have hStrCl : Closed (.neutral (.const strName [] cStr) []) := closed_of_named hNmStr
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨G1, hp1, .neutral (.const strName [] cStr) [], hStrR, hStrCl, hStrO, ?_⟩
      intro Δ' _ _
      exact .stringIO hKnStr hNmStr
    | true =>
      simp only [↓reduceIte] at hcall
      obtain ⟨⟨b, self2⟩, hsup, hcall⟩ := bind_eq_ok hcall
      obtain ⟨hp2, hsupPost⟩ := Inv.of_string_expansion_supported hp1.inv hsup
      have hp02 := hp1.trans hp2
      cases b with
      | true =>
        change ok (core.result.Result.Ok strV, self2) = ok (r, en') at hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        have hSchema : W.StringTypeSchema e := by
          cases hReadS with
          | str hsv =>
            obtain ⟨txt, htxt⟩ := hinv.extra.valsStr s e hsv
            exact (hsupPost rfl).1 e txt htxt
        refine ⟨G1, hp02, .neutral (.const strName [] cStr) [], hStrR.mono hp2.ext, hStrCl,
          (hp2.ghost.valOrigin hStrR).trans hStrO, ?_⟩
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp02.inv.frame.scopeEntry,
          fun _ _ _ _ _ _ _ => .stringFullSchema hKnStr hNmStr hSchema⟩
      | false =>
        obtain ⟨vw1, hvw1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rDecl, hrDecl, hcall⟩ := bind_eq_ok hcall
        cases rDecl with
        | Err err =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G1, hp02, trivial⟩
        | Ok dVal =>
          dsimp only at hcall
          cases hUn : dVal.unsafe_ with
          | true =>
            rw [hUn] at hcall; simp only [↓reduceIte] at hcall
            obtain ⟨f, _, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G1, hp02, trivial⟩
          | false =>
            rw [hUn] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
            cases hPa : dVal.partial with
            | true =>
              rw [hPa] at hcall; simp only [↓reduceIte] at hcall
              obtain ⟨f, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G1, hp02, trivial⟩
            | false =>
              rw [hPa] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨bEmpty, hbEmpty, hcall⟩ := bind_eq_ok hcall
              cases bEmpty with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                obtain ⟨f, _, hcall⟩ := bind_eq_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp02, trivial⟩
              | true =>
                simp only [↓reduceIte] at hcall
                obtain ⟨dStr, hdStr, hdParamsEq, _, _, hdUnEq, hdPaEq⟩ :=
                  hp2.inv.world.decl vw1 strName dVal hvw1 hrDecl
                have hdParams : dStr.params = [] := by
                  rw [hdParamsEq]
                  unfold alloc.vec.Vec.is_empty at hbEmpty
                  have hlen0 : dVal.params.val.length = 0 := by
                    simpa [alloc.vec.Vec.len] using Result.ok_injective hbEmpty
                  exact List.eq_nil_of_length_eq_zero hlen0
                have hdSafe : dStr.unsafe_ = false ∧ dStr.partial_ = false :=
                  ⟨hdUnEq.trans hUn, hdPaEq.trans hPa⟩
                obtain ⟨v2, hv2, hcall⟩ := bind_eq_ok hcall
                obtain ⟨_, _, _, hsv2⟩ := view_val_spec hvw1 hv2
                have hv2Eq : v2 = .Str e := by
                  cases hReadS.mono hp02.ext with
                  | str hsv0 => rw [hsv2] at hsv0; exact Option.some.inj hsv0
                subst hv2Eq
                obtain ⟨b1, hb1, hcall⟩ := bind_eq_ok hcall
                cases b1 with
                | true =>
                  simp only [↓reduceIte] at hcall
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  obtain ⟨tCached, hmem⟩ := hashmap_contains_key_mem_u32_u32 hb1
                  obtain ⟨n0, τ0, hKn0, hτ0, _, _, _, hScEv0⟩ := hp2.inv.cache.stringTypes e self2.scope tCached hmem
                  have hnEq : n0 = strName := Option.some.inj (hKn0.1.symm.trans hKnStr.1)
                  subst hnEq
                  have hτEq : τ0 = .neutral (.const n0 [] cStr) [] := by rw [hτ0, hcStrW]
                  rw [hτEq, hp2.inv.frame.scope] at hScEv0
                  refine ⟨G1, hp02, .neutral (.const n0 [] cStr) [], hStrR.mono hp2.ext, hStrCl,
                    (hp2.ghost.valOrigin hStrR).trans hStrO, ?_⟩
                  simpa using hScEv0
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                  obtain ⟨⟨r1, self3⟩, hlist, hcall⟩ := bind_eq_ok hcall
                  obtain ⟨G3, hp3, hlistPost⟩ := hc.string_list hp2.inv (hReadS.mono hp02.ext) hlist
                  have hp03 := hp02.trans hp3
                  cases r1 with
                  | Err err =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                    exact ⟨G3, hp03, trivial⟩
                  | Ok val1 =>
                    obtain ⟨text, vList, hWNode, hListR, hListCl, hListO, hListEv⟩ := hlistPost
                    simp only [↓reduceIte] at hListEv
                    obtain ⟨⟨r2, self4⟩, hparts, hcall⟩ := bind_eq_ok hcall
                    obtain ⟨hself4Eq, hpartsPost⟩ := Inv.of_string_parts hp3.inv hparts
                    subst hself4Eq
                    cases r2 with
                    | Err err =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                      exact ⟨G3, hp03, trivial⟩
                    | Ok parts =>
                      rcases parts with ⟨_, _, _, _, of_list⟩
                      have hKnOl := hpartsPost.2.2.2.2
                      obtain ⟨⟨of_list1, self5⟩, hnm5, hcall⟩ := bind_eq_ok hcall
                      obtain ⟨G5, cOl, hp5, hFitsOl, hOlR, hOlO⟩ :=
                        Inv.of_named_empty hp3.inv array_empty_to_slice_val hnm5
                      have hp05 := hp03.trans hp5
                      have hNmOl : W.Named of_list [] (.neutral (.const of_list [] cOl) []) := ⟨cOl, hFitsOl, rfl⟩
                      have hOlCl : Closed (.neutral (.const of_list [] cOl) []) := closed_of_named hNmOl
                      obtain ⟨⟨r3, self6⟩, happ, hcall⟩ := bind_eq_ok hcall
                      obtain ⟨G6, hp6, happPost⟩ := hc.apply hp5.inv hOlR (hListR.mono hp5.ext) (hOlCl _) (hListCl _)
                        (by rw [hOlO]; trivial) (by rw [(hp5.ghost.valOrigin hListR).trans hListO]; trivial) happ
                      have hp06 := hp05.trans hp6
                      cases r3 with
                      | Err err =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                        exact ⟨G6, hp06, trivial⟩
                      | Ok val3 =>
                        obtain ⟨ctor, hCtorR, hCtorSc, hCtorU, hCtorEv⟩ := happPost
                        rw [hOlO, (hp5.ghost.valOrigin hListR).trans hListO,
                          LocalOrigin.join_independent_left] at hCtorU hCtorEv
                        have hCtorO : G6.handles.val val3 = .independent := usableBy_indep_eq hCtorU
                        have hCtorCl : Closed ctor := scopedBy_closed2 hOlCl hListCl hCtorSc
                        obtain ⟨⟨r4, self7⟩, hchk, hcall⟩ := bind_eq_ok hcall
                        obtain ⟨G7, hp7, hchkPost⟩ := hc.checked_type hp6.inv hCtorR (hCtorCl _)
                          (by rw [hCtorO]; trivial) hchk
                        have hp07 := hp06.trans hp7
                        cases r4 with
                        | Err err =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                          exact ⟨G7, hp07, trivial⟩
                        | Ok val4 =>
                          obtain ⟨actual, hActR, hActSc, hActU, hActEv⟩ := hchkPost
                          rw [hCtorO] at hActU hActEv
                          have hActO : G7.handles.val val4 = .independent := usableBy_indep_eq hActU
                          have hActCl : Closed actual := scopedBy_closed hCtorCl hActSc
                          have hp17 := hp2.trans (hp3.trans (hp5.trans (hp6.trans hp7)))
                          have hStrR7 := hStrR.mono hp17.ext
                          have hStrO7 := (hp17.ghost.valOrigin hStrR).trans hStrO
                          obtain ⟨⟨r5, self8⟩, hconv, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨G8, hp8, hconvPost⟩ := hc.conv_types hp7.inv hActR hStrR7 (hActCl _) (hStrCl _)
                            (by rw [hActO]; trivial) (by rw [hStrO7]; trivial) hconv
                          have hp08 := hp07.trans hp8
                          cases r5 with
                          | Err err =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                            exact ⟨G8, hp08, trivial⟩
                          | Ok eqOk =>
                            cases eqOk with
                            | false =>
                              obtain ⟨f, _, hcall⟩ := bind_eq_ok hcall
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                              exact ⟨G8, hp08, trivial⟩
                            | true =>
                              obtain ⟨⟨old, hm⟩, hhm, hcall⟩ := bind_eq_ok hcall
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                              have hConvEv := hconvPost rfl
                              rw [hActO, hStrO7, LocalOrigin.join_independent_left] at hConvEv
                              have hFullEv : ScopedEvidence W G8 .independent Δ.scope
                                  (.stringType .full (.str e) (.neutral (.const strName [] cStr) [])) := by
                                obtain ⟨info, hinfo, hListDer⟩ :=
                                  hListEv.mono (hp5.trans (hp6.trans (hp7.trans hp8))).ghost.locals
                                    (hp5.trans (hp6.trans (hp7.trans hp8))).ghost.scopes
                                obtain ⟨info2, hinfo2, hActDer⟩ :=
                                  hActEv.mono hp8.ghost.locals hp8.ghost.scopes
                                have hinfoEq : info2 = info := Option.some.inj (hinfo2.symm.trans hinfo)
                                subst hinfoEq
                                refine ⟨info2, hinfo2, fun Δ' hcur hp hsc hu hpa hal => ?_⟩
                                rcases hConvEv Δ' hcur trivial with hdt | hdf
                                · exact .stringFull (dir := true) hWNode hKnStr hNmStr hdStr hdParams (fun _ => hdSafe)
                                    (hListDer Δ' hcur hp hsc hu hpa hal) hKnOl hNmOl
                                    (Evidence.mono_locals (hp7.trans hp8).ghost.locals hCtorEv Δ' hcur trivial)
                                    (hActDer Δ' hcur hp hsc hu hpa hal) (fun _ => hdt) (fun h => by cases h)
                                · exact .stringFull (dir := false) hWNode hKnStr hNmStr hdStr hdParams (fun _ => hdSafe)
                                    (hListDer Δ' hcur hp hsc hu hpa hal) hKnOl hNmOl
                                    (Evidence.mono_locals (hp7.trans hp8).ghost.locals hCtorEv Δ' hcur trivial)
                                    (hActDer Δ' hcur hp hsc hu hpa hal) (fun h => by cases h) (fun _ => hdf)
                              have hStrEvIns : ScopedEvidence W G8 .independent self8.scope.val
                                  (.stringType .full (.str e) (.neutral (.const strName [] (W.cls strName)) [])) := by
                                rw [hp8.inv.frame.scope, ← hcStrW]
                                exact hFullEv
                              have hEqPair : KernelModel.EqSpec
                                  (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := fun k q => by
                                rcases k with ⟨k1, k2⟩; rcases q with ⟨q1, q2⟩
                                by_cases h1 : k1 = q1 <;> by_cases h2 : k2 = q2 <;>
                                  simp [Pair.Insts.CoreCmpPartialEqPair.eq, liftFun2,
                                    core.cmp.impls.PartialEqU32.eq, h1, h2]
                              have hp9 := Inv.setStringTypes hp8.inv (hashmap_insert_entries_mem hEqPair hhm)
                                hKnStr rfl (hcStrW ▸ hStrR7.mono hp8.ext) (hcStrW ▸ hStrCl)
                                ((hp8.ghost.valOrigin hStrR7).trans hStrO7) hStrEvIns
                              refine ⟨G8, hp08.trans hp9, .neutral (.const strName [] cStr) [],
                                (hStrR7.mono hp8.ext).mono hp9.ext, hStrCl,
                                (hp8.ghost.valOrigin hStrR7).trans hStrO7, ?_⟩
                              simpa using hFullEv

/-! ### 4. `as_nat`, `nat_from_whnf_loop`, and `nat_from_whnf` -/

theorem as_nat_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    AsNatSpec W (Proof.Core.as_nat (Proof.Core.body fs)) := by
  rw [Proof.Core.as_nat.eq_body]
  intro G Δ en en' v a r hinv hNatRes hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.as_nat.body] at hcall
  obtain ⟨⟨r1, self1⟩, hwhnf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hwhnfPost⟩ := hc.whnf hinv hRead hBel hAllow hwhnf
  cases r1 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hBel)
    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hAllow
    obtain ⟨G2, hp2, hnatPost⟩ := hc.nat_from_whnf hp1.inv hNatRes hbR hbBel hbAllow hcall
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu =>
        have hEv1 : Evidence W G2.locals (G.handles.val v) (.whnf a b) :=
          Evidence.mono_locals hp2.ghost.locals hbEv
        have hEv2 : Evidence W G2.locals (G.handles.val v) (.asNat b bu.val) :=
          evidence_of_usable hbU hnatPost
        exact Evidence.asNat_of_whnf hEv1 hEv2

theorem nat_from_whnf_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf_loop.eq_body]
  intro G Δ en en' v succs a r hinv hNatRes hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf_loop.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some n =>
    obtain ⟨bu, hbu, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have haEq : a = .nat n.val := view_nat_value_spec hvw hRead ho
    subst haEq
    simp only [Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec, Result.ok.injEq] at hbu
    subst hbu
    refine ⟨G, EnginePost.refl hinv, n.val, rfl, fun _ _ _ => .asNatLit .whnfRefl⟩
  | none =>
    obtain ⟨v2, hv2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv2
    cases v2 with
    | Neutral hd sp =>
      cases hd with
      | Const c lvls cls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
          obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
          cases s with
          | inr p =>
            obtain ⟨rfl⟩ := Result.ok_injective hcall
            cases hbVal : b with
            | false => rw [hbVal] at hs; simp at hs
            | true =>
              rw [hbVal] at hs
              simp only [↓reduceIte] at hs
              split at hs
              · rename_i hsp0
                obtain ⟨bu, hbu, hs⟩ := bind_eq_ok hs
                cases Result.ok_injective hs
                simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec,
                  Result.ok.injEq] at hbu
                subst hbu
                have hcZero : W.known.nat_zero = some c := by
                  rw [hbVal] at hb
                  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
                  cases hkz : en.known.nat_zero with
                  | none => rw [hkz] at hb; simp at hb
                  | some z =>
                    rw [hkz] at hb
                    simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb
                    have hcz : c = z := of_decide_eq_true hb
                    rw [← hinv.world.known, hkz, hcz]
                have haShape : ∃ us, a = .neutral (.const c us .Constructor) [] := by
                  cases hRead with
                  | neutral hsv0 hhd0 hspR =>
                    rw [hsv] at hsv0; cases hsv0
                    cases hhd0 with
                    | const hlv =>
                      rw [hsp0] at hspR
                      have hnil : _ = [] := Reads.functional hspR (Reads.spine_zero hinv.cache.spines0)
                      exact ⟨_, by rw [hnil]⟩
                  | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
                    rw [hsv] at hsv0; cases hsv0
                obtain ⟨us, rfl⟩ := haShape
                refine ⟨G, EnginePost.refl hinv, 0, by simp, fun _ _ _ =>
                  .asNatZero .whnfRefl (hNatRes.1 c hcZero)⟩
              · simp at hs
          | inl u =>
            obtain ⟨b1, hb1, hcall⟩ := bind_eq_ok hcall
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            | true =>
              simp only [↓reduceIte] at hcall
              have hcSucc : W.known.nat_succ = some c := by
                unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb1
                cases hks : en.known.nat_succ with
                | none => rw [hks] at hb1; simp at hb1
                | some s0 =>
                  rw [hks] at hb1
                  simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb1
                  have hcs : c = s0 := of_decide_eq_true hb1
                  rw [← hinv.world.known, hks, hcs]
              obtain ⟨vw3, hvw3, hcall⟩ := bind_eq_ok hcall
              obtain ⟨len1, hlen1, hcall⟩ := bind_eq_ok hcall
              split at hcall
              · rename_i hlenEq1
                obtain ⟨succs1, hsuccs1, hcall⟩ := bind_eq_ok hcall
                have hsuccs1Val : succs1.val = succs.val + 1 := by
                  have hadd : UScalar.add succs 1#u64 = ok succs1 := hsuccs1
                  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
                  split at hadd
                  · cases Result.ok_injective hadd; rfl
                  · simp at hadd
                obtain ⟨slArgs, hslArgs, hcall⟩ := bind_eq_ok hcall
                obtain ⟨pred, hpred, hcall⟩ := bind_eq_ok hcall
                have haShape : ∃ us aPred, a = .neutral (.const c us .Constructor) [aPred] ∧
                    ReadsVal (EngineRd en) pred aPred ∧ UsableBy (G.handles.val v) (G.handles.val pred) := by
                  cases hRead with
                  | neutral hsv0 hhd0 hspR =>
                    rw [hsv] at hsv0; cases hsv0
                    cases hhd0 with
                    | const hlv =>
                      obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
                      have hvsLen : vs.length = 1 := by
                        have := view_spine_len_spec hvw3 hspH hlen1
                        rw [hlenEq1] at this
                        exact this.symm
                      have hslVal : slArgs.val = vs := view_args_spec hvw3 hspH hslArgs
                      cases vs with
                      | nil => simp at hvsLen
                      | cons p0 rest =>
                        cases rest with
                        | cons _ _ => simp at hvsLen
                        | nil =>
                          cases hfor with
                          | cons hpR hnil =>
                            cases hnil
                            have hp0Eq : pred = p0 := by
                              unfold Slice.index_usize at hpred
                              have h0 : slArgs[0#usize]? = some p0 := by
                                change slArgs.val[0]? = some p0
                                rw [hslVal]; rfl
                              rw [h0] at hpred
                              exact (Result.ok_injective hpred).symm
                            subst hp0Eq
                            have hUs : UsableBy (G.handles.val v) (G.handles.val pred) :=
                              (hinv.neuOrigin v _ sp [pred] hsv hspH).2 pred (by simp)
                            exact ⟨_, _, rfl, hpR, hUs⟩
                  | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
                    rw [hsv] at hsv0; cases hsv0
                obtain ⟨us, aPred, rfl, hPredR, hPredUs⟩ := haShape
                have hPredBel : aPred.Below en.d.val := by
                  cases hBel with
                  | neutral _ hargs => exact hargs aPred (by simp)
                have hPredAllow : (G.handles.val pred).Allows Δ := hPredUs Δ hAllow
                obtain ⟨⟨r1, self1⟩, hwhnf, hcall⟩ := bind_eq_ok hcall
                obtain ⟨G1, hp1, hwhnfPost⟩ := hc.whnf hinv hPredR hPredBel hPredAllow hwhnf
                cases r1 with
                | Err err =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G1, hp1, trivial⟩
                | Ok val =>
                  obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
                  have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hPredBel)
                  have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hPredAllow
                  obtain ⟨G2, hp2, hrecPost⟩ := hc.nat_from_whnf_loop hp1.inv hNatRes hbR hbBel hbAllow hcall
                  refine ⟨G2, hp1.trans hp2, ?_⟩
                  cases r with
                  | Err _ => trivial
                  | Ok opt =>
                    cases opt with
                    | none => trivial
                    | some bu =>
                      obtain ⟨k, hbuVal, hkEv⟩ := hrecPost
                      refine ⟨k + 1, by omega, ?_⟩
                      have hEvWhnf : Evidence W G2.locals (G.handles.val v) (.whnf aPred b) :=
                        evidence_of_usable hPredUs (Evidence.mono_locals hp2.ghost.locals hbEv)
                      have hEvAs : Evidence W G2.locals (G.handles.val v) (.asNat b k) :=
                        evidence_of_usable (LocalOrigin.Refines.trans hbU hPredUs) hkEv
                      have hEvPred := Evidence.asNat_of_whnf hEvWhnf hEvAs
                      intro Δ' hcur hAl
                      exact .asNatSucc .whnfRefl (hNatRes.2 c hcSucc) (hEvPred Δ' hcur hAl)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G, EnginePost.refl hinv, trivial⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩

theorem nat_from_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    AsNatSpec W (Proof.Core.nat_from_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf.eq_body]
  intro G Δ en en' v a r hinv hNatRes hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf.body] at hcall
  obtain ⟨G', hp, hpost⟩ := hc.nat_from_whnf_loop hinv hNatRes hRead hBel hAllow hcall
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok opt =>
    cases opt with
    | none => trivial
    | some bu =>
      obtain ⟨k, hbuVal, hkEv⟩ := hpost
      have hkEq : bu.val = k := by simpa using hbuVal
      simpa [hkEq] using hkEv

end Layered.Nbe.Physical
