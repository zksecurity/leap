import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 4: `step` + `step.closure` (`Proof.Core.step*`)

Proves `step_closure_step` and `step_step` on the 178-component `Proof.Core` block:
- `step`: non-neutral → `Ok none`; neutral with `s.red = STUCK` → `Ok none`;
  `s.red ≠ NONE, STUCK` → `CacheOK.red` hit; `s.red = NONE` → `charge_probe` +
  `guarded step.closure` + `Inv.setRed`, with uniform `EnginePost` on both `Ok` and `Err`.
- `step.closure`: `Var` → `Ok none`; `Local lid` → `LocalHeadOK` + `NeuOriginOK.of_local` +
  `eval ROOT` + `apply_spine` (`Derives.stepLocal`); `Proj` → `whnf` + `project` + `apply_spine`
  (`Derives.stepProj`); `Const` → `unfold` / `iota` / `quot` via `ValsClassOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem origin_join_refines_of_parts {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) :
    (a.join b).Refines o := by
  intro Δ' hΔ'
  have ha' := ha Δ' hΔ'
  have hb' := hb Δ' hΔ'
  exact (LocalOrigin.join_allows_refines ha' hb').1

private theorem origin_joinList_refines_of_parts {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) :
    (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines_of_parts (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

private theorem vec_index_mut_usize_spec' {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x y : α} {back : α → alloc.vec.Vec α}
    (hget : v.val[i.val]? = some x)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (y, back)) :
    y = x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hlt : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [hz, WP.spec_ok] at hsp
  have hget' : v.val[i.val]? = some z := by
    rw [List.getElem?_eq_getElem hlt, ← hsp]
  exact ⟨Option.some.inj (hget'.symm.trans hget), rfl⟩

/-- Physical-gate step theorem for `nbe.Engine.step.closure` on `Proof.Core`. -/
theorem step_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StepClosureSpec W
      (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once.eq_body]
  intro G Δ en en' hd sp v whnfFlag a r hinv hsv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once.body] at h
  cases hread with
  | neutral hv hh hspR =>
    rw [hsv] at hv; cases hv
    obtain ⟨hheadBel, hargsBel⟩ := CVal.Below.neutral_inv hbel
    obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
    have ⟨hGvEq, hargUs⟩ := hinv.neuOrigin v hd sp bvs hsv hbvs
    have hheadUs : UsableBy (G.handles.val v) (headOrigin G (EngineRd en) hd) :=
      hinv.neuOrigin.head_usable hsv hbvs
    have hheadAllow : (headOrigin G (EngineRd en) hd).Allows Δ := hheadUs Δ hallow
    have hargsAllow : ∀ u ∈ bvs, (G.handles.val u).Allows Δ := fun u hu => hargUs u hu Δ hallow
    cases hd with
    | Var _ _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | Local lid =>
      cases hh with
      | @loc _ info ty hinfo htyR =>
        simp only [lift, bind_ok] at h
        obtain ⟨li, hli, h⟩ := bind_eq_ok h
        have hgetL : en.s.locals.val[lid.val]? = some li := by
          have hg := vec_index_usize_eq hli
          rw [cast_u32_usize_val] at hg; exact hg
        rw [hinfo] at hgetL; cases hgetL
        cases hvalOpt : info.value with
        | none =>
          rw [hvalOpt] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | some value =>
          rw [hvalOpt] at h
          obtain ⟨c0, ty0, hty0, _, _, _, hheadOrig, hloc0⟩ := hinv.localHead lid info hinfo
          have htyEq : ty0 = ty := Reads.functional hty0 htyR
          subst ty0
          have hGvDep : G.handles.val v = .dependent c0 :=
            hinv.neuOrigin.of_local hsv hinfo hheadOrig hbvs
          have hc0Eq : Δ.context = c0 := by rw [hGvDep] at hallow; exact hallow
          obtain ⟨⟨r0, en1⟩, heval, h⟩ := bind_eq_ok h
          obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv (envRep_root_id hinv.cache.substRoots)
            CEnv.Below.root
            (by rw [hinv.cache.substRootsOrigin.1]; trivial) heval
          cases r0 with
          | Err e0 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, trivial⟩
          | Ok val =>
            obtain ⟨h0, hvalR, hsc0, hu0, hev0⟩ := hevOut
            have hrootOrig1 : G1.handles.env nbe.ROOT = .independent :=
              hp1.inv.cache.substRootsOrigin.1
            have hvalRefDep : (evalOrigin W Δ G1.handles nbe.ROOT value).Refines (.dependent c0) := by
              rw [← hc0Eq]
              exact evalOrigin_refines_dep (by rw [hrootOrig1]; trivial)
            have hvalUs : UsableBy (G.handles.val v) (G1.handles.val val) := by
              rw [hGvDep]; exact hu0.trans hvalRefDep
            have hvalAllow : (G1.handles.val val).Allows Δ := hvalUs Δ hallow
            have hargsUs1 : ∀ u ∈ bvs, UsableBy (G.handles.val v) (G1.handles.val u) := fun u hu => by
              rw [forall₂_valOrigin_eq hp1.ghost hforB u hu]
              exact hargUs u hu
            obtain ⟨⟨r1, en2⟩, has, h⟩ := bind_eq_ok h
            obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G2, hp2, hasOut⟩ := hc.apply_spine hp1.inv hvalR
              (hspR.mono hp1.ext) (hbvs.mono hp1.ext)
              (hsc0 _ CEnv.Below.root) (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
              hvalAllow (fun u hu => hargsUs1 u hu Δ hallow) has
            have hp12 := hp1.trans hp2
            cases r1 with
            | Err e0 =>
              unfold core.result.Result.map at hr2
              cases Result.ok_injective hr2
              exact ⟨G2, hp12, trivial⟩
            | Ok out =>
              unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr2
              simp only [bind_ok] at hr2
              cases Result.ok_injective hr2
              obtain ⟨vr, hvr, hscAS, huAS, hasEv⟩ := hasOut
              have hjoinRef : ((G1.handles.val val).join (LocalOrigin.joinList (bvs.map G1.handles.val))).Refines
                  (G.handles.val v) :=
                origin_join_refines_of_parts hvalUs
                  (origin_joinList_refines_of_parts (fun x hx => by
                    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                    exact hargsUs1 u hu))
              refine ⟨G2, hp12, vr, hvr, fun k hk => ?_, huAS.trans hjoinRef, ?_⟩
              · cases hk with
                | neutral _ hargsB =>
                  exact hscAS k ⟨hsc0 k CEnv.Below.root, hargsB⟩
              · intro Δ' hcur hΔ'
                have hc' : Δ'.context = c0 := by rw [hGvDep] at hΔ'; exact hΔ'
                have hlocΔ' : Δ'.locals lid.val = some ⟨info.index.val, ty, some value⟩ := by
                  rw [hcur lid.val, hc']
                  exact hp12.ghost.locals c0 lid.val _ (hvalOpt ▸ hloc0)
                have hev2 := Evidence.mono_locals hp2.ghost.locals hev0
                have hder1 := hev2 Δ' hcur (hvalRefDep Δ' hc')
                have hder2 := hasEv Δ' hcur (hjoinRef Δ' hΔ')
                exact .stepLocal hder1 hder2 hlocΔ'
    | Proj owner field recv =>
      cases hh with
      | proj hrecvR =>
        cases hheadBel with
        | proj hrecvBel =>
        have hrecvUs : UsableBy (G.handles.val v) (G.handles.val recv) := hheadUs
        have hrecvAllow : (G.handles.val recv).Allows Δ := hheadAllow
        obtain ⟨⟨r0, en1⟩, hwh, h0⟩ := bind_eq_ok h
        obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf
          hinv hrecvR hrecvBel hrecvAllow hwh
        cases r0 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
          exact ⟨G1, hp1, trivial⟩
        | Ok val =>
          obtain ⟨vrecv', hvalR, hscW, huW, hwhEv⟩ := hwhOut
          obtain ⟨b1, _, h1⟩ := bind_eq_ok h0
          obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
          cases s1 with
          | inr p =>
            have hpNone : p.2 = en1 ∧ p.1 = core.result.Result.Ok none := by
              split at hs1
              · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨b2, _, hs1⟩ := bind_eq_ok hs1
                split at hs1
                · cases Result.ok_injective hs1
                · have := Sum.inr.inj (Result.ok_injective hs1)
                  exact ⟨congrArg Prod.snd this.symm, congrArg Prod.fst this.symm⟩
              · cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            rw [hpNone.1, hpNone.2]
            exact ⟨G1, hp1, trivial⟩
          | inl en1' =>
            have hen1Eq : en1' = en1 := by
              split at hs1
              · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨b2, _, hs1⟩ := bind_eq_ok hs1
                split at hs1
                · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
                · cases Result.ok_injective hs1
              · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
            subst en1'
            obtain ⟨⟨r1, en2⟩, hproj, h3⟩ := bind_eq_ok h2
            obtain ⟨G2, hp2, hprojOut⟩ := hc.project hp1.inv hvalR
              (hp1.sameD.symm ▸ hscW _ hrecvBel) (huW Δ hrecvAllow) hproj
            have hp12 := hp1.trans hp2
            cases r1 with
            | Err e0 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h3)
              exact ⟨G2, hp12, trivial⟩
            | Ok val1 =>
              obtain ⟨vg, hval1R, hscP, huP, hprojEv⟩ := hprojOut
              obtain ⟨s2, hs2, h4⟩ := bind_eq_ok h3
              cases s2 with
              | inr p =>
                have hpNone : p.2 = en2 ∧ p.1 = core.result.Result.Ok none := by
                  split at hs2
                  · obtain ⟨b2, _, hs2⟩ := bind_eq_ok hs2
                    split at hs2
                    · have := Sum.inr.inj (Result.ok_injective hs2)
                      exact ⟨congrArg Prod.snd this.symm, congrArg Prod.fst this.symm⟩
                    · cases Result.ok_injective hs2
                  · cases Result.ok_injective hs2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
                rw [hpNone.1, hpNone.2]
                exact ⟨G2, hp12, trivial⟩
              | inl en2' =>
                have hen2Eq : en2' = en2 := by
                  split at hs2
                  · obtain ⟨b2, _, hs2⟩ := bind_eq_ok hs2
                    split at hs2
                    · cases Result.ok_injective hs2
                    · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
                  · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
                subst en2'
                have hval1Us : UsableBy (G.handles.val v) (G2.handles.val val1) :=
                  (huP.trans huW).trans hrecvUs
                have hargsUs2 : ∀ u ∈ bvs, UsableBy (G.handles.val v) (G2.handles.val u) := fun u hu => by
                  rw [forall₂_valOrigin_eq hp12.ghost hforB u hu]
                  exact hargUs u hu
                obtain ⟨⟨r2, en3⟩, has, h5⟩ := bind_eq_ok h4
                obtain ⟨G3, hp3, hasOut⟩ := hc.apply_spine hp2.inv hval1R
                  (hspR.mono hp12.ext) (hbvs.mono hp12.ext)
                  (hp12.sameD.symm ▸ hscP _ (hscW _ hrecvBel))
                  (fun a ha => hp12.sameD.symm ▸ hargsBel a ha)
                  (hval1Us Δ hallow)
                  (fun u hu => hargsUs2 u hu Δ hallow) has
                have hp13 := hp12.trans hp3
                cases r2 with
                | Err e0 =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
                  exact ⟨G3, hp13, trivial⟩
                | Ok val2 =>
                  obtain ⟨b2, _, h6⟩ := bind_eq_ok h5
                  obtain ⟨o, ho, h7⟩ := bind_eq_ok h6
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
                  cases b2 with
                  | false =>
                    unfold core.bool.Bool.then_some at ho
                    cases Result.ok_injective ho
                    exact ⟨G3, hp13, trivial⟩
                  | true =>
                    unfold core.bool.Bool.then_some at ho
                    cases Result.ok_injective ho
                    obtain ⟨vr, hvr, hscAS, huAS, hasEv⟩ := hasOut
                    have hjoinRef : ((G2.handles.val val1).join (LocalOrigin.joinList (bvs.map G2.handles.val))).Refines
                        (G.handles.val v) :=
                      origin_join_refines_of_parts hval1Us
                        (origin_joinList_refines_of_parts (fun x hx => by
                          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                          exact hargsUs2 u hu))
                    refine ⟨G3, hp13, vr, hvr, fun k hk => ?_, huAS.trans hjoinRef, ?_⟩
                    · cases hk with
                      | neutral hhB hargsB =>
                        cases hhB with
                        | proj hrecvB =>
                          exact hscAS k ⟨hscP k (hscW k hrecvB), hargsB⟩
                    · intro Δ' hcur hΔ'
                      have hwh3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hwhEv
                      have hproj3 := Evidence.mono_locals hp3.ghost.locals hprojEv
                      exact .stepProj
                        (hwh3 Δ' hcur (hrecvUs Δ' hΔ'))
                        (hproj3 Δ' hcur ((huW.trans hrecvUs) Δ' hΔ'))
                        (hasEv Δ' hcur (hjoinRef Δ' hΔ'))
    | Const n lvls c1 =>
      cases hh with
      | const hlvls =>
        have hGvConst : G.handles.val v = LocalOrigin.joinList (bvs.map G.handles.val) := by
          simpa [headOrigin, LocalOrigin.join_independent_left] using hGvEq
        have hfit : W.ClassFits n c1 := hinv.valsClass v (.Const n lvls c1) sp n lvls c1 hsv rfl
        cases c1 with
        | Definition =>
          have hcis : W.ClassIs n .Definition := by
            rcases hfit with heq | hne
            · exact ⟨heq.symm, fun h' => by cases h'⟩
            · cases hne
          unfold StepResult; rw [hGvConst]
          exact hc.unfold hinv hlvls hspR hbvs hargsBel hcis hargsAllow h
        | Recursor =>
          have hcis : W.ClassIs n .Recursor := by
            rcases hfit with heq | hne
            · exact ⟨heq.symm, fun h' => by cases h'⟩
            · cases hne
          unfold StepResult; rw [hGvConst]
          exact hc.iota hinv hlvls hspR hbvs hargsBel hcis hargsAllow h
        | QuotLift =>
          have hcis : W.ClassIs n .QuotLift := by
            rcases hfit with heq | hne
            · exact ⟨heq.symm, fun h' => by cases h'⟩
            · cases hne
          unfold StepResult; rw [hGvConst]
          exact hc.quot hinv hlvls hspR hbvs hargsBel (.inl rfl) hcis hargsAllow h
        | QuotInd =>
          have hcis : W.ClassIs n .QuotInd := by
            rcases hfit with heq | hne
            · exact ⟨heq.symm, fun h' => by cases h'⟩
            · cases hne
          unfold StepResult; rw [hGvConst]
          exact hc.quot hinv hlvls hspR hbvs hargsBel (.inr rfl) hcis hargsAllow h
        | Opaque | Inductive | Constructor | QuotMk =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
  | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
    rw [hsv] at hv; cases hv

/-- Physical-gate step theorem for `nbe.Engine.step` on `Proof.Core`. -/
theorem step_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StepSpec W (Proof.Core.step (Proof.Core.body fs)) := by
  rw [Proof.Core.step.eq_body]
  intro G Δ en en' v whnfFlag a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨slot, hget, hslVal, hsv⟩ := view_val_spec hvw hv2
  cases v2 with
  | Neutral head sp =>
    simp only [lift, bind_ok] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : s = slot := by
      have hg := vec_index_usize_eq hs
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst hsEq
    split at h
    · -- `s.red = 4294967295#u32` (`nbe.NONE`): compute via `charge_probe` + `guarded step.closure`
      obtain ⟨⟨r0, self1⟩, hcp, h⟩ := bind_eq_ok h
      have hp1 : EnginePost W G Δ en self1 G := charge_probe_spec hinv hcp
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, hp1, trivial⟩
      | Ok _ =>
        obtain ⟨⟨r1, self2⟩, hguard, h⟩ := bind_eq_ok h
        have hstepRes : StepResult W G Δ self1 self2 v a r1 := by
          rcases guarded_spec hp1.inv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
          · exact ⟨G, hp, trivial⟩
          · have hpA : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
              hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
            obtain ⟨G2, hpB, hres⟩ := hc.step_c
              hinv1 (hp1.ext.vals v _ hsv) (hread.mono hp1.ext) (hp1.sameD.symm ▸ hbel) hallow hcall
            have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
              hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
            refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
            cases r1 with
            | Err _ => trivial
            | Ok opt => exact hres
        obtain ⟨G2, hp2, hres2⟩ := hstepRes
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok opt =>
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          obtain ⟨⟨s1, back⟩, hidx, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hi1Eq : i1 = STUCK_VAL := by rw [nbe_stuck_eq] at hi1; exact (Result.ok_injective hi1).symm
          subst hi1Eq
          have hslot2 : ∃ sl2, self2.s.vals.val[v.val]? = some sl2 := by
            have hsv2 := hp12.ext.vals v _ hsv
            unfold Rd.slotVal at hsv2
            cases hg2 : self2.s.vals.val[v.val]? with
            | none => simp [hg2] at hsv2
            | some sl2 => exact ⟨sl2, rfl⟩
          obtain ⟨sl2, hget2⟩ := hslot2
          have hiVal : (UScalar.cast .Usize v).val = v.val := cast_u32_usize_val v
          obtain ⟨hs1Eq, rfl⟩ := vec_index_mut_usize_spec' (hiVal ▸ hget2) hidx
          rw [hs1Eq]
          have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.vals v _ hsv
          cases opt with
          | none =>
            unfold core.option.Option.map_or at hi2
            have hi2Eq : i2 = STUCK_VAL := (Result.ok_injective hi2).symm
            subst hi2Eq
            have hp3 := hp2.inv.setRed hget2 (fun _ hneSt => absurd rfl hneSt)
            exact ⟨G2, hp12.trans hp3, trivial⟩
          | some out =>
            unfold core.option.Option.map_or
              nbe.Engine.step.closure_1.Insts.CoreOpsFunctionFnOnceTupleVU32
              nbe.Engine.step.closure_1.Insts.CoreOpsFunctionFnOnceTupleVU32.call_once at hi2
            have hi2Eq : i2 = out := (Result.ok_injective hi2).symm
            subst hi2Eq
            obtain ⟨b, hbR, hsc, hu, hev⟩ := hres2
            have hp3 := hp2.inv.setRed hget2 (fun _ _ =>
              ⟨a, b, hread.mono hp12.ext, hbR, hsc, hvOrig2.symm ▸ hu, hvOrig2.symm ▸ hev⟩)
            exact ⟨G2, hp12.trans hp3, b, hbR.mono hp3.ext, hsc, hu, hev⟩
    · -- `s.red = 4294967294#u32` (`STUCK_VAL`): known stuck
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    · -- `s.red ≠ NONE, STUCK`: cache hit via `CacheOK.red`
      rename_i hne1 hne2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hneNone : s.red ≠ nbe.NONE := fun heq => hne1 (heq.trans nbe_none_val)
      have hneStuck : s.red ≠ STUCK_VAL := fun heq => hne2 heq
      obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.red v s hget hneNone hneStuck
      have haEq : a0 = a := Reads.functional ha0 hread
      subst haEq
      exact ⟨G, EnginePost.refl hinv, b0, hb0, hsc0, hu0, hev0⟩
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, trivial⟩

end Layered.Nbe.Physical
