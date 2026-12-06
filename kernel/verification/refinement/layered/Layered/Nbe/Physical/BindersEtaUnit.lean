import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE

/-!
# Batch E (3/4): Binders, Eta, Structure Eta, and Unit Conversion Step Proofs

Proves the `Proof.Core.body` step theorems for the 12 binder/eta/unit components of `Proof.Core`:
1. `conv_pis_loop_step` (`ConvPisLoopSpec`)
2. `conv_pis_closure_step` (`ConvPisClosureSpec`)
3. `conv_pis_step` (`ConvPisSpec`)
4. `body_type_step` (`BodyTypeSpec`)
5. `conv_lambdas_loop_step` (`ConvLambdasLoopSpec`)
6. `conv_lambdas_closure_step` (`ConvLambdasClosureSpec`)
7. `conv_lambdas_step` (`ConvLambdasSpec`)
8. `conv_eta_closure_step` (`ConvEtaClosureSpec`)
9. `conv_eta_step` (`ConvEtaSpec`)
10. `conv_structure_eta_loop_step` (`ConvStructureEtaLoopSpec`)
11. `conv_structure_eta_step` (`ConvTypesSpec`)
12. `conv_unit_step` (`ConvTypesSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

open Kernel.nbe
open Layered.Nbe

/-! ### Local Helpers -/

private theorem withD_rd (en : nbe.Engine) (d' : U32) :
    EngineRd { en with d := d' } = EngineRd en := rfl

private theorem EnginePost.trans_withD {W G Δ G1 G2} {en e1 e2 : nbe.Engine} {d1 : U32}
    (h1 : EnginePost W G Δ en e1 G1)
    (h2 : EnginePost W G1 Δ { e1 with d := d1 } e2 G2) :
    EnginePost W G Δ en { e2 with d := en.d } G2 :=
  { inv := Inv.withD h2.inv en.d
    ext := h1.ext.trans h2.ext
    ghost := h1.ghost.trans h2.ghost h1.ext
    sameEnv := h2.sameEnv.trans h1.sameEnv
    sameT := h2.sameT.trans h1.sameT
    sameNodes := h2.sameNodes.trans h1.sameNodes
    sameMeta := h2.sameMeta.trans h1.sameMeta
    sameKnown := h2.sameKnown.trans h1.sameKnown
    sameLocalsVec := h2.sameLocalsVec.trans h1.sameLocalsVec
    sameContext := h2.sameContext.trans h1.sameContext
    sameGeneration := h2.sameGeneration.trans h1.sameGeneration
    sameParams := h2.sameParams.trans h1.sameParams
    sameScope := h2.sameScope.trans h1.sameScope
    sameUnsafe := h2.sameUnsafe.trans h1.sameUnsafe
    sameSynContext := h2.sameSynContext.trans h1.sameSynContext
    sameD := rfl }

private theorem EnginePost.withD_self {W G Δ G1} {en e1 : nbe.Engine}
    (h1 : EnginePost W G Δ en e1 G1) :
    EnginePost W G Δ en { e1 with d := en.d } G1 := by
  have heq : { e1 with d := en.d } = e1 := by
    have hd := h1.sameD
    cases e1; simp_all
  rw [heq]; exact h1

private theorem u32_add1_val_be {d d1 : U32} (h : (d + 1#u32 : Result U32) = ok d1) :
    d1.val = d.val + 1 := by
  have h1 : UScalar.add d 1#u32 = ok d1 := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h1
  split at h1
  · cases Result.ok_injective h1; rfl
  · simp at h1

private theorem usize_add_val_be {a b c : Usize} (h : (a + b : Result Usize) = ok c) :
    c.val = a.val + b.val := by
  have h1 : UScalar.add a b = ok c := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h1
  split at h1
  · cases Result.ok_injective h1; rfl
  · simp at h1

private theorem usize_cast_u32_val_be (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem u32_cast_usize_val_be {f : Usize} (hf : f.val < 2 ^ 32) :
    (UScalar.cast .U32 f).val = f.val := by
  change (BitVec.setWidth 32 f.bv).toNat = f.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hf

private theorem vec_index_usize_be {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem range_next_usize_be {iter iter1 : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1)) :
    (o = none ∧ iter.start.val ≥ iter.«end».val) ∨
    (o = some iter.start ∧ iter.start.val < iter.«end».val ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.«end» = iter.«end») := by
  have hs := range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨ho, hlt, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, _⟩ := hs.2 hge
    exact .inl ⟨ho, hge⟩

private theorem LocalTable.Grows.refl (L : LocalTable) : LocalTable.Grows L L :=
  fun _ _ _ h => h

private theorem LocalTable.Grows.trans {L1 L2 L3 : LocalTable}
    (h12 : LocalTable.Grows L1 L2) (h23 : LocalTable.Grows L2 L3) :
    LocalTable.Grows L1 L3 :=
  fun c i l h => h23 c i l (h12 c i l h)

private theorem origin_allows_rescope {o : LocalOrigin} {Δ : Ctx} {ps sc u pa}
    (h : o.Allows Δ) : o.Allows (Δ.rescope ps sc u pa) := by
  cases o <;> exact h

private theorem v_eq_iff_be {x y : nbe.V} {b : Bool}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq x y = ok b) : b = true ↔ x = y := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  cases Result.ok_injective h
  exact decide_eq_true_iff

private theorem v_ne_iff_be {x y : nbe.V} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default nbe.V.Insts.CoreCmpPartialEqV x y = ok b) :
    b = true ↔ x ≠ y := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hiff := v_eq_iff_be hb0
  cases b0 with
  | true =>
    have hEq : x = y := hiff.mp rfl
    subst hEq
    simp
  | false =>
    have hNe : x ≠ y := fun heq => by cases hiff.mpr heq
    simp [hNe]

private theorem evalOrigin_refines_join_be {W : World} {Δ : Ctx} {H : Handles}
    {f a : nbe.V} {env1 env2 : nbe.EnvId} {body : U32}
    (hallowF : (H.val f).Allows Δ) (hallowA : (H.val a).Allows Δ)
    (hlamUs : UsableBy (H.val f) (H.env env1))
    (hlamFree : HasFree W body → ∃ c, H.val f = .dependent c)
    (henv2 : UsableBy ((H.env env1).join (H.val a)) (H.env env2)) :
    (evalOrigin W Δ H env2 body).Refines ((H.val f).join (H.val a)) := by
  intro Δ' hΔ'
  have hfa := LocalOrigin.join_allows_refines hallowF hallowA
  have hF' : (H.val f).Allows Δ' := hfa.2.1 Δ' hΔ'
  have hA' : (H.val a).Allows Δ' := hfa.2.2 Δ' hΔ'
  unfold evalOrigin
  by_cases hfree : HasFree W body
  · simp only [hfree, ↓reduceIte]
    obtain ⟨c, hfc⟩ := hlamFree hfree
    have hcΔ : Δ.context = c := by rw [hfc] at hallowF; exact hallowF
    have hcΔ' : Δ'.context = c := by rw [hfc] at hF'; exact hF'
    change Δ'.context = Δ.context
    omega
  · simp only [hfree, ↓reduceIte]
    have he1A' : ((H.env env1).join (H.val a)).Allows Δ' :=
      (LocalOrigin.join_allows_refines (hlamUs Δ' hF') hA').1
    exact henv2 Δ' he1A'

private theorem neu_spine_info_be {W G Δ} {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head}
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
    obtain ⟨_, huVs⟩ := hinv.neuOrigin v hd sp vs hslot hvsH
    refine ⟨vs, hvsH, hfor, huVs, fun k hB a ha => ?_⟩
    cases hB with | neutral _ hargs => exact hargs a ha

private theorem spine_handles_get_be {R : Rd} {sp : U32} {spRec : nbe.Spine} {vs : List nbe.V}
    (hsp : R.s.spines.val[sp.val]? = some spRec)
    (hH : SpineHandles R sp vs) :
    vs.length = spRec.len.val ∧
    ∀ j < spRec.len.val, R.s.spine_args.val[spRec.start.val + j]? = vs[j]? := by
  obtain ⟨nd', hsp', hlen, hget⟩ := hH
  rw [hsp] at hsp'; cases hsp'
  exact ⟨hlen, fun j hj => by
    have hj' : j < vs.length := hlen.symm ▸ hj
    rw [List.getElem?_eq_getElem hj']; exact hget j hj'⟩

private theorem forall₂_mem_reads_be {R : Rd} {vs : List nbe.V} {vals : List CVal}
    (hfor : List.Forall₂ (ReadsVal R) vs vals) {u : nbe.V} (hu : u ∈ vs) :
    ∃ a, ReadsVal R u a := by
  induction hfor with
  | nil => cases hu
  | cons hr _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, hr⟩
    · exact ih hu'

private theorem forall₂_getElem_be {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (hfor : List.Forall₂ P xs ys) {i : Nat} {x : α} {y : β}
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : P x y := by
  induction hfor generalizing i with
  | nil => simp at hx
  | cons hxy _ ih =>
    cases i with
    | zero => simp at hx hy; subst hx; subst hy; exact hxy
    | succ i' => simp at hx hy; exact ih hx hy

private theorem derives_lift_locals_be {W} {L1 L2 : LocalTable} {Δ : Ctx} {f : Form}
    (hL : LocalTable.Grows L1 L2) (hcur : FrameCurrent Δ L2)
    (hd : Derives W { Δ with locals := L1 Δ.context } f) :
    Derives W Δ f := by
  have h1 := hd.mono_locals (L' := Δ.locals) (fun i l hl => by rw [hcur i]; exact hL Δ.context i l hl)
  exact h1

private theorem conv_ev_mono_be {W} {L1 L2 : LocalTable} {o : LocalOrigin} {a b : CVal}
    (hL : LocalTable.Grows L1 L2) (hev : ConversionEvidence W L1 o a b) :
    ConversionEvidence W L2 o a b := fun Δ hcur hal => by
  have h0 := hev { Δ with locals := L1 Δ.context } (fun _ => rfl) (by cases o <;> exact hal)
  exact h0.imp (derives_lift_locals_be hL hcur) (derives_lift_locals_be hL hcur)

private theorem scoped_evidence_mono_be {W G1 G2} {o1 o2 : LocalOrigin} {sc : Nat} {f : Form}
    (hL : LocalTable.Grows G1.locals G2.locals)
    (hS : ∀ s info, G1.scopes s = some info → G2.scopes s = some info)
    (href : o1.Refines o2)
    (hev : ScopedEvidence W G1 o1 sc f) :
    ScopedEvidence W G2 o2 sc f := by
  obtain ⟨info, hinfo, hder⟩ := hev
  refine ⟨info, hS sc info hinfo, fun Δ hcur hp hsc hu hpa hal => ?_⟩
  have h0 := hder { Δ with locals := G1.locals Δ.context } (fun _ => rfl) hp hsc hu hpa
    (by have := href Δ hal; cases o1 <;> exact this)
  exact derives_lift_locals_be hL hcur h0

/-! ### 1. `conv_pis_loop` -/

theorem conv_pis_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvPisLoopSpec W
      (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop
        (Proof.Core.body fs)) := by
  unfold ConvPisLoopSpec
  intro G Δ v v1 v' v1' en en' i ax ay r hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hvv1 : v = v1 := (v_eq_iff_be hb).mp rfl
    subst hvv1
    have hEq : ax = ay := Reads.functional hvR hv1R
    subst hEq
    exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, hsc, h2⟩ := bind_eq_ok h
    obtain ⟨he1Eq, hscSound⟩ := Inv.of_same_closure hinv hvR hv1R hsc
    rw [he1Eq] at h2
    cases rSc with
    | Err eSc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      exact ⟨G, (EnginePost.refl hinv).withD_self, trivial⟩
    | Ok bSc =>
      cases bSc with
      | true =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
        have hSame : SameClosure W ax ay := hscSound rfl
        exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl (.convCong (.congClosure hSame))⟩
      | false =>
        obtain ⟨i1, _, h2⟩ := bind_eq_ok h2
        obtain ⟨i2, _, h2⟩ := bind_eq_ok h2
        split at h2
        · obtain ⟨_, _, h2⟩ := bind_eq_ok h2
          obtain ⟨_, _, h2⟩ := bind_eq_ok h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
          exact ⟨G, (EnginePost.refl hinv).withD_self, trivial⟩
        · obtain ⟨⟨r1, e2⟩, hld1, h2⟩ := bind_eq_ok h2
          obtain ⟨G2, hp2, hld1Post⟩ := ih.lam_domain hinv hvR (.inr hpiX) haxB hvA hld1
          cases r1 with
          | Err eErr =>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact ⟨G2, hp2.withD_self, trivial⟩
          | Ok val1 =>
            obtain ⟨dx, hdxR, hdxSc, hdxUs, hdxEv⟩ := hld1Post
            have hv1R2 : ReadsVal (EngineRd e2) v1 ay := hv1R.mono hp2.ext
            have hGv1_2 : G2.handles.val v1 = G.handles.val v1 := hp2.ghost.valOrigin hv1R
            obtain ⟨⟨r2, e3⟩, hld2, h2⟩ := bind_eq_ok h2
            obtain ⟨G3, hp3, hld2Post⟩ := ih.lam_domain hp2.inv hv1R2 (.inr hpiY)
              (hp2.sameD.symm ▸ hayB) (hGv1_2.symm ▸ hv1A) hld2
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err eErr =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨G3, hp23.withD_self, trivial⟩
            | Ok val2 =>
              obtain ⟨dy, hdyR, hdySc, hdyUs, hdyEv⟩ := hld2Post
              rw [hGv1_2] at hdyUs hdyEv
              obtain ⟨bNe, hbNe, h2⟩ := bind_eq_ok h2
              obtain ⟨s, hs, h2⟩ := bind_eq_ok h2
              let oJoin := (G.handles.val v).join (G.handles.val v1)
              obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
              have hdxR3 : ReadsVal (EngineRd e3) val1 dx := hdxR.mono hp3.ext
              have hGval1_3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hdxR
              have hsSpec :
                  (∀ e4, s = .inl e4 →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧
                      ConversionEvidence W G4.locals oJoin dx dy) ∧
                  (∀ r' v'1 v'2 e4, s = .inr (r', v'1, v'2, e4) →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧ (∀ b', r' = .Ok b' → b' = false)) := by
                cases bNe with
                | false =>
                  cases Result.ok_injective hs
                  have hvalEq : val1 = val2 := by
                    by_contra hne
                    have := (v_ne_iff_be hbNe).mpr hne
                    cases this
                  subst hvalEq
                  have hdEq : dx = dy := Reads.functional hdxR3 hdyR
                  subst hdEq
                  exact ⟨(fun e4 hc => by cases hc; exact ⟨G3, EnginePost.refl hp3.inv, fun _ _ _ => .inl .convRefl⟩),
                    (fun _ _ _ _ hc => by cases hc)⟩
                | true =>
                  obtain ⟨⟨r3, e4⟩, hconv, hs⟩ := bind_eq_ok hs
                  obtain ⟨G4, hp4, hconvPost⟩ := ih.conv hp3.inv hdxR3 hdyR
                    (hp23.sameD.symm ▸ hdxSc en.d.val haxB)
                    (hp23.sameD.symm ▸ hdySc en.d.val hayB)
                    (hGval1_3.symm ▸ hdxUs Δ hvA) (hdyUs Δ hv1A) hconv
                  cases r3 with
                  | Err eErr =>
                    cases Result.ok_injective hs
                    exact ⟨(fun _ hc => by cases hc),
                      (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, fun _ hok => by cases hok⟩)⟩
                  | Ok b3 =>
                    cases b3 with
                    | false =>
                      cases Result.ok_injective hs
                      exact ⟨(fun _ hc => by cases hc),
                        (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, fun _ hok => by cases hok; rfl⟩)⟩
                    | true =>
                      cases Result.ok_injective hs
                      refine ⟨fun _ hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
                      cases hc
                      have hconvEv := hconvPost rfl
                      have hRef : ((G3.handles.val val1).join (G3.handles.val val2)).Refines oJoin := by
                        intro Δ' hal'
                        have hA1 : (G3.handles.val val1).Allows Δ' :=
                          hGval1_3.symm ▸ hdxUs Δ' (huV Δ' hal')
                        have hA2 : (G3.handles.val val2).Allows Δ' := hdyUs Δ' (huV1 Δ' hal')
                        exact (LocalOrigin.join_allows_refines hA1 hA2).1
                      exact ⟨G4, hp4, fun Δ' hcur hal' => hconvEv Δ' hcur (hRef Δ' hal')⟩
              cases s with
              | inr t =>
                rcases t with ⟨r', v'1, v'2, e4⟩
                obtain ⟨G4, hp4, hfalse⟩ := hsSpec.2 r' v'1 v'2 e4 rfl
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                refine ⟨G4, (hp23.trans hp4).withD_self, ?_⟩
                cases r' with
                | Err _ => trivial
                | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
              | inl e4 =>
                obtain ⟨G4, hp4, hdomConv⟩ := hsSpec.1 e4 rfl
                have hp14 := hp23.trans hp4
                have hvR4 : ReadsVal (EngineRd e4) v ax := hvR.mono hp14.ext
                have hv1R4 : ReadsVal (EngineRd e4) v1 ay := hv1R.mono hp14.ext
                have hdxR4 : ReadsVal (EngineRd e4) val1 dx := hdxR3.mono hp4.ext
                have hGv4 : G4.handles.val v = G.handles.val v := hp14.ghost.valOrigin hvR
                have hGv1_4 : G4.handles.val v1 = G.handles.val v1 := hp14.ghost.valOrigin hv1R
                have hGval1_4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hdxR3).trans hGval1_3
                obtain ⟨⟨b2, e5⟩, hbu1, h2⟩ := bind_eq_ok h2
                obtain ⟨he5Eq, hbu1Av⟩ := binds_unused_spec hp14.inv hvR4 hbu1
                rw [he5Eq] at h2
                obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h2
                obtain ⟨⟨e6, v2⟩, he6v2, h2⟩ := bind_eq_ok h2
                have hs1Spec :
                    (∀ e7, s1 = .inl e7 → e7 = e4) ∧
                    (∀ e7 vU, s1 = .inr (e7, vU) → e7 = e4 ∧ vU = nbe.UNUSED ∧ PiAvoids W ax ∧ PiAvoids W ay) := by
                  cases b2 with
                  | false =>
                    cases Result.ok_injective hs1
                    exact ⟨fun _ hc => by cases hc; rfl, fun _ _ hc => by cases hc⟩
                  | true =>
                    obtain ⟨⟨b3, e5'⟩, hbu2, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨he5'Eq, hbu2Av⟩ := binds_unused_spec hp14.inv hv1R4 hbu2
                    rw [he5'Eq] at hs1
                    cases b3 with
                    | false =>
                      cases Result.ok_injective hs1
                      exact ⟨fun _ hc => by cases hc; rfl, fun _ _ hc => by cases hc⟩
                    | true =>
                      cases Result.ok_injective hs1
                      exact ⟨(fun _ hc => by cases hc),
                        (fun _ _ hc => by cases hc; exact ⟨rfl, rfl, hbu1Av rfl, hbu2Av rfl⟩)⟩
                -- Unify `e6` and `v2` into one shared post-setup statement!
                have hSetup :
                    ∃ G5 e5Base va,
                      EnginePost W G4 Δ e4 e5Base G5 ∧
                      e6 = { e5Base with d := e6.d } ∧
                      ReadsVal (EngineRd e6) v2 va ∧
                      ax.Below e6.d.val ∧ ay.Below e6.d.val ∧ va.Below e6.d.val ∧
                      UsableBy oJoin (G5.handles.val v2) ∧
                      ((va = .unused ∧ PiAvoids W ax ∧ PiAvoids W ay) ∨
                       va = .rigidVar en.d.val dx) := by
                  cases s1 with
                  | inr p =>
                    rcases p with ⟨e7, vU⟩
                    obtain ⟨he7Eq, rfl, hAvX, hAvY⟩ := hs1Spec.2 e7 vU rfl
                    rw [he7Eq] at he6v2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he6v2)
                    have hUnR : ReadsVal (EngineRd e4) nbe.UNUSED .unused :=
                      .unused hp14.inv.extra.unused0.1
                    refine ⟨G4, e4, .unused, EnginePost.refl hp14.inv, rfl, hUnR,
                      hp14.sameD.symm ▸ haxB, hp14.sameD.symm ▸ hayB, .unused, ?_, .inl ⟨rfl, hAvX, hAvY⟩⟩
                    rw [hp14.inv.extra.unused0.2]; intro _ _; trivial
                  | inl e7 =>
                    have he7Eq := hs1Spec.1 e7 rfl
                    subst he7Eq
                    obtain ⟨⟨v3, e8⟩, hfr, he6v2⟩ := bind_eq_ok he6v2
                    obtain ⟨G5, hp5, hv3R, hG5v3⟩ := Inv.of_fresh hp14.inv hdxR4 hfr
                    obtain ⟨i3, hi3, he6v2⟩ := bind_eq_ok he6v2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he6v2)
                    have hi3Val : i3.val = en.d.val + 1 := by
                      rw [u32_add1_val_be hi3, hp5.sameD, hp14.sameD]
                    have hv3R' : ReadsVal (EngineRd { e8 with d := i3 }) v3 (.rigidVar en.d.val dx) := by
                      simpa [withD_rd, hp14.sameD] using hv3R
                    have hle : en.d.val ≤ i3.val := by omega
                    have hdxB : dx.Below en.d.val := hdxSc en.d.val haxB
                    refine ⟨G5, e8, .rigidVar en.d.val dx, hp5, rfl, hv3R',
                      CVal.Below.mono hle haxB, CVal.Below.mono hle hayB,
                      .neutral (.rigid (by change en.d.val < i3.val; omega) (CVal.Below.mono hle hdxB))
                        (fun _ hm => by cases hm),
                      ?_, .inr rfl⟩
                    rw [hG5v3, hGval1_4]
                    exact hdxUs.trans huV
                obtain ⟨G5, e5Base, va, hp5, he6Eq, hv2R, haxB6, hayB6, hvaB6, hv2Us, hvaCase⟩ := hSetup
                have hp15 := hp14.trans hp5
                have hinv6 : Inv W G5 Δ e6 := by rw [he6Eq]; exact Inv.withD hp5.inv e6.d
                have hvR6 : ReadsVal (EngineRd e6) v ax := by
                  rw [he6Eq, withD_rd]; exact hvR.mono hp15.ext
                have hv1R6 : ReadsVal (EngineRd e6) v1 ay := by
                  rw [he6Eq, withD_rd]; exact hv1R.mono hp15.ext
                have hGv5 : G5.handles.val v = G.handles.val v := hp15.ghost.valOrigin hvR
                have hGv1_5 : G5.handles.val v1 = G.handles.val v1 := hp15.ghost.valOrigin hv1R
                have htrans_e6 : ∀ {G' eEnd},
                    EnginePost W G5 Δ e6 eEnd G' →
                    EnginePost W G Δ en { eEnd with d := en.d } G' := fun hpEnd => by
                  rw [he6Eq] at hpEnd
                  exact hp15.trans_withD hpEnd
                obtain ⟨⟨r3, e7⟩, hinst1, h2⟩ := bind_eq_ok h2
                obtain ⟨G6, hp6, hinst1Post⟩ := ih.instantiate hinv6 hvR6 hpiX hv2R
                  haxB6 hvaB6 (hGv5.symm ▸ hvA) (hv2Us Δ hoJoinA) hinst1
                cases r3 with
                | Err eErr =>
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                  exact ⟨G6, htrans_e6 hp6, trivial⟩
                | Ok val3 =>
                  obtain ⟨bx, hbxR, hbxSc, hbxUs, hbxEv⟩ := hinst1Post
                  rw [hGv5] at hbxUs hbxEv
                  have hv1R7 : ReadsVal (EngineRd e7) v1 ay := hv1R6.mono hp6.ext
                  have hv2R7 : ReadsVal (EngineRd e7) v2 va := hv2R.mono hp6.ext
                  have hGv1_6 : G6.handles.val v1 = G.handles.val v1 :=
                    (hp6.ghost.valOrigin hv1R6).trans hGv1_5
                  have hGv2_6 : G6.handles.val v2 = G5.handles.val v2 := hp6.ghost.valOrigin hv2R
                  obtain ⟨⟨r4, e8⟩, hinst2, h2⟩ := bind_eq_ok h2
                  obtain ⟨G7, hp7, hinst2Post⟩ := ih.instantiate hp6.inv hv1R7 hpiY hv2R7
                    (hp6.sameD.symm ▸ hayB6) (hp6.sameD.symm ▸ hvaB6)
                    (hGv1_6.symm ▸ hv1A) (hGv2_6.symm ▸ hv2Us Δ hoJoinA) hinst2
                  have hp67 := hp6.trans hp7
                  cases r4 with
                  | Err eErr =>
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                    exact ⟨G7, htrans_e6 hp67, trivial⟩
                  | Ok val4 =>
                    obtain ⟨by', hbyR, hbySc, hbyUs, hbyEv⟩ := hinst2Post
                    rw [hGv1_6, hGv2_6] at hbyUs hbyEv
                    have hbxR8 : ReadsVal (EngineRd e8) val3 bx := hbxR.mono hp7.ext
                    have hGval3_7 : G7.handles.val val3 = G6.handles.val val3 := hp7.ghost.valOrigin hbxR
                    have hval3Us : UsableBy oJoin (G7.handles.val val3) := by
                      rw [hGval3_7]
                      intro Δ' hal'
                      exact hbxUs Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                    have hval4Us : UsableBy oJoin (G7.handles.val val4) := by
                      intro Δ' hal'
                      exact hbyUs Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                    have hbxB8 : bx.Below e8.d.val := hp67.sameD.symm ▸ hbxSc e6.d.val ⟨haxB6, hvaB6⟩
                    have hbyB8 : by'.Below e8.d.val := hp67.sameD.symm ▸ hbySc e6.d.val ⟨hayB6, hvaB6⟩
                    obtain ⟨vw8, hvw8, h2⟩ := bind_eq_ok h2
                    obtain ⟨b3, hb3, h2⟩ := bind_eq_ok h2
                    -- Both the recursive `conv_pis_loop` branch and the fallback `conv` branch yield the same postcondition!
                    have hBodyRes :
                        ∃ G', EnginePost W G7 Δ e8 { en' with d := e8.d } G' ∧
                          (r = .Ok true → ConversionEvidence W G'.locals oJoin bx by') := by
                      have hRefBody : ((G7.handles.val val3).join (G7.handles.val val4)).Refines oJoin := by
                        intro Δ' hal'
                        exact (LocalOrigin.join_allows_refines (hval3Us Δ' hal') (hval4Us Δ' hal')).1
                      have hConvCase :
                          ∀ (hconv : (do let (r5, e9) ← Proof.Core.conv fs e8 val3 val4; ok (r5, val3, val4, e9)) = ok (r, v', v1', en')),
                          ∃ G', EnginePost W G7 Δ e8 { en' with d := e8.d } G' ∧
                            (r = .Ok true → ConversionEvidence W G'.locals oJoin bx by') := fun hconv => by
                        obtain ⟨⟨r5, e9⟩, hcv, hrest⟩ := bind_eq_ok hconv
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
                        obtain ⟨G8, hp8, hcvPost⟩ := ih.conv hp7.inv hbxR8 hbyR hbxB8 hbyB8
                          (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) hcv
                        refine ⟨G8, hp8.withD_self, fun hok => ?_⟩
                        subst hok
                        intro Δ' hcur hal'
                        exact hcvPost rfl Δ' hcur (hRefBody Δ' hal')
                      cases b3 with
                      | false => exact hConvCase h2
                      | true =>
                        obtain ⟨b4, hb4, h2⟩ := bind_eq_ok h2
                        cases b4 with
                        | false => exact hConvCase h2
                        | true =>
                          have hpiBx : IsPi bx := (view_is_pi_spec hvw8 hbxR8 hb3).mp rfl
                          have hpiBy : IsPi by' := (view_is_pi_spec hvw8 hbyR hb4).mp rfl
                          obtain ⟨G8, hp8, hrecPost⟩ := ih.conv_pis_loop hp7.inv hbxR8 hbyR
                            hpiBx hpiBy hbxB8 hbyB8 (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) h2
                          refine ⟨G8, hp8, fun hok => ?_⟩
                          subst hok
                          intro Δ' hcur hal'
                          exact hrecPost rfl Δ' hcur (hRefBody Δ' hal')
                    obtain ⟨G8, hp8, hBodyConv⟩ := hBodyRes
                    have hp68 : EnginePost W G5 Δ e6 { en' with d := e6.d } G8 := by
                      have hp68' := hp67.trans hp8
                      have hdeq2 : { en' with d := e8.d } = { en' with d := e6.d } := by
                        congr 1; exact hp67.sameD
                      rw [← hdeq2]; exact hp68'
                    have hpFinal : EnginePost W G Δ en { en' with d := en.d } G8 := by
                      have h1 := htrans_e6 hp68
                      simpa using h1
                    refine ⟨G8, hpFinal, ?_⟩
                    cases r with
                    | Err _ => trivial
                    | Ok bRes =>
                      intro hbRes Δ' hcur hal'
                      have hL4to8 : LocalTable.Grows G4.locals G8.locals :=
                        LocalTable.Grows.trans hp5.ghost.locals
                          (LocalTable.Grows.trans hp67.ghost.locals hp8.ghost.locals)
                      have hdomX' := (Evidence.mono_locals
                        (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hL4to8)) hdxEv)
                        Δ' hcur (huV Δ' hal')
                      have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hL4to8) hdyEv)
                        Δ' hcur (huV1 Δ' hal')
                      have hdomC' := conv_ev_mono_be hL4to8 hdomConv Δ' hcur hal'
                      have hinstX' := (Evidence.mono_locals (LocalTable.Grows.trans hp7.ghost.locals hp8.ghost.locals) hbxEv)
                        Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                      have hinstY' := (Evidence.mono_locals hp8.ghost.locals hbyEv)
                        Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                      have hbodyC' := hBodyConv (by rw [hbRes]) Δ' hcur hal'
                      rcases hvaCase with ⟨rfl, hAvX, hAvY⟩ | rfl
                      · rcases hdomC' with hD | hD <;> rcases hbodyC' with hB | hB
                        · exact .inl (.convPiUnused (dirD := true) (dirB := true)
                            hpiX hpiY hAvX hAvY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                            hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
                        · exact .inl (.convPiUnused (dirD := true) (dirB := false)
                            hpiX hpiY hAvX hAvY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                            hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))
                        · exact .inl (.convPiUnused (dirD := false) (dirB := true)
                            hpiX hpiY hAvX hAvY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                            hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
                        · exact .inl (.convPiUnused (dirD := false) (dirB := false)
                            hpiX hpiY hAvX hAvY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                            hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))
                      · have hdxB0 : dx.Below en.d.val := hdxSc en.d.val haxB
                        have hdyB0 : dy.Below en.d.val := hdySc en.d.val hayB
                        rcases hdomC' with hD | hD <;> rcases hbodyC' with hB | hB
                        · exact .inl (.convPi (dirD := true) (dirB := true)
                            hpiX hpiY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                            haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
                        · exact .inl (.convPi (dirD := true) (dirB := false)
                            hpiX hpiY hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                            haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))
                        · exact .inl (.convPi (dirD := false) (dirB := true)
                            hpiX hpiY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                            haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun _ => hB) (fun hc => by cases hc))
                        · exact .inl (.convPi (dirD := false) (dirB := false)
                            hpiX hpiY hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                            haxB hayB hdxB0 hdyB0 hinstX' hinstY' (fun hc => by cases hc) (fun _ => hB))

/-! ### 2. `conv_pis.closure` -/

theorem conv_pis_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvPisClosureSpec W
      (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut
        (Proof.Core.body fs)) := by
  unfold ConvPisClosureSpec
  intro G Δ v v1 en i ax ay r c' b0 b1 b2 hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut.body] at h
  obtain ⟨⟨r1, v2, v3, e1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨fun c1 => rfl, ?_⟩
  exact ih.conv_pis_loop hinv hvR hv1R hpiX hpiY haxB hayB hvA hv1A hloop

/-! ### 3. `conv_pis` -/

theorem conv_pis_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvPisSpec W (Proof.Core.conv_pis (Proof.Core.body fs)) := by
  unfold ConvPisSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR hpiX hpiY haxB hayB hxA hyA h
  rw [Proof.Core.conv_pis.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_pis.body] at h
  obtain ⟨⟨res, c', _, _, b2⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hb2, G', hp', hpost⟩ := ih.conv_pis_c hinv hxR hyR hpiX hpiY haxB hayB hxA hyA hcall
  have heq : (b2 c').2.2.1 = c'.2.2.1 := hb2 c'
  rw [heq]
  exact ⟨G', hp', hpost⟩

/-! ### 4. `body_type` -/

theorem body_type_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    BodyTypeSpec W (Proof.Core.body_type (Proof.Core.body fs)) := by
  unfold BodyTypeSpec
  intro G Δ en en' lam v d b σ a r hinv hlamR hvR hlamB haB hlamA hvA h
  rw [Proof.Core.body_type.eq_body] at h
  core_opaque dsimp only [Proof.Core.body_type.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot := view_val_slot hvw hv2
  cases hlamR with
  | lam hsv hrep =>
    rw [hslot] at hsv; cases hsv
    obtain ⟨henvUs, _, hbodyFree⟩ := hinv.closureOrigin.1 lam d _ b (.inl hslot)
    obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hrep2, henv2Us⟩ :=
      Inv.of_extend hinv hrep hvR (henvUs Δ hlamA) hvA hext
    have hσB : σ.Below en.d.val := by cases hlamB; assumption
    have hσPushB : (σ.push a).Below self1.d.val :=
      hp1.sameD.symm ▸ CEnv.Below.push hσB haB
    have hG1lam : G1.handles.val lam = G.handles.val lam := hp1.ghost.valOrigin (.lam hslot hrep)
    have hG1v : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hvR
    have hG1env1 : G1.handles.env _ = G.handles.env _ := hp1.ghost.envOrigin hrep
    have hEnv2Allow : (G1.handles.env env2).Allows Δ :=
      henv2Us Δ (LocalOrigin.join_allows_refines (henvUs Δ hlamA) hvA).1
    obtain ⟨G2, hp2, hinferPost⟩ := ih.infer hp1.inv hrep2 hσPushB hEnv2Allow h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok ty =>
      obtain ⟨τ, hτR, hτSc, hτUs, hτEv⟩ := hinferPost
      simp only [↓reduceIte] at hτEv
      have hevRef : (evalOrigin W Δ G1.handles env2 b).Refines ((G.handles.val lam).join (G.handles.val v)) := by
        rw [← hG1lam, ← hG1v]
        exact evalOrigin_refines_join_be (hG1lam.symm ▸ hlamA) (hG1v.symm ▸ hvA)
          (by rw [hG1lam, hG1env1]; exact henvUs)
          (by rw [hG1lam]; exact hbodyFree)
          (by rw [hG1env1, hG1v]; exact henv2Us)
      refine ⟨τ, hτR, fun k ⟨hlamBk, haBk⟩ => ?_, hτUs.trans hevRef, ?_⟩
      · cases hlamBk with | lam hσBk => exact hτSc k (CEnv.Below.push hσBk haBk)
      · exact scoped_evidence_mono_be (LocalTable.Grows.refl _) (fun _ _ h => h) hevRef hτEv

/-! ### 5. `conv_lambdas_loop` -/

theorem conv_lambdas_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLambdasLoopSpec W
      (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop
        (Proof.Core.body fs)) := by
  unfold ConvLambdasLoopSpec
  intro G Δ v v1 v' v1' en en' i ax ay r hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop.body] at h
  obtain ⟨d1, σ1, b1, rfl⟩ : ∃ d1 σ1 b1, ax = .lam d1 σ1 b1 := by
    cases ax <;> simp [IsLam] at hlamX; exact ⟨_, _, _, rfl⟩
  obtain ⟨d2, σ2, b2, rfl⟩ : ∃ d2 σ2 b2, ay = .lam d2 σ2 b2 := by
    cases ay <;> simp [IsLam] at hlamY; exact ⟨_, _, _, rfl⟩
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hvv1 : v = v1 := (v_eq_iff_be hb).mp rfl
    subst hvv1
    have hEq := Reads.functional hvR hv1R
    cases hEq
    exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, hsc, h2⟩ := bind_eq_ok h
    obtain ⟨he1Eq, hscSound⟩ := Inv.of_same_closure hinv hvR hv1R hsc
    rw [he1Eq] at h2
    cases rSc with
    | Err eSc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      exact ⟨G, (EnginePost.refl hinv).withD_self, trivial⟩
    | Ok bSc =>
      cases bSc with
      | true =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
        have hSame : SameClosure W (.lam d1 σ1 b1) (.lam d2 σ2 b2) := hscSound rfl
        exact ⟨G, (EnginePost.refl hinv).withD_self, fun _ _ _ _ => .inl (.convCong (.congClosure hSame))⟩
      | false =>
        obtain ⟨i1, _, h2⟩ := bind_eq_ok h2
        obtain ⟨i2, _, h2⟩ := bind_eq_ok h2
        split at h2
        · obtain ⟨_, _, h2⟩ := bind_eq_ok h2
          obtain ⟨_, _, h2⟩ := bind_eq_ok h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
          exact ⟨G, (EnginePost.refl hinv).withD_self, trivial⟩
        · obtain ⟨⟨r1, e2⟩, hld1, h2⟩ := bind_eq_ok h2
          obtain ⟨G2, hp2, hld1Post⟩ := ih.lam_domain hinv hvR (.inl ⟨d1, σ1, b1, rfl⟩) haxB hvA hld1
          cases r1 with
          | Err eErr =>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact ⟨G2, hp2.withD_self, trivial⟩
          | Ok val1 =>
            obtain ⟨dx, hdxR, hdxSc, hdxUs, hdxEv⟩ := hld1Post
            have hv1R2 : ReadsVal (EngineRd e2) v1 (.lam d2 σ2 b2) := hv1R.mono hp2.ext
            have hGv1_2 : G2.handles.val v1 = G.handles.val v1 := hp2.ghost.valOrigin hv1R
            obtain ⟨⟨r2, e3⟩, hld2, h2⟩ := bind_eq_ok h2
            obtain ⟨G3, hp3, hld2Post⟩ := ih.lam_domain hp2.inv hv1R2 (.inl ⟨d2, σ2, b2, rfl⟩)
              (hp2.sameD.symm ▸ hayB) (hGv1_2.symm ▸ hv1A) hld2
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err eErr =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨G3, hp23.withD_self, trivial⟩
            | Ok val2 =>
              obtain ⟨dy, hdyR, hdySc, hdyUs, hdyEv⟩ := hld2Post
              rw [hGv1_2] at hdyUs hdyEv
              obtain ⟨bNe, hbNe, h2⟩ := bind_eq_ok h2
              obtain ⟨s, hs, h2⟩ := bind_eq_ok h2
              let oJoin := (G.handles.val v).join (G.handles.val v1)
              obtain ⟨hoJoinA, huV, huV1⟩ := LocalOrigin.join_allows_refines hvA hv1A
              have hdxR3 : ReadsVal (EngineRd e3) val1 dx := hdxR.mono hp3.ext
              have hGval1_3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hdxR
              have hsSpec :
                  (∀ e4, s = .inl e4 →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧
                      ConversionEvidence W G4.locals oJoin dx dy) ∧
                  (∀ r' v'1 v'2 e4, s = .inr (r', v'1, v'2, e4) →
                    ∃ G4, EnginePost W G3 Δ e3 e4 G4 ∧ (∀ b', r' = .Ok b' → b' = false)) := by
                cases bNe with
                | false =>
                  cases Result.ok_injective hs
                  have hvalEq : val1 = val2 := by
                    by_contra hne
                    have := (v_ne_iff_be hbNe).mpr hne
                    cases this
                  subst hvalEq
                  have hdEq : dx = dy := Reads.functional hdxR3 hdyR
                  subst hdEq
                  exact ⟨(fun e4 hc => by cases hc; exact ⟨G3, EnginePost.refl hp3.inv, fun _ _ _ => .inl .convRefl⟩),
                    (fun _ _ _ _ hc => by cases hc)⟩
                | true =>
                  obtain ⟨⟨r3, e4⟩, hconv, hs⟩ := bind_eq_ok hs
                  obtain ⟨G4, hp4, hconvPost⟩ := ih.conv hp3.inv hdxR3 hdyR
                    (hp23.sameD.symm ▸ hdxSc en.d.val haxB)
                    (hp23.sameD.symm ▸ hdySc en.d.val hayB)
                    (hGval1_3.symm ▸ hdxUs Δ hvA) (hdyUs Δ hv1A) hconv
                  cases r3 with
                  | Err eErr =>
                    cases Result.ok_injective hs
                    exact ⟨(fun _ hc => by cases hc),
                      (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, fun _ hok => by cases hok⟩)⟩
                  | Ok b3 =>
                    cases b3 with
                    | false =>
                      cases Result.ok_injective hs
                      exact ⟨(fun _ hc => by cases hc),
                        (fun _ _ _ _ hc => by cases hc; exact ⟨G4, hp4, fun _ hok => by cases hok; rfl⟩)⟩
                    | true =>
                      cases Result.ok_injective hs
                      refine ⟨fun _ hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
                      cases hc
                      have hconvEv := hconvPost rfl
                      have hRef : ((G3.handles.val val1).join (G3.handles.val val2)).Refines oJoin := by
                        intro Δ' hal'
                        have hA1 : (G3.handles.val val1).Allows Δ' :=
                          hGval1_3.symm ▸ hdxUs Δ' (huV Δ' hal')
                        have hA2 : (G3.handles.val val2).Allows Δ' := hdyUs Δ' (huV1 Δ' hal')
                        exact (LocalOrigin.join_allows_refines hA1 hA2).1
                      exact ⟨G4, hp4, fun Δ' hcur hal' => hconvEv Δ' hcur (hRef Δ' hal')⟩
              cases s with
              | inr t =>
                rcases t with ⟨r', v'1, v'2, e4⟩
                obtain ⟨G4, hp4, hfalse⟩ := hsSpec.2 r' v'1 v'2 e4 rfl
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                refine ⟨G4, (hp23.trans hp4).withD_self, ?_⟩
                cases r' with
                | Err _ => trivial
                | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
              | inl e4 =>
                obtain ⟨G4, hp4, hdomConv⟩ := hsSpec.1 e4 rfl
                have hp14 := hp23.trans hp4
                have hdxR4 : ReadsVal (EngineRd e4) val1 dx := hdxR3.mono hp4.ext
                have hGval1_4 : G4.handles.val val1 = G2.handles.val val1 :=
                  (hp4.ghost.valOrigin hdxR3).trans hGval1_3
                obtain ⟨⟨v2, e5⟩, hfr, h2⟩ := bind_eq_ok h2
                obtain ⟨G5, hp5, hv2R5, hG5v2⟩ := Inv.of_fresh hp14.inv hdxR4 hfr
                have hp15 := hp14.trans hp5
                obtain ⟨i3, hi3, h2⟩ := bind_eq_ok h2
                have hi3Val : i3.val = en.d.val + 1 := by
                  rw [u32_add1_val_be hi3, hp15.sameD]
                let e5d : nbe.Engine := { e5 with d := i3 }
                have hinv5d : Inv W G5 Δ e5d := Inv.withD hp5.inv i3
                have hvR5d : ReadsVal (EngineRd e5d) v (.lam d1 σ1 b1) := hvR.mono hp15.ext
                have hv1R5d : ReadsVal (EngineRd e5d) v1 (.lam d2 σ2 b2) := hv1R.mono hp15.ext
                have hv2R5d : ReadsVal (EngineRd e5d) v2 (.rigidVar en.d.val dx) := by
                  simpa [e5d, withD_rd, hp14.sameD] using hv2R5
                have hGv5 : G5.handles.val v = G.handles.val v := hp15.ghost.valOrigin hvR
                have hGv1_5 : G5.handles.val v1 = G.handles.val v1 := hp15.ghost.valOrigin hv1R
                have hv2Us : UsableBy oJoin (G5.handles.val v2) := by
                  rw [hG5v2, hGval1_4]; exact hdxUs.trans huV
                have hle : en.d.val ≤ i3.val := by omega
                have hdxB0 : dx.Below en.d.val := hdxSc en.d.val haxB
                have hdyB0 : dy.Below en.d.val := hdySc en.d.val hayB
                have hσ1B0 : σ1.Below en.d.val := by cases haxB; assumption
                have hσ2B0 : σ2.Below en.d.val := by cases hayB; assumption
                have haxB5d : (CVal.lam d1 σ1 b1).Below e5d.d.val := CVal.Below.mono hle haxB
                have hayB5d : (CVal.lam d2 σ2 b2).Below e5d.d.val := CVal.Below.mono hle hayB
                have hv2B5d : (CVal.rigidVar en.d.val dx).Below e5d.d.val :=
                  .neutral (.rigid (by change en.d.val < i3.val; omega) (CVal.Below.mono hle hdxB0))
                    (fun _ hm => by cases hm)
                obtain ⟨⟨r3, e6⟩, happ1, h2⟩ := bind_eq_ok h2
                obtain ⟨G6, hp6, happ1Post⟩ := ih.apply hinv5d hvR5d hv2R5d
                  haxB5d hv2B5d (hGv5.symm ▸ hvA) (hv2Us Δ hoJoinA) happ1
                cases r3 with
                | Err eErr =>
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                  exact ⟨G6, hp15.trans_withD hp6, trivial⟩
                | Ok val3 =>
                  obtain ⟨bx, hbxR, hbxSc, hbxUs, hbxEv⟩ := happ1Post
                  rw [hGv5] at hbxUs hbxEv
                  have hv1R6 : ReadsVal (EngineRd e6) v1 (.lam d2 σ2 b2) := hv1R5d.mono hp6.ext
                  have hv2R6 : ReadsVal (EngineRd e6) v2 (.rigidVar en.d.val dx) := hv2R5d.mono hp6.ext
                  have hGv1_6 : G6.handles.val v1 = G.handles.val v1 :=
                    (hp6.ghost.valOrigin hv1R5d).trans hGv1_5
                  have hGv2_6 : G6.handles.val v2 = G5.handles.val v2 := hp6.ghost.valOrigin hv2R5d
                  obtain ⟨⟨r4, e7⟩, happ2, h2⟩ := bind_eq_ok h2
                  obtain ⟨G7, hp7, happ2Post⟩ := ih.apply hp6.inv hv1R6 hv2R6
                    (hp6.sameD.symm ▸ hayB5d) (hp6.sameD.symm ▸ hv2B5d)
                    (hGv1_6.symm ▸ hv1A) (hGv2_6.symm ▸ hv2Us Δ hoJoinA) happ2
                  have hp67 := hp6.trans hp7
                  cases r4 with
                  | Err eErr =>
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                    exact ⟨G7, hp15.trans_withD hp67, trivial⟩
                  | Ok val4 =>
                    obtain ⟨by', hbyR, hbySc, hbyUs, hbyEv⟩ := happ2Post
                    rw [hGv1_6, hGv2_6] at hbyUs hbyEv
                    have hbxR7 : ReadsVal (EngineRd e7) val3 bx := hbxR.mono hp7.ext
                    have hGval3_7 : G7.handles.val val3 = G6.handles.val val3 := hp7.ghost.valOrigin hbxR
                    have hval3Us : UsableBy oJoin (G7.handles.val val3) := by
                      rw [hGval3_7]
                      intro Δ' hal'
                      exact hbxUs Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                    have hval4Us : UsableBy oJoin (G7.handles.val val4) := by
                      intro Δ' hal'
                      exact hbyUs Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                    have hbxB7 : bx.Below e7.d.val := hp67.sameD.symm ▸ hbxSc e5d.d.val ⟨haxB5d, hv2B5d⟩
                    have hbyB7 : by'.Below e7.d.val := hp67.sameD.symm ▸ hbySc e5d.d.val ⟨hayB5d, hv2B5d⟩
                    obtain ⟨vw7, hvw7, h2⟩ := bind_eq_ok h2
                    obtain ⟨v4, hv4, h2⟩ := bind_eq_ok h2
                    obtain ⟨v5, hv5, h2⟩ := bind_eq_ok h2
                    obtain ⟨b2Lam, hb2Lam, h2⟩ := bind_eq_ok h2
                    cases b2Lam with
                    | true =>
                      -- Both bodies are lambdas: recurse via `conv_lambdas_loop` and apply `convLamNested`!
                      have hIsLamBx : IsLam bx := by
                        cases v4 with
                        | Lam _ _ _ =>
                          have hsv4 := view_val_slot hvw7 hv4
                          cases hbxR7 with
                          | lam hsv _ => trivial
                          | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                            rw [hsv4] at hsv; cases hsv
                        | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
                          cases Result.ok_injective hb2Lam
                      have hIsLamBy : IsLam by' := by
                        cases v4 with
                        | Lam _ _ _ =>
                          cases v5 with
                          | Lam _ _ _ =>
                            have hsv5 := view_val_slot hvw7 hv5
                            cases hbyR with
                            | lam hsv _ => trivial
                            | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                              rw [hsv5] at hsv; cases hsv
                          | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
                            cases Result.ok_injective hb2Lam
                        | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused =>
                          cases Result.ok_injective hb2Lam
                      obtain ⟨G8, hp8, hrecPost⟩ := ih.conv_lambdas_loop hp7.inv hbxR7 hbyR
                        hIsLamBx hIsLamBy hbxB7 hbyB7 (hval3Us Δ hoJoinA) (hval4Us Δ hoJoinA) h2
                      have hpFinal : EnginePost W G Δ en { en' with d := en.d } G8 := by
                        have h68 := hp67.trans hp8
                        have h1 := hp15.trans_withD h68
                        simpa using h1
                      refine ⟨G8, hpFinal, ?_⟩
                      cases r with
                      | Err _ => trivial
                      | Ok bRes =>
                        intro hbRes Δ' hcur hal'
                        have hG4to8 : LocalTable.Grows G4.locals G8.locals :=
                          LocalTable.Grows.trans hp5.ghost.locals
                            (LocalTable.Grows.trans hp67.ghost.locals hp8.ghost.locals)
                        have hdomX' := (Evidence.mono_locals
                          (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hG4to8)) hdxEv)
                          Δ' hcur (huV Δ' hal')
                        have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hG4to8) hdyEv)
                          Δ' hcur (huV1 Δ' hal')
                        have hdomC' := conv_ev_mono_be hG4to8 hdomConv Δ' hcur hal'
                        have happX' := (Evidence.mono_locals (LocalTable.Grows.trans hp7.ghost.locals hp8.ghost.locals) hbxEv)
                          Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                        have happY' := (Evidence.mono_locals hp8.ghost.locals hbyEv)
                          Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                        have hRefBody : ((G7.handles.val val3).join (G7.handles.val val4)).Allows Δ' :=
                          (LocalOrigin.join_allows_refines (hval3Us Δ' hal') (hval4Us Δ' hal')).1
                        have hbodyC' := hrecPost hbRes Δ' hcur hRefBody
                        rcases hdomC' with hD | hD <;> rcases hbodyC' with hB | hB
                        · exact .inl (.convLamNested (dirD := true) (dirB := true)
                            hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                            hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hIsLamBx hIsLamBy
                            (fun _ => hB) (fun hc => by cases hc))
                        · exact .inl (.convLamNested (dirD := true) (dirB := false)
                            hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                            hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hIsLamBx hIsLamBy
                            (fun hc => by cases hc) (fun _ => hB))
                        · exact .inl (.convLamNested (dirD := false) (dirB := true)
                            hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                            hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hIsLamBx hIsLamBy
                            (fun _ => hB) (fun hc => by cases hc))
                        · exact .inl (.convLamNested (dirD := false) (dirB := false)
                            hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                            hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hIsLamBx hIsLamBy
                            (fun hc => by cases hc) (fun _ => hB))
                    | false =>
                      -- Check body types via `body_type` + `conv_types`, then `conv` bodies → `convLam` + `bodiesTyped`!
                      have hvR7 : ReadsVal (EngineRd e7) v (.lam d1 σ1 b1) := hvR5d.mono hp67.ext
                      have hv1R7 : ReadsVal (EngineRd e7) v1 (.lam d2 σ2 b2) := hv1R5d.mono hp67.ext
                      have hv2R7 : ReadsVal (EngineRd e7) v2 (.rigidVar en.d.val dx) := hv2R5d.mono hp67.ext
                      have hGv7 : G7.handles.val v = G.handles.val v :=
                        (hp67.ghost.valOrigin hvR5d).trans hGv5
                      have hGv1_7 : G7.handles.val v1 = G.handles.val v1 :=
                        (hp67.ghost.valOrigin hv1R5d).trans hGv1_5
                      have hGv2_7 : G7.handles.val v2 = G5.handles.val v2 :=
                        hp67.ghost.valOrigin hv2R5d
                      obtain ⟨⟨r5, e8⟩, hbt1, h2⟩ := bind_eq_ok h2
                      obtain ⟨G8, hp8, hbt1Post⟩ := ih.body_type hp7.inv hvR7 hv2R7
                        (hp67.sameD.symm ▸ haxB5d) (hp67.sameD.symm ▸ hv2B5d)
                        (hGv7.symm ▸ hvA) (hGv2_7.symm ▸ hv2Us Δ hoJoinA) hbt1
                      have hp68 := hp67.trans hp8
                      cases r5 with
                      | Err eErr =>
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                        exact ⟨G8, hp15.trans_withD hp68, trivial⟩
                      | Ok val5 =>
                        obtain ⟨t1, ht1R, ht1Sc, ht1Us, ht1Ev⟩ := hbt1Post
                        rw [hGv7, hGv2_7] at ht1Us ht1Ev
                        have hv1R8 : ReadsVal (EngineRd e8) v1 (.lam d2 σ2 b2) := hv1R7.mono hp8.ext
                        have hv2R8 : ReadsVal (EngineRd e8) v2 (.rigidVar en.d.val dx) := hv2R7.mono hp8.ext
                        have hGv1_8 : G8.handles.val v1 = G.handles.val v1 :=
                          (hp8.ghost.valOrigin hv1R7).trans hGv1_7
                        have hGv2_8 : G8.handles.val v2 = G5.handles.val v2 :=
                          (hp8.ghost.valOrigin hv2R7).trans hGv2_7
                        obtain ⟨⟨r6, e9⟩, hbt2, h2⟩ := bind_eq_ok h2
                        obtain ⟨G9, hp9, hbt2Post⟩ := ih.body_type hp8.inv hv1R8 hv2R8
                          (hp68.sameD.symm ▸ hayB5d) (hp68.sameD.symm ▸ hv2B5d)
                          (hGv1_8.symm ▸ hv1A) (hGv2_8.symm ▸ hv2Us Δ hoJoinA) hbt2
                        have hp69 := hp68.trans hp9
                        cases r6 with
                        | Err eErr =>
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                          exact ⟨G9, hp15.trans_withD hp69, trivial⟩
                        | Ok val6 =>
                          obtain ⟨t2, ht2R, ht2Sc, ht2Us, ht2Ev⟩ := hbt2Post
                          rw [hGv1_8, hGv2_8] at ht2Us ht2Ev
                          have ht1R9 : ReadsVal (EngineRd e9) val5 t1 := ht1R.mono hp9.ext
                          have hGval5_9 : G9.handles.val val5 = G8.handles.val val5 := hp9.ghost.valOrigin ht1R
                          have ht1UsO : UsableBy oJoin (G9.handles.val val5) := by
                            rw [hGval5_9]
                            intro Δ' hal'
                            exact ht1Us Δ' (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                          have ht2UsO : UsableBy oJoin (G9.handles.val val6) := by
                            intro Δ' hal'
                            exact ht2Us Δ' (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                          obtain ⟨⟨r7, e10⟩, hct, h2⟩ := bind_eq_ok h2
                          obtain ⟨G10, hp10, hctPost⟩ := ih.conv_types hp9.inv ht1R9 ht2R
                            (hp69.sameD.symm ▸ ht1Sc e5d.d.val ⟨haxB5d, hv2B5d⟩)
                            (hp69.sameD.symm ▸ ht2Sc e5d.d.val ⟨hayB5d, hv2B5d⟩)
                            (ht1UsO Δ hoJoinA) (ht2UsO Δ hoJoinA) hct
                          have hp610 := hp69.trans hp10
                          cases r7 with
                          | Err eErr =>
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                            exact ⟨G10, hp15.trans_withD hp610, trivial⟩
                          | Ok val7 =>
                            cases val7 with
                            | false =>
                              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                              exact ⟨G10, hp15.trans_withD hp610, fun hc => by cases hc⟩
                            | true =>
                              have htyConv := hctPost rfl
                              have hp710 := hp8.trans (hp9.trans hp10)
                              have hbxR10 : ReadsVal (EngineRd e10) val3 bx := hbxR7.mono hp710.ext
                              have hbyR10 : ReadsVal (EngineRd e10) val4 by' := hbyR.mono hp710.ext
                              have hGval3_10 : G10.handles.val val3 = G7.handles.val val3 := hp710.ghost.valOrigin hbxR7
                              have hGval4_10 : G10.handles.val val4 = G7.handles.val val4 := hp710.ghost.valOrigin hbyR
                              obtain ⟨⟨r8, e11⟩, hconvB, h2⟩ := bind_eq_ok h2
                              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
                              obtain ⟨G11, hp11, hconvBPost⟩ := ih.conv hp10.inv hbxR10 hbyR10
                                (hp710.sameD.symm ▸ hbxB7) (hp710.sameD.symm ▸ hbyB7)
                                (hGval3_10.symm ▸ hval3Us Δ hoJoinA) (hGval4_10.symm ▸ hval4Us Δ hoJoinA) hconvB
                              have hp611 := hp610.trans hp11
                              refine ⟨G11, hp15.trans_withD hp611, ?_⟩
                              cases r8 with
                              | Err _ => trivial
                              | Ok b8 =>
                                intro hb8 Δ' hcur hal'
                                have hG4to11 : LocalTable.Grows G4.locals G11.locals :=
                                  LocalTable.Grows.trans hp5.ghost.locals hp611.ghost.locals
                                have hdomX' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp3.ghost.locals (LocalTable.Grows.trans hp4.ghost.locals hG4to11)) hdxEv)
                                  Δ' hcur (huV Δ' hal')
                                have hdomY' := (Evidence.mono_locals (LocalTable.Grows.trans hp4.ghost.locals hG4to11) hdyEv)
                                  Δ' hcur (huV1 Δ' hal')
                                have hdomC' := conv_ev_mono_be hG4to11 hdomConv Δ' hcur hal'
                                have happX' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp7.ghost.locals (LocalTable.Grows.trans hp710.ghost.locals hp11.ghost.locals)) hbxEv)
                                  Δ' hcur (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1
                                have happY' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp710.ghost.locals hp11.ghost.locals) hbyEv)
                                  Δ' hcur (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1
                                have hbt1G11 : ScopedEvidence W G11 ((G.handles.val v).join (G5.handles.val v2)) Δ.scope
                                    (.infer .full (σ1.push (.rigidVar en.d.val dx)) b1 t1) :=
                                  scoped_evidence_mono_be
                                    (LocalTable.Grows.trans hp9.ghost.locals (LocalTable.Grows.trans hp10.ghost.locals hp11.ghost.locals))
                                    (fun s info h => hp11.ghost.scopes s info (hp10.ghost.scopes s info (hp9.ghost.scopes s info h)))
                                    (fun _ h => h) ht1Ev
                                have hbt2G11 : ScopedEvidence W G11 ((G.handles.val v1).join (G5.handles.val v2)) Δ.scope
                                    (.infer .full (σ2.push (.rigidVar en.d.val dx)) b2 t2) :=
                                  scoped_evidence_mono_be (LocalTable.Grows.trans hp10.ghost.locals hp11.ghost.locals)
                                    (fun s info h => hp11.ghost.scopes s info (hp10.ghost.scopes s info h))
                                    (fun _ h => h) ht2Ev
                                obtain ⟨info1, _, hder1⟩ := hbt1G11
                                obtain ⟨info2, _, hder2⟩ := hbt2G11
                                have hinf1' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                                    (.infer .full (σ1.push (.rigidVar en.d.val dx)) b1 t1) :=
                                  hder1 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                                    (origin_allows_rescope (LocalOrigin.join_allows_refines (huV Δ' hal') (hv2Us Δ' hal')).1)
                                have hinf2' : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                    (.infer .full (σ2.push (.rigidVar en.d.val dx)) b2 t2) :=
                                  hder2 (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_) hcur rfl rfl rfl rfl
                                    (origin_allows_rescope (LocalOrigin.join_allows_refines (huV1 Δ' hal') (hv2Us Δ' hal')).1)
                                have htyC' := conv_ev_mono_be hp11.ghost.locals htyConv Δ' hcur
                                  (LocalOrigin.join_allows_refines (ht1UsO Δ' hal') (ht2UsO Δ' hal')).1
                                have hBodiesTyped : Derives W Δ' (.bodiesTyped d1 σ1 b1 d2 σ2 b2 en.d.val dx) := by
                                  rcases htyC' with hT | hT
                                  · exact .bodiesTyped (dirT := true) hinf1' hinf2' (fun _ => hT) (fun hc => by cases hc)
                                  · exact .bodiesTyped (dirT := false) hinf1' hinf2' (fun hc => by cases hc) (fun _ => hT)
                                have hbodyC' := hconvBPost hb8 Δ' hcur
                                  (LocalOrigin.join_allows_refines (hGval3_10.symm ▸ hval3Us Δ' hal')
                                    (hGval4_10.symm ▸ hval4Us Δ' hal')).1
                                rcases hdomC' with hD | hD <;> rcases hbodyC' with hB | hB
                                · exact .inl (.convLam (dirD := true) (dirB := true)
                                    hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                                    hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hBodiesTyped
                                    (fun _ => hB) (fun hc => by cases hc))
                                · exact .inl (.convLam (dirD := true) (dirB := false)
                                    hdomX' hdomY' (fun _ => hD) (fun hc => by cases hc)
                                    hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hBodiesTyped
                                    (fun hc => by cases hc) (fun _ => hB))
                                · exact .inl (.convLam (dirD := false) (dirB := true)
                                    hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                                    hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hBodiesTyped
                                    (fun _ => hB) (fun hc => by cases hc))
                                · exact .inl (.convLam (dirD := false) (dirB := false)
                                    hdomX' hdomY' (fun hc => by cases hc) (fun _ => hD)
                                    hσ1B0 hσ2B0 hdxB0 hdyB0 happX' happY' hBodiesTyped
                                    (fun hc => by cases hc) (fun _ => hB))

/-! ### 6. `conv_lambdas.closure` -/

theorem conv_lambdas_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLambdasClosureSpec W
      (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut
        (Proof.Core.body fs)) := by
  unfold ConvLambdasClosureSpec
  intro G Δ v v1 en i ax ay r c' b0 b1 b2 hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A h
  rw [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut.body] at h
  obtain ⟨⟨r1, v2, v3, e1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨fun c1 => rfl, ?_⟩
  exact ih.conv_lambdas_loop hinv hvR hv1R hlamX hlamY haxB hayB hvA hv1A hloop

/-! ### 7. `conv_lambdas` -/

theorem conv_lambdas_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLambdasSpec W (Proof.Core.conv_lambdas (Proof.Core.body fs)) := by
  unfold ConvLambdasSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR hlamX hlamY haxB hayB hxA hyA h
  rw [Proof.Core.conv_lambdas.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_lambdas.body] at h
  obtain ⟨⟨res, c', _, _, b2⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hb2, G', hp', hpost⟩ := ih.conv_lambdas_c hinv hxR hyR hlamX hlamY haxB hayB hxA hyA hcall
  have heq : (b2 c').2.2.1 = c'.2.2.1 := hb2 c'
  rw [heq]
  exact ⟨G', hp', hpost⟩

/-! ### 8. `conv_eta.closure` -/

theorem conv_eta_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvEtaClosureSpec W
      (Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once
        (Proof.Core.body fs)) := by
  unfold ConvEtaClosureSpec
  intro G Δ lam other xv en en' d b σ ch args vx o r
    hinv hlamR hothR hxvR hlamB hothB hxvB hoA hlamUs hothUs hxvUs h
  rw [Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.body] at h
  obtain ⟨⟨r0, e1⟩, happ1, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, happ1Post⟩ := ih.apply hinv hlamR hxvR hlamB hxvB (hlamUs Δ hoA) (hxvUs Δ hoA) happ1
  cases r0 with
  | Err eErr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok blV =>
    obtain ⟨bl, hblR, hblSc, hblUs, hblEv⟩ := happ1Post
    have hothR1 : ReadsVal (EngineRd e1) other (.neutral ch args) := hothR.mono hp1.ext
    have hxvR1 : ReadsVal (EngineRd e1) xv vx := hxvR.mono hp1.ext
    have hG1oth : G1.handles.val other = G.handles.val other := hp1.ghost.valOrigin hothR
    have hG1xv : G1.handles.val xv = G.handles.val xv := hp1.ghost.valOrigin hxvR
    obtain ⟨⟨r1, e2⟩, happ2, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, happ2Post⟩ := ih.apply hp1.inv hothR1 hxvR1
      (hp1.sameD.symm ▸ hothB) (hp1.sameD.symm ▸ hxvB)
      (hG1oth.symm ▸ hothUs Δ hoA) (hG1xv.symm ▸ hxvUs Δ hoA) happ2
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err eErr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, trivial⟩
    | Ok boV =>
      obtain ⟨bo, hboR, hboSc, hboUs, hboEv⟩ := happ2Post
      rw [hG1oth, hG1xv] at hboUs hboEv
      have hlamR2 : ReadsVal (EngineRd e2) lam (.lam d σ b) := hlamR.mono hp12.ext
      have hxvR2 : ReadsVal (EngineRd e2) xv vx := hxvR.mono hp12.ext
      have hG2lam : G2.handles.val lam = G.handles.val lam := hp12.ghost.valOrigin hlamR
      have hG2xv : G2.handles.val xv = G.handles.val xv := hp12.ghost.valOrigin hxvR
      obtain ⟨⟨r2, e3⟩, hbt, h⟩ := bind_eq_ok h
      obtain ⟨G3, hp3, hbtPost⟩ := ih.body_type hp2.inv hlamR2 hxvR2
        (hp12.sameD.symm ▸ hlamB) (hp12.sameD.symm ▸ hxvB)
        (hG2lam.symm ▸ hlamUs Δ hoA) (hG2xv.symm ▸ hxvUs Δ hoA) hbt
      have hp13 := hp12.trans hp3
      cases r2 with
      | Err eErr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G3, hp13, trivial⟩
      | Ok tlV =>
        obtain ⟨tl, htlR, htlSc, htlUs, htlEv⟩ := hbtPost
        rw [hG2lam, hG2xv] at htlUs htlEv
        have hboR3 : ReadsVal (EngineRd e3) boV bo := hboR.mono hp3.ext
        have hG3bo : G3.handles.val boV = G2.handles.val boV := hp3.ghost.valOrigin hboR
        have hboUsO : UsableBy o (G3.handles.val boV) := by
          rw [hG3bo]; intro Δ' hal'
          exact hboUs Δ' (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
        obtain ⟨⟨r3, e4⟩, hchk, h⟩ := bind_eq_ok h
        obtain ⟨G4, hp4, hchkPost⟩ := ih.checked_type hp3.inv hboR3
          (hp13.sameD.symm ▸ hboSc en.d.val ⟨hothB, hxvB⟩) (hboUsO Δ hoA) hchk
        have hp14 := hp13.trans hp4
        cases r3 with
        | Err eErr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G4, hp14, trivial⟩
        | Ok tbV =>
          obtain ⟨tb, htbR, htbSc, htbUs, htbEv⟩ := hchkPost
          have htlR4 : ReadsVal (EngineRd e4) tlV tl := htlR.mono hp4.ext
          have hG4tl : G4.handles.val tlV = G3.handles.val tlV := hp4.ghost.valOrigin htlR
          have htlUsO : UsableBy o (G4.handles.val tlV) := by
            rw [hG4tl]; intro Δ' hal'
            exact htlUs Δ' (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
          have htbUsO : UsableBy o (G4.handles.val tbV) := htbUs.trans hboUsO
          obtain ⟨⟨r4, e5⟩, hct, h⟩ := bind_eq_ok h
          obtain ⟨G5, hp5, hctPost⟩ := ih.conv_types hp4.inv htlR4 htbR
            (hp14.sameD.symm ▸ htlSc en.d.val ⟨hlamB, hxvB⟩)
            (hp14.sameD.symm ▸ htbSc en.d.val (hboSc en.d.val ⟨hothB, hxvB⟩))
            (htlUsO Δ hoA) (htbUsO Δ hoA) hct
          have hp15 := hp14.trans hp5
          cases r4 with
          | Err eErr =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G5, hp15, trivial⟩
          | Ok b4 =>
            cases b4 with
            | false =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G5, hp15, fun hc => by cases hc⟩
            | true =>
              have htyConv := hctPost rfl
              have hp25 := hp2.trans (hp3.trans (hp4.trans hp5))
              have hp35 := hp3.trans (hp4.trans hp5)
              have hblR5 : ReadsVal (EngineRd e5) blV bl := hblR.mono hp25.ext
              have hboR5 : ReadsVal (EngineRd e5) boV bo := hboR.mono hp35.ext
              have hG5bl : G5.handles.val blV = G1.handles.val blV := hp25.ghost.valOrigin hblR
              have hG5bo : G5.handles.val boV = G2.handles.val boV := hp35.ghost.valOrigin hboR
              have hblUsO : UsableBy o (G5.handles.val blV) := by
                rw [hG5bl]; intro Δ' hal'
                exact hblUs Δ' (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
              have hboUsO5 : UsableBy o (G5.handles.val boV) := by
                rw [hG5bo]; intro Δ' hal'
                exact hboUs Δ' (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
              obtain ⟨G6, hp6, hconvPost⟩ := ih.conv hp5.inv hblR5 hboR5
                (hp15.sameD.symm ▸ hblSc en.d.val ⟨hlamB, hxvB⟩)
                (hp15.sameD.symm ▸ hboSc en.d.val ⟨hothB, hxvB⟩)
                (hblUsO Δ hoA) (hboUsO5 Δ hoA) h
              refine ⟨G6, hp15.trans hp6, ?_⟩
              cases r with
              | Err _ => trivial
              | Ok bRes =>
                intro hbRes
                have hblEv6 : Evidence W G6.locals o (.apply (.lam d σ b) vx bl) := fun Δ' hcur hal' =>
                  (Evidence.mono_locals (LocalTable.Grows.trans hp25.ghost.locals hp6.ghost.locals) hblEv) Δ' hcur
                    (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1
                have hboEv6 : Evidence W G6.locals o (.apply (.neutral ch args) vx bo) := fun Δ' hcur hal' =>
                  (Evidence.mono_locals (LocalTable.Grows.trans hp35.ghost.locals hp6.ghost.locals) hboEv) Δ' hcur
                    (LocalOrigin.join_allows_refines (hothUs Δ' hal') (hxvUs Δ' hal')).1
                have htlEv6 : ScopedEvidence W G6 o Δ.scope (.infer .full (σ.push vx) b tl) :=
                  scoped_evidence_mono_be
                    (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hp6.ghost.locals))
                    (fun s info h => hp6.ghost.scopes s info (hp5.ghost.scopes s info (hp4.ghost.scopes s info h)))
                    (fun Δ' hal' => (LocalOrigin.join_allows_refines (hlamUs Δ' hal') (hxvUs Δ' hal')).1) htlEv
                have htbEv6 : ScopedEvidence W G6 o Δ.scope (.vtype .full bo tb) :=
                  scoped_evidence_mono_be (LocalTable.Grows.trans hp5.ghost.locals hp6.ghost.locals)
                    (fun s info h => hp6.ghost.scopes s info (hp5.ghost.scopes s info h)) hboUsO htbEv
                have htyConv6 : ConversionEvidence W G6.locals o tl tb := fun Δ' hcur hal' =>
                  conv_ev_mono_be hp6.ghost.locals htyConv Δ' hcur
                    (LocalOrigin.join_allows_refines (htlUsO Δ' hal') (htbUsO Δ' hal')).1
                have hbodyConv6 : ConversionEvidence W G6.locals o bl bo := fun Δ' hcur hal' =>
                  hconvPost hbRes Δ' hcur (LocalOrigin.join_allows_refines (hblUsO Δ' hal') (hboUsO5 Δ' hal')).1
                exact ⟨bl, bo, tl, tb, hblEv6, hboEv6, htlEv6, htbEv6, htyConv6, hbodyConv6⟩

/-! ### 9. `conv_eta` -/

theorem conv_eta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvEtaSpec W (Proof.Core.conv_eta (Proof.Core.body fs)) := by
  unfold ConvEtaSpec
  intro G Δ en en' lam other d b σ ch args r hinv hlamR hothR hlamB hothB hlamA hothA h
  rw [Proof.Core.conv_eta.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_eta.body] at h
  obtain ⟨⟨r0, e1⟩, hvt, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hvtPost⟩ := ih.value_type hinv hothR hothB hothA hvt
  cases r0 with
  | Err eErr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok tv =>
    obtain ⟨t, htR, htSc, htUs, htEv⟩ := hvtPost
    obtain ⟨⟨r1, e2⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htR
      (hp1.sameD.symm ▸ htSc en.d.val hothB) (htUs Δ hothA) hwh
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err eErr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, trivial⟩
    | Ok pv =>
      obtain ⟨P, hPR, hPSc, hPUs, hPEv⟩ := hwhPost
      have hPUsOth : UsableBy (G.handles.val other) (G2.handles.val pv) := hPUs.trans htUs
      obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
      cases bPi with
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, fun hc => by cases hc⟩
      | true =>
        have hIsPiP : IsPi P := (view_is_pi_spec hvw2 hPR hbPi).mp rfl
        have hlamR2 : ReadsVal (EngineRd e2) lam (.lam d σ b) := hlamR.mono hp12.ext
        have hG2lam : G2.handles.val lam = G.handles.val lam := hp12.ghost.valOrigin hlamR
        obtain ⟨⟨r2, e3⟩, hld1, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hld1Post⟩ := ih.lam_domain hp2.inv hlamR2 (.inl ⟨d, σ, b, rfl⟩)
          (hp12.sameD.symm ▸ hlamB) (hG2lam.symm ▸ hlamA) hld1
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err eErr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, trivial⟩
        | Ok dlV =>
          obtain ⟨dl, hdlR, hdlSc, hdlUs, hdlEv⟩ := hld1Post
          rw [hG2lam] at hdlUs hdlEv
          have hPR3 : ReadsVal (EngineRd e3) pv P := hPR.mono hp3.ext
          have hG3pv : G3.handles.val pv = G2.handles.val pv := hp3.ghost.valOrigin hPR
          have hPB0 : P.Below en.d.val := hPSc en.d.val (htSc en.d.val hothB)
          obtain ⟨⟨r3, e4⟩, hld2, h⟩ := bind_eq_ok h
          obtain ⟨G4, hp4, hld2Post⟩ := ih.lam_domain hp3.inv hPR3 (.inr hIsPiP)
            (hp13.sameD.symm ▸ hPB0) (hG3pv.symm ▸ hPUsOth Δ hothA) hld2
          have hp14 := hp13.trans hp4
          cases r3 with
          | Err eErr =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G4, hp14, trivial⟩
          | Ok dtV =>
            obtain ⟨dt, hdtR, hdtSc, hdtUs, hdtEv⟩ := hld2Post
            rw [hG3pv] at hdtUs hdtEv
            have hdlR4 : ReadsVal (EngineRd e4) dlV dl := hdlR.mono hp4.ext
            have hG4dl : G4.handles.val dlV = G3.handles.val dlV := hp4.ghost.valOrigin hdlR
            have hdlB0 : dl.Below en.d.val := hdlSc en.d.val hlamB
            have hdtB0 : dt.Below en.d.val := hdtSc en.d.val hPB0
            obtain ⟨⟨r4, e5⟩, hcvD, h⟩ := bind_eq_ok h
            obtain ⟨G5, hp5, hcvDPost⟩ := ih.conv hp4.inv hdlR4 hdtR
              (hp14.sameD.symm ▸ hdlB0) (hp14.sameD.symm ▸ hdtB0)
              (hG4dl.symm ▸ hdlUs Δ hlamA) ((hdtUs.trans hPUsOth) Δ hothA) hcvD
            have hp15 := hp14.trans hp5
            cases r4 with
            | Err eErr =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G5, hp15, trivial⟩
            | Ok b4 =>
              cases b4 with
              | false =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G5, hp15, fun hc => by cases hc⟩
              | true =>
                have hdomConv := hcvDPost rfl
                have hdlR5 : ReadsVal (EngineRd e5) dlV dl := hdlR4.mono hp5.ext
                obtain ⟨G6, e6, xv, d1, r0, e7, hp6, hxvR6, hG6xv, hd1Val, hinv6d, hcall, hunderPost⟩ :=
                  under_spec hp5.inv hdlR5 h
                have hp16 := hp15.trans hp6
                let oJoin := (G.handles.val lam).join (G.handles.val other)
                obtain ⟨hoJoinA, huLam, huOth⟩ := LocalOrigin.join_allows_refines hlamA hothA
                have hle : en.d.val ≤ d1.val := by rw [hd1Val, hp15.sameD]; omega
                have hxvR6' : ReadsVal (EngineRd { e6 with d := d1 }) xv (.rigidVar en.d.val dl) := by
                  simpa [withD_rd, hp15.sameD] using hxvR6
                have hxvB6 : (CVal.rigidVar en.d.val dl).Below d1.val :=
                  .neutral (.rigid (by rw [hd1Val, hp15.sameD]; omega) (CVal.Below.mono hle hdlB0))
                    (fun _ hm => by cases hm)
                have hG6lam : G6.handles.val lam = G.handles.val lam := hp16.ghost.valOrigin hlamR
                have hG6oth : G6.handles.val other = G.handles.val other := hp16.ghost.valOrigin hothR
                have hG5dl : G5.handles.val dlV = G3.handles.val dlV :=
                  (hp5.ghost.valOrigin hdlR4).trans hG4dl
                have hxvUsO : UsableBy oJoin (G6.handles.val xv) := by
                  rw [hG6xv, hG5dl]; exact hdlUs.trans huLam
                obtain ⟨G7, hp7, hcallPost⟩ := ih.conv_eta_c hinv6d
                  (hlamR.mono hp16.ext) (hothR.mono hp16.ext) hxvR6'
                  (CVal.Below.mono hle hlamB) (CVal.Below.mono hle hothB) hxvB6
                  hoJoinA (hG6lam.symm ▸ huLam) (hG6oth.symm ▸ huOth) hxvUsO hcall
                obtain ⟨hpUnder, _, hrEq⟩ := hunderPost G7 hp7
                refine ⟨G7, hp15.trans hpUnder, ?_⟩
                cases r0 with
                | Err _ =>
                  obtain ⟨e, rfl⟩ := hrEq
                  trivial
                | Ok bRes =>
                  subst hrEq
                  intro hbRes Δ' hcur hal'
                  obtain ⟨bl, bo, tl, tb, hblEv, hboEv, htlEv, htbEv, htyConv, hbodyConv⟩ := hcallPost hbRes
                  have hG5to7 : LocalTable.Grows G5.locals G7.locals :=
                    LocalTable.Grows.trans hp6.ghost.locals hp7.ghost.locals
                  have hG2to7 : LocalTable.Grows G2.locals G7.locals :=
                    LocalTable.Grows.trans hp3.ghost.locals
                      (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7))
                  have hvt' := (Evidence.mono_locals (LocalTable.Grows.trans hp2.ghost.locals hG2to7) htEv) Δ' hcur (huOth Δ' hal')
                  have hwh' := (Evidence.mono_locals hG2to7 hPEv) Δ' hcur (htUs Δ' (huOth Δ' hal'))
                  have hdl' := (Evidence.mono_locals
                    (LocalTable.Grows.trans hp4.ghost.locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7)) hdlEv)
                    Δ' hcur (huLam Δ' hal')
                  have hdt' := (Evidence.mono_locals (LocalTable.Grows.trans hp5.ghost.locals hG5to7) hdtEv)
                    Δ' hcur (hPUsOth Δ' (huOth Δ' hal'))
                  have hdomC' := conv_ev_mono_be hG5to7 hdomConv Δ' hcur
                    (LocalOrigin.join_allows_refines
                      (hG4dl.symm ▸ hdlUs Δ' (huLam Δ' hal'))
                      ((hdtUs.trans hPUsOth) Δ' (huOth Δ' hal'))).1
                  have hbl' := hblEv Δ' hcur hal'
                  have hbo' := hboEv Δ' hcur hal'
                  obtain ⟨info1, hinfo1, hder1⟩ := htlEv
                  obtain ⟨info2, hinfo2, hder2⟩ := htbEv
                  have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
                  subst hinfoEq
                  have htl' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                      (.infer .full (σ.push (.rigidVar en.d.val dl)) b tl) :=
                    hder1 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                      (origin_allows_rescope hal')
                  have htb' : Derives W (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_)
                      (.vtype .full bo tb) :=
                    hder2 (Δ'.rescope info1.params Δ.scope info1.unsafe_ info1.partial_) hcur rfl rfl rfl rfl
                      (origin_allows_rescope hal')
                  have htyC' := htyConv Δ' hcur hal'
                  have hbodyC' := hbodyConv Δ' hcur hal'
                  have hσB0 : σ.Below en.d.val := by cases hlamB; assumption
                  rcases hdomC' with hD | hD <;> rcases htyC' with hT | hT <;> rcases hbodyC' with hB | hB
                  · exact .inl (.convEta (dirD := true) (dirT := true) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := true) (dirT := true) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := true) (dirT := false) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := true) (dirT := false) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun _ => hD) (fun hc => by cases hc)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := false) (dirT := true) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := false) (dirT := true) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun _ => hT) (fun hc => by cases hc) (fun hc => by cases hc) (fun _ => hB))
                  · exact .inl (.convEta (dirD := false) (dirT := false) (dirB := true)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun _ => hB) (fun hc => by cases hc))
                  · exact .inl (.convEta (dirD := false) (dirT := false) (dirB := false)
                      hvt' hwh' hIsPiP hdl' hdt' (fun hc => by cases hc) (fun _ => hD)
                      hσB0 hothB hPB0 hdlB0 hdtB0 hbl' hbo' htl' htb'
                      (fun hc => by cases hc) (fun _ => hT) (fun hc => by cases hc) (fun _ => hB))

/-! ### 10. `conv_structure_eta_loop` -/

theorem conv_structure_eta_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStructureEtaLoopSpec W (Proof.Core.conv_structure_eta_loop (Proof.Core.body fs)) := by
  unfold ConvStructureEtaLoopSpec
  intro G Δ iter en x y c sp induct params fields tx ty start
    e c1 s s1 e1 c2 s2 s3 e2 c3 s4 s5 e3 c4 ax yVs yargs o out
    hinv hxR haxB hle hEnd hF32 hLen hYArgs hforY hargsB hoA hxUs hyUs h
  rw [Proof.Core.conv_structure_eta_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_structure_eta_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_be hnext with ⟨rfl, hge⟩ | ⟨rfl, hStartLt, hStart1, hEnd1⟩
  · rw [hEnd] at hge
    cases Result.ok_injective h
    refine ⟨fun en' hc => ?_, fun _ _ hc => by cases hc⟩
    cases hc
    have hEq : params.val + iter.start.val = yargs.length := by omega
    refine ⟨G, EnginePost.refl hinv, fun _ _ _ => ?_⟩
    rw [hEq, List.drop_length]
    exact .etaConvFieldsNil
  · rw [hEnd] at hStartLt hEnd1
    obtain ⟨iU32, hiU32, h⟩ := bind_eq_ok h
    have hiU32Val : iU32.val = iter.start.val := by
      simp only [lift] at hiU32; cases Result.ok_injective hiU32
      exact u32_cast_usize_val_be (by omega)
    obtain ⟨⟨r0, e1'⟩, hproj, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hprojPost⟩ := ih.project hinv hxR haxB (hxUs Δ hoA) hproj
    obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
    have hs6Spec :
        (∀ r' en', s6 = .inl (r', en') →
          ∃ G', EnginePost W G Δ en en' G' ∧ (∀ val, r' = .Ok val → val = false)) ∧
        (∀ en2, s6 = .inr (en2, x, y, c, sp, induct, params, fields, tx, ty,
            start, iter1, e, c1, s, s1, e1, c2, s2, s3, e2, c3, s4, s5, e3, c4) →
          ∃ G2 p a, EnginePost W G Δ en en2 G2 ∧
            yargs[params.val + iter.start.val]? = some a ∧
            Evidence W G2.locals o (.project ax induct iter.start.val p) ∧
            ConversionEvidence W G2.locals o p a) := by
      cases r0 with
      | Err eErr =>
        cases Result.ok_injective hs6
        exact ⟨fun _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ hok => by cases hok⟩,
          fun _ hc => by cases hc⟩
      | Ok pv =>
        obtain ⟨p, hpR, hpSc, hpUs, hpEv⟩ := hprojPost
        rw [hiU32Val] at hpEv
        obtain ⟨i1, hi1, hs6⟩ := bind_eq_ok hs6
        obtain ⟨i2, hi2, hs6⟩ := bind_eq_ok hs6
        obtain ⟨fieldV, hfieldIdx, hs6⟩ := bind_eq_ok hs6
        have hi2Val : i2.val = start.val + params.val + iter.start.val := by
          rw [usize_add_val_be hi2, usize_add_val_be hi1]
        have hIdx1 : e1'.s.spine_args.val[i2.val]? = some fieldV := vec_index_usize_be hfieldIdx
        have hIdx0 : en.s.spine_args.val[start.val + params.val + iter.start.val]? =
            yVs[params.val + iter.start.val]? := hYArgs iter.start.val hStartLt
        have hltY : params.val + iter.start.val < yargs.length := by omega
        have hltYVs : params.val + iter.start.val < yVs.length := by rw [hforY.length_eq]; exact hltY
        obtain ⟨a, haGet⟩ : ∃ a, yargs[params.val + iter.start.val]? = some a :=
          ⟨yargs[params.val + iter.start.val]'hltY, List.getElem?_eq_getElem hltY⟩
        obtain ⟨fv0, hfv0Get⟩ : ∃ fv0, yVs[params.val + iter.start.val]? = some fv0 :=
          ⟨yVs[params.val + iter.start.val]'hltYVs, List.getElem?_eq_getElem hltYVs⟩
        have hfvEq : fv0 = fieldV := by
          rw [hfv0Get] at hIdx0
          have h1 := hp1.ext.spine_args _ _ hIdx0
          rw [← hi2Val] at h1
          exact Option.some.inj (h1.symm.trans hIdx1)
        subst hfvEq
        have hfvR0 : ReadsVal (EngineRd en) fv0 a := forall₂_getElem_be hforY hfv0Get haGet
        have hfvR1 : ReadsVal (EngineRd e1') fv0 a := hfvR0.mono hp1.ext
        have hG1fv : G1.handles.val fv0 = G.handles.val fv0 := hp1.ghost.valOrigin hfvR0
        have hfvMem : fv0 ∈ yVs := List.mem_of_getElem? hfv0Get
        have haMem : a ∈ yargs := List.mem_of_getElem? haGet
        obtain ⟨⟨r1, e2'⟩, hconv, hs6⟩ := bind_eq_ok hs6
        obtain ⟨G2, hp2, hconvPost⟩ := ih.conv hp1.inv hpR hfvR1
          (hp1.sameD.symm ▸ hpSc en.d.val haxB)
          (hp1.sameD.symm ▸ hargsB a haMem)
          ((hpUs.trans hxUs) Δ hoA) (hG1fv.symm ▸ (hyUs fv0 hfvMem) Δ hoA) hconv
        have hp12 := hp1.trans hp2
        obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
        have hs6Eq : s6 = s7 := by
          cases s7 <;> exact (Result.ok_injective hs6).symm
        subst hs6Eq
        cases r1 with
        | Err eErr =>
          cases Result.ok_injective hs7
          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G2, hp12, fun _ hok => by cases hok⟩),
            (fun _ hc => by cases hc)⟩
        | Ok b1 =>
          cases b1 with
          | false =>
            cases Result.ok_injective hs7
            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G2, hp12, fun _ hok => by cases hok; rfl⟩),
              (fun _ hc => by cases hc)⟩
          | true =>
            cases Result.ok_injective hs7
            refine ⟨(fun _ _ hc => by cases hc), fun en2 hc => ?_⟩
            cases hc
            have hconvEv := hconvPost rfl
            refine ⟨G2, p, a, hp12, haGet,
              fun Δ' hcur hal' => (Evidence.mono_locals hp2.ghost.locals hpEv) Δ' hcur (hxUs Δ' hal'),
              fun Δ' hcur hal' => hconvEv Δ' hcur
                (LocalOrigin.join_allows_refines
                  ((hpUs.trans hxUs) Δ' hal') (hG1fv.symm ▸ hyUs fv0 hfvMem Δ' hal')).1⟩
    cases s6 with
    | inl pErr =>
      rcases pErr with ⟨r', en'⟩
      cases Result.ok_injective h
      refine ⟨(fun _ hc => by cases hc), fun r'' en'' hc => ?_⟩
      cases hc
      exact hs6Spec.1 r' en' rfl
    | inr t =>
      have htEq : ∃ en2, t = (en2, x, y, c, sp, induct, params, fields, tx, ty,
          start, iter1, e, c1, s, s1, e1, c2, s2, s3, e2, c3, s4, s5, e3, c4) := by
        cases r0 with
        | Err _ => cases Result.ok_injective hs6
        | Ok _ =>
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨_, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨⟨r1, e2'⟩, _, hs6⟩ := bind_eq_ok hs6
          obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
          have : Sum.inr t = s7 := by cases s7 <;> exact (Result.ok_injective hs6).symm
          rw [← this] at hs7
          cases r1 with
          | Err _ => cases Result.ok_injective hs7
          | Ok b1 =>
            cases b1 with
            | false => cases Result.ok_injective hs7
            | true => exact ⟨e2', (Sum.inr.inj (Result.ok_injective hs7)).symm⟩
      obtain ⟨en2, rfl⟩ := htEq
      obtain ⟨G2, p, a, hp12, haGet, hpEv2, hconvEv2⟩ := hs6Spec.2 en2 rfl
      have hYArgs2 : ∀ j < fields.val, en2.s.spine_args.val[start.val + params.val + j]? = yVs[params.val + j]? := by
        intro j hj
        have hlt : params.val + j < yVs.length := by rw [hforY.length_eq]; omega
        obtain ⟨u, hu⟩ : ∃ u, yVs[params.val + j]? = some u :=
          ⟨yVs[params.val + j]'hlt, List.getElem?_eq_getElem hlt⟩
        have h0 := hYArgs j hj
        rw [hu] at h0 ⊢
        exact hp12.ext.spine_args _ _ h0
      have hforY2 : List.Forall₂ (ReadsVal (EngineRd en2)) yVs yargs :=
        hforY.imp (fun _ _ hr => hr.mono hp12.ext)
      have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
      have hyUs2 : ∀ u ∈ yVs, UsableBy o (G2.handles.val u) := fun u hu => by
        obtain ⟨_, hru⟩ := forall₂_mem_reads_be hforY hu
        rw [hp12.ghost.valOrigin hru]; exact hyUs u hu
      have hrec := ih.conv_structure_eta_loop hp12.inv (hxR.mono hp12.ext)
        (hp12.sameD.symm ▸ haxB) (by omega) hEnd1 hF32 hLen hYArgs2 hforY2
        (fun a' ha' => hp12.sameD.symm ▸ hargsB a' ha') hoA (hG2x.symm ▸ hxUs) hyUs2 h
      refine ⟨fun en' hout => ?_, fun r' en' hout => ?_⟩
      · obtain ⟨G3, hp3, hrestEv⟩ := hrec.1 en' hout
        refine ⟨G3, hp12.trans hp3, fun Δ' hcur hal' => ?_⟩
        have hdrop : yargs.drop (params.val + iter.start.val) =
            a :: yargs.drop (params.val + (iter.start.val + 1)) := by
          have hlt : params.val + iter.start.val < yargs.length := by omega
          have hcons := List.drop_eq_getElem_cons hlt
          have haEl : yargs[params.val + iter.start.val]'hlt = a :=
            Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans haGet)
          rw [hcons, haEl, Nat.add_assoc]
        rw [hdrop]
        have hp3' := (Evidence.mono_locals hp3.ghost.locals hpEv2) Δ' hcur hal'
        have hconv3' := conv_ev_mono_be hp3.ghost.locals hconvEv2 Δ' hcur hal'
        have hrest' := hrestEv Δ' hcur hal'
        rw [hStart1] at hrest'
        rcases hconv3' with hC | hC
        · exact .etaConvFieldsCons (dir := true) hp3' (fun _ => hC) (fun hc => by cases hc) hrest'
        · exact .etaConvFieldsCons (dir := false) hp3' (fun hc => by cases hc) (fun _ => hC) hrest'
      · obtain ⟨G3, hp3, hfalse⟩ := hrec.2 r' en' hout
        exact ⟨G3, hp12.trans hp3, hfalse⟩

/-! ### 11. `conv_structure_eta` -/

theorem conv_structure_eta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv_structure_eta (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_structure_eta.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_structure_eta.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  have hslotY := view_val_slot hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c lvls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨bTy, hbTy, h⟩ := bind_eq_ok h
        cases bTy with
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
        | false =>
          have hNotTyX : ¬ IsTypeV ax := view_is_type_spec hvw hxR hbTy
          obtain ⟨rDecl, hrDecl, h⟩ := bind_eq_ok h
          cases rDecl with
          | Err _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | Ok declVal =>
            obtain ⟨cd, hcdW, _, _, hcdKind, _, _⟩ := hinv.world.decl vw c declVal hvw hrDecl
            dsimp only at h
            cases hk : declVal.kind with
            | Constructor induct params fields =>
              rw [hk] at hcdKind h
              obtain ⟨bNr, hbNr, h⟩ := bind_eq_ok h
              cases bNr with
              | false =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
              | true =>
                have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw induct hvw hbNr
                obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
                obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                split at h
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
                · rename_i hneI
                  have hEqU : i1 = i2 := by
                    by_contra hne
                    exact hneI (bne_iff_ne.mpr hne)
                  obtain ⟨cus, yargs, rfl⟩ : ∃ cus yargs, ay = .neutral (.const c cus .Constructor) yargs := by
                    cases hyR with
                    | neutral hsv hhd _ =>
                      rw [hslotY] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
                    | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                      rw [hslotY] at hsv; cases hsv
                  obtain ⟨yVs, hyH, hforY, hyUs, hyBel⟩ := neu_spine_info_be hinv hslotY hyR
                  have hiLenVal : iLen.val = yVs.length := view_spine_len_spec hvw hyH hiLen
                  have hi1Val : i1.val = iLen.val := by
                    simp only [lift] at hi1; cases Result.ok_injective hi1; exact usize_cast_u32_val_be iLen
                  have hi2Val : i2.val = params.val + fields.val := usize_add_val_be hi2
                  have hYargsLen : yargs.length = params.val + fields.val := by
                    rw [← hforY.length_eq, ← hiLenVal, ← hi1Val, hEqU, hi2Val]
                  have hF32 : fields.val ≤ 2 ^ 32 := by
                    have hlt32 : iLen.val < 2 ^ 32 := iLen.bv.isLt
                    have hEqV : i1.val = i2.val := congrArg UScalar.val hEqU
                    omega
                  obtain ⟨⟨r1, e1⟩, hvt1, h⟩ := bind_eq_ok h
                  obtain ⟨G1, hp1, hvt1Post⟩ := ih.value_type hinv hxR haxB hxA hvt1
                  cases r1 with
                  | Err _ =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G1, hp1, trivial⟩
                  | Ok txV =>
                    obtain ⟨tx, htxR, htxSc, htxUs, htxEv⟩ := hvt1Post
                    have hyR1 : ReadsVal (EngineRd e1) y (.neutral (.const c cus .Constructor) yargs) :=
                      hyR.mono hp1.ext
                    have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
                    obtain ⟨⟨r2, e2⟩, hvt2, h⟩ := bind_eq_ok h
                    obtain ⟨G2, hp2, hvt2Post⟩ := ih.value_type hp1.inv hyR1
                      (hp1.sameD.symm ▸ hayB) (hG1y.symm ▸ hyA) hvt2
                    have hp12 := hp1.trans hp2
                    cases r2 with
                    | Err _ =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12, trivial⟩
                    | Ok tyV =>
                      obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Post
                      rw [hG1y] at htyUs htyEv
                      have htxR2 : ReadsVal (EngineRd e2) txV tx := htxR.mono hp2.ext
                      have hG2tx : G2.handles.val txV = G1.handles.val txV := hp2.ghost.valOrigin htxR
                      obtain ⟨⟨r3, e3⟩, hct, h⟩ := bind_eq_ok h
                      obtain ⟨G3, hp3, hctPost⟩ := ih.conv_types hp2.inv htxR2 htyR
                        (hp12.sameD.symm ▸ htxSc en.d.val haxB)
                        (hp12.sameD.symm ▸ htySc en.d.val hayB)
                        (hG2tx.symm ▸ htxUs Δ hxA) (htyUs Δ hyA) hct
                      have hp13 := hp12.trans hp3
                      cases r3 with
                      | Err _ =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G3, hp13, trivial⟩
                      | Ok b3 =>
                        cases b3 with
                        | false =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G3, hp13, fun hc => by cases hc⟩
                        | true =>
                          have htyConv := hctPost rfl
                          obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
                          obtain ⟨spRec, hspIdx, h⟩ := bind_eq_ok h
                          obtain ⟨startU, hstartU, h⟩ := bind_eq_ok h
                          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                          have hspGet3 : e3.s.spines.val[sp.val]? = some spRec := by
                            have hi3V : i3.val = sp.val := by
                              simp only [lift] at hi3; cases Result.ok_injective hi3; exact usize_cast_u32_val_be sp
                            rw [← hi3V]; exact vec_index_usize_be hspIdx
                          obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_be hspGet3 (hyH.mono hp13.ext)
                          have hstartVal : startU.val = spRec.start.val := by
                            simp only [lift] at hstartU; cases Result.ok_injective hstartU
                            exact usize_cast_u32_val_be spRec.start
                          let oJoin := (G.handles.val x).join (G.handles.val y)
                          obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                          have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
                          have hyUs3 : ∀ u ∈ yVs, UsableBy oJoin (G3.handles.val u) := fun u hu => by
                            obtain ⟨_, hru⟩ := forall₂_mem_reads_be hforY hu
                            rw [hp13.ghost.valOrigin hru]; exact (hyUs u hu).trans huY
                          have hYArgs3 : ∀ j < fields.val,
                              e3.s.spine_args.val[startU.val + params.val + j]? = yVs[params.val + j]? := by
                            intro j hj
                            have hspLen : spRec.len.val = params.val + fields.val := by
                              rw [← hyVsLen, hforY.length_eq, hYargsLen]
                            rw [hstartVal, Nat.add_assoc]
                            exact hyArgsGet (params.val + j) (by omega)
                          have hloop := ih.conv_structure_eta_loop hp13.inv (hxR.mono hp13.ext)
                            (hp13.sameD.symm ▸ haxB) (Nat.zero_le _) rfl hF32 hYargsLen.symm
                            hYArgs3 (hforY.imp (fun _ _ hr => hr.mono hp13.ext))
                            (fun a ha => hp13.sameD.symm ▸ hyBel en.d.val hayB a ha)
                            hoJoinA (hG3x.symm ▸ huX) hyUs3 hs1
                          cases s1 with
                          | inr p =>
                            rcases p with ⟨r', en''⟩
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            obtain ⟨G4, hp4, hfalse⟩ := hloop.2 r' en'' rfl
                            refine ⟨G4, hp13.trans hp4, ?_⟩
                            cases r' with
                            | Err _ => trivial
                            | Ok b' => intro hb'; exact absurd (hfalse b' rfl) (by rw [hb']; decide)
                          | inl en'' =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            obtain ⟨G4, hp4, hfieldsEv⟩ := hloop.1 en'' rfl
                            refine ⟨G4, hp13.trans hp4, fun _ Δ' hcur hal' => ?_⟩
                            have htx' := (Evidence.mono_locals
                              (LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)) htxEv)
                              Δ' hcur (huX Δ' hal')
                            have hty' := (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals) htyEv)
                              Δ' hcur (huY Δ' hal')
                            have htyC' := conv_ev_mono_be hp4.ghost.locals htyConv Δ' hcur
                              (LocalOrigin.join_allows_refines
                                (hG2tx.symm ▸ htxUs Δ' (huX Δ' hal'))
                                (htyUs Δ' (huY Δ' hal'))).1
                            have hfields' : Derives W Δ' (.etaConvFields ax induct 0 (yargs.drop params.val)) := by
                              simpa using hfieldsEv Δ' hcur hal'
                            rcases htyC' with hT | hT
                            · exact .inl (.convStructEta (.etaConv (dir := true) hNotTyX hcdW hcdKind
                                hNonrec hYargsLen htx' hty' (fun _ => hT) (fun hc => by cases hc) hfields'))
                            · exact .inl (.convStructEta (.etaConv (dir := false) hNotTyX hcdW hcdKind
                                hNonrec hYargsLen htx' hty' (fun hc => by cases hc) (fun _ => hT) hfields'))
            | _ =>
              rw [hk] at h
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

/-! ### 12. `conv_unit` -/

theorem conv_unit_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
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
    have hNotTyX : ¬ IsTypeV ax := view_is_type_spec hvw hxR hbX
    obtain ⟨bY, hbY, h⟩ := bind_eq_ok h
    cases bY with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    | false =>
      have hNotTyY : ¬ IsTypeV ay := view_is_type_spec hvw hyR hbY
      obtain ⟨⟨r0, e1⟩, hvt1, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hvt1Post⟩ := ih.value_type hinv hxR haxB hxA hvt1
      cases r0 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok tV =>
        obtain ⟨t, htR, htSc, htUs, htEv⟩ := hvt1Post
        obtain ⟨⟨r1, e2⟩, hwh, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htR
          (hp1.sameD.symm ▸ htSc en.d.val haxB) (htUs Δ hxA) hwh
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok tWhV =>
          obtain ⟨tWh, htWhR, htWhSc, htWhUs, htWhEv⟩ := hwhPost
          have htWhUsX : UsableBy (G.handles.val x) (G2.handles.val tWhV) := htWhUs.trans htUs
          obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
          obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
          have hslotT := view_val_slot hvw2 hv2
          cases v2 with
          | Neutral hd sp =>
            cases hd with
            | Const ind lvls cls =>
              cases cls with
              | Inductive =>
                obtain ⟨bNr, hbNr, h⟩ := bind_eq_ok h
                cases bNr with
                | false =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp12, fun hc => by cases hc⟩
                | true =>
                  have hNonrec : NonrecStructure W ind := hp2.inv.world.nonrecStructure vw2 ind hvw2 hbNr
                  obtain ⟨rDeclI, hrDeclI, h⟩ := bind_eq_ok h
                  cases rDeclI with
                  | Err _ =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G2, hp12, trivial⟩
                  | Ok declI =>
                    obtain ⟨di, hdiW, _, _, hdiKind, _, _⟩ := hp2.inv.world.decl vw2 ind declI hvw2 hrDeclI
                    dsimp only at h
                    cases hkI : declI.kind with
                    | Inductive params ni ctors rec refl nst all res idx =>
                      rw [hkI] at hdiKind h
                      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                      split at h
                      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G2, hp12, fun hc => by cases hc⟩
                      · rename_i hneP
                        have hEqU : i2 = params := by
                          by_contra hne
                          exact hneP (bne_iff_ne.mpr hne)
                        obtain ⟨is, targs, rfl⟩ : ∃ is targs, tWh = .neutral (.const ind is .Inductive) targs := by
                          cases htWhR with
                          | neutral hsv hhd _ =>
                            rw [hslotT] at hsv; cases hsv; cases hhd; exact ⟨_, _, rfl⟩
                          | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                            rw [hslotT] at hsv; cases hsv
                        obtain ⟨tVs, htH, hforT, _, _⟩ := neu_spine_info_be hp2.inv hslotT htWhR
                        have hi1Val : i1.val = tVs.length := view_spine_len_spec hvw2 htH hi1
                        have hi2Val : i2.val = i1.val := by
                          simp only [lift] at hi2; cases Result.ok_injective hi2; exact usize_cast_u32_val_be i1
                        have hTargsLen : targs.length = params.val := by
                          rw [← hforT.length_eq, ← hi1Val, ← hi2Val, hEqU]
                        obtain ⟨ctor, hctorIdx, h⟩ := bind_eq_ok h
                        have hctorGet : ctors.val[0]? = some ctor := vec_index_usize_be hctorIdx
                        obtain ⟨rDeclC, hrDeclC, h⟩ := bind_eq_ok h
                        cases rDeclC with
                        | Err _ =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G2, hp12, trivial⟩
                        | Ok declC =>
                          obtain ⟨cd, hcdW, _, _, hcdKind, _, _⟩ := hp2.inv.world.decl vw2 ctor declC hvw2 hrDeclC
                          obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
                          cases b3 with
                          | false =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G2, hp12, fun hc => by cases hc⟩
                          | true =>
                            obtain ⟨cpar, cparams, hcdKindC⟩ :
                                ∃ cpar cparams, cd.kind = .Constructor cpar cparams 0#usize := by
                              cases hkC : declC.kind with
                              | Constructor cp cpr nf =>
                                rw [hkC] at hb3 hcdKind
                                cases hnf : nf.val with
                                | zero =>
                                  have hnf0 : nf = 0#usize := UScalar.eq_of_val_eq hnf
                                  subst hnf0; exact ⟨cp, cpr, hcdKind⟩
                                | succ _ => dsimp only at hb3; rw [hnf] at hb3; cases Result.ok_injective hb3
                              | _ =>
                                rw [hkC] at hb3; cases Result.ok_injective hb3
                            have hyR2 : ReadsVal (EngineRd e2) y ay := hyR.mono hp12.ext
                            have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
                            obtain ⟨⟨r4, e3⟩, hvt2, h⟩ := bind_eq_ok h
                            obtain ⟨G3, hp3, hvt2Post⟩ := ih.value_type hp2.inv hyR2
                              (hp12.sameD.symm ▸ hayB) (hG2y.symm ▸ hyA) hvt2
                            have hp13 := hp12.trans hp3
                            cases r4 with
                            | Err _ =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G3, hp13, trivial⟩
                            | Ok tyV =>
                              obtain ⟨ty, htyR, htySc, htyUs, htyEv⟩ := hvt2Post
                              rw [hG2y] at htyUs htyEv
                              have htWhR3 : ReadsVal (EngineRd e3) tWhV (.neutral (.const ind is .Inductive) targs) :=
                                htWhR.mono hp3.ext
                              have hG3tWh : G3.handles.val tWhV = G2.handles.val tWhV := hp3.ghost.valOrigin htWhR
                              obtain ⟨G4, hp4, hctPost⟩ := ih.conv_types hp3.inv htWhR3 htyR
                                (hp13.sameD.symm ▸ htWhSc en.d.val (htSc en.d.val haxB))
                                (hp13.sameD.symm ▸ htySc en.d.val hayB)
                                (hG3tWh.symm ▸ htWhUsX Δ hxA) (htyUs Δ hyA) h
                              refine ⟨G4, hp13.trans hp4, ?_⟩
                              cases r with
                              | Err _ => trivial
                              | Ok bRes =>
                                intro hbRes Δ' hcur hal'
                                obtain ⟨_, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
                                have hvt1' := (Evidence.mono_locals
                                  (LocalTable.Grows.trans hp2.ghost.locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals)) htEv)
                                  Δ' hcur (huX Δ' hal')
                                have hwh' := (Evidence.mono_locals (LocalTable.Grows.trans hp3.ghost.locals hp4.ghost.locals) htWhEv)
                                  Δ' hcur (htUs Δ' (huX Δ' hal'))
                                have hvt2' := (Evidence.mono_locals hp4.ghost.locals htyEv)
                                  Δ' hcur (huY Δ' hal')
                                have htyC' := hctPost hbRes Δ' hcur
                                  (LocalOrigin.join_allows_refines
                                    (hG3tWh.symm ▸ htWhUsX Δ' (huX Δ' hal'))
                                    (htyUs Δ' (huY Δ' hal'))).1
                                rcases htyC' with hT | hT
                                · exact .inl (.convUnit (dir := true) hNotTyX hNotTyY hvt1' hwh' hNonrec
                                    hdiW hdiKind hTargsLen hctorGet hcdW hcdKindC hvt2'
                                    (fun _ => hT) (fun hc => by cases hc))
                                · exact .inl (.convUnit (dir := false) hNotTyX hNotTyY hvt1' hwh' hNonrec
                                    hdiW hdiKind hTargsLen hctorGet hcdW hcdKindC hvt2'
                                    (fun hc => by cases hc) (fun _ => hT))
                    | _ =>
                      rw [hkI] at h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12, fun hc => by cases hc⟩
              | _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp12, fun hc => by cases hc⟩
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, fun hc => by cases hc⟩
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, fun hc => by cases hc⟩

end Layered.Nbe.Physical
