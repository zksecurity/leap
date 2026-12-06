import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE

/-!
# Batch E (4/4): Main Conversion Driver (`Conv.lean`)

Proves the `Proof.Core.body` step theorems for the final 7 conversion components of `Proof.Core`:
1. `conv_cold_step` (`ConvStepSpec`)
2. `conv_delta_step` (`ConvStepSpec`)
3. `conv_step_step` (`ConvStepSpec`)
4. `conv_closure_step` (`ConvClosureSpec`)
5. `conv_loop0_step` (`ConvLoop0Spec`)
6. `conv_fn_step` (`ConvTypesSpec`)
7. `conv_types_step` (`ConvTypesSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

open Kernel.nbe
open Layered.Nbe

/-! ### Local Helpers -/

private theorem LocalTable.Grows.trans_cv {L1 L2 L3 : LocalTable}
    (h12 : LocalTable.Grows L1 L2) (h23 : LocalTable.Grows L2 L3) :
    LocalTable.Grows L1 L3 :=
  fun c i l h => h23 c i l (h12 c i l h)

private theorem derives_lift_locals_cv {W} {L1 L2 : LocalTable} {Δ : Ctx} {f : Form}
    (hL : LocalTable.Grows L1 L2) (hcur : FrameCurrent Δ L2)
    (hd : Derives W { Δ with locals := L1 Δ.context } f) :
    Derives W Δ f :=
  hd.mono_locals (L' := Δ.locals) (fun i l hl => by rw [hcur i]; exact hL Δ.context i l hl)

private theorem conv_ev_mono_cv {W} {L1 L2 : LocalTable} {o : LocalOrigin} {a b : CVal}
    (hL : LocalTable.Grows L1 L2) (hev : ConversionEvidence W L1 o a b) :
    ConversionEvidence W L2 o a b := fun Δ hcur hal => by
  have h0 := hev { Δ with locals := L1 Δ.context } (fun _ => rfl) (by cases o <;> exact hal)
  exact h0.imp (derives_lift_locals_cv hL hcur) (derives_lift_locals_cv hL hcur)

private theorem v_eq_iff_cv {x y : nbe.V} {b : Bool}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq x y = ok b) : b = true ↔ x = y := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  cases Result.ok_injective h
  exact decide_eq_true_iff

private theorem usize_cast_u32_val_cv (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem vec_index_usize_cv {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem origin_allows_locals_cv {o : LocalOrigin} {Δ : Ctx} {L}
    (h : o.Allows Δ) : o.Allows { Δ with locals := L } := by
  cases o <;> exact h

private theorem result_map_done_spec {r : core.result.Result Bool nbe.Failure}
    {r' : core.result.Result nbe.Step nbe.Failure}
    (h : core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r () = ok r') :
    match r with
    | .Ok b => r' = .Ok (.Done b)
    | .Err e => r' = .Err e := by
  unfold core.result.Result.map at h
  cases r with
  | Err e => cases Result.ok_injective h; rfl
  | Ok b =>
    unfold nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep
      nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep.call_once
      nbe.Step.Done.constructor at h
    simp only [bind_ok] at h
    cases Result.ok_injective h; rfl

private theorem biguint_arc_eq_true {a b : alloc.sync.Arc num_bigint.biguint.BigUint}
    (h : alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint a b = ok true) :
    a.val = b.val := by
  unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint at h
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec] at h
  exact of_decide_eq_true (Result.ok_injective h)

private theorem node_str_eq_true {s1 s2 : alloc.sync.Arc String}
    (h : expr_ast.Node.Insts.CoreCmpPartialEqNode.eq (.Str s1) (.Str s2) = ok true) :
    s1 = s2 := by
  simp only [expr_ast.Node.Insts.CoreCmpPartialEqNode.eq, expr_ast.Node.read_discriminant,
    ↓reduceIte, alloc.sync.Arc.eq,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq] at h
  exact beq_iff_eq.mp (Result.ok_injective h)

private theorem usable_join_left_cv {o1 o2 : LocalOrigin} :
    UsableBy (o1.join o2) o1 := fun _ h => by
  cases o1 <;> cases o2 <;> simp [LocalOrigin.join, LocalOrigin.Allows] at h ⊢ <;> exact h

private theorem usable_join_right_cv {Δ : Ctx} {o1 o2 : LocalOrigin}
    (h1 : o1.Allows Δ) (h2 : o2.Allows Δ) :
    UsableBy (o1.join o2) o2 := (LocalOrigin.join_allows_refines h1 h2).2.2

private theorem usable_join_pair_cv {o ox oy : LocalOrigin}
    (hx : UsableBy o ox) (hy : UsableBy o oy) : UsableBy o (ox.join oy) := fun Δ h =>
  (LocalOrigin.join_allows_refines (hx Δ h) (hy Δ h)).1

private theorem usable_join_comm_cv {Δ : Ctx} {ox oy : LocalOrigin}
    (hx : ox.Allows Δ) (hy : oy.Allows Δ) :
    UsableBy (ox.join oy) (oy.join ox) :=
  usable_join_pair_cv (usable_join_right_cv hx hy) usable_join_left_cv

private theorem proj_head_info_cv {W G Δ} {en : nbe.Engine} {v sx : nbe.V}
    {nx ix sp : U32} {av : CVal}
    (hinv : Inv W G Δ en)
    (hslot : (EngineRd en).slotVal v = some (.Neutral (.Proj nx ix sx) sp))
    (hr : ReadsVal (EngineRd en) v av) :
    ∃ (vsx : CVal) (args : List CVal),
      av = .neutral (.proj nx ix.val vsx) args ∧
      ReadsVal (EngineRd en) sx vsx ∧
      UsableBy (G.handles.val v) (G.handles.val sx) ∧
      (av.Below en.d.val → vsx.Below en.d.val) := by
  cases hr with
  | neutral hsv hhd hsp =>
    rw [hslot] at hsv; cases hsv
    cases hhd with
    | proj hsxR =>
      obtain ⟨vs, hvsH, _⟩ := SpineHandles.of_reads hsp
      obtain ⟨hno, _⟩ := hinv.neuOrigin v (.Proj nx ix sx) sp vs hslot hvsH
      refine ⟨_, _, rfl, hsxR, ?_, ?_⟩
      · intro Δ' hal'
        rw [hno] at hal'
        exact usable_join_left_cv Δ' hal'
      · intro hB
        cases hB with
        | neutral hhB _ => cases hhB with | proj h => exact h
  | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
    rw [hslot] at hsv; cases hsv

private def ConvStepPost (W : World) (G : Ghost) (e2 : nbe.Engine) (x y : nbe.V)
    (ax ay : CVal) (r : core.result.Result nbe.Step nbe.Failure) (G2 : Ghost) : Prop :=
  match r with
  | .Err _ => True
  | .Ok (.Done b) =>
    b = true → ConversionEvidence W G2.locals ((G.handles.val x).join (G.handles.val y)) ax ay
  | .Ok (.Next a b) =>
    ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
      va.Below e2.d.val ∧ vb.Below e2.d.val ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val a) ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val b) ∧
      ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
        ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
        (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
        (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))

private theorem conv_step_post_mono {W G G1 G2 Δ} {en e1 e2 : nbe.Engine} {x y : nbe.V}
    {ax ay : CVal} {r : core.result.Result nbe.Step nbe.Failure}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (hp1 : EnginePost W G Δ en e1 G1)
    (hp2 : EnginePost W G1 Δ e1 e2 G2)
    (hpost : ConvStepPost W G1 e2 x y ax ay r G2) :
    ∃ G', EnginePost W G Δ en e2 G' ∧ ConvStepPost W G e2 x y ax ay r G' := by
  have hGx : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
  have hGy : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
  refine ⟨G2, hp1.trans hp2, ?_⟩
  unfold ConvStepPost at hpost ⊢
  cases r with
  | Err _ => trivial
  | Ok st =>
    cases st with
    | Done b => dsimp only at hpost ⊢; rw [hGx, hGy] at hpost; exact hpost
    | Next a b => dsimp only at hpost ⊢; rw [hGx, hGy] at hpost; exact hpost

private theorem step_back_l {W} {G : Ghost} {x : nbe.V} {oY : LocalOrigin} {ax ax' ay : CVal}
    (hstep : Evidence W G.locals (G.handles.val x) (.step ax ax'))
    {Δ' : Ctx} (hext : LocalsExtends (G.locals Δ'.context) Δ'.locals)
    (hal : ((G.handles.val x).join oY).Allows Δ')
    (hconv : Derives W Δ' (.conv ax' ay) ∨ Derives W Δ' (.conv ay ax')) :
    Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax) := by
  have hxA' : (G.handles.val x).Allows Δ' := usable_join_left_cv Δ' hal
  have hs0 : Derives W { Δ' with locals := G.locals Δ'.context } (.step ax ax') :=
    hstep { Δ' with locals := G.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hxA')
  have hs' : Derives W Δ' (.step ax ax') := hs0.mono_locals (L' := Δ'.locals) hext
  rcases hconv with hc | hc
  · exact .inl (.convStepL (dir := true) hs' (fun _ => hc) (fun h => by cases h))
  · exact .inl (.convStepL (dir := false) hs' (fun h => by cases h) (fun _ => hc))

private theorem step_back_r {W} {G : Ghost} {Δ : Ctx} {y : nbe.V} {oX : LocalOrigin} {ax ay ay' : CVal}
    (hoxA : oX.Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hstep : Evidence W G.locals (G.handles.val y) (.step ay ay'))
    {Δ' : Ctx} (hext : LocalsExtends (G.locals Δ'.context) Δ'.locals)
    (hal : (oX.join (G.handles.val y)).Allows Δ')
    (hconv : Derives W Δ' (.conv ax ay') ∨ Derives W Δ' (.conv ay' ax)) :
    Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax) := by
  have hyA' : (G.handles.val y).Allows Δ' := usable_join_right_cv hoxA hyA Δ' hal
  have hs0 : Derives W { Δ' with locals := G.locals Δ'.context } (.step ay ay') :=
    hstep { Δ' with locals := G.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hyA')
  have hs' : Derives W Δ' (.step ay ay') := hs0.mono_locals (L' := Δ'.locals) hext
  rcases hconv with hc | hc
  · exact .inl (.convStepR (dir := true) hs' (fun _ => hc) (fun h => by cases h))
  · exact .inl (.convStepR (dir := false) hs' (fun h => by cases h) (fun _ => hc))

private theorem unwrap_or_opt_spec {α : Type} (o : Option α) (d : α) :
    core.option.Option.unwrap_or o d = match o with | some v => v | none => d := by
  cases o <;> rfl

private theorem vec_index_usize_of_get_cv {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have hget : v[i.val]? = some x := by simpa [alloc.vec.Vec.getElem?_Nat_eq] using h
  rw [hget]

private theorem has_nat_predecessor_mono_cv {W G G1 Δ} {en e1 : nbe.Engine} {vw : nbe.View} {v : nbe.V}
    (hp : EnginePost W G Δ en e1 G1)
    (hvw : nbe.Engine.view en = ok vw)
    (hhas : nbe.View.has_nat_predecessor vw v = ok true) :
    ∃ vw1, nbe.Engine.view e1 = ok vw1 ∧ nbe.View.has_nat_predecessor vw1 v = ok true := by
  let vw1 : nbe.View :=
    { t := e1.t, s := e1.s, nodes := e1.nodes, «meta» := e1.«meta»,
      env := e1.env, context := e1.context, known := e1.known }
  have hvw1 : nbe.Engine.view e1 = ok vw1 := rfl
  refine ⟨vw1, hvw1, ?_⟩
  unfold nbe.View.has_nat_predecessor at hhas ⊢
  obtain ⟨v1, hv1, hhas⟩ := bind_eq_ok hhas
  have hslot0 := view_val_slot hvw hv1
  have hslot1 : (EngineRd e1).slotVal v = some v1 := hp.ext.vals v v1 hslot0
  have hv1' : nbe.View.val vw1 v = ok v1 := by
    unfold nbe.View.val
    obtain ⟨slot, hget, hvalEq⟩ : ∃ slot, e1.s.vals.val[v.val]? = some slot ∧ slot.val = v1 := by
      unfold Rd.slotVal EngineRd at hslot1
      cases hg : e1.s.vals.val[v.val]? with
      | none => rw [hg] at hslot1; cases hslot1
      | some sl => rw [hg] at hslot1; exact ⟨sl, rfl, Option.some.inj hslot1⟩
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Slot) e1.s.vals
        (UScalar.cast .Usize v) = ok slot := by
      apply vec_index_usize_of_get_cv
      rw [usize_cast_u32_val_cv]; exact hget
    simp only [lift, bind_ok]
    rw [hidx, bind_ok, hvalEq]
  rw [hv1', bind_ok]
  have hknEq : vw1.known = vw.known := by
    have h0 := view_spec hvw
    change e1.known = vw.known
    rw [h0.2.2.2.2.2.2, hp.sameKnown]
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const c lvls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨b, hb, hhas⟩ := bind_eq_ok hhas
        dsimp only
        rw [hknEq, hb, bind_ok]
        cases b with
        | false => simp at hhas
        | true =>
          simp only [↓reduceIte] at hhas ⊢
          obtain ⟨slen, hslen, hhas⟩ := bind_eq_ok hhas
          have hslen1 : nbe.View.spine_len vw1 sp = ok slen := by
            unfold nbe.View.spine_len at hslen ⊢
            obtain ⟨isp, hisp, hslen⟩ := bind_eq_ok hslen
            obtain ⟨spRec, hspIdx, hslen⟩ := bind_eq_ok hslen
            cases Result.ok_injective hslen
            have hget0 : en.s.spines.val[isp.val]? = some spRec := by
              have h0 := view_spec hvw
              have hgetVw := vec_index_usize_cv hspIdx
              rw [h0.2.1] at hgetVw; exact hgetVw
            have hget1 : e1.s.spines.val[isp.val]? = some spRec := hp.ext.spines _ _ hget0
            rw [hisp, bind_ok, vec_index_usize_of_get_cv hget1, bind_ok]
          rw [hslen1, bind_ok]; exact hhas
      | _ => simp at hhas
    | _ => simp at hhas
  | Nat i =>
    obtain ⟨i1, hi1, hhas⟩ := bind_eq_ok hhas
    obtain ⟨a, haIdx, hhas⟩ := bind_eq_ok hhas
    have hget0 : en.s.nats.val[i1.val]? = some a := by
      have h0 := view_spec hvw
      have hgetVw := vec_index_usize_cv haIdx
      rw [h0.2.1] at hgetVw; exact hgetVw
    have hget1 : e1.s.nats.val[i1.val]? = some a := hp.ext.nats _ _ hget0
    dsimp only
    rw [hi1, bind_ok, vec_index_usize_of_get_cv hget1, bind_ok]
    exact hhas
  | _ => simp at hhas

/-! ### 1. `conv_cold` -/

theorem conv_cold_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStepSpec W (Proof.Core.conv_cold (Proof.Core.body fs)) := by
  unfold ConvStepSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_cold.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_cold.body] at h
  obtain ⟨⟨r0, e1⟩, hpi, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hpiPost⟩ := ih.proof_irrelevant hinv hxR hyR haxB hayB hxA hyA hpi
  cases r0 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok opt =>
    cases opt with
    | some bPi =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, fun hb => hpiPost (by rw [hb])⟩
    | none =>
      have hxR1 : ReadsVal (EngineRd e1) x ax := hxR.mono hp1.ext
      have hyR1 : ReadsVal (EngineRd e1) y ay := hyR.mono hp1.ext
      have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
      have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hslotX := view_val_slot hvw1 hv1
      have hslotY := view_val_slot hvw1 hv2
      -- Prove the unified specification for `s : Sum Engine (Result Step Failure × Engine)`
      have hsSpec :
          (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G1 Δ e1 e2 G2) ∧
          (∀ r' e2, s = .inr (r', e2) →
            ∃ G2, EnginePost W G1 Δ e1 e2 G2 ∧
              match r' with
              | .Err _ => True
              | .Ok (.Done b) =>
                b = true → ConversionEvidence W G2.locals ((G1.handles.val x).join (G1.handles.val y)) ax ay
              | .Ok (.Next a b) =>
                ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
                  va.Below e2.d.val ∧ vb.Below e2.d.val ∧
                  UsableBy ((G1.handles.val x).join (G1.handles.val y)) (G2.handles.val a) ∧
                  UsableBy ((G1.handles.val x).join (G1.handles.val y)) (G2.handles.val b) ∧
                  ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
                    ((G1.handles.val x).join (G1.handles.val y)).Allows Δ' →
                    (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                    (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
        -- Helper for neutral-lam / lam-neutral / lam-lam / neutral-nat / nat-neutral / neutral-str / str-neutral
        have hInlRefl : ∀ {P : core.result.Result nbe.Step nbe.Failure → nbe.Engine → Prop},
            ok (Sum.inl e1) = ok s →
            (∀ e2, s = .inl e2 → ∃ G2, EnginePost W G1 Δ e1 e2 G2) ∧
            (∀ r' e2, s = .inr (r', e2) → P r' e2) := fun hhs => by
          cases Result.ok_injective hhs
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1, EnginePost.refl hp1.inv⟩), (fun _ _ hc => by cases hc)⟩
        cases v1 with
        | Neutral hx1 spx1 =>
          cases v2 with
          | Lam d2 env2 body2 =>
            obtain ⟨ch1, args1, rfl⟩ : ∃ ch1 args1, ax = .neutral ch1 args1 := by
              cases hxR1 with
              | neutral hsv _ _ => rw [hslotX] at hsv; cases hsv; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotX] at hsv; cases hsv
            obtain ⟨σ2, rfl⟩ : ∃ σ2, ay = .lam d2 σ2 body2 := by
              cases hyR1 with
              | lam hsv _ => rw [hslotY] at hsv; cases hsv; exact ⟨_, rfl⟩
              | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            obtain ⟨⟨r1, e2⟩, heta, hs⟩ := bind_eq_ok hs
            obtain ⟨r2, hmap, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            obtain ⟨G2, hp2, hetaPost⟩ := ih.conv_eta hp1.inv hyR1 hxR1
              (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ haxB)
              (hG1y.symm ▸ hyA) (hG1x.symm ▸ hxA) heta
            have hmapS := result_map_done_spec hmap
            refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
            cases hc
            refine ⟨G2, hp2, ?_⟩
            cases r1 with
            | Err _ => rw [hmapS]; trivial
            | Ok b1 =>
              rw [hmapS]; intro hb1
              exact conv_evidence_comm (hG1y.symm ▸ hyA) (hG1x.symm ▸ hxA) (hetaPost hb1)
          | Nat _ =>
            obtain ⟨ch1, args1, rfl⟩ : ∃ ch1 args1, ax = .neutral ch1 args1 := by
              cases hxR1 with
              | neutral hsv _ _ => rw [hslotX] at hsv; cases hsv; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotX] at hsv; cases hsv
            obtain ⟨k, rfl⟩ : ∃ k, ay = .nat k := by
              cases hyR1 with
              | nat hsv _ => rw [hslotY] at hsv; cases hsv; exact ⟨_, rfl⟩
              | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | str hsv | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            obtain ⟨⟨r1, e2⟩, hnc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hncPost⟩ := Inv.of_nat_constructor hp1.inv hyR1 hnc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, trivial⟩)⟩
            | Ok val1 =>
              cases Result.ok_injective hs
              obtain ⟨vc, hvcR, hvcCl, hG2v, hncW⟩ := hncPost
              refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
              cases hc
              have hG2x : G2.handles.val x = G1.handles.val x := hp2.ghost.valOrigin hxR1
              refine ⟨G2, hp2, .neutral ch1 args1, vc, hxR1.mono hp2.ext, hvcR,
                hp2.sameD.symm ▸ hp1.sameD.symm ▸ haxB, hvcCl _, ?_, ?_, ?_⟩
              · rw [hG2x]; exact usable_join_left_cv
              · rw [hG2v]; exact fun _ _ => trivial
              · intro Δ' _ _ hconv
                rcases hconv with h1 | h1
                · exact .inl (.convNatR hncW h1)
                · exact .inr (.convNatL hncW h1)
          | Str eStr =>
            obtain ⟨ch1, args1, rfl⟩ : ∃ ch1 args1, ax = .neutral ch1 args1 := by
              cases hxR1 with
              | neutral hsv _ _ => rw [hslotX] at hsv; cases hsv; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotX] at hsv; cases hsv
            have hayEq : ay = .str eStr := by
              cases hyR1 with
              | str hsv => rw [hslotY] at hsv; cases hsv; rfl
              | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            subst hayEq
            obtain ⟨⟨r1, e2⟩, hsc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hscPost⟩ := ih.string_constructor hp1.inv hyR1 hsc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, trivial⟩)⟩
            | Ok optC =>
              cases optC with
              | none =>
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
              | some cV =>
                obtain ⟨vc, hvcR, hvcCl, hG2c, hscEv⟩ := hscPost
                obtain ⟨⟨r2, e3⟩, hwh, hs⟩ := bind_eq_ok hs
                obtain ⟨G3, hp3, hwhPost⟩ := ih.whnf hp2.inv hvcR (hvcCl _)
                  (by rw [hG2c]; trivial) hwh
                have hp23 := hp2.trans hp3
                cases r2 with
                | Err _ =>
                  cases Result.ok_injective hs
                  exact ⟨(fun _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G3, hp23, trivial⟩)⟩
                | Ok val2 =>
                  cases Result.ok_injective hs
                  obtain ⟨vc', hvc'R, hvc'Sc, hvc'Us, hwhEv⟩ := hwhPost
                  rw [hG2c] at hvc'Us hwhEv
                  have hG3x : G3.handles.val x = G1.handles.val x := hp23.ghost.valOrigin hxR1
                  refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                  cases hc
                  refine ⟨G3, hp23, .neutral ch1 args1, vc', hxR1.mono hp23.ext, hvc'R,
                    hp23.sameD.symm ▸ hp1.sameD.symm ▸ haxB, hvc'Sc _ (hvcCl _), ?_, ?_, ?_⟩
                  · rw [hG3x]; exact usable_join_left_cv
                  · exact fun Δ' _ => hvc'Us Δ' trivial
                  · intro Δ' hext _ hconv
                    have hsc0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.strCtor (.str eStr) vc) :=
                      (Evidence.mono_locals hp3.ghost.locals hscEv) { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hwh0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.whnf vc vc') :=
                      hwhEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hsc' := hsc0.mono_locals (L' := Δ'.locals) hext
                    have hwh' := hwh0.mono_locals (L' := Δ'.locals) hext
                    rcases hconv with h1 | h1
                    · exact .inl (.convStrR hsc' hwh' h1)
                    · exact .inr (.convStrL hsc' hwh' h1)
          | Neutral _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Unused => exact hInlRefl hs
        | Lam d1 env1 body1 =>
          obtain ⟨σ1, rfl⟩ : ∃ σ1, ax = .lam d1 σ1 body1 := by
            cases hxR1 with
            | lam hsv _ => rw [hslotX] at hsv; cases hsv; exact ⟨_, rfl⟩
            | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
              rw [hslotX] at hsv; cases hsv
          cases v2 with
          | Neutral _ _ =>
            obtain ⟨ch2, args2, rfl⟩ : ∃ ch2 args2, ay = .neutral ch2 args2 := by
              cases hyR1 with
              | neutral hsv _ _ => rw [hslotY] at hsv; cases hsv; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            obtain ⟨⟨r1, e2⟩, heta, hs⟩ := bind_eq_ok hs
            obtain ⟨r2, hmap, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            obtain ⟨G2, hp2, hetaPost⟩ := ih.conv_eta hp1.inv hxR1 hyR1
              (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
              (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) heta
            have hmapS := result_map_done_spec hmap
            refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
            cases hc
            refine ⟨G2, hp2, ?_⟩
            cases r1 with
            | Err _ => rw [hmapS]; trivial
            | Ok b1 => rw [hmapS]; exact hetaPost
          | Lam d2 env2 body2 =>
            obtain ⟨σ2, rfl⟩ : ∃ σ2, ay = .lam d2 σ2 body2 := by
              cases hyR1 with
              | lam hsv _ => rw [hslotY] at hsv; cases hsv; exact ⟨_, rfl⟩
              | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            obtain ⟨⟨r1, e2⟩, hlam, hs⟩ := bind_eq_ok hs
            obtain ⟨r2, hmap, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            obtain ⟨G2, hp2, hlamPost⟩ := ih.conv_lambdas hp1.inv hxR1 hyR1 trivial trivial
              (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
              (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) hlam
            have hmapS := result_map_done_spec hmap
            refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
            cases hc
            refine ⟨G2, hp2, ?_⟩
            cases r1 with
            | Err _ => rw [hmapS]; trivial
            | Ok b1 => rw [hmapS]; exact hlamPost
          | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact hInlRefl hs
        | Nat _ =>
          cases v2 with
          | Neutral _ _ =>
            obtain ⟨k, rfl⟩ : ∃ k, ax = .nat k := by
              cases hxR1 with
              | nat hsv _ => rw [hslotX] at hsv; cases hsv; exact ⟨_, rfl⟩
              | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | str hsv | unused hsv =>
                rw [hslotX] at hsv; cases hsv
            obtain ⟨ch2, args2, rfl⟩ : ∃ ch2 args2, ay = .neutral ch2 args2 := by
              cases hyR1 with
              | neutral hsv _ _ => rw [hslotY] at hsv; cases hsv; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            obtain ⟨⟨r1, e2⟩, hnc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hncPost⟩ := Inv.of_nat_constructor hp1.inv hxR1 hnc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, trivial⟩)⟩
            | Ok val1 =>
              cases Result.ok_injective hs
              obtain ⟨vc, hvcR, hvcCl, hG2v, hncW⟩ := hncPost
              have hG2y : G2.handles.val y = G1.handles.val y := hp2.ghost.valOrigin hyR1
              refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
              cases hc
              refine ⟨G2, hp2, vc, .neutral ch2 args2, hvcR, hyR1.mono hp2.ext,
                hvcCl _, hp2.sameD.symm ▸ hp1.sameD.symm ▸ hayB, ?_, ?_, ?_⟩
              · rw [hG2v]; exact fun _ _ => trivial
              · rw [hG2y]; exact usable_join_right_cv (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA)
              · intro Δ' _ _ hconv
                rcases hconv with h1 | h1
                · exact .inl (.convNatL hncW h1)
                · exact .inr (.convNatR hncW h1)
          | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact hInlRefl hs
        | Str eStr =>
          cases v2 with
          | Neutral _ _ =>
            have haxEq : ax = .str eStr := by
              cases hxR1 with
              | str hsv => rw [hslotX] at hsv; cases hsv; rfl
              | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | unused hsv =>
                rw [hslotX] at hsv; cases hsv
            subst haxEq
            obtain ⟨ch2, args2, rfl⟩ : ∃ ch2 args2, ay = .neutral ch2 args2 := by
              cases hyR1 with
              | neutral hsv _ _ => rw [hslotY] at hsv; cases hsv; exact ⟨_, _, rfl⟩
              | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
                rw [hslotY] at hsv; cases hsv
            obtain ⟨⟨r1, e2⟩, hsc, hs⟩ := bind_eq_ok hs
            obtain ⟨G2, hp2, hscPost⟩ := ih.string_constructor hp1.inv hxR1 hsc
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc),
                (fun _ _ hc => by cases hc; exact ⟨G2, hp2, trivial⟩)⟩
            | Ok optC =>
              cases optC with
              | none =>
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
              | some cV =>
                obtain ⟨vc, hvcR, hvcCl, hG2c, hscEv⟩ := hscPost
                obtain ⟨⟨r2, e3⟩, hwh, hs⟩ := bind_eq_ok hs
                obtain ⟨G3, hp3, hwhPost⟩ := ih.whnf hp2.inv hvcR (hvcCl _)
                  (by rw [hG2c]; trivial) hwh
                have hp23 := hp2.trans hp3
                cases r2 with
                | Err _ =>
                  cases Result.ok_injective hs
                  exact ⟨(fun _ hc => by cases hc),
                    (fun _ _ hc => by cases hc; exact ⟨G3, hp23, trivial⟩)⟩
                | Ok val2 =>
                  cases Result.ok_injective hs
                  obtain ⟨vc', hvc'R, hvc'Sc, hvc'Us, hwhEv⟩ := hwhPost
                  rw [hG2c] at hvc'Us hwhEv
                  have hG3y : G3.handles.val y = G1.handles.val y := hp23.ghost.valOrigin hyR1
                  refine ⟨(fun _ hc => by cases hc), fun r' e2' hc => ?_⟩
                  cases hc
                  refine ⟨G3, hp23, vc', .neutral ch2 args2, hvc'R, hyR1.mono hp23.ext,
                    hvc'Sc _ (hvcCl _), hp23.sameD.symm ▸ hp1.sameD.symm ▸ hayB, ?_, ?_, ?_⟩
                  · exact fun Δ' _ => hvc'Us Δ' trivial
                  · rw [hG3y]; exact usable_join_right_cv (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA)
                  · intro Δ' hext _ hconv
                    have hsc0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.strCtor (.str eStr) vc) :=
                      (Evidence.mono_locals hp3.ghost.locals hscEv) { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hwh0 : Derives W { Δ' with locals := G3.locals Δ'.context } (.whnf vc vc') :=
                      hwhEv { Δ' with locals := G3.locals Δ'.context } (fun _ => rfl) trivial
                    have hsc' := hsc0.mono_locals (L' := Δ'.locals) hext
                    have hwh' := hwh0.mono_locals (L' := Δ'.locals) hext
                    rcases hconv with h1 | h1
                    · exact .inl (.convStrL hsc' hwh' h1)
                    · exact .inr (.convStrR hsc' hwh' h1)
          | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Str _ | Unused => exact hInlRefl hs
        | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Unused => exact hInlRefl hs
      cases s with
      | inr p =>
        rcases p with ⟨r', e2⟩
        obtain ⟨G2, hp2, hpost⟩ := hsSpec.2 r' e2 rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact conv_step_post_mono hxR hyR hp1 hp2 hpost
      | inl e2 =>
        obtain ⟨G2, hp2⟩ := hsSpec.1 e2 rfl
        have hp12 := hp1.trans hp2
        have hxR2 : ReadsVal (EngineRd e2) x ax := hxR.mono hp12.ext
        have hyR2 : ReadsVal (EngineRd e2) y ay := hyR.mono hp12.ext
        have hG2x : G2.handles.val x = G.handles.val x := hp12.ghost.valOrigin hxR
        have hG2y : G2.handles.val y = G.handles.val y := hp12.ghost.valOrigin hyR
        obtain ⟨⟨r1, e3⟩, hse1, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hse1Post⟩ := ih.conv_structure_eta hp2.inv hxR2 hyR2
          (hp12.sameD.symm ▸ haxB) (hp12.sameD.symm ▸ hayB)
          (hG2x.symm ▸ hxA) (hG2y.symm ▸ hyA) hse1
        have hp13 := hp12.trans hp3
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, trivial⟩
        | Ok b1 =>
          cases b1 with
          | true =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hev := hse1Post rfl
            rw [hG2x, hG2y] at hev
            exact ⟨G3, hp13, fun _ => hev⟩
          | false =>
            have hxR3 : ReadsVal (EngineRd e3) x ax := hxR.mono hp13.ext
            have hyR3 : ReadsVal (EngineRd e3) y ay := hyR.mono hp13.ext
            have hG3x : G3.handles.val x = G.handles.val x := hp13.ghost.valOrigin hxR
            have hG3y : G3.handles.val y = G.handles.val y := hp13.ghost.valOrigin hyR
            obtain ⟨⟨r2, e4⟩, hse2, h⟩ := bind_eq_ok h
            obtain ⟨G4, hp4, hse2Post⟩ := ih.conv_structure_eta hp3.inv hyR3 hxR3
              (hp13.sameD.symm ▸ hayB) (hp13.sameD.symm ▸ haxB)
              (hG3y.symm ▸ hyA) (hG3x.symm ▸ hxA) hse2
            have hp14 := hp13.trans hp4
            cases r2 with
            | Err _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G4, hp14, trivial⟩
            | Ok b2 =>
              cases b2 with
              | true =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hev := hse2Post rfl
                rw [hG3x, hG3y] at hev
                exact ⟨G4, hp14, fun _ => conv_evidence_comm hyA hxA hev⟩
              | false =>
                have hxR4 : ReadsVal (EngineRd e4) x ax := hxR.mono hp14.ext
                have hyR4 : ReadsVal (EngineRd e4) y ay := hyR.mono hp14.ext
                have hG4x : G4.handles.val x = G.handles.val x := hp14.ghost.valOrigin hxR
                have hG4y : G4.handles.val y = G.handles.val y := hp14.ghost.valOrigin hyR
                obtain ⟨⟨r3, e5⟩, hcu, h⟩ := bind_eq_ok h
                obtain ⟨r4, hmap, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨G5, hp5, hcuPost⟩ := ih.conv_unit hp4.inv hxR4 hyR4
                  (hp14.sameD.symm ▸ haxB) (hp14.sameD.symm ▸ hayB)
                  (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hcu
                have hmapS := result_map_done_spec hmap
                refine ⟨G5, hp14.trans hp5, ?_⟩
                cases r3 with
                | Err _ => rw [hmapS]; trivial
                | Ok b3 =>
                  rw [hmapS]; intro hb3
                  have hev := hcuPost hb3
                  rw [hG4x, hG4y] at hev
                  exact hev

/-! ### 2. `conv_delta` -/

private theorem conv_delta_next_pair_cv {W} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V}
    {ax ay : CVal} {sx sy : Option nbe.V} {vx vy : nbe.V}
    (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hsx : ∀ x', sx = some x' →
      ∃ ax', ReadsVal (EngineRd en) x' ax' ∧ ax'.Below en.d.val ∧
        UsableBy (G.handles.val x) (G.handles.val x') ∧
        Evidence W G.locals (G.handles.val x) (.step ax ax'))
    (hsy : ∀ y', sy = some y' →
      ∃ ay', ReadsVal (EngineRd en) y' ay' ∧ ay'.Below en.d.val ∧
        UsableBy (G.handles.val y) (G.handles.val y') ∧
        Evidence W G.locals (G.handles.val y) (.step ay ay'))
    (hvx : lift (core.option.Option.unwrap_or sx x) = ok vx)
    (hvy : lift (core.option.Option.unwrap_or sy y) = ok vy) :
    ∃ va vb, ReadsVal (EngineRd en) vx va ∧ ReadsVal (EngineRd en) vy vb ∧
      va.Below en.d.val ∧ vb.Below en.d.val ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G.handles.val vx) ∧
      UsableBy ((G.handles.val x).join (G.handles.val y)) (G.handles.val vy) ∧
      ∀ Δ', LocalsExtends (G.locals Δ'.context) Δ'.locals →
        ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
        (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
        (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax)) := by
  simp only [lift, unwrap_or_opt_spec] at hvx hvy
  cases sx with
  | none =>
    cases Result.ok_injective hvx
    cases sy with
    | none =>
      cases Result.ok_injective hvy
      exact ⟨ax, ay, hxR, hyR, haxB, hayB, usable_join_left_cv, usable_join_right_cv hxA hyA, (fun _ _ _ h => h)⟩
    | some y' =>
      cases Result.ok_injective hvy
      obtain ⟨ay', hy'R, hay'B, hy'Us, hy'Ev⟩ := hsy y' rfl
      refine ⟨ax, ay', hxR, hy'R, haxB, hay'B,
        usable_join_left_cv, hy'Us.trans (usable_join_right_cv hxA hyA), ?_⟩
      intro Δ' hext hal hconv
      exact step_back_r hxA hyA hy'Ev hext hal hconv
  | some x' =>
    cases Result.ok_injective hvx
    obtain ⟨ax', hx'R, hax'B, hx'Us, hx'Ev⟩ := hsx x' rfl
    cases sy with
    | none =>
      cases Result.ok_injective hvy
      refine ⟨ax', ay, hx'R, hyR, hax'B, hayB,
        hx'Us.trans usable_join_left_cv, usable_join_right_cv hxA hyA, ?_⟩
      intro Δ' hext hal hconv
      exact step_back_l hx'Ev hext hal hconv
    | some y' =>
      cases Result.ok_injective hvy
      obtain ⟨ay', hy'R, hay'B, hy'Us, hy'Ev⟩ := hsy y' rfl
      refine ⟨ax', ay', hx'R, hy'R, hax'B, hay'B,
        hx'Us.trans usable_join_left_cv, hy'Us.trans (usable_join_right_cv hxA hyA), ?_⟩
      intro Δ' hext hal hconv
      have h1 := step_back_r hxA hyA hy'Ev hext hal hconv
      exact step_back_l hx'Ev hext hal h1

theorem conv_delta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStepSpec W (Proof.Core.conv_delta (Proof.Core.body fs)) := by
  unfold ConvStepSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_delta.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_delta.body] at h
  -- Helper for a single `step` / `delta_step` producing `Sum.inl eNext` or `Sum.inr (Next ...)`
  have hStepPostL : ∀ {G0 e0 e1 r0}
      (hp0 : EnginePost W G Δ en e0 G0)
      (hst : StepResult W G0 Δ e0 e1 x ax r0),
      ∃ G1, EnginePost W G Δ en e1 G1 ∧
        match r0 with
        | .Err _ => True
        | .Ok none => True
        | .Ok (some x') =>
          ∃ va vb, ReadsVal (EngineRd e1) x' va ∧ ReadsVal (EngineRd e1) y vb ∧
            va.Below e1.d.val ∧ vb.Below e1.d.val ∧
            UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val x') ∧
            UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val y) ∧
            ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
              ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
              (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
              (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax)) := by
    intro G0 e0 e1 r0 hp0 hst
    obtain ⟨G1, hp1, hstP⟩ := hst
    have hp01 := hp0.trans hp1
    refine ⟨G1, hp01, ?_⟩
    cases r0 with
    | Err _ => trivial
    | Ok opt =>
      cases opt with
      | none => trivial
      | some x' =>
        obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hstP
        have hG0x : G0.handles.val x = G.handles.val x := hp0.ghost.valOrigin hxR
        have hG1y : G1.handles.val y = G.handles.val y := hp01.ghost.valOrigin hyR
        rw [hG0x] at hx'Us hx'Ev
        refine ⟨ax', ay, hx'R, hyR.mono hp01.ext,
          hp01.sameD.symm ▸ hax'Sc en.d.val haxB, hp01.sameD.symm ▸ hayB,
          hx'Us.trans usable_join_left_cv, hG1y.symm ▸ usable_join_right_cv hxA hyA, ?_⟩
        intro Δ' hext hal hconv
        have hxA' : (G.handles.val x).Allows Δ' := usable_join_left_cv Δ' hal
        have hs0 := hx'Ev { Δ' with locals := G1.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hxA')
        have hs' := hs0.mono_locals (L' := Δ'.locals) hext
        rcases hconv with hc | hc
        · exact .inl (.convStepL (dir := true) hs' (fun _ => hc) (fun h => by cases h))
        · exact .inl (.convStepL (dir := false) hs' (fun h => by cases h) (fun _ => hc))
  have hStepPostR : ∀ {G0 e0 e1 r0}
      (hp0 : EnginePost W G Δ en e0 G0)
      (hst : StepResult W G0 Δ e0 e1 y ay r0),
      ∃ G1, EnginePost W G Δ en e1 G1 ∧
        match r0 with
        | .Err _ => True
        | .Ok none => True
        | .Ok (some y') =>
          ∃ va vb, ReadsVal (EngineRd e1) x va ∧ ReadsVal (EngineRd e1) y' vb ∧
            va.Below e1.d.val ∧ vb.Below e1.d.val ∧
            UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val x) ∧
            UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val y') ∧
            ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
              ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
              (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
              (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax)) := by
    intro G0 e0 e1 r0 hp0 hst
    obtain ⟨G1, hp1, hstP⟩ := hst
    have hp01 := hp0.trans hp1
    refine ⟨G1, hp01, ?_⟩
    cases r0 with
    | Err _ => trivial
    | Ok opt =>
      cases opt with
      | none => trivial
      | some y' =>
        obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hstP
        have hG0y : G0.handles.val y = G.handles.val y := hp0.ghost.valOrigin hyR
        have hG1x : G1.handles.val x = G.handles.val x := hp01.ghost.valOrigin hxR
        rw [hG0y] at hy'Us hy'Ev
        refine ⟨ax, ay', hxR.mono hp01.ext, hy'R,
          hp01.sameD.symm ▸ haxB, hp01.sameD.symm ▸ hay'Sc en.d.val hayB,
          hG1x.symm ▸ usable_join_left_cv, hy'Us.trans (usable_join_right_cv hxA hyA), ?_⟩
        intro Δ' hext hal hconv
        have hyA' : (G.handles.val y).Allows Δ' := usable_join_right_cv hxA hyA Δ' hal
        have hs0 := hy'Ev { Δ' with locals := G1.locals Δ'.context } (fun _ => rfl) (origin_allows_locals_cv hyA')
        have hs' := hs0.mono_locals (L' := Δ'.locals) hext
        rcases hconv with hc | hc
        · exact .inl (.convStepR (dir := true) hs' (fun _ => hc) (fun h => by cases h))
        · exact .inl (.convStepR (dir := false) hs' (fun h => by cases h) (fun _ => hc))
  -- Stage 0: `reduces_first x`
  obtain ⟨vw0, _, h⟩ := bind_eq_ok h
  obtain ⟨b0, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs0Spec :
      (∀ e1, s = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
      (∀ r' e1, s = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          match r' with
          | .Err _ => True
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next a b) =>
            ∃ va vb, ReadsVal (EngineRd e1) a va ∧ ReadsVal (EngineRd e1) b vb ∧
              va.Below e1.d.val ∧ vb.Below e1.d.val ∧
              UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val a) ∧
            UsableBy ((G.handles.val x).join (G.handles.val y)) (G1.handles.val b) ∧
              ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
                ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
    cases b0 with
    | false =>
      cases Result.ok_injective hs
      exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
    | true =>
      obtain ⟨⟨r0, e1⟩, hst, hs⟩ := bind_eq_ok hs
      obtain ⟨G1, hp1, hP⟩ := hStepPostL (EnginePost.refl hinv) (ih.step hinv hxR haxB hxA hst)
      cases r0 with
      | Err _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, trivial⟩)⟩
      | Ok opt =>
        cases opt with
        | none =>
          cases Result.ok_injective hs
          exact ⟨(fun _ hc => by cases hc; exact ⟨G1, hp1⟩), (fun _ _ hc => by cases hc)⟩
        | some r1 =>
          cases Result.ok_injective hs
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, hP⟩)⟩
  cases s with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hs0Spec.2 r' e1 rfl
  | inl e1 =>
    obtain ⟨G1, hp1⟩ := hs0Spec.1 e1 rfl
    -- Stage 1: `reduces_first y`
    obtain ⟨vw1, _, h⟩ := bind_eq_ok h
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1Spec :
        (∀ e2, s1 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
        (∀ r' e2, s1 = .inr (r', e2) →
          ∃ G2, EnginePost W G Δ en e2 G2 ∧
            match r' with
            | .Err _ => True
            | .Ok (.Done b) =>
              b = true → ConversionEvidence W G2.locals ((G.handles.val x).join (G.handles.val y)) ax ay
            | .Ok (.Next a b) =>
              ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
                va.Below e2.d.val ∧ vb.Below e2.d.val ∧
                UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val a) ∧
                UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val b) ∧
                ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
                  ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                  (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                  (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
      cases b1 with
      | false =>
        cases Result.ok_injective hs1
        exact ⟨(fun _ hc => by cases hc; exact ⟨G1, hp1⟩), (fun _ _ hc => by cases hc)⟩
      | true =>
        obtain ⟨⟨r0, e2⟩, hst, hs1⟩ := bind_eq_ok hs1
        have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
        obtain ⟨G2, hp2, hP⟩ := hStepPostR hp1
          (ih.step hp1.inv (hyR.mono hp1.ext) (hp1.sameD.symm ▸ hayB) (hG1y.symm ▸ hyA) hst)
        cases r0 with
        | Err _ =>
          cases Result.ok_injective hs1
          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp2, trivial⟩)⟩
        | Ok opt =>
          cases opt with
          | none =>
            cases Result.ok_injective hs1
            exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
          | some r1 =>
            cases Result.ok_injective hs1
            exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp2, hP⟩)⟩
    cases s1 with
    | inr p =>
      rcases p with ⟨r', e2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hs1Spec.2 r' e2 rfl
    | inl e2 =>
      obtain ⟨G2, hp2⟩ := hs1Spec.1 e2 rfl
      -- Stage 2: `same_head` + `congruent` + `probe_spines`
      obtain ⟨⟨same, e3⟩, hsh, h⟩ := bind_eq_ok h
      obtain ⟨hp23, hsameSound⟩ := Inv.of_same_head hp2.inv (hxR.mono hp2.ext) (hyR.mono hp2.ext) hsh
      have hp3 := hp2.trans hp23
      obtain ⟨vw2, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨rank, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hs2Spec :
          (∀ e4, s2 = .inl e4 → ∃ G4, EnginePost W G Δ en e4 G4) ∧
          (∀ r' e4, s2 = .inr (r', e4) →
            ∃ G4, EnginePost W G Δ en e4 G4 ∧
              match r' with
              | .Err _ => True
              | .Ok (.Done b) =>
                b = true → ConversionEvidence W G4.locals ((G.handles.val x).join (G.handles.val y)) ax ay
              | .Ok (.Next _ _) => False) := by
        cases same with
        | false =>
          cases Result.ok_injective hs2
          exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp3⟩), (fun _ _ hc => by cases hc)⟩
        | true =>
          change (if rank > 0#u8 then _ else _) = _ at hs2
          split at hs2
          · obtain ⟨⟨rC, e4, _⟩, hcong, hs2⟩ := bind_eq_ok hs2
            have hG2x : G2.handles.val x = G.handles.val x := hp3.ghost.valOrigin hxR
            have hG2y : G2.handles.val y = G.handles.val y := hp3.ghost.valOrigin hyR
            obtain ⟨G4, hp4, hcongPost⟩ := ih.congruent hp3.inv (hxR.mono hp3.ext) (hyR.mono hp3.ext)
              (hp3.sameD.symm ▸ haxB) (hp3.sameD.symm ▸ hayB)
              (hG2x.symm ▸ hxA) (hG2y.symm ▸ hyA) hcong
            have hp34 := hp3.trans hp4
            cases rC with
            | Err _ =>
              cases Result.ok_injective hs2
              exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp34, trivial⟩)⟩
            | Ok bC =>
              cases bC with
              | true =>
                cases Result.ok_injective hs2
                have hcev := hcongPost rfl
                rw [hG2x, hG2y] at hcev
                exact ⟨(fun _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact ⟨G4, hp34, fun _ Δ' hcur hal' => (hcev Δ' hcur hal').imp .convCong .convCong⟩)⟩
              | false =>
                obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hsameSound rfl
                subst haxN; subst hayN
                have hG4x : G4.handles.val x = G.handles.val x := hp34.ghost.valOrigin hxR
                have hG4y : G4.handles.val y = G.handles.val y := hp34.ghost.valOrigin hyR
                obtain ⟨⟨rP, e5⟩, hps, hs2⟩ := bind_eq_ok hs2
                obtain ⟨G5, hp5, hpsPost⟩ := ih.probe_spines hp34.inv
                  (hxR.mono hp34.ext) (hyR.mono hp34.ext)
                  (hp34.sameD.symm ▸ haxB) (hp34.sameD.symm ▸ hayB)
                  (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hps
                have hp35 := hp34.trans hp5
                cases rP with
                | Err _ =>
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G5, hp35, trivial⟩)⟩
                | Ok bP =>
                  cases bP with
                  | false =>
                    cases Result.ok_injective hs2
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G5, hp35⟩), (fun _ _ hc => by cases hc)⟩
                  | true =>
                    cases Result.ok_injective hs2
                    have hspEv := hpsPost rfl
                    rw [hG4x, hG4y] at hspEv
                    exact ⟨(fun _ hc => by cases hc),
                      (fun _ _ hc => by cases hc; exact ⟨G5, hp35, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
          · cases Result.ok_injective hs2
            exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp3⟩), (fun _ _ hc => by cases hc)⟩
      cases s2 with
      | inr p =>
        rcases p with ⟨r', e4⟩
        obtain ⟨G4, hp4, hP⟩ := hs2Spec.2 r' e4 rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G4, hp4, ?_⟩
        cases r' with
        | Err _ => trivial
        | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP
      | inl e4 =>
        obtain ⟨G4, hp4⟩ := hs2Spec.1 e4 rfl
        -- Stage 3: `proof_irrelevant`
        have hG4x : G4.handles.val x = G.handles.val x := hp4.ghost.valOrigin hxR
        have hG4y : G4.handles.val y = G.handles.val y := hp4.ghost.valOrigin hyR
        obtain ⟨⟨rPi, e5⟩, hpi, h⟩ := bind_eq_ok h
        obtain ⟨G5, hp5, hpiPost⟩ := ih.proof_irrelevant hp4.inv (hxR.mono hp4.ext) (hyR.mono hp4.ext)
          (hp4.sameD.symm ▸ haxB) (hp4.sameD.symm ▸ hayB)
          (hG4x.symm ▸ hxA) (hG4y.symm ▸ hyA) hpi
        have hp45 := hp4.trans hp5
        cases rPi with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G5, hp45, trivial⟩
        | Ok optPi =>
          cases optPi with
          | some bPi =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G5, hp45, fun hb => ?_⟩
            have hev := hpiPost (by rw [hb])
            rw [hG4x, hG4y] at hev
            exact hev
          | none =>
            -- Stage 4: `is_eliminator x` / `is_eliminator y`
            obtain ⟨vw3, _, h⟩ := bind_eq_ok h
            obtain ⟨b2, _, h⟩ := bind_eq_ok h
            obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
            have hs3Spec :
                (∀ e6, s3 = .inl e6 → ∃ G6, EnginePost W G Δ en e6 G6) ∧
                (∀ r' e6, s3 = .inr (r', e6) →
                  ∃ G6, EnginePost W G Δ en e6 G6 ∧
                    match r' with
                    | .Err _ => True
                    | .Ok (.Done b) =>
                      b = true → ConversionEvidence W G6.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                    | .Ok (.Next a b) =>
                      ∃ va vb, ReadsVal (EngineRd e6) a va ∧ ReadsVal (EngineRd e6) b vb ∧
                        va.Below e6.d.val ∧ vb.Below e6.d.val ∧
                        UsableBy ((G.handles.val x).join (G.handles.val y)) (G6.handles.val a) ∧
                        UsableBy ((G.handles.val x).join (G.handles.val y)) (G6.handles.val b) ∧
                        ∀ Δ', LocalsExtends (G6.locals Δ'.context) Δ'.locals →
                          ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                          (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                          (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
              cases b2 with
              | false =>
                cases Result.ok_injective hs3
                exact ⟨(fun _ hc => by cases hc; exact ⟨G5, hp45⟩), (fun _ _ hc => by cases hc)⟩
              | true =>
                obtain ⟨⟨r1, e6⟩, hst, hs3⟩ := bind_eq_ok hs3
                have hG5x : G5.handles.val x = G.handles.val x := hp45.ghost.valOrigin hxR
                obtain ⟨G6, hp6, hP⟩ := hStepPostL hp45
                  (ih.step hp45.inv (hxR.mono hp45.ext) (hp45.sameD.symm ▸ haxB) (hG5x.symm ▸ hxA) hst)
                cases r1 with
                | Err _ =>
                  cases Result.ok_injective hs3
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G6, hp6, trivial⟩)⟩
                | Ok opt =>
                  cases opt with
                  | none =>
                    cases Result.ok_injective hs3
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G6, hp6⟩), (fun _ _ hc => by cases hc)⟩
                  | some r2 =>
                    cases Result.ok_injective hs3
                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G6, hp6, hP⟩)⟩
            cases s3 with
            | inr p =>
              rcases p with ⟨r', e6⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact hs3Spec.2 r' e6 rfl
            | inl e6 =>
              obtain ⟨G6, hp6⟩ := hs3Spec.1 e6 rfl
              obtain ⟨vw4, _, h⟩ := bind_eq_ok h
              obtain ⟨b3, _, h⟩ := bind_eq_ok h
              obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
              have hs4Spec :
                  (∀ e7, s4 = .inl e7 → ∃ G7, EnginePost W G Δ en e7 G7) ∧
                  (∀ r' e7, s4 = .inr (r', e7) →
                    ∃ G7, EnginePost W G Δ en e7 G7 ∧
                      match r' with
                      | .Err _ => True
                      | .Ok (.Done b) =>
                        b = true → ConversionEvidence W G7.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                      | .Ok (.Next a b) =>
                        ∃ va vb, ReadsVal (EngineRd e7) a va ∧ ReadsVal (EngineRd e7) b vb ∧
                          va.Below e7.d.val ∧ vb.Below e7.d.val ∧
                          UsableBy ((G.handles.val x).join (G.handles.val y)) (G7.handles.val a) ∧
                          UsableBy ((G.handles.val x).join (G.handles.val y)) (G7.handles.val b) ∧
                          ∀ Δ', LocalsExtends (G7.locals Δ'.context) Δ'.locals →
                            ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                            (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                            (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
                cases b3 with
                | false =>
                  cases Result.ok_injective hs4
                  exact ⟨(fun _ hc => by cases hc; exact ⟨G6, hp6⟩), (fun _ _ hc => by cases hc)⟩
                | true =>
                  obtain ⟨⟨r1, e7⟩, hst, hs4⟩ := bind_eq_ok hs4
                  have hG6y : G6.handles.val y = G.handles.val y := hp6.ghost.valOrigin hyR
                  obtain ⟨G7, hp7, hP⟩ := hStepPostR hp6
                    (ih.step hp6.inv (hyR.mono hp6.ext) (hp6.sameD.symm ▸ hayB) (hG6y.symm ▸ hyA) hst)
                  cases r1 with
                  | Err _ =>
                    cases Result.ok_injective hs4
                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G7, hp7, trivial⟩)⟩
                  | Ok opt =>
                    cases opt with
                    | none =>
                      cases Result.ok_injective hs4
                      exact ⟨(fun _ hc => by cases hc; exact ⟨G7, hp7⟩), (fun _ _ hc => by cases hc)⟩
                    | some r2 =>
                      cases Result.ok_injective hs4
                      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G7, hp7, hP⟩)⟩
              cases s4 with
              | inr p =>
                rcases p with ⟨r', e7⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact hs4Spec.2 r' e7 rfl
              | inl e7 =>
                obtain ⟨G7, hp7⟩ := hs4Spec.1 e7 rfl
                -- Stage 5: `is_definition x` / `is_definition y` + `delta_step`
                obtain ⟨vw5, _, h⟩ := bind_eq_ok h
                obtain ⟨b4, _, h⟩ := bind_eq_ok h
                obtain ⟨b5, _, h⟩ := bind_eq_ok h
                obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
                have hs5Spec :
                    (∀ e8, s5 = .inl e8 → ∃ G8, EnginePost W G Δ en e8 G8) ∧
                    (∀ r' e8, s5 = .inr (r', e8) →
                      ∃ G8, EnginePost W G Δ en e8 G8 ∧
                        match r' with
                        | .Err _ => True
                        | .Ok (.Done b) =>
                          b = true → ConversionEvidence W G8.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                        | .Ok (.Next a b) =>
                          ∃ va vb, ReadsVal (EngineRd e8) a va ∧ ReadsVal (EngineRd e8) b vb ∧
                            va.Below e8.d.val ∧ vb.Below e8.d.val ∧
                            UsableBy ((G.handles.val x).join (G.handles.val y)) (G8.handles.val a) ∧
                            UsableBy ((G.handles.val x).join (G.handles.val y)) (G8.handles.val b) ∧
                            ∀ Δ', LocalsExtends (G8.locals Δ'.context) Δ'.locals →
                              ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                              (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                              (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
                  cases b4 with
                  | false =>
                    cases b5 with
                    | false =>
                      cases Result.ok_injective hs5
                      exact ⟨(fun _ hc => by cases hc; exact ⟨G7, hp7⟩), (fun _ _ hc => by cases hc)⟩
                    | true =>
                      obtain ⟨⟨r1, e8⟩, hds, hs5⟩ := bind_eq_ok hs5
                      have hG7y : G7.handles.val y = G.handles.val y := hp7.ghost.valOrigin hyR
                      obtain ⟨G8, hp8, hP⟩ := hStepPostR hp7
                        (ih.delta_step hp7.inv (hyR.mono hp7.ext) (hp7.sameD.symm ▸ hayB) (hG7y.symm ▸ hyA) hds)
                      cases r1 with
                      | Err _ =>
                        cases Result.ok_injective hs5
                        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, trivial⟩)⟩
                      | Ok opt =>
                        cases opt with
                        | none =>
                          cases Result.ok_injective hs5
                          exact ⟨(fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
                        | some r2 =>
                          cases Result.ok_injective hs5
                          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, hP⟩)⟩
                  | true =>
                    cases b5 with
                    | false =>
                      obtain ⟨⟨r1, e8⟩, hds, hs5⟩ := bind_eq_ok hs5
                      have hG7x : G7.handles.val x = G.handles.val x := hp7.ghost.valOrigin hxR
                      obtain ⟨G8, hp8, hP⟩ := hStepPostL hp7
                        (ih.delta_step hp7.inv (hxR.mono hp7.ext) (hp7.sameD.symm ▸ haxB) (hG7x.symm ▸ hxA) hds)
                      cases r1 with
                      | Err _ =>
                        cases Result.ok_injective hs5
                        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, trivial⟩)⟩
                      | Ok opt =>
                        cases opt with
                        | none =>
                          cases Result.ok_injective hs5
                          exact ⟨(fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
                        | some r2 =>
                          cases Result.ok_injective hs5
                          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G8, hp8, hP⟩)⟩
                    | true =>
                      -- Both `x` and `y` are definitions: unfold one or both!
                      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
                      obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
                      obtain ⟨⟨b6, e8⟩, hsh2, hs5⟩ := bind_eq_ok hs5
                      obtain ⟨hp78, _⟩ := Inv.of_same_head hp7.inv (hxR.mono hp7.ext) (hyR.mono hp7.ext) hsh2
                      have hp8 := hp7.trans hp78
                      obtain ⟨s6, hs6, hs5⟩ := bind_eq_ok hs5
                      obtain ⟨s7, hs7, hs5⟩ := bind_eq_ok hs5
                      -- Helper for an optional step result `(e9, sx, sy)`
                      let OptStepInv (eCur : nbe.Engine) (sx sy : Option nbe.V) : Prop :=
                        ∃ GCur, EnginePost W G Δ en eCur GCur ∧
                          (∀ x', sx = some x' →
                            ∃ ax', ReadsVal (EngineRd eCur) x' ax' ∧ ax'.Below eCur.d.val ∧
                              UsableBy (GCur.handles.val x) (GCur.handles.val x') ∧
                              Evidence W GCur.locals (GCur.handles.val x) (.step ax ax')) ∧
                          (∀ y', sy = some y' →
                            ∃ ay', ReadsVal (EngineRd eCur) y' ay' ∧ ay'.Below eCur.d.val ∧
                              UsableBy (GCur.handles.val y) (GCur.handles.val y') ∧
                              Evidence W GCur.locals (GCur.handles.val y) (.step ay ay'))
                      have hPairDelta : ∀ {G0 e0 e1' e2' r1 r2},
                          EnginePost W G Δ en e0 G0 →
                          Proof.Core.delta_step fs e0 x = ok (r1, e1') →
                          (∀ val1, r1 = .Ok val1 → Proof.Core.delta_step fs e1' y = ok (r2, e2')) →
                          (match r1 with
                           | .Err _ => ∃ G1, EnginePost W G Δ en e1' G1
                           | .Ok val1 =>
                             match r2 with
                             | .Err _ => ∃ G2, EnginePost W G Δ en e2' G2
                             | .Ok val2 => OptStepInv e2' val1 val2) := by
                        intro G0 e0 e1' e2' r1 r2 hp0 hds1 hds2
                        have hG0x : G0.handles.val x = G.handles.val x := hp0.ghost.valOrigin hxR
                        obtain ⟨G1', hp1', hds1P⟩ := ih.delta_step hp0.inv (hxR.mono hp0.ext)
                          (hp0.sameD.symm ▸ haxB) (hG0x.symm ▸ hxA) hds1
                        have hp01' := hp0.trans hp1'
                        cases r1 with
                        | Err _ => exact ⟨G1', hp01'⟩
                        | Ok val1 =>
                          have hG1'y : G1'.handles.val y = G.handles.val y := hp01'.ghost.valOrigin hyR
                          obtain ⟨G2', hp2', hds2P⟩ := ih.delta_step hp01'.inv (hyR.mono hp01'.ext)
                            (hp01'.sameD.symm ▸ hayB) (hG1'y.symm ▸ hyA) (hds2 val1 rfl)
                          have hp02' := hp01'.trans hp2'
                          cases r2 with
                          | Err _ => exact ⟨G2', hp02'⟩
                          | Ok val2 =>
                            refine ⟨G2', hp02', fun x' hx' => ?_, fun y' hy' => ?_⟩
                            · subst hx'
                              obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hds1P
                              have hG2'x' : G2'.handles.val x' = G1'.handles.val x' := hp2'.ghost.valOrigin hx'R
                              have hG2'x : G2'.handles.val x = G0.handles.val x :=
                                (hp02'.ghost.valOrigin hxR).trans hG0x.symm
                              refine ⟨ax', hx'R.mono hp2'.ext, hp02'.sameD.symm ▸ hax'Sc en.d.val haxB,
                                by rw [hG2'x', hG2'x]; exact hx'Us, ?_⟩
                              rw [hG2'x]; exact Evidence.mono_locals hp2'.ghost.locals hx'Ev
                            · subst hy'
                              obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hds2P
                              have hG2'y : G2'.handles.val y = G1'.handles.val y :=
                                (hp02'.ghost.valOrigin hyR).trans hG1'y.symm
                              refine ⟨ay', hy'R, hp02'.sameD.symm ▸ hay'Sc en.d.val hayB,
                                by rw [hG2'y]; exact hy'Us, by rw [hG2'y]; exact hy'Ev⟩
                      have hs6Spec :
                          (∀ e9, s6 = .inl e9 → e9 = e8) ∧
                          (∀ r' e9, s6 = .inr (.inl (r', e9)) → ∃ G9, EnginePost W G Δ en e9 G9 ∧ ∃ e, r' = .Err e) ∧
                          (∀ e9 sx sy, s6 = .inr (.inr (e9, sx, sy)) → OptStepInv e9 sx sy) := by
                        cases b6 with
                        | true =>
                          cases Result.ok_injective hs6
                          exact ⟨(fun _ hc => by cases hc; rfl), (fun _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
                        | false =>
                          obtain ⟨b7, _, hs6⟩ := bind_eq_ok hs6
                          cases b7 with
                          | true =>
                            cases Result.ok_injective hs6
                            exact ⟨(fun _ hc => by cases hc; rfl), (fun _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
                          | false =>
                            obtain ⟨b8, _, hs6⟩ := bind_eq_ok hs6
                            cases b8 with
                            | true =>
                              obtain ⟨⟨r1, e9⟩, hds1, hs6⟩ := bind_eq_ok hs6
                              have hG8x : G7.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
                              obtain ⟨G9, hp9, hds1P⟩ := ih.delta_step hp8.inv (hxR.mono hp8.ext)
                                (hp8.sameD.symm ▸ haxB) (hG8x.symm ▸ hxA) hds1
                              have hp89 := hp8.trans hp9
                              cases r1 with
                              | Err eErr =>
                                cases Result.ok_injective hs6
                                exact ⟨(fun _ hc => by cases hc),
                                  (fun _ _ hc => by cases hc; exact ⟨G9, hp89, eErr, rfl⟩),
                                  (fun _ _ _ hc => by cases hc)⟩
                              | Ok val1 =>
                                cases Result.ok_injective hs6
                                refine ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
                                cases hc
                                refine ⟨G9, hp89, fun x' hx' => ?_, fun _ hc => by cases hc⟩
                                subst hx'
                                obtain ⟨ax', hx'R, hax'Sc, hx'Us, hx'Ev⟩ := hds1P
                                have hG9x : G9.handles.val x = G7.handles.val x :=
                                  (hp89.ghost.valOrigin hxR).trans hG8x.symm
                                exact ⟨ax', hx'R, hp89.sameD.symm ▸ hax'Sc en.d.val haxB,
                                  by rw [hG9x]; exact hx'Us, by rw [hG9x]; exact hx'Ev⟩
                            | false =>
                              obtain ⟨⟨r1, e9⟩, hds1, hs6⟩ := bind_eq_ok hs6
                              have hG8y : G7.handles.val y = G.handles.val y := hp8.ghost.valOrigin hyR
                              obtain ⟨G9, hp9, hds1P⟩ := ih.delta_step hp8.inv (hyR.mono hp8.ext)
                                (hp8.sameD.symm ▸ hayB) (hG8y.symm ▸ hyA) hds1
                              have hp89 := hp8.trans hp9
                              cases r1 with
                              | Err eErr =>
                                cases Result.ok_injective hs6
                                exact ⟨(fun _ hc => by cases hc),
                                  (fun _ _ hc => by cases hc; exact ⟨G9, hp89, eErr, rfl⟩),
                                  (fun _ _ _ hc => by cases hc)⟩
                              | Ok val1 =>
                                cases Result.ok_injective hs6
                                refine ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc), fun _ _ _ hc => ?_⟩
                                cases hc
                                refine ⟨G9, hp89, (fun _ hc => by cases hc), fun y' hy' => ?_⟩
                                subst hy'
                                obtain ⟨ay', hy'R, hay'Sc, hy'Us, hy'Ev⟩ := hds1P
                                have hG9y : G9.handles.val y = G7.handles.val y :=
                                  (hp89.ghost.valOrigin hyR).trans hG8y.symm
                                exact ⟨ay', hy'R, hp89.sameD.symm ▸ hay'Sc en.d.val hayB,
                                  by rw [hG9y]; exact hy'Us, by rw [hG9y]; exact hy'Ev⟩
                      have hs7Spec :
                          (∀ e9 sx sy, s7 = .inl (e9, sx, sy) → OptStepInv e9 sx sy) ∧
                          (∀ r' e9, s7 = .inr (r', e9) → ∃ G9, EnginePost W G Δ en e9 G9 ∧ ∃ e, r' = .Err e) := by
                        cases s6 with
                        | inl e9 =>
                          have he9 := hs6Spec.1 e9 rfl
                          subst he9
                          obtain ⟨⟨r1, e10⟩, hds1, hs7⟩ := bind_eq_ok hs7
                          cases r1 with
                          | Err eErr =>
                            cases Result.ok_injective hs7
                            have hG8x : G7.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
                            obtain ⟨G10, hp10, _⟩ := ih.delta_step hp8.inv (hxR.mono hp8.ext)
                              (hp8.sameD.symm ▸ haxB) (hG8x.symm ▸ hxA) hds1
                            exact ⟨(fun _ _ _ hc => by cases hc),
                              (fun _ _ hc => by cases hc; exact ⟨G10, hp8.trans hp10, eErr, rfl⟩)⟩
                          | Ok val1 =>
                            obtain ⟨⟨r2, e11⟩, hds2, hs7⟩ := bind_eq_ok hs7
                            have hP := hPairDelta hp8 hds1 (fun _ _ => hds2)
                            cases r2 with
                            | Err eErr =>
                              cases Result.ok_injective hs7
                              obtain ⟨G11, hp11⟩ := hP
                              exact ⟨(fun _ _ _ hc => by cases hc),
                                (fun _ _ hc => by cases hc; exact ⟨G11, hp11, eErr, rfl⟩)⟩
                            | Ok val2 =>
                              cases Result.ok_injective hs7
                              exact ⟨(fun _ _ _ hc => by cases hc; exact hP), (fun _ _ hc => by cases hc)⟩
                        | inr s8 =>
                          cases s8 with
                          | inl p =>
                            rcases p with ⟨r', e9⟩
                            cases Result.ok_injective hs7
                            exact ⟨(fun _ _ _ hc => by cases hc),
                              (fun _ _ hc => by cases hc; exact hs6Spec.2.1 r' e9 rfl)⟩
                          | inr t =>
                            rcases t with ⟨e9, sx, sy⟩
                            cases Result.ok_injective hs7
                            exact ⟨(fun _ _ _ hc => by cases hc; exact hs6Spec.2.2 e9 sx sy rfl),
                              (fun _ _ hc => by cases hc)⟩
                      cases s7 with
                      | inr p =>
                        rcases p with ⟨r', e9⟩
                        cases Result.ok_injective hs5
                        obtain ⟨G9, hp9, eErr, rfl⟩ := hs7Spec.2 r' e9 rfl
                        exact ⟨(fun _ hc => by cases hc),
                          (fun _ _ hc => by cases hc; exact ⟨G9, hp9, trivial⟩)⟩
                      | inl t =>
                        rcases t with ⟨e9, sx, sy⟩
                        obtain ⟨G9, hp9, hsxP, hsyP⟩ := hs7Spec.1 e9 sx sy rfl
                        have hG9x : G9.handles.val x = G.handles.val x := hp9.ghost.valOrigin hxR
                        have hG9y : G9.handles.val y = G.handles.val y := hp9.ghost.valOrigin hyR
                        cases sx with
                        | some x' =>
                          obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
                          obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
                          cases Result.ok_injective hs5
                          have hNxt := conv_delta_next_pair_cv (hxR.mono hp9.ext) (hyR.mono hp9.ext)
                            (hp9.sameD.symm ▸ haxB) (hp9.sameD.symm ▸ hayB)
                            (hG9x.symm ▸ hxA) (hG9y.symm ▸ hyA) hsxP hsyP hv6 hv7
                          rw [hG9x, hG9y] at hNxt
                          exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp9, hNxt⟩)⟩
                        | none =>
                          cases sy with
                          | some y' =>
                            obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
                            obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
                            cases Result.ok_injective hs5
                            have hNxt := conv_delta_next_pair_cv (hxR.mono hp9.ext) (hyR.mono hp9.ext)
                              (hp9.sameD.symm ▸ haxB) (hp9.sameD.symm ▸ hayB)
                              (hG9x.symm ▸ hxA) (hG9y.symm ▸ hyA) hsxP hsyP hv6 hv7
                            rw [hG9x, hG9y] at hNxt
                            exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp9, hNxt⟩)⟩
                          | none =>
                            obtain ⟨⟨r1, e10⟩, hds1, hs5⟩ := bind_eq_ok hs5
                            cases r1 with
                            | Err _ =>
                              cases Result.ok_injective hs5
                              obtain ⟨G10, hp10, _⟩ := ih.delta_step hp9.inv (hxR.mono hp9.ext)
                                (hp9.sameD.symm ▸ haxB) (hG9x.symm ▸ hxA) hds1
                              exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G10, hp9.trans hp10, trivial⟩)⟩
                            | Ok val1 =>
                              obtain ⟨⟨r2, e11⟩, hds2, hs5⟩ := bind_eq_ok hs5
                              have hP := hPairDelta hp9 hds1 (fun _ _ => hds2)
                              cases r2 with
                              | Err _ =>
                                cases Result.ok_injective hs5
                                obtain ⟨G11, hp11⟩ := hP
                                exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, trivial⟩)⟩
                              | Ok val2 =>
                                obtain ⟨G11, hp11, hsx11, hsy11⟩ := hP
                                have hG11x : G11.handles.val x = G.handles.val x := hp11.ghost.valOrigin hxR
                                have hG11y : G11.handles.val y = G.handles.val y := hp11.ghost.valOrigin hyR
                                change (if core.option.Option.is_some val1 = true then _ else _) = _ at hs5
                                split at hs5
                                · obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
                                  obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
                                  cases Result.ok_injective hs5
                                  have hNxt := conv_delta_next_pair_cv (hxR.mono hp11.ext) (hyR.mono hp11.ext)
                                    (hp11.sameD.symm ▸ haxB) (hp11.sameD.symm ▸ hayB)
                                    (hG11x.symm ▸ hxA) (hG11y.symm ▸ hyA) hsx11 hsy11 hv6 hv7
                                  rw [hG11x, hG11y] at hNxt
                                  exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, hNxt⟩)⟩
                                · split at hs5
                                  · obtain ⟨v6, hv6, hs5⟩ := bind_eq_ok hs5
                                    obtain ⟨v7, hv7, hs5⟩ := bind_eq_ok hs5
                                    cases Result.ok_injective hs5
                                    have hNxt := conv_delta_next_pair_cv (hxR.mono hp11.ext) (hyR.mono hp11.ext)
                                      (hp11.sameD.symm ▸ haxB) (hp11.sameD.symm ▸ hayB)
                                      (hG11x.symm ▸ hxA) (hG11y.symm ▸ hyA) hsx11 hsy11 hv6 hv7
                                    rw [hG11x, hG11y] at hNxt
                                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G11, hp11, hNxt⟩)⟩
                                  · cases Result.ok_injective hs5
                                    exact ⟨(fun _ hc => by cases hc; exact ⟨G11, hp11⟩), (fun _ _ hc => by cases hc)⟩
                cases s5 with
                | inr p =>
                  rcases p with ⟨r', e8⟩
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact hs5Spec.2 r' e8 rfl
                | inl e8 =>
                  obtain ⟨G8, hp8⟩ := hs5Spec.1 e8 rfl
                  -- Stage 6: `if same then conv_spines`
                  obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
                  have hs6Spec :
                      (∀ e9, s6 = .inl e9 → ∃ G9, EnginePost W G Δ en e9 G9) ∧
                      (∀ r' e9, s6 = .inr (r', e9) →
                        ∃ G9, EnginePost W G Δ en e9 G9 ∧
                          match r' with
                          | .Err _ => True
                          | .Ok (.Done b) =>
                            b = true → ConversionEvidence W G9.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                          | .Ok (.Next _ _) => False) := by
                    cases same with
                    | false =>
                      cases Result.ok_injective hs6
                      exact ⟨(fun _ hc => by cases hc; exact ⟨G8, hp8⟩), (fun _ _ hc => by cases hc)⟩
                    | true =>
                      obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hsameSound rfl
                      subst haxN; subst hayN
                      have hG8x : G8.handles.val x = G.handles.val x := hp8.ghost.valOrigin hxR
                      have hG8y : G8.handles.val y = G.handles.val y := hp8.ghost.valOrigin hyR
                      obtain ⟨⟨r1, e9⟩, hcs, hs6⟩ := bind_eq_ok hs6
                      obtain ⟨G9, hp9, hcsPost⟩ := ih.conv_spines hp8.inv
                        (hxR.mono hp8.ext) (hyR.mono hp8.ext)
                        (hp8.sameD.symm ▸ haxB) (hp8.sameD.symm ▸ hayB)
                        (hG8x.symm ▸ hxA) (hG8y.symm ▸ hyA) hcs
                      have hp89 := hp8.trans hp9
                      cases r1 with
                      | Err _ =>
                        cases Result.ok_injective hs6
                        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G9, hp89, trivial⟩)⟩
                      | Ok b1 =>
                        cases b1 with
                        | false =>
                          cases Result.ok_injective hs6
                          exact ⟨(fun _ hc => by cases hc; exact ⟨G9, hp89⟩), (fun _ _ hc => by cases hc)⟩
                        | true =>
                          cases Result.ok_injective hs6
                          have hspEv := hcsPost rfl
                          rw [hG8x, hG8y] at hspEv
                          exact ⟨(fun _ hc => by cases hc),
                            (fun _ _ hc => by cases hc; exact ⟨G9, hp89, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
                  cases s6 with
                  | inr p =>
                    rcases p with ⟨r', e9⟩
                    obtain ⟨G9, hp9, hP⟩ := hs6Spec.2 r' e9 rfl
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    refine ⟨G9, hp9, ?_⟩
                    cases r' with
                    | Err _ => trivial
                    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP
                  | inl e9 =>
                    obtain ⟨G9, hp9⟩ := hs6Spec.1 e9 rfl
                    -- Stage 7: `Proj` congruence or fallback `conv_cold`
                    have hCold : ∀ {GCur eCur} (hpCur : EnginePost W G Δ en eCur GCur),
                        Proof.Core.conv_cold fs eCur x y = ok (r, en') →
                        ∃ G', EnginePost W G Δ en en' G' ∧
                          ConvStepPost W G en' x y ax ay r G' := by
                      intro GCur eCur hpCur hcc
                      have hGx := hpCur.ghost.valOrigin hxR
                      have hGy := hpCur.ghost.valOrigin hyR
                      obtain ⟨G', hp', hP⟩ := ih.conv_cold hpCur.inv (hxR.mono hpCur.ext) (hyR.mono hpCur.ext)
                        (hpCur.sameD.symm ▸ haxB) (hpCur.sameD.symm ▸ hayB)
                        (hGx.symm ▸ hxA) (hGy.symm ▸ hyA) hcc
                      exact conv_step_post_mono hxR hyR hpCur hp' hP
                    obtain ⟨vw6, hvw6, h⟩ := bind_eq_ok h
                    obtain ⟨v7, hv7, h⟩ := bind_eq_ok h
                    obtain ⟨v8, hv8, h⟩ := bind_eq_ok h
                    have hslotX9 := view_val_slot hvw6 hv7
                    have hslotY9 := view_val_slot hvw6 hv8
                    cases v7 with
                    | Neutral hdx spx =>
                      cases v8 with
                      | Neutral hdy spy =>
                        cases hdx with
                        | Proj nx ix sx =>
                          cases hdy with
                          | Proj ny iy sy =>
                            dsimp only at h
                            split at h
                            · rename_i hnxEq; subst hnxEq
                              split at h
                              · rename_i hixEq; subst hixEq
                                obtain ⟨b6, _, h⟩ := bind_eq_ok h
                                cases b6 with
                                | false => exact hCold hp9 h
                                | true =>
                                  obtain ⟨iL1, _, h⟩ := bind_eq_ok h
                                  obtain ⟨iL2, _, h⟩ := bind_eq_ok h
                                  split at h
                                  · obtain ⟨vsx, xs, rfl, hsxR, hsxUs, hsxB⟩ :=
                                      proj_head_info_cv hp9.inv hslotX9 (hxR.mono hp9.ext)
                                    obtain ⟨vsy, ys, rfl, hsyR, hsyUs, hsyB⟩ :=
                                      proj_head_info_cv hp9.inv hslotY9 (hyR.mono hp9.ext)
                                    have hG9x : G9.handles.val x = G.handles.val x := hp9.ghost.valOrigin hxR
                                    have hG9y : G9.handles.val y = G.handles.val y := hp9.ghost.valOrigin hyR
                                    obtain ⟨⟨r1, e10⟩, hcvS, h⟩ := bind_eq_ok h
                                    obtain ⟨G10, hp10, hcvSPost⟩ := ih.conv hp9.inv hsxR hsyR
                                      (hsxB (hp9.sameD.symm ▸ haxB)) (hsyB (hp9.sameD.symm ▸ hayB))
                                      (hsxUs Δ (hG9x.symm ▸ hxA)) (hsyUs Δ (hG9y.symm ▸ hyA)) hcvS
                                    have hp910 := hp9.trans hp10
                                    cases r1 with
                                    | Err _ =>
                                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                      exact ⟨G10, hp910, trivial⟩
                                    | Ok b1 =>
                                      cases b1 with
                                      | false => exact hCold hp910 h
                                      | true =>
                                        have hsConv := hcvSPost rfl
                                        have hG10x : G10.handles.val x = G.handles.val x := hp910.ghost.valOrigin hxR
                                        have hG10y : G10.handles.val y = G.handles.val y := hp910.ghost.valOrigin hyR
                                        obtain ⟨⟨r2, e11⟩, hcs, h⟩ := bind_eq_ok h
                                        obtain ⟨G11, hp11, hcsPost⟩ := ih.conv_spines hp910.inv
                                          (hxR.mono hp910.ext) (hyR.mono hp910.ext)
                                          (hp910.sameD.symm ▸ haxB) (hp910.sameD.symm ▸ hayB)
                                          (hG10x.symm ▸ hxA) (hG10y.symm ▸ hyA) hcs
                                        have hp911 := hp910.trans hp11
                                        cases r2 with
                                        | Err _ =>
                                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                          exact ⟨G11, hp911, trivial⟩
                                        | Ok b2 =>
                                          cases b2 with
                                          | false => exact hCold hp911 h
                                          | true =>
                                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                            have hspEv := hcsPost rfl
                                            rw [hG10x, hG10y] at hspEv
                                            refine ⟨G11, hp911, fun _ Δ' hcur hal' => ?_⟩
                                            have hsC' := conv_ev_mono_cv hp11.ghost.locals hsConv Δ' hcur
                                              (usable_join_pair_cv (hsxUs.trans (hG9x.symm ▸ usable_join_left_cv))
                                                (hsyUs.trans (hG9y.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                                            have hsp' := hspEv Δ' hcur hal'
                                            rcases hsC' with hS | hS
                                            · exact .inl (.convProj (dir := true) (fun _ => hS) (fun hc => by cases hc) hsp')
                                            · exact .inl (.convProj (dir := false) (fun hc => by cases hc) (fun _ => hS) hsp')
                                  · exact hCold hp9 h
                              · exact hCold hp9 h
                            · exact hCold hp9 h
                          | _ => exact hCold hp9 h
                        | _ => exact hCold hp9 h
                      | _ => exact hCold hp9 h
                    | _ => exact hCold hp9 h

/-! ### 3. `conv_step` -/

theorem conv_step_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvStepSpec W (Proof.Core.conv_step (Proof.Core.body fs)) := by
  unfold ConvStepSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_step.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hslotX := view_val_slot hvw hv1
  have hslotY := view_val_slot hvw hv2
  have hsSpec :
      (∀ e c, s = .inl (e, c) → e = en.env ∧ c = en.context) ∧
      (∀ r' e1, s = .inr (r', e1) →
        ∃ G1, EnginePost W G Δ en e1 G1 ∧
          match r' with
          | .Err _ => True
          | .Ok (.Done b) =>
            b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
          | .Ok (.Next _ _) => False) := by
    have hInl0 : ∀ {P : core.result.Result nbe.Step nbe.Failure → nbe.Engine → Prop},
        ok (Sum.inl (en.env, en.context)) = ok s →
        (∀ e c, s = .inl (e, c) → e = en.env ∧ c = en.context) ∧
        (∀ r' e1, s = .inr (r', e1) → P r' e1) := fun hhs => by
      cases Result.ok_injective hhs
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩), (fun _ _ hc => by cases hc)⟩
    cases v1 with
    | Lam d1 env1 body1 =>
      cases v2 with
      | Lam d2 env2 body2 =>
        have hlamX : IsLam ax := by
          cases hxR with
          | lam hsv _ => trivial
          | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
            rw [hslotX] at hsv; cases hsv
        have hlamY : IsLam ay := by
          cases hyR with
          | lam hsv _ => trivial
          | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
            rw [hslotY] at hsv; cases hsv
        obtain ⟨⟨r1, e1⟩, hlam, hs⟩ := bind_eq_ok hs
        obtain ⟨r2, hmap, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨G1, hp1, hlamPost⟩ := ih.conv_lambdas hinv hxR hyR hlamX hlamY haxB hayB hxA hyA hlam
        have hmapS := result_map_done_spec hmap
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G1, hp1, ?_⟩
        cases r1 with
        | Err _ => rw [hmapS]; trivial
        | Ok b1 => rw [hmapS]; exact hlamPost
      | _ => exact hInl0 hs
    | «Sort» a =>
      cases v2 with
      | «Sort» b =>
        obtain ⟨u, rfl, haR⟩ : ∃ u, ax = .sort u ∧ (EngineRd en).LvlReads a u := by
          cases hxR with
          | sort hsv hl => rw [hslotX] at hsv; cases hsv; exact ⟨_, rfl, hl⟩
          | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | nat hsv _ | str hsv | unused hsv =>
            rw [hslotX] at hsv; cases hsv
        obtain ⟨v, rfl, hbR⟩ : ∃ v, ay = .sort v ∧ (EngineRd en).LvlReads b v := by
          cases hyR with
          | sort hsv hl => rw [hslotY] at hsv; cases hsv; exact ⟨_, rfl, hl⟩
          | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | nat hsv _ | str hsv | unused hsv =>
            rw [hslotY] at hsv; cases hsv
        obtain ⟨⟨b1, e1⟩, hleq, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨hp1, hleqT, _⟩ := Inv.of_level_eq hinv haR hbR hleq
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, hp1, fun hb1 => ?_⟩
        have huv := hleqT hb1
        subst huv
        exact fun _ _ _ => .inl .convRefl
      | _ => exact hInl0 hs
    | Nat a =>
      cases v2 with
      | Nat b =>
        obtain ⟨ka, rfl, hnaGet⟩ : ∃ ka, ax = .nat ka ∧ ∃ bu, en.s.nats.val[a.val]? = some bu ∧ bu.val = ka := by
          cases hxR with
          | nat hsv hn => rw [hslotX] at hsv; cases hsv; exact ⟨_, rfl, hn⟩
          | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | str hsv | unused hsv =>
            rw [hslotX] at hsv; cases hsv
        obtain ⟨kb, rfl, hnbGet⟩ : ∃ kb, ay = .nat kb ∧ ∃ bu, en.s.nats.val[b.val]? = some bu ∧ bu.val = kb := by
          cases hyR with
          | nat hsv hn => rw [hslotY] at hsv; cases hsv; exact ⟨_, rfl, hn⟩
          | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | str hsv | unused hsv =>
            rw [hslotY] at hsv; cases hsv
        obtain ⟨ia, hia, hs⟩ := bind_eq_ok hs
        obtain ⟨a1, ha1Idx, hs⟩ := bind_eq_ok hs
        obtain ⟨ib, hib, hs⟩ := bind_eq_ok hs
        obtain ⟨a2, ha2Idx, hs⟩ := bind_eq_ok hs
        obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, EnginePost.refl hinv, fun hb1T => ?_⟩
        subst hb1T
        have hiaV : ia.val = a.val := by
          simp only [lift] at hia; cases Result.ok_injective hia; exact usize_cast_u32_val_cv a
        have hibV : ib.val = b.val := by
          simp only [lift] at hib; cases Result.ok_injective hib; exact usize_cast_u32_val_cv b
        obtain ⟨buA, hbuAGet, hbuAVal⟩ := hnaGet
        obtain ⟨buB, hbuBGet, hbuBVal⟩ := hnbGet
        have ha1Eq : a1 = buA := Option.some.inj ((vec_index_usize_cv ha1Idx).symm.trans (hiaV ▸ hbuAGet))
        have ha2Eq : a2 = buB := Option.some.inj ((vec_index_usize_cv ha2Idx).symm.trans (hibV ▸ hbuBGet))
        have hValEq : ka = kb := by
          rw [← hbuAVal, ← hbuBVal, ← ha1Eq, ← ha2Eq]
          exact biguint_arc_eq_true hb1
        subst hValEq
        exact fun _ _ _ => .inl .convRefl
      | _ => exact hInl0 hs
    | Str a =>
      cases v2 with
      | Str b =>
        have haxEq : ax = .str a := by
          cases hxR with
          | str hsv => rw [hslotX] at hsv; cases hsv; rfl
          | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | unused hsv =>
            rw [hslotX] at hsv; cases hsv
        have hayEq : ay = .str b := by
          cases hyR with
          | str hsv => rw [hslotY] at hsv; cases hsv; rfl
          | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | unused hsv =>
            rw [hslotY] at hsv; cases hsv
        subst haxEq; subst hayEq
        obtain ⟨na, hna, hs⟩ := bind_eq_ok hs
        obtain ⟨nb, hnb, hs⟩ := bind_eq_ok hs
        obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        refine ⟨(fun _ _ hc => by cases hc), fun r' e1' hc => ?_⟩
        cases hc
        refine ⟨G, EnginePost.refl hinv, fun hb1T => ?_⟩
        subst hb1T
        obtain ⟨sa, hsa⟩ := hinv.extra.valsStr x a hslotX
        obtain ⟨sb, hsb⟩ := hinv.extra.valsStr y b hslotY
        have hnaW := hinv.world.node vw a na hvw hna
        have hnbW := hinv.world.node vw b nb hvw hnb
        have hnaEq : na = .Str sa := Option.some.inj (hnaW.symm.trans hsa)
        have hnbEq : nb = .Str sb := Option.some.inj (hnbW.symm.trans hsb)
        rw [hnaEq, hnbEq] at hb1
        have hsEq : sa = sb := node_str_eq_true hb1
        subst hsEq
        exact fun _ _ _ => .inl (.convStrEq hsa hsb)
      | _ => exact hInl0 hs
    | _ => exact hInl0 hs
  cases s with
  | inr p =>
    rcases p with ⟨r', e1⟩
    obtain ⟨G1, hp1, hP⟩ := hsSpec.2 r' e1 rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨G1, hp1, ?_⟩
    cases r' with
    | Err _ => trivial
    | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP
  | inl p =>
    rcases p with ⟨eEnv, cCtx⟩
    obtain ⟨rfl, rfl⟩ := hsSpec.1 eEnv cCtx rfl
    -- `{ en with env := en.env, context := en.context } = en`
    have henEq : ({ en with env := en.env, context := en.context } : nbe.Engine) = en := by cases en; rfl
    rw [henEq] at h
    -- Stage 1: `is_pi x && is_pi y`
    obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
    obtain ⟨bPiX, hbPiX, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1Spec :
        (∀ r' e1, s1 = .inr (r', e1) →
          ∃ G1, EnginePost W G Δ en e1 G1 ∧
            match r' with
            | .Err _ => True
            | .Ok (.Done b) =>
              b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
            | .Ok (.Next _ _) => False) := by
      cases bPiX with
      | false => cases Result.ok_injective hs1; exact fun _ _ hc => by cases hc
      | true =>
        obtain ⟨bPiY, hbPiY, hs1⟩ := bind_eq_ok hs1
        cases bPiY with
        | false => cases Result.ok_injective hs1; exact fun _ _ hc => by cases hc
        | true =>
          have hpiX : IsPi ax := (view_is_pi_spec hvw3 hxR hbPiX).mp rfl
          have hpiY : IsPi ay := (view_is_pi_spec hvw3 hyR hbPiY).mp rfl
          obtain ⟨⟨r1, e1⟩, hpis, hs1⟩ := bind_eq_ok hs1
          obtain ⟨r2, hmap, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          obtain ⟨G1, hp1, hpisPost⟩ := ih.conv_pis hinv hxR hyR hpiX hpiY haxB hayB hxA hyA hpis
          have hmapS := result_map_done_spec hmap
          intro r' e1' hc; cases hc
          refine ⟨G1, hp1, ?_⟩
          cases r1 with
          | Err _ => rw [hmapS]; trivial
          | Ok b1 => rw [hmapS]; exact hpisPost
    cases s1 with
    | inr p1 =>
      rcases p1 with ⟨r', e1⟩
      obtain ⟨G1, hp1, hP⟩ := hs1Spec r' e1 rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G1, hp1, ?_⟩
      cases r' with
      | Err _ => trivial
      | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP
    | inl _ =>
      -- Stage 2: `has_nat_predecessor x && has_nat_predecessor y`
      obtain ⟨bPredX, hbPredX, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      have hs2Spec :
          (∀ r' e2, s2 = .inr (r', e2) →
            ∃ G2, EnginePost W G Δ en e2 G2 ∧
              match r' with
              | .Err _ => True
              | .Ok (.Done _) => False
              | .Ok (.Next a b) =>
                ∃ va vb, ReadsVal (EngineRd e2) a va ∧ ReadsVal (EngineRd e2) b vb ∧
                  va.Below e2.d.val ∧ vb.Below e2.d.val ∧
                  UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val a) ∧
                UsableBy ((G.handles.val x).join (G.handles.val y)) (G2.handles.val b) ∧
                  ∀ Δ', LocalsExtends (G2.locals Δ'.context) Δ'.locals →
                    ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
                    (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                    (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))) := by
        cases bPredX with
        | false => cases Result.ok_injective hs2; exact fun _ _ hc => by cases hc
        | true =>
          obtain ⟨bPredY, hbPredY, hs2⟩ := bind_eq_ok hs2
          cases bPredY with
          | false => cases Result.ok_injective hs2; exact fun _ _ hc => by cases hc
          | true =>
            obtain ⟨⟨px, e1⟩, hpx, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨py, e2⟩, hpy, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            obtain ⟨G1, pax, hp1, hpxR, hpredX, hpxSc, hpxUs⟩ :=
              Inv.of_nat_predecessor hinv hvw3 hxR hbPredX hpx
            obtain ⟨vw1, hvw1, hbPredY1⟩ := has_nat_predecessor_mono_cv hp1 hvw3 hbPredY
            obtain ⟨G2, pay, hp2, hpyR, hpredY, hpySc, hpyUs⟩ :=
              Inv.of_nat_predecessor hp1.inv hvw1 (hyR.mono hp1.ext) hbPredY1 hpy
            have hp12 := hp1.trans hp2
            have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
            have hG2px : G2.handles.val px = G1.handles.val px := hp2.ghost.valOrigin hpxR
            rw [hG1y] at hpyUs
            intro r' e2' hc; cases hc
            refine ⟨G2, hp12, pax, pay, hpxR.mono hp2.ext, hpyR,
              hp12.sameD.symm ▸ hpxSc en.d.val haxB, hp12.sameD.symm ▸ hpySc en.d.val hayB, ?_, ?_, ?_⟩
            · rw [hG2px]; exact hpxUs.trans usable_join_left_cv
            · exact hpyUs.trans (usable_join_right_cv hxA hyA)
            · intro Δ' _ _ hconv
              rcases hconv with hc | hc
              · exact .inl (.convNatPred (dir := true) hpredX hpredY (fun _ => hc) (fun hf => by cases hf))
              · exact .inl (.convNatPred (dir := false) hpredX hpredY (fun hf => by cases hf) (fun _ => hc))
      cases s2 with
      | inr p2 =>
        rcases p2 with ⟨r', e2⟩
        obtain ⟨G2, hp2, hP⟩ := hs2Spec r' e2 rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G2, hp2, ?_⟩
        cases r' with
        | Err _ => trivial
        | Ok st => cases st with | Done _ => exact False.elim hP | Next _ _ => exact hP
      | inl _ =>
        -- Stage 3: `nat_zero x && nat_zero y`
        obtain ⟨bZ1, hbZ1, h⟩ := bind_eq_ok h
        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
        have hs3Spec :
            ∀ r' e1, s3 = .inr (r', e1) →
              e1 = en ∧ r' = .Ok (.Done true) ∧ NatZeroV W ax ∧ NatZeroV W ay := by
          cases bZ1 with
          | false => cases Result.ok_injective hs3; exact fun _ _ hc => by cases hc
          | true =>
            obtain ⟨bZ2, hbZ2, hs3⟩ := bind_eq_ok hs3
            cases bZ2 with
            | false => cases Result.ok_injective hs3; exact fun _ _ hc => by cases hc
            | true =>
              cases Result.ok_injective hs3
              intro r' e1 hc; cases hc
              exact ⟨rfl, rfl, view_nat_zero_spec hinv hvw3 hxR hbZ1, view_nat_zero_spec hinv hvw3 hyR hbZ2⟩
        cases s3 with
        | inr p3 =>
          rcases p3 with ⟨r', e1⟩
          obtain ⟨rfl, rfl, hzX, hzY⟩ := hs3Spec r' e1 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.convNatZero hzX hzY)⟩
        | inl _ =>
          -- Stage 4: neutrals fast path (`same_head` + `conv_spines`, or `Proj` congruence)
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨neutrals, _, h⟩ := bind_eq_ok h
          obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
          have hs4Spec :
              (∀ e1, s4 = .inl e1 → ∃ G1, EnginePost W G Δ en e1 G1) ∧
              (∀ r' e1, s4 = .inr (r', e1) →
                ∃ G1, EnginePost W G Δ en e1 G1 ∧
                  match r' with
                  | .Err _ => True
                  | .Ok (.Done b) =>
                    b = true → ConversionEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                  | .Ok (.Next _ _) => False) := by
            cases neutrals with
            | false =>
              cases Result.ok_injective hs4
              exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
            | true =>
              obtain ⟨bRed, _, hs4⟩ := bind_eq_ok hs4
              cases bRed with
              | true =>
                cases Result.ok_injective hs4
                exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv⟩), (fun _ _ hc => by cases hc)⟩
              | false =>
                obtain ⟨⟨bSH, e1⟩, hsh, hs4⟩ := bind_eq_ok hs4
                obtain ⟨hp1, hshSound⟩ := Inv.of_same_head hinv hxR hyR hsh
                obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
                have hs5Spec :
                    (∀ e2, s5 = .inl e2 → ∃ G2, EnginePost W G Δ en e2 G2) ∧
                    (∀ r' e2, s5 = .inr (r', e2) →
                      ∃ G2, EnginePost W G Δ en e2 G2 ∧
                        match r' with
                        | .Err _ => True
                        | .Ok (.Done b) =>
                          b = true → ConversionEvidence W G2.locals ((G.handles.val x).join (G.handles.val y)) ax ay
                        | .Ok (.Next _ _) => False) := by
                  cases bSH with
                  | false =>
                    cases Result.ok_injective hs5
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G, hp1⟩), (fun _ _ hc => by cases hc)⟩
                  | true =>
                    obtain ⟨chx, chy, xs, ys, haxN, hayN, hSH⟩ := hshSound rfl
                    subst haxN; subst hayN
                    have hG1x : G.handles.val x = G.handles.val x := rfl
                    obtain ⟨⟨r1, e2⟩, hcs, hs5⟩ := bind_eq_ok hs5
                    obtain ⟨G2, hp2, hcsPost⟩ := ih.conv_spines hp1.inv
                      (hxR.mono hp1.ext) (hyR.mono hp1.ext)
                      (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB) hxA hyA hcs
                    have hp12 := hp1.trans hp2
                    cases r1 with
                    | Err _ =>
                      cases Result.ok_injective hs5
                      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp12, trivial⟩)⟩
                    | Ok b1 =>
                      cases b1 with
                      | false =>
                        cases Result.ok_injective hs5
                        exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp12⟩), (fun _ _ hc => by cases hc)⟩
                      | true =>
                        cases Result.ok_injective hs5
                        have hspEv := hcsPost rfl
                        exact ⟨(fun _ hc => by cases hc),
                          (fun _ _ hc => by cases hc; exact ⟨G2, hp12, fun _ Δ' hcur hal' => .inl (.convNeutral hSH (hspEv Δ' hcur hal'))⟩)⟩
                cases s5 with
                | inr p5 =>
                  rcases p5 with ⟨r', e2⟩
                  cases Result.ok_injective hs4
                  exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact hs5Spec.2 r' e2 rfl)⟩
                | inl e2 =>
                  obtain ⟨G2, hp2⟩ := hs5Spec.1 e2 rfl
                  have hKeepS5 : ∀ {P : core.result.Result nbe.Step nbe.Failure → nbe.Engine → Prop},
                      ok (Sum.inl e2) = ok s4 →
                      (∀ e', s4 = .inl e' → ∃ G', EnginePost W G Δ en e' G') ∧
                      (∀ r' e', s4 = .inr (r', e') → P r' e') := fun hhs => by
                    cases Result.ok_injective hhs
                    exact ⟨(fun _ hc => by cases hc; exact ⟨G2, hp2⟩), (fun _ _ hc => by cases hc)⟩
                  obtain ⟨vw5, hvw5, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨v6, hv6, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨v7, hv7, hs4⟩ := bind_eq_ok hs4
                  have hslotX2 := view_val_slot hvw5 hv6
                  have hslotY2 := view_val_slot hvw5 hv7
                  cases v6 with
                  | Neutral hdx spx =>
                    cases v7 with
                    | Neutral hdy spy =>
                      cases hdx with
                      | Proj nx ix sx =>
                        cases hdy with
                        | Proj ny iy sy =>
                          dsimp only at hs4
                          split at hs4
                          · rename_i hnxEq; subst hnxEq
                            split at hs4
                            · rename_i hixEq; subst hixEq
                              obtain ⟨b6, _, hs4⟩ := bind_eq_ok hs4
                              cases b6 with
                              | false => exact hKeepS5 hs4
                              | true =>
                                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                                obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
                                split at hs4
                                · obtain ⟨vsx, xs, rfl, hsxR, hsxUs, hsxB⟩ :=
                                    proj_head_info_cv hp2.inv hslotX2 (hxR.mono hp2.ext)
                                  obtain ⟨vsy, ys, rfl, hsyR, hsyUs, hsyB⟩ :=
                                    proj_head_info_cv hp2.inv hslotY2 (hyR.mono hp2.ext)
                                  have hG2x : G2.handles.val x = G.handles.val x := hp2.ghost.valOrigin hxR
                                  have hG2y : G2.handles.val y = G.handles.val y := hp2.ghost.valOrigin hyR
                                  obtain ⟨⟨r1, e3⟩, hcvS, hs4⟩ := bind_eq_ok hs4
                                  obtain ⟨G3, hp3, hcvSPost⟩ := ih.conv hp2.inv hsxR hsyR
                                    (hsxB (hp2.sameD.symm ▸ haxB)) (hsyB (hp2.sameD.symm ▸ hayB))
                                    (hsxUs Δ (hG2x.symm ▸ hxA)) (hsyUs Δ (hG2y.symm ▸ hyA)) hcvS
                                  have hp23 := hp2.trans hp3
                                  cases r1 with
                                  | Err _ =>
                                    cases Result.ok_injective hs4
                                    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G3, hp23, trivial⟩)⟩
                                  | Ok b1 =>
                                    cases b1 with
                                    | false =>
                                      cases Result.ok_injective hs4
                                      exact ⟨(fun _ hc => by cases hc; exact ⟨G3, hp23⟩), (fun _ _ hc => by cases hc)⟩
                                    | true =>
                                      have hsConv := hcvSPost rfl
                                      have hG3x : G3.handles.val x = G.handles.val x := hp23.ghost.valOrigin hxR
                                      have hG3y : G3.handles.val y = G.handles.val y := hp23.ghost.valOrigin hyR
                                      obtain ⟨⟨r2, e4⟩, hcs, hs4⟩ := bind_eq_ok hs4
                                      obtain ⟨G4, hp4, hcsPost⟩ := ih.conv_spines hp23.inv
                                        (hxR.mono hp23.ext) (hyR.mono hp23.ext)
                                        (hp23.sameD.symm ▸ haxB) (hp23.sameD.symm ▸ hayB)
                                        (hG3x.symm ▸ hxA) (hG3y.symm ▸ hyA) hcs
                                      have hp24 := hp23.trans hp4
                                      cases r2 with
                                      | Err _ =>
                                        cases Result.ok_injective hs4
                                        exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G4, hp24, trivial⟩)⟩
                                      | Ok b2 =>
                                        cases b2 with
                                        | false =>
                                          cases Result.ok_injective hs4
                                          exact ⟨(fun _ hc => by cases hc; exact ⟨G4, hp24⟩), (fun _ _ hc => by cases hc)⟩
                                        | true =>
                                          cases Result.ok_injective hs4
                                          have hspEv := hcsPost rfl
                                          rw [hG3x, hG3y] at hspEv
                                          refine ⟨(fun _ hc => by cases hc), fun r' e' hc => ?_⟩
                                          cases hc
                                          refine ⟨G4, hp24, fun _ Δ' hcur hal' => ?_⟩
                                          have hsC' := conv_ev_mono_cv hp4.ghost.locals hsConv Δ' hcur
                                            (usable_join_pair_cv (hsxUs.trans (hG2x.symm ▸ usable_join_left_cv))
                                              (hsyUs.trans (hG2y.symm ▸ usable_join_right_cv hxA hyA)) Δ' hal')
                                          have hsp' := hspEv Δ' hcur hal'
                                          rcases hsC' with hS | hS
                                          · exact .inl (.convProj (dir := true) (fun _ => hS) (fun hc => by cases hc) hsp')
                                          · exact .inl (.convProj (dir := false) (fun hc => by cases hc) (fun _ => hS) hsp')
                                · exact hKeepS5 hs4
                            · exact hKeepS5 hs4
                          · exact hKeepS5 hs4
                        | _ => exact hKeepS5 hs4
                      | _ => exact hKeepS5 hs4
                    | _ => exact hKeepS5 hs4
                  | _ => exact hKeepS5 hs4
          cases s4 with
          | inr p4 =>
            rcases p4 with ⟨r', e1⟩
            obtain ⟨G1, hp1, hP⟩ := hs4Spec.2 r' e1 rfl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G1, hp1, ?_⟩
            cases r' with
            | Err _ => trivial
            | Ok st => cases st with | Done _ => exact hP | Next _ _ => exact False.elim hP
          | inl e1 =>
            obtain ⟨G1, hp1⟩ := hs4Spec.1 e1 rfl
            have hG1x : G1.handles.val x = G.handles.val x := hp1.ghost.valOrigin hxR
            have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨b4, _, h⟩ := bind_eq_ok h
            cases b4 with
            | true =>
              obtain ⟨G2, hp2, hP⟩ := ih.conv_delta hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
                (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
                (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) h
              exact conv_step_post_mono hxR hyR hp1 hp2 hP
            | false =>
              obtain ⟨b5, _, h⟩ := bind_eq_ok h
              cases b5 with
              | true =>
                obtain ⟨G2, hp2, hP⟩ := ih.conv_delta hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
                  (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
                  (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) h
                exact conv_step_post_mono hxR hyR hp1 hp2 hP
              | false =>
                obtain ⟨G2, hp2, hP⟩ := ih.conv_cold hp1.inv (hxR.mono hp1.ext) (hyR.mono hp1.ext)
                  (hp1.sameD.symm ▸ haxB) (hp1.sameD.symm ▸ hayB)
                  (hG1x.symm ▸ hxA) (hG1y.symm ▸ hyA) h
                exact conv_step_post_mono hxR hyR hp1 hp2 hP

/-! ### 4. `conv.closure` -/

theorem conv_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvClosureSpec W
      (Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once
        (Proof.Core.body fs)) := by
  unfold ConvClosureSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once.eq_body] at h
  core_opaque dsimp only
    [Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once.body] at h
  exact ih.conv_step hinv hxR hyR haxB hayB hxA hyA h

/-! ### 5. `conv_loop0` -/

theorem conv_loop0_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvLoop0Spec W (Proof.Core.conv_loop0 (Proof.Core.body fs)) := by
  unfold ConvLoop0Spec
  intro G Δ en x y x1 y1 visited eager e c ax1 ay1 out
    hinv hx1R hy1R hax1B hay1B hx1A hy1A hVis h
  rw [Proof.Core.conv_loop0.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_loop0.body] at h
  -- Helper: given `EnginePost W G Δ en en' G'` and `ConversionEvidence` for `(ax1, ay1)`,
  -- transport evidence to every `key ∈ visited.data.val`!
  have hVisDone : ∀ {G' en'} (hp : EnginePost W G Δ en en' G')
      (hev : ConversionEvidence W G'.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1),
      ∀ key ∈ visited.data.val,
        ∃ (vx vy : nbe.V) (va vb : CVal),
          key.val = vx.val * 2 ^ 32 + vy.val ∧
          ReadsVal (EngineRd en') vx va ∧ ReadsVal (EngineRd en') vy vb ∧
          ConversionEvidence W G'.locals ((G'.handles.val vx).join (G'.handles.val vy)) va vb := by
    intro G' en' hp hev key hkey
    obtain ⟨vx, vy, va, vb, hkVal, hvxR, hvyR, hUs, hback⟩ := hVis key hkey
    have hG'vx : G'.handles.val vx = G.handles.val vx := hp.ghost.valOrigin hvxR
    have hG'vy : G'.handles.val vy = G.handles.val vy := hp.ghost.valOrigin hvyR
    refine ⟨vx, vy, va, vb, hkVal, hvxR.mono hp.ext, hvyR.mono hp.ext, fun Δ' hcur hal' => ?_⟩
    rw [hG'vx, hG'vy] at hal'
    have hxyA' : ((G.handles.val x1).join (G.handles.val y1)).Allows Δ' := hUs Δ' hal'
    exact hback Δ' (fun i l hl => by rw [hcur i]; exact hp.ghost.locals Δ'.context i l hl) hal'
      (hev Δ' hcur hxyA')
  obtain ⟨bEq, hbEq, h1⟩ := bind_eq_ok h
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  obtain ⟨s1, hs1, hTail⟩ := bind_eq_ok h2
  -- First prove the spec of `s1` (which flattens `s` into: `.inl doneTuple | .inr (.inl nextTuple) | .inr (.inr errPair)`).
  -- We work by cases on `bEq` inside a clean helper for `s`.
  have hsSpec :
      (∀ en1, s = .inl en1 →
        ∃ G1, EnginePost W G Δ en en1 G1 ∧
          ConversionEvidence W G1.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1) ∧
      (∀ eNext x' y' a b4 visited1 eager' e' c',
        s = .inr (.inl (eNext, x', y', a, b4, visited1, eager', e', c')) →
        ∃ G1 va vb, EnginePost W G Δ en eNext G1 ∧
          ReadsVal (EngineRd eNext) a va ∧ ReadsVal (EngineRd eNext) b4 vb ∧
          va.Below eNext.d.val ∧ vb.Below eNext.d.val ∧
          UsableBy ((G.handles.val x1).join (G.handles.val y1)) (G1.handles.val a) ∧
          UsableBy ((G.handles.val x1).join (G.handles.val y1)) (G1.handles.val b4) ∧
          (∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
            ((G.handles.val x1).join (G.handles.val y1)).Allows Δ' →
            (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
            (Derives W Δ' (.conv ax1 ay1) ∨ Derives W Δ' (.conv ay1 ax1))) ∧
          (∀ key ∈ visited1.data.val,
            ∃ (vx vy : nbe.V) (vc vd : CVal),
              key.val = vx.val * 2 ^ 32 + vy.val ∧
              ReadsVal (EngineRd eNext) vx vc ∧ ReadsVal (EngineRd eNext) vy vd ∧
              UsableBy ((G1.handles.val vx).join (G1.handles.val vy)) ((G1.handles.val a).join (G1.handles.val b4)) ∧
              ∀ Δ', LocalsExtends (G1.locals Δ'.context) Δ'.locals →
                ((G1.handles.val vx).join (G1.handles.val vy)).Allows Δ' →
                (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                (Derives W Δ' (.conv vc vd) ∨ Derives W Δ' (.conv vd vc)))) ∧
      (∀ eDone xD yD visited1 verdict,
        s = .inr (.inr (.inl (eDone, xD, yD, visited1, verdict))) →
        ∃ G1, EnginePost W G Δ en eDone G1 ∧
          (verdict = true →
            ConversionEvidence W G1.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1 ∧
            ∀ key ∈ visited1.data.val,
              ∃ (vx vy : nbe.V) (va vb : CVal),
                key.val = vx.val * 2 ^ 32 + vy.val ∧
                ReadsVal (EngineRd eDone) vx va ∧ ReadsVal (EngineRd eDone) vy vb ∧
                ConversionEvidence W G1.locals ((G1.handles.val vx).join (G1.handles.val vy)) va vb)) ∧
      (∀ r' eErr, s = .inr (.inr (.inr (r', eErr))) →
        ∃ G1, EnginePost W G Δ en eErr G1 ∧ (∀ val, r' = .Ok val → val = false)) := by
    cases bEq with
    | true =>
      cases Result.ok_injective hs
      have hxy : x1 = y1 := (v_eq_iff_cv hbEq).mp rfl
      subst hxy
      have haEq : ax1 = ay1 := Reads.functional hx1R hy1R
      subst haEq
      refine ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .inl .convRefl⟩),
        (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
        (fun _ _ _ _ _ hc => by cases hc),
        (fun _ _ hc => by cases hc)⟩
    | false =>
      obtain ⟨⟨rSc, e1⟩, hsc, hs⟩ := bind_eq_ok hs
      obtain ⟨he1Eq, hscSound⟩ := Inv.of_same_closure hinv hx1R hy1R hsc
      rw [he1Eq] at hs
      cases rSc with
      | Err _ =>
        cases Result.ok_injective hs
        exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
          (fun _ _ _ _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, fun _ hok => by cases hok⟩)⟩
      | Ok bSc =>
        cases bSc with
        | true =>
          cases Result.ok_injective hs
          have hSC : SameClosure W ax1 ay1 := hscSound rfl
          exact ⟨(fun _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .inl (.convCong (.congClosure hSC))⟩),
            (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
            (fun _ _ _ _ _ hc => by cases hc),
            (fun _ _ hc => by cases hc)⟩
        | false =>
          obtain ⟨⟨rCh, e2⟩, hch, hs⟩ := bind_eq_ok hs
          have hp2 : EnginePost W G Δ en e2 G := charge_probe_step_spec hinv hch
          cases rCh with
          | Err _ =>
            cases Result.ok_injective hs
            exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
              (fun _ _ _ _ _ hc => by cases hc),
              (fun _ _ hc => by cases hc; exact ⟨G, hp2, fun _ hok => by cases hok⟩)⟩
          | Ok _ =>
            obtain ⟨bLt, hbLt, hs⟩ := bind_eq_ok hs
            obtain ⟨key, hkey, hs⟩ := bind_eq_ok hs
            have hpack := pack_ordered_spec hbLt hkey
            obtain ⟨tblEq, htblEqIdx, hs⟩ := bind_eq_ok hs
            obtain ⟨oEq, hoEqGet, hs⟩ := bind_eq_ok hs
            obtain ⟨sMid, hsMid, hs⟩ := bind_eq_ok hs
            -- Check the 3 outcomes of `sMid`
            have hx1R2 : ReadsVal (EngineRd e2) x1 ax1 := hx1R.mono hp2.ext
            have hy1R2 : ReadsVal (EngineRd e2) y1 ay1 := hy1R.mono hp2.ext
            have hsMidSpec :
                (∀ eD visD verdD, sMid = .inl (eD, visD, verdD) →
                  ∃ G3, EnginePost W G Δ en eD G3 ∧
                    (verdD = true →
                      ConversionEvidence W G3.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1 ∧
                      ∀ k ∈ visD.data.val,
                        ∃ (vx vy : nbe.V) (va vb : CVal),
                          k.val = vx.val * 2 ^ 32 + vy.val ∧
                          ReadsVal (EngineRd eD) vx va ∧ ReadsVal (EngineRd eD) vy vb ∧
                          ConversionEvidence W G3.locals ((G3.handles.val vx).join (G3.handles.val vy)) va vb)) ∧
                (∀ eNext x' y' a b4 vis1 eager' e' c',
                  sMid = .inr (.inl (eNext, x', y', a, b4, vis1, eager', e', c')) →
                  ∃ G3 va vb, EnginePost W G Δ en eNext G3 ∧
                    ReadsVal (EngineRd eNext) a va ∧ ReadsVal (EngineRd eNext) b4 vb ∧
                    va.Below eNext.d.val ∧ vb.Below eNext.d.val ∧
                    UsableBy ((G.handles.val x1).join (G.handles.val y1)) (G3.handles.val a) ∧
                    UsableBy ((G.handles.val x1).join (G.handles.val y1)) (G3.handles.val b4) ∧
                    (∀ Δ', LocalsExtends (G3.locals Δ'.context) Δ'.locals →
                      ((G.handles.val x1).join (G.handles.val y1)).Allows Δ' →
                      (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                      (Derives W Δ' (.conv ax1 ay1) ∨ Derives W Δ' (.conv ay1 ax1))) ∧
                    (∀ k ∈ vis1.data.val,
                      ∃ (vx vy : nbe.V) (vc vd : CVal),
                        k.val = vx.val * 2 ^ 32 + vy.val ∧
                        ReadsVal (EngineRd eNext) vx vc ∧ ReadsVal (EngineRd eNext) vy vd ∧
                        UsableBy ((G3.handles.val vx).join (G3.handles.val vy)) ((G3.handles.val a).join (G3.handles.val b4)) ∧
                        ∀ Δ', LocalsExtends (G3.locals Δ'.context) Δ'.locals →
                          ((G3.handles.val vx).join (G3.handles.val vy)).Allows Δ' →
                          (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                          (Derives W Δ' (.conv vc vd) ∨ Derives W Δ' (.conv vd vc)))) ∧
                (∀ r' eErr, sMid = .inr (.inr (r', eErr)) →
                  ∃ G3, EnginePost W G Δ en eErr G3 ∧ (∀ val, r' = .Ok val → val = false)) := by
              cases oEq with
              | some uEq =>
                -- Hit in `s.equal`!
                dsimp only [core.option.Option.is_some, ↓reduceIte] at hsMid
                cases Result.ok_injective hsMid
                have hevHit : ConversionEvidence W G.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1 := by
                  rcases hpack with ⟨_, hkV⟩ | ⟨_, hkV⟩
                  · exact array_equal_get_spec hp2.inv htblEqIdx hoEqGet hkV hx1R2 hy1R2
                  · exact conv_evidence_comm hy1A hx1A
                      (array_equal_get_spec hp2.inv htblEqIdx hoEqGet hkV hy1R2 hx1R2)
                refine ⟨(fun _ _ _ hc => by cases hc; exact ⟨G, hp2, fun _ => ⟨hevHit, hVisDone hp2 hevHit⟩⟩),
                  (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
                  (fun _ _ hc => by cases hc)⟩
              | none =>
                dsimp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at hsMid
                obtain ⟨_, _, hsMid⟩ := bind_eq_ok hsMid
                obtain ⟨oUneq, _, hsMid⟩ := bind_eq_ok hsMid
                cases oUneq with
                | some _ =>
                  dsimp only [core.option.Option.is_some, Option.isSome, ↓reduceIte] at hsMid
                  cases Result.ok_injective hsMid
                  exact ⟨(fun _ _ _ hc => by cases hc; exact ⟨G, hp2, fun hf => by cases hf⟩),
                    (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
                    (fun _ _ hc => by cases hc)⟩
                | none =>
                  dsimp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte] at hsMid
                  obtain ⟨visited1, hpush, hsMid⟩ := bind_eq_ok hsMid
                  have hvis1Data : visited1.data.val = visited.data.val ++ [key] := smallvec_push_val_c2 hpush
                  obtain ⟨⟨r2, e3⟩, hguard, hsMid⟩ := bind_eq_ok hsMid
                  let PStep (G3 : Ghost) (e3' : nbe.Engine) (st : nbe.Step) : Prop :=
                    match st with
                    | .Done b =>
                      b = true → ConversionEvidence W G3.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1
                    | .Next a b =>
                      ∃ va vb, ReadsVal (EngineRd e3') a va ∧ ReadsVal (EngineRd e3') b vb ∧
                        va.Below e3'.d.val ∧ vb.Below e3'.d.val ∧
                        UsableBy ((G.handles.val x1).join (G.handles.val y1)) (G3.handles.val a) ∧
                        UsableBy ((G.handles.val x1).join (G.handles.val y1)) (G3.handles.val b) ∧
                        ∀ Δ', LocalsExtends (G3.locals Δ'.context) Δ'.locals →
                          ((G.handles.val x1).join (G.handles.val y1)).Allows Δ' →
                          (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
                          (Derives W Δ' (.conv ax1 ay1) ∨ Derives W Δ' (.conv ay1 ax1))
                  obtain ⟨G3, hp23, hguardP⟩ := guarded_step_spec (P := PStep) hp2.inv hguard
                    (fun {dp r1 en1} hcall => by
                      have hinvD := (hp2.inv.withDepth dp).inv
                      obtain ⟨G', hp', hP'⟩ := ih.conv_c hinvD hx1R2 hy1R2
                        (hp2.sameD.symm ▸ hax1B) (hp2.sameD.symm ▸ hay1B) hx1A hy1A hcall
                      exact ⟨G', hp', fun val hok => by subst hok; cases val <;> exact hP'⟩)
                    (fun _ _ st _ hP => by cases st <;> exact hP)
                  have hp3 := hp2.trans hp23
                  cases r2 with
                  | Err _ =>
                    cases Result.ok_injective hsMid
                    exact ⟨(fun _ _ _ hc => by cases hc),
                      (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
                      (fun _ _ hc => by cases hc; exact ⟨G3, hp3, fun _ hok => by cases hok⟩)⟩
                  | Ok st =>
                    have hstP := hguardP st rfl
                    cases st with
                    | Done r3 =>
                      cases Result.ok_injective hsMid
                      refine ⟨(fun _ _ _ hc => ?_), (fun _ _ _ _ _ _ _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
                      cases hc
                      refine ⟨G3, hp3, fun hr3 => ?_⟩
                      have hev3 := hstP hr3
                      refine ⟨hev3, fun k hk => ?_⟩
                      rw [hvis1Data, List.mem_append, List.mem_singleton] at hk
                      rcases hk with hkOld | rfl
                      · exact hVisDone hp3 hev3 k hkOld
                      · have hG3x1 : G3.handles.val x1 = G.handles.val x1 := hp3.ghost.valOrigin hx1R
                        have hG3y1 : G3.handles.val y1 = G.handles.val y1 := hp3.ghost.valOrigin hy1R
                        rcases hpack with ⟨_, hkV⟩ | ⟨_, hkV⟩
                        · exact ⟨x1, y1, ax1, ay1, hkV, hx1R.mono hp3.ext, hy1R.mono hp3.ext,
                            by rw [hG3x1, hG3y1]; exact hev3⟩
                        · exact ⟨y1, x1, ay1, ax1, hkV, hy1R.mono hp3.ext, hx1R.mono hp3.ext,
                            by rw [hG3x1, hG3y1]; exact conv_evidence_comm hx1A hy1A hev3⟩
                    | Next a b4 =>
                      cases Result.ok_injective hsMid
                      obtain ⟨va, vb, haR, hb4R, hvaB, hvbB, haUs, hbUs, hbackAB⟩ := hstP
                      have habUs : UsableBy ((G.handles.val x1).join (G.handles.val y1))
                          ((G3.handles.val a).join (G3.handles.val b4)) :=
                        usable_join_pair_cv haUs hbUs
                      refine ⟨(fun _ _ _ hc => by cases hc), fun _ _ _ _ _ _ _ _ _ hc => ?_, (fun _ _ hc => by cases hc)⟩
                      cases hc
                      refine ⟨G3, va, vb, hp3, haR, hb4R, hvaB, hvbB, haUs, hbUs, hbackAB, fun k hk => ?_⟩
                      rw [hvis1Data, List.mem_append, List.mem_singleton] at hk
                      rcases hk with hkOld | rfl
                      · obtain ⟨vx, vy, vc, vd, hkV, hvxR, hvyR, hUsOld, hbackOld⟩ := hVis k hkOld
                        have hG3vx : G3.handles.val vx = G.handles.val vx := hp3.ghost.valOrigin hvxR
                        have hG3vy : G3.handles.val vy = G.handles.val vy := hp3.ghost.valOrigin hvyR
                        refine ⟨vx, vy, vc, vd, hkV, hvxR.mono hp3.ext, hvyR.mono hp3.ext,
                          by rw [hG3vx, hG3vy]; exact habUs.trans hUsOld, fun Δ' hext hal' hconv => ?_⟩
                        rw [hG3vx, hG3vy] at hal'
                        have hmid := hbackAB Δ' hext (hUsOld Δ' hal') hconv
                        exact hbackOld Δ' (fun i l hl => hext i l (hp3.ghost.locals Δ'.context i l hl)) hal' hmid
                      · have hG3x1 : G3.handles.val x1 = G.handles.val x1 := hp3.ghost.valOrigin hx1R
                        have hG3y1 : G3.handles.val y1 = G.handles.val y1 := hp3.ghost.valOrigin hy1R
                        rcases hpack with ⟨_, hkV⟩ | ⟨_, hkV⟩
                        · exact ⟨x1, y1, ax1, ay1, hkV, hx1R.mono hp3.ext, hy1R.mono hp3.ext,
                            by rw [hG3x1, hG3y1]; exact habUs,
                            fun Δ' hext hal' hconv => hbackAB Δ' hext (by rw [← hG3x1, ← hG3y1]; exact hal') hconv⟩
                        · refine ⟨y1, x1, ay1, ax1, hkV, hy1R.mono hp3.ext, hx1R.mono hp3.ext,
                            by rw [hG3x1, hG3y1]; exact habUs.trans (usable_join_comm_cv hy1A hx1A),
                            fun Δ' hext hal' hconv => ?_⟩
                          rw [hG3x1, hG3y1] at hal'
                          have hmid := hbackAB Δ' hext (usable_join_comm_cv hy1A hx1A Δ' hal') hconv
                          exact hmid.symm
            -- Map `sMid` through `hs` to `s`
            cases sMid with
            | inl t1 =>
              rcases t1 with ⟨eD, visD, verdD⟩
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
                (fun _ _ _ _ _ hc => by cases hc; exact hsMidSpec.1 eD visD verdD rfl),
                (fun _ _ hc => by cases hc)⟩
            | inr s2 =>
              cases s2 with
              | inl t1 =>
                rcases t1 with ⟨eNext, x', y', a, b4, vis1, eager', e', c'⟩
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc),
                  (fun _ _ _ _ _ _ _ _ _ hc => by cases hc; exact hsMidSpec.2.1 eNext x' y' a b4 vis1 eager' e' c' rfl),
                  (fun _ _ _ _ _ hc => by cases hc),
                  (fun _ _ hc => by cases hc)⟩
              | inr p =>
                rcases p with ⟨r', eErr⟩
                cases Result.ok_injective hs
                exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ _ _ _ hc => by cases hc),
                  (fun _ _ _ _ _ hc => by cases hc),
                  (fun _ _ hc => by cases hc; exact hsMidSpec.2.2 r' eErr rfl)⟩
  -- Now dispatch `s` through `hs1` and `hTail`!
  cases s with
  | inl e1 =>
    cases Result.ok_injective hs1
    cases Result.ok_injective hTail
    obtain ⟨G1, hp1, hev1⟩ := hsSpec.1 e1 rfl
    refine ⟨fun _ _ _ _ _ hc => ?_, (fun _ _ hc => by cases hc)⟩
    cases hc
    exact ⟨G1, hp1, fun _ => ⟨hev1, hVisDone hp1 hev1⟩⟩
  | inr s2 =>
    cases s2 with
    | inl t =>
      rcases t with ⟨eNext, x', y', a, b4, vis1, eager', e', c'⟩
      cases Result.ok_injective hs1
      obtain ⟨G1, va, vb, hp1, haR, hb4R, hvaB, hvbB, haUs, hbUs, hbackAB, hVis1⟩ :=
        hsSpec.2.1 eNext x' y' a b4 vis1 eager' e' c' rfl
      have hoXYA : ((G.handles.val x1).join (G.handles.val y1)).Allows Δ :=
        (LocalOrigin.join_allows_refines hx1A hy1A).1
      have haA : (G1.handles.val a).Allows Δ := haUs Δ hoXYA
      have hb4A : (G1.handles.val b4).Allows Δ := hbUs Δ hoXYA
      have habUs : UsableBy ((G.handles.val x1).join (G.handles.val y1))
          ((G1.handles.val a).join (G1.handles.val b4)) :=
        usable_join_pair_cv haUs hbUs
      have hrec := ih.conv_loop0 hp1.inv haR hb4R hvaB hvbB haA hb4A hVis1 hTail
      refine ⟨fun en' xf yf visited' verdict hout => ?_, fun r' en' hout => ?_⟩
      · obtain ⟨G2, hp2, hrecP⟩ := hrec.1 en' xf yf visited' verdict hout
        refine ⟨G2, hp1.trans hp2, fun hverd => ?_⟩
        obtain ⟨hevAB, hvisOut⟩ := hrecP hverd
        refine ⟨fun Δ' hcur hal' => ?_, hvisOut⟩
        exact hbackAB Δ' (fun i l hl => by rw [hcur i]; exact hp2.ghost.locals Δ'.context i l hl) hal'
          (hevAB Δ' hcur (habUs Δ' hal'))
      · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 r' en' hout
        exact ⟨G2, hp1.trans hp2, hfalse⟩
    | inr s3 =>
      cases s3 with
      | inl t =>
        rcases t with ⟨eDone, xD, yD, vis1, verd⟩
        cases Result.ok_injective hs1
        cases Result.ok_injective hTail
        refine ⟨fun _ _ _ _ _ hc => ?_, (fun _ _ hc => by cases hc)⟩
        cases hc
        exact hsSpec.2.2.1 eDone xD yD vis1 verd rfl
      | inr p =>
        rcases p with ⟨r', eErr⟩
        cases Result.ok_injective hs1
        cases Result.ok_injective hTail
        refine ⟨(fun _ _ _ _ _ hc => by cases hc), fun _ _ hc => ?_⟩
        cases hc
        exact hsSpec.2.2.2 r' eErr rfl

/-! ### 6. `conv` -/

theorem conv_fn_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv.body] at h
  obtain ⟨visited, hvisNew, h⟩ := bind_eq_ok h
  obtain ⟨eager, heager, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hvisNil : visited.data.val = [] := by
    unfold smallvec.SmallVec.new at hvisNew
    cases Result.ok_injective hvisNew; rfl
  have hloop := ih.conv_loop0 hinv hxR hyR haxB hayB hxA hyA
    (fun k hk => by rw [hvisNil] at hk; cases hk) hs
  cases s with
  | inr p =>
    rcases p with ⟨r', e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hfalse⟩ := hloop.2 r' e' rfl
    refine ⟨G1, hp1, ?_⟩
    cases r' with
    | Err _ => trivial
    | Ok b => intro hb; exact absurd (hfalse b rfl) (by rw [hb]; decide)
  | inl t =>
    rcases t with ⟨e1, xf, yf, visited1, verdict⟩
    obtain ⟨G1, hp1, hloopP⟩ := hloop.1 e1 xf yf visited1 verdict rfl
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨e2, hloop1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hiterRem : iter.remaining = visited1.data.val := by
      unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter at hiter
      cases Result.ok_injective hiter; rfl
    have hp12 : EnginePost W G1 Δ e1 e2 G1 := conv_loop1_spec hp1.inv
      (fun hv k hk => (hloopP hv).2 k (hiterRem ▸ hk)) hloop1
    exact ⟨G1, hp1.trans hp12, fun hv => (hloopP hv).1⟩

/-! ### 7. `conv_types` -/

theorem conv_types_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConvTypesSpec W (Proof.Core.conv_types (Proof.Core.body fs)) := by
  unfold ConvTypesSpec
  intro G Δ en en' x y ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.conv_types.eq_body] at h
  core_opaque dsimp only [Proof.Core.conv_types.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := (v_eq_iff_cv hb).mp rfl
    subst hxy
    have haEq : ax = ay := Reads.functional hxR hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .convRefl⟩
  | false =>
    exact ih.conv hinv hxR hyR haxB hayB hxA hyA h

end Layered.Nbe.Physical
