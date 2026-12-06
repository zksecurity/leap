import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE

/-!
# Batch E (1/4): Structural Congruence (`Congruence.lean`)

Proves step preservation on `Proof.Core` for the 6 congruence components:
- `nbe.Engine.under01Boolcongruent_stepclosure` (`UnderCongruentStepSpec`),
- `nbe.Engine.congruent_step.closure.call_once` (`CongruentStepClosureSpec`),
- `nbe.Engine.congruent_step_loop` (`CongruentStepLoopSpec`),
- `nbe.Engine.congruent_step` (`CongruentBodySpec`),
- `nbe.Engine.congruent_body` (`CongruentBodySpec`),
- `nbe.Engine.congruent` (`CongruentSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem origin_join_refines_cg {o o₁ o₂ : LocalOrigin}
    (h1 : UsableBy o o₁) (h2 : UsableBy o o₂) : (o₁.join o₂).Refines o := fun Δ' hΔ =>
  (LocalOrigin.join_allows_refines (h1 Δ' hΔ) (h2 Δ' hΔ)).1

private theorem u32_add_val_cg {a b r : U32} (h : a + b = ok r) : r.val = a.val + b.val := by
  have h1 : UScalar.add a b = ok r := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h1
  split at h1
  · cases Result.ok_injective h1; rfl
  · simp at h1

private theorem usize_add_val_cg {a b r : Usize} (h : a + b = ok r) : r.val = a.val + b.val := by
  have h1 : UScalar.add a b = ok r := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h1
  split at h1
  · cases Result.ok_injective h1; rfl
  · simp at h1

private theorem u32_sub_val_cg {a b r : U32} (h : a - b = ok r) : r.val = a.val - b.val := by
  have h1 : UScalar.sub a b = ok r := h
  unfold UScalar.sub at h1
  split at h1
  · simp at h1
  · cases Result.ok_injective h1
    change (BitVec.ofNat UScalarTy.U32.numBits (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have ha : a.val < 2 ^ 32 := a.hBounds
    exact Nat.mod_eq_of_lt (by change a.val - b.val < 2 ^ 32; omega)

private theorem usize_cast_u32_val_cg (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem u32_sub_one_eq {a b : U32} (hadd : a + 1#u32 = ok b) :
    ∀ {c : U32}, b - 1#u32 = ok c → c = a := by
  intro c hsub
  have h1 := u32_add_val_cg hadd
  have h2 := u32_sub_val_cg hsub
  exact UScalar.eq_of_val_eq (by omega)

private theorem range_next_usize_cg {iter iter1 : core.ops.range.Range Usize} {o : Option Usize}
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

private theorem vec_index_usize_cg {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem spine_handles_get_cg {R : Rd} {sp : U32} {nd : nbe.Spine} {vs : List nbe.V}
    (hsp : R.s.spines.val[sp.val]? = some nd) (hH : SpineHandles R sp vs) :
    vs.length = nd.len.val ∧ ∀ j < nd.len.val, R.s.spine_args.val[nd.start.val + j]? = vs[j]? := by
  obtain ⟨nd', hsp', hlen, hget⟩ := hH
  rw [hsp] at hsp'; cases hsp'
  exact ⟨hlen, fun j hj => by
    have hj' : j < vs.length := hlen.symm ▸ hj
    rw [List.getElem?_eq_getElem hj']; exact hget j hj'⟩

private theorem forall₂_mem_reads_cg {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) : ∀ {u}, u ∈ xs → ∃ a, P u a := by
  induction h with
  | nil => intro u hu; cases hu
  | cons h1 _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, h1⟩
    · exact ih hu'

private theorem forall₂_get_cg {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {i : Nat} (hi : i < xs.length) :
    P (xs[i]'hi) (ys[i]'(h.length_eq ▸ hi)) := by
  induction h generalizing i with
  | nil => cases hi
  | cons h1 _ ih =>
    cases i with
    | zero => exact h1
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem drop_cons_cg {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem neu_proj_usable_cg {W G Δ en x n i rV sp rx xs}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal x = some (.Neutral (.Proj n i rV) sp))
    (hr : ReadsVal (EngineRd en) x (.neutral (.proj n i.val rx) xs)) :
    ReadsVal (EngineRd en) rV rx ∧ UsableBy (G.handles.val x) (G.handles.val rV) ∧
    (∀ k, (CVal.neutral (.proj n i.val rx) xs).Below k → rx.Below k ∧ ∀ a ∈ xs, a.Below k) := by
  cases hr with
  | neutral hsv' hhd hsp =>
    rw [hsv] at hsv'; cases hsv'
    cases hhd with
    | proj hrV =>
      obtain ⟨vs, hvsH, _⟩ := SpineHandles.of_reads hsp
      obtain ⟨hGx, _⟩ := hinv.neuOrigin x (.Proj n i rV) sp vs hsv hvsH
      have huR : UsableBy (G.handles.val x) (G.handles.val rV) := by
        intro Δ' hΔ'
        rw [hGx] at hΔ'
        exact LocalOrigin.join_allows_left hΔ'
      refine ⟨hrV, huR, fun k hbel => ?_⟩
      cases hbel with
      | neutral hh hargs =>
        cases hh with
        | proj hrx => exact ⟨hrx, hargs⟩

private theorem neu_spine_info_cg {W G Δ en x hx sp ch xs}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal x = some (.Neutral hx sp))
    (hr : ReadsVal (EngineRd en) x (.neutral ch xs)) :
    ∃ vs, SpineHandles (EngineRd en) sp vs ∧
      List.Forall₂ (ReadsVal (EngineRd en)) vs xs ∧
      (∀ u ∈ vs, UsableBy (G.handles.val x) (G.handles.val u)) ∧
      (∀ k, (CVal.neutral ch xs).Below k → ∀ a ∈ xs, a.Below k) := by
  cases hr with
  | neutral hsv' _ hsp =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨vs, hvsH, hfor⟩ := SpineHandles.of_reads hsp
    obtain ⟨_, huVs⟩ := hinv.neuOrigin x hx sp vs hsv hvsH
    refine ⟨vs, hvsH, hfor, huVs, fun k hbel => ?_⟩
    cases hbel with
    | neutral _ hargs => exact hargs

private theorem rigidVar_below_succ_cg {k : Nat} {D : CVal} (hD : D.Below k) :
    (CVal.rigidVar k D).Below (k + 1) :=
  .neutral (.rigid (Nat.lt_succ_self k) (CVal.Below.mono (Nat.le_succ k) hD)) (fun _ h => by cases h)

/-! ### 1. `under01Boolcongruent_stepclosure` -/

theorem under01Boolcongruent_stepclosure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    UnderCongruentStepSpec W (Proof.Core.under01Boolcongruent_stepclosure (Proof.Core.body fs)) := by
  unfold UnderCongruentStepSpec
  intro G Δ en en' dom x y isLam budget c' D ax ay o r
    hinv hDR hxR hyR hpi hDB haxB hayB hoA huD huX huY h
  rw [Proof.Core.under01Boolcongruent_stepclosure.eq_body] at h
  core_opaque dsimp only [Proof.Core.under01Boolcongruent_stepclosure.body] at h
  obtain ⟨⟨xv, self1⟩, hfresh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hxvR, hG1xv⟩ := Inv.of_fresh hinv hDR hfresh
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  have hd1Val : d1.val = en.d.val + 1 := by
    have h1 := u32_add_val_cg hd1
    rw [hp1.sameD] at h1
    exact h1
  have hinv1d : Inv W G1 Δ { self1 with d := d1 } := Inv.withD hp1.inv d1
  have huX1 : UsableBy o (G1.handles.val x) := by rw [hp1.ghost.valOrigin hxR]; exact huX
  have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
  have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hG1xv]; exact huD
  have haxB1 : ax.Below d1.val := hd1Val ▸ CVal.Below.mono (Nat.le_succ _) haxB
  have hayB1 : ay.Below d1.val := hd1Val ▸ CVal.Below.mono (Nat.le_succ _) hayB
  have hxvB1 : (CVal.rigidVar en.d.val D).Below d1.val := by
    rw [hd1Val]; exact rigidVar_below_succ_cg hDB
  obtain ⟨⟨r1, self2, c1⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨G2, hp2, hcallPost⟩ := ih.congruent_step_c hinv1d
    (hxR.mono hp1.ext) (hyR.mono hp1.ext) (hp1.sameD ▸ hxvR) hpi
    haxB1 hayB1 hxvB1 hoA huX1 huY1 huXv1 hcall
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  have hd2Eq : d2 = en.d := by
    have hsd : self2.d = d1 := hp2.sameD
    rw [hsd] at hd2
    have hadd : en.d + 1#u32 = ok d1 := hp1.sameD ▸ hd1
    exact u32_sub_one_eq hadd hd2
  have hp2d : EnginePost W G1 Δ self1 { self2 with d := d2 } G2 :=
    { inv := Inv.withD hp2.inv d2
      ext := hp2.ext
      ghost := hp2.ghost
      sameEnv := hp2.sameEnv
      sameT := hp2.sameT
      sameNodes := hp2.sameNodes
      sameMeta := hp2.sameMeta
      sameKnown := hp2.sameKnown
      sameLocalsVec := hp2.sameLocalsVec
      sameContext := hp2.sameContext
      sameGeneration := hp2.sameGeneration
      sameParams := hp2.sameParams
      sameScope := hp2.sameScope
      sameUnsafe := hp2.sameUnsafe
      sameSynContext := hp2.sameSynContext
      sameD := hd2Eq.trans hp1.sameD.symm }
  have hp12 := hp1.trans hp2d
  cases r1 with
  | Ok b =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12, hcallPost⟩
  | Err failure =>
    obtain ⟨f1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12, trivial⟩

/-! ### 2. `congruent_step.closure` -/

theorem congruent_step_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentStepClosureSpec W
      (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once
        (Proof.Core.body fs)) := by
  unfold CongruentStepClosureSpec
  intro G Δ isLam x y xv budget en en' c' ax ay vx o r
    hinv hxR hyR hxvR hpi haxB hayB hvxB hoA huX huY huXv h
  rw [Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once.body] at h
  cases isLam with
  | true =>
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    simp only [↓reduceIte] at hs0
    obtain ⟨⟨r1, en1⟩, happ1, hs0⟩ := bind_eq_ok hs0
    obtain ⟨G1, hp1, happ1Post⟩ := ih.apply hinv hxR hxvR haxB hvxB (huX Δ hoA) (huXv Δ hoA) happ1
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok bxV =>
      obtain ⟨bx, hbxR, hbxSc, hbxU, hbxEv⟩ := happ1Post
      have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
      have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hp1.ghost.valOrigin hxvR]; exact huXv
      obtain ⟨⟨r2, en2⟩, happ2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G2, hp2, happ2Post⟩ := ih.apply hp1.inv (hyR.mono hp1.ext) (hxvR.mono hp1.ext)
        (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ hvxB) (huY1 Δ hoA) (huXv1 Δ hoA) happ2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩
      | Ok byV =>
        cases Result.ok_injective hs0
        obtain ⟨by', hbyR, hbySc, hbyU, hbyEv⟩ := happ2Post
        have hjoin1 : ((G.handles.val x).join (G.handles.val xv)).Refines o :=
          origin_join_refines_cg huX huXv
        have hjoin2 : ((G1.handles.val y).join (G1.handles.val xv)).Refines o :=
          origin_join_refines_cg huY1 huXv1
        have huBx2 : UsableBy o (G2.handles.val bxV) := by
          rw [hp2.ghost.valOrigin hbxR]; exact hbxU.trans hjoin1
        have huBy2 : UsableBy o (G2.handles.val byV) := hbyU.trans hjoin2
        have hbxB2 : bx.Below en2.d.val := hp12.sameD.symm ▸ hbxSc en.d.val ⟨haxB, hvxB⟩
        have hbyB2 : by'.Below en2.d.val := hp2.sameD.symm ▸ hbySc en1.d.val
          ⟨hp1.sameD.symm ▸ hayB, hp1.sameD.symm ▸ hvxB⟩
        obtain ⟨⟨r3, en3, bud3⟩, hcb, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G3, hp3, hcbPost⟩ := ih.congruent_body hp2.inv (hbxR.mono hp2.ext) hbyR
          hbxB2 hbyB2 (huBx2 Δ hoA) (huBy2 Δ hoA) hcb
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r3 with
        | Err _ => trivial
        | Ok bRes =>
          intro hbRes
          have hjoinB : ((G2.handles.val bxV).join (G2.handles.val byV)).Refines o :=
            origin_join_refines_cg huBx2 huBy2
          refine ⟨bx, by', ?_, ?_, fun Δ' hcur hal => hcbPost hbRes Δ' hcur (hjoinB Δ' hal)⟩
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals (hp2.trans hp3).ghost.locals hbxEv) Δ' hcur (hjoin1 Δ' hal)
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals hp3.ghost.locals hbyEv) Δ' hcur (hjoin2 Δ' hal)
  | false =>
    obtain ⟨hpiX, hpiY⟩ := hpi rfl
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    simp only [Bool.false_eq_true, ↓reduceIte] at hs0
    obtain ⟨⟨r1, en1⟩, hinst1, hs0⟩ := bind_eq_ok hs0
    obtain ⟨G1, hp1, hinst1Post⟩ := ih.instantiate hinv hxR hpiX hxvR haxB hvxB
      (huX Δ hoA) (huXv Δ hoA) hinst1
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok bxV =>
      obtain ⟨bx, hbxR, hbxSc, hbxU, hbxEv⟩ := hinst1Post
      have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
      have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hp1.ghost.valOrigin hxvR]; exact huXv
      obtain ⟨⟨r2, en2⟩, hinst2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G2, hp2, hinst2Post⟩ := ih.instantiate hp1.inv (hyR.mono hp1.ext) hpiY (hxvR.mono hp1.ext)
        (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ hvxB) (huY1 Δ hoA) (huXv1 Δ hoA) hinst2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩
      | Ok byV =>
        cases Result.ok_injective hs0
        obtain ⟨by', hbyR, hbySc, hbyU, hbyEv⟩ := hinst2Post
        have hjoin1 : ((G.handles.val x).join (G.handles.val xv)).Refines o :=
          origin_join_refines_cg huX huXv
        have hjoin2 : ((G1.handles.val y).join (G1.handles.val xv)).Refines o :=
          origin_join_refines_cg huY1 huXv1
        have huBx2 : UsableBy o (G2.handles.val bxV) := by
          rw [hp2.ghost.valOrigin hbxR]; exact hbxU.trans hjoin1
        have huBy2 : UsableBy o (G2.handles.val byV) := hbyU.trans hjoin2
        have hbxB2 : bx.Below en2.d.val := hp12.sameD.symm ▸ hbxSc en.d.val ⟨haxB, hvxB⟩
        have hbyB2 : by'.Below en2.d.val := hp2.sameD.symm ▸ hbySc en1.d.val
          ⟨hp1.sameD.symm ▸ hayB, hp1.sameD.symm ▸ hvxB⟩
        obtain ⟨⟨r3, en3, bud3⟩, hcg, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G3, hp3, hcgPost⟩ := ih.congruent hp2.inv (hbxR.mono hp2.ext) hbyR
          hbxB2 hbyB2 (huBx2 Δ hoA) (huBy2 Δ hoA) hcg
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r3 with
        | Err _ => trivial
        | Ok bRes =>
          intro hbRes
          have hjoinB : ((G2.handles.val bxV).join (G2.handles.val byV)).Refines o :=
            origin_join_refines_cg huBx2 huBy2
          refine ⟨bx, by', ?_, ?_, fun Δ' hcur hal => hcgPost hbRes Δ' hcur (hjoinB Δ' hal)⟩
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals (hp2.trans hp3).ghost.locals hbxEv) Δ' hcur (hjoin1 Δ' hal)
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals hp3.ghost.locals hbyEv) Δ' hcur (hjoin2 Δ' hal)

/-! ### 3. `congruent_step_loop` -/

theorem congruent_step_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentStepLoopSpec W (Proof.Core.congruent_step_loop (Proof.Core.body fs)) := by
  unfold CongruentStepLoopSpec
  intro G Δ iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len e c s s1 e1 c1
    xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU h
  rw [Proof.Core.congruent_step_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_step_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_cg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    have hEqX : iter.start.val = xs.length := by omega
    have hEqY : iter.start.val = ys.length := by omega
    refine ⟨fun en' b' hc => ?_, fun _ _ _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun Δ' _ _ => by
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      exact .congArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨aV, haIdx, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨bV, hbIdx, h⟩ := bind_eq_ok h
    have hi1Val : i1.val = ax.val + iter.start.val := usize_add_val_cg hi1
    have hi2Val : i2.val = ay.val + iter.start.val := usize_add_val_cg hi2
    have hltXVs : iter.start.val < xVs.length := by rw [hforX.length_eq]; omega
    have hltYVs : iter.start.val < yVs.length := by rw [hforY.length_eq]; omega
    have hltXs : iter.start.val < xs.length := by omega
    have hltYs : iter.start.val < ys.length := by omega
    have haGet := vec_index_usize_cg haIdx
    rw [hi1Val, hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs, Option.some.injEq] at haGet
    have hbGet := vec_index_usize_cg hbIdx
    rw [hi2Val, hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs, Option.some.injEq] at hbGet
    have haR : ReadsVal (EngineRd en) aV (xs[iter.start.val]'hltXs) := by
      rw [← haGet]; exact forall₂_get_cg hforX hltXVs
    have hbR : ReadsVal (EngineRd en) bV (ys[iter.start.val]'hltYs) := by
      rw [← hbGet]; exact forall₂_get_cg hforY hltYVs
    have haMem : aV ∈ xVs := by rw [← haGet]; exact List.getElem_mem hltXVs
    have hbMem : bV ∈ yVs := by rw [← hbGet]; exact List.getElem_mem hltYVs
    obtain ⟨⟨r1, self1, bud1⟩, hcg, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hcgPost⟩ := ih.congruent hinv haR hbR
      (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
      (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) hcg
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hs2
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc),
        (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => by cases h⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => by cases h; rfl⟩)⟩
      | true =>
        simp only [↓reduceIte] at hs2
        cases Result.ok_injective hs2
        have hXArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ax.val + j]? = xVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < xVs.length := by rw [hforX.length_eq]; omega
          have hg0 := hXArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hYArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ay.val + j]? = yVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < yVs.length := by rw [hforY.length_eq]; omega
          have hg0 := hYArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hxU1 : ∀ u ∈ xVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact hxU u hu
        have hyU1 : ∀ u ∈ yVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact hyU u hu
        have hrec := ih.congruent_step_loop hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) hXArgs1 hYArgs1
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hyB b hb)
          hoA hxU1 hyU1 h
        refine ⟨fun en' b' hc => ?_, fun r' en' b' hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' b' hc
          have hp12 := hp1.trans hp2
          rw [hiter1S] at hEvRest
          rw [drop_cons_cg hltXs, drop_cons_cg hltYs]
          have hJoinRef : ((G.handles.val aV).join (G.handles.val bV)).Refines o :=
            origin_join_refines_cg (hxU aV haMem) (hyU bV hbMem)
          have hCg := CongruenceEvidence.mono_locals hp2.ghost.locals (hcgPost rfl)
          refine ⟨G2, hp12, fun Δ' hcur hal => ?_⟩
          rcases hCg Δ' hcur (hJoinRef Δ' hal) with h1 | h2
          · exact .congArgsCons (dir := true) (fun _ => h1) (fun h => by cases h) (hEvRest Δ' hcur hal)
          · exact .congArgsCons (dir := false) (fun h => by cases h) (fun _ => h2) (hEvRest Δ' hcur hal)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 r' en' b' hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

/-! ### 4. `congruent_step` -/

theorem congruent_step_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentBodySpec W (Proof.Core.congruent_step (Proof.Core.body fs)) := by
  unfold CongruentBodySpec
  intro G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.congruent_step.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvw hv1
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvw hv2
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases v1 with
  | Neutral hx sx =>
    cases v2 with
    | Neutral hy sy =>
      obtain ⟨chx, xs, rfl⟩ : ∃ chx xs, ax = .neutral chx xs := by
        cases hxR with
        | neutral hsv _ _ => rw [hslot1] at hsv; cases hsv; exact ⟨_, _, rfl⟩
        | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot1] at hsv; cases hsv
      obtain ⟨chy, ys, rfl⟩ : ∃ chy ys, ay = .neutral chy ys := by
        cases hyR with
        | neutral hsv _ _ => rw [hslot2] at hsv; cases hsv; exact ⟨_, _, rfl⟩
        | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot2] at hsv; cases hsv
      obtain ⟨lenx, hlenx, hs0⟩ := bind_eq_ok hs0
      obtain ⟨leny, hleny, hs0⟩ := bind_eq_ok hs0
      by_cases hneLen : lenx ≠ leny
      · have hneB : (lenx != leny) = true := by simp [hneLen]
        simp only [hneB] at hs0
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
      · have hlenEq : lenx = leny := Classical.not_not.mp hneLen
        have hneB : (lenx != leny) = false := by simp [hlenEq]
        simp only [hneB] at hs0
        obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
        obtain ⟨s2, hs2, hs0⟩ := bind_eq_ok hs0
        -- Analyze s1 + s2: either Proj-Proj congruence or SameHead
        have hs2Spec :
            (∀ self1 bud1, s2 = .inl (self1, bud1) →
              ∃ G1, EnginePost W G Δ en self1 G1 ∧
                (SameHead W chx chy ∨
                  ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
                    CongruenceEvidence W G1.locals oJoin rx ry)) ∧
            (∀ r' self1 bud1, s2 = .inr (r', self1, bud1) →
              ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ b, r' = .Ok b → b = false)) := by
          have hs1Spec :
              (s1 = .inl () → True) ∧
              (∀ r' self1 bud1, s1 = .inr (.inl (r', self1, bud1)) →
                ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ b, r' = .Ok b → b = false)) ∧
              (∀ self1 bud1, s1 = .inr (.inr (self1, bud1)) →
                ∃ G1, EnginePost W G Δ en self1 G1 ∧
                  ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
                    CongruenceEvidence W G1.locals oJoin rx ry) := by
            cases hx with
            | Proj nx ix rxV =>
              obtain ⟨s1', hs1', hs1⟩ := bind_eq_ok hs1
              cases hy with
              | Proj ny iy ryV =>
                by_cases hnx : nx = ny
                · subst hnx
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1'
                  by_cases hix : ix = iy
                  · subst hix
                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1'
                    obtain ⟨rx, rfl⟩ : ∃ rx, chx = .proj nx ix.val rx := by
                      cases hxR with | neutral hsv hhd _ =>
                        rw [hslot1] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
                    obtain ⟨ry, rfl⟩ : ∃ ry, chy = .proj nx ix.val ry := by
                      cases hyR with | neutral hsv hhd _ =>
                        rw [hslot2] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
                    obtain ⟨hrxR, hurx, hrxB⟩ := neu_proj_usable_cg hinv hslot1 hxR
                    obtain ⟨hryR, hury, hryB⟩ := neu_proj_usable_cg hinv hslot2 hyR
                    have hurxJ : UsableBy oJoin (G.handles.val rxV) := hurx.trans huX
                    have huryJ : UsableBy oJoin (G.handles.val ryV) := hury.trans huY
                    obtain ⟨⟨rP, self1, bud1⟩, hcgP, hs1'⟩ := bind_eq_ok hs1'
                    obtain ⟨G1, hp1, hcgPPost⟩ := ih.congruent hinv hrxR hryR
                      (hrxB _ haxB).1 (hryB _ hayB).1 (hurxJ Δ hoJoinA) (huryJ Δ hoJoinA) hcgP
                    cases rP with
                    | Err eP =>
                      cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                      exact ⟨fun _ => trivial,
                        (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => by cases h⟩),
                        fun _ _ hc => by cases hc⟩
                    | Ok bP =>
                      cases bP with
                      | false =>
                        simp at hs1'
                        cases hs1'; cases Result.ok_injective hs1
                        exact ⟨fun _ => trivial,
                          (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => by cases h; rfl⟩),
                          fun _ _ hc => by cases hc⟩
                      | true =>
                        simp at hs1'
                        cases hs1'; cases Result.ok_injective hs1
                        have hJoinR : ((G.handles.val rxV).join (G.handles.val ryV)).Refines oJoin :=
                          origin_join_refines_cg hurxJ huryJ
                        exact ⟨fun _ => trivial,
                          (fun _ _ _ hc => by cases hc),
                          fun _ _ hc => by
                            cases hc
                            exact ⟨G1, hp1, nx, ix.val, rx, ry, rfl, rfl,
                              fun Δ' hcur hal => hcgPPost rfl Δ' hcur (hJoinR Δ' hal)⟩⟩
                  · have hneI : (ix != iy) = true := bne_iff_ne.mpr hix
                    simp only [hneI, ↓reduceIte] at hs1'
                    cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                    exact ⟨fun _ => trivial,
                      (fun _ _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, fun _ h => by cases h; rfl⟩),
                      fun _ _ hc => by cases hc⟩
                · have hneN : (nx != ny) = true := bne_iff_ne.mpr hnx
                  simp only [hneN, ↓reduceIte] at hs1'
                  cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                  exact ⟨fun _ => trivial,
                    (fun _ _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, fun _ h => by cases h; rfl⟩),
                    fun _ _ hc => by cases hc⟩
              | _ =>
                cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                exact ⟨fun _ => trivial, (fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
            | _ =>
              cases Result.ok_injective hs1
              exact ⟨fun _ => trivial, (fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
          cases s1 with
          | inl _ =>
            obtain ⟨⟨bsh, self1⟩, hsh, hs2⟩ := bind_eq_ok hs2
            obtain ⟨hp1, hshSound⟩ := Inv.of_same_head hinv hxR hyR hsh
            cases bsh with
            | true =>
              simp at hs2
              cases hs2
              have ⟨hx0, hy0, xs0, ys0, heq1, heq2, hsh'⟩ := hshSound rfl
              cases heq1; cases heq2
              exact ⟨(fun _ _ hc => by cases hc; exact ⟨G, hp1, .inl hsh'⟩),
                fun _ _ _ hc => by cases hc⟩
            | false =>
              simp at hs2
              cases hs2
              refine ⟨(fun _ _ hc => by cases hc), fun r' _ _ hc => ?_⟩
              cases hc
              exact ⟨G, hp1, fun b hb => by cases hb; rfl⟩
          | inr s3 =>
            cases s3 with
            | inl t =>
              cases Result.ok_injective hs2
              exact ⟨(fun _ _ hc => by cases hc),
                (fun _ _ _ hc => by cases hc; exact hs1Spec.2.1 _ _ _ rfl)⟩
            | inr p =>
              cases Result.ok_injective hs2
              obtain ⟨self1, bud1⟩ := p
              obtain ⟨G1, hp1, n, i, rx, ry, hchx, hchy, hcgR⟩ := hs1Spec.2.2 self1 bud1 rfl
              exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inr ⟨n, i, rx, ry, hchx, hchy, hcgR⟩⟩),
                fun _ _ _ hc => by cases hc⟩
        cases s2 with
        | inr t =>
          rcases t with ⟨r', self1, bud1⟩
          obtain ⟨G1, hp1, hfalse⟩ := hs2Spec.2 r' self1 bud1 rfl
          cases Result.ok_injective hs0
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G1, hp1, ?_⟩
          cases r' with
          | Err _ => trivial
          | Ok b => intro hb; exact absurd (hfalse b rfl) (by rw [hb]; decide)
        | inl p =>
          rcases p with ⟨self1, bud1⟩
          obtain ⟨G1, hp1, hhead⟩ := hs2Spec.1 self1 bud1 rfl
          by_cases hsxy : sx = sy
          · subst hsxy
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs0
            cases Result.ok_injective hs0
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hxsys : xs = ys := by
              cases hxR with | neutral hsv1 _ hsp1 =>
                cases hyR with | neutral hsv2 _ hsp2 =>
                  rw [hslot1] at hsv1; cases hsv1
                  rw [hslot2] at hsv2; cases hsv2
                  exact hsp1.functional hsp2
            subst hxsys
            refine ⟨G1, hp1, fun _ Δ' hcur hal => ?_⟩
            rcases hhead with hsh | ⟨n, i, rx, ry, rfl, rfl, hcgR⟩
            · exact .inl (.congBodyNeutral hsh (Derives.congArgs_refl _))
            · rcases hcgR Δ' hcur hal with h1 | h2
              · exact .inl (.congBodyProj (dir := true) (fun _ => h1) (fun h => by cases h) (Derives.congArgs_refl _))
              · exact .inl (.congBodyProj (dir := false) (fun h => by cases h) (fun _ => h2) (Derives.congArgs_refl _))
          · have hneB : (sx != sy) = true := bne_iff_ne.mpr hsxy
            simp only [hneB, ↓reduceIte] at hs0
            obtain ⟨ix, hix, hs0⟩ := bind_eq_ok hs0
            obtain ⟨spX, hspX, hs0⟩ := bind_eq_ok hs0
            obtain ⟨axU, haxU, hs0⟩ := bind_eq_ok hs0
            obtain ⟨iy, hiy, hs0⟩ := bind_eq_ok hs0
            obtain ⟨spY, hspY, hs0⟩ := bind_eq_ok hs0
            obtain ⟨ayU, hayU, hs0⟩ := bind_eq_ok hs0
            obtain ⟨ix2, hix2, hs0⟩ := bind_eq_ok hs0
            obtain ⟨spX2, hspX2, hs0⟩ := bind_eq_ok hs0
            obtain ⟨lenU, hlenU, hs0⟩ := bind_eq_ok hs0
            obtain ⟨s6, hs6, hs0⟩ := bind_eq_ok hs0
            obtain ⟨xVs, hxH, hforX, huXVs, hxsBel⟩ := neu_spine_info_cg hinv hslot1 hxR
            obtain ⟨yVs, hyH, hforY, huYVs, hysBel⟩ := neu_spine_info_cg hinv hslot2 hyR
            have hspXGet : self1.s.spines.val[sx.val]? = some spX := by
              have hixV : ix.val = sx.val := by
                simp only [lift] at hix; cases Result.ok_injective hix; exact usize_cast_u32_val_cg sx
              rw [← hixV]; exact vec_index_usize_cg hspX
            have hspYGet : self1.s.spines.val[sy.val]? = some spY := by
              have hiyV : iy.val = sy.val := by
                simp only [lift] at hiy; cases Result.ok_injective hiy; exact usize_cast_u32_val_cg sy
              rw [← hiyV]; exact vec_index_usize_cg hspY
            have hspX2Get : self1.s.spines.val[sx.val]? = some spX2 := by
              have hix2V : ix2.val = sx.val := by
                simp only [lift] at hix2; cases Result.ok_injective hix2; exact usize_cast_u32_val_cg sx
              rw [← hix2V]; exact vec_index_usize_cg hspX2
            have hspXEq : spX2 = spX := Option.some.inj (hspX2Get.symm.trans hspXGet)
            have hxH1 := hxH.mono hp1.ext
            have hyH1 := hyH.mono hp1.ext
            obtain ⟨hxVsLen, hxArgsGet⟩ := spine_handles_get_cg hspXGet hxH1
            obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_cg hspYGet hyH1
            have haxUVal : axU.val = spX.start.val := by
              simp only [lift] at haxU; cases Result.ok_injective haxU; exact usize_cast_u32_val_cg spX.start
            have hayUVal : ayU.val = spY.start.val := by
              simp only [lift] at hayU; cases Result.ok_injective hayU; exact usize_cast_u32_val_cg spY.start
            have hlenUVal : lenU.val = spX.len.val := by
              simp only [lift] at hlenU; cases Result.ok_injective hlenU
              rw [hspXEq]; exact usize_cast_u32_val_cg spX.len
            have hlenXY : spX.len.val = spY.len.val := by
              have h1 := view_spine_len_spec hvw hxH hlenx
              have h2 := view_spine_len_spec hvw hyH hleny
              rw [← hxVsLen, ← hyVsLen, ← h1, ← h2, hlenEq]
            have hEndX : lenU.val = xs.length := by rw [hlenUVal, ← hxVsLen, hforX.length_eq]
            have hEndY : lenU.val = ys.length := by rw [hlenUVal, hlenXY, ← hyVsLen, hforY.length_eq]
            have hforX1 := hforX.imp (fun _ _ hr => hr.mono hp1.ext)
            have hforY1 := hforY.imp (fun _ _ hr => hr.mono hp1.ext)
            have huXVs1 : ∀ u ∈ xVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
              obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforX hu
              rw [hp1.ghost.valOrigin hru]; exact (huXVs u hu).trans huX
            have huYVs1 : ∀ u ∈ yVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
              obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforY hu
              rw [hp1.ghost.valOrigin hru]; exact (huYVs u hu).trans huY
            have hloop := ih.congruent_step_loop hp1.inv (Nat.zero_le _) hEndX hEndY
              (fun j hj => by rw [haxUVal]; exact hxArgsGet j (hlenUVal ▸ hj))
              (fun j hj => by rw [hayUVal]; exact hyArgsGet j (hlenXY ▸ hlenUVal ▸ hj))
              hforX1 hforY1
              (fun a ha => hp1.sameD.symm ▸ hxsBel _ haxB a ha)
              (fun b hb => hp1.sameD.symm ▸ hysBel _ hayB b hb)
              hoJoinA huXVs1 huYVs1 hs6
            cases s6 with
            | inl p1 =>
              rcases p1 with ⟨e2, bud2⟩
              obtain ⟨G2, hp2, hArgsEv⟩ := hloop.1 e2 bud2 rfl
              cases Result.ok_injective hs0
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              refine ⟨G2, hp1.trans hp2, fun _ Δ' hcur hal => ?_⟩
              rcases hhead with hsh | ⟨n, i, rx, ry, rfl, rfl, hcgR⟩
              · exact .inl (.congBodyNeutral hsh (hArgsEv Δ' hcur hal))
              · rcases CongruenceEvidence.mono_locals hp2.ghost.locals hcgR Δ' hcur hal with h1 | h2
                · exact .inl (.congBodyProj (dir := true) (fun _ => h1) (fun h => by cases h) (hArgsEv Δ' hcur hal))
                · exact .inl (.congBodyProj (dir := false) (fun h => by cases h) (fun _ => h2) (hArgsEv Δ' hcur hal))
            | inr t =>
              rcases t with ⟨r', e2, bud2⟩
              obtain ⟨G2, hp2, hfalse⟩ := hloop.2 r' e2 bud2 rfl
              cases Result.ok_injective hs0
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              refine ⟨G2, hp1.trans hp2, ?_⟩
              cases r' with
              | Err _ => trivial
              | Ok b => intro hb; exact absurd (hfalse b rfl) (by rw [hb]; decide)
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | Lam d1 env1 b1 =>
    cases v2 with
    | Lam d2 env2 b2 =>
      cases Result.ok_injective hs0
      obtain ⟨σ1, rfl⟩ : ∃ σ1, ax = .lam d1 σ1 b1 := by
        cases hxR with
        | lam hsv _ => rw [hslot1] at hsv; cases hsv; exact ⟨_, rfl⟩
        | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot1] at hsv; cases hsv
      obtain ⟨σ2, rfl⟩ : ∃ σ2, ay = .lam d2 σ2 b2 := by
        cases hyR with
        | lam hsv _ => rw [hslot2] at hsv; cases hsv; exact ⟨_, rfl⟩
        | neutral hsv _ _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot2] at hsv; cases hsv
      obtain ⟨⟨r1, self1⟩, hdom1, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hdom1Post⟩ := ih.lam_domain hinv hxR (.inl ⟨d1, σ1, b1, rfl⟩) haxB hxA hdom1
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok dxV =>
        obtain ⟨dx, hdxR, hdxSc, hdxU, hdxEv⟩ := hdom1Post
        have hyA1 : (G1.handles.val y).Allows Δ := by rw [hp1.ghost.valOrigin hyR]; exact hyA
        obtain ⟨⟨r2, self2⟩, hdom2, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hdom2Post⟩ := ih.lam_domain hp1.inv (hyR.mono hp1.ext) (.inl ⟨d2, σ2, b2, rfl⟩)
          (hp1.sameD.symm ▸ hayB) hyA1 hdom2
        have hp12 := hp1.trans hp2
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok dyV =>
          obtain ⟨dy, hdyR, hdySc, hdyU, hdyEv⟩ := hdom2Post
          have huDx2 : UsableBy oJoin (G2.handles.val dxV) := by
            rw [hp2.ghost.valOrigin hdxR]; exact hdxU.trans huX
          have huDy2 : UsableBy oJoin (G2.handles.val dyV) := by
            have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
            exact (hG1y ▸ hdyU).trans huY
          have hdxB2 : dx.Below self2.d.val := hp12.sameD.symm ▸ hdxSc en.d.val haxB
          have hdyB2 : dy.Below self2.d.val := hp12.sameD.symm ▸ hdySc en.d.val hayB
          obtain ⟨⟨r3, self3, bud1⟩, hcgD, h⟩ := bind_eq_ok h
          obtain ⟨G3, hp3, hcgDPost⟩ := ih.congruent hp2.inv (hdxR.mono hp2.ext) hdyR
            hdxB2 hdyB2 (huDx2 Δ hoJoinA) (huDy2 Δ hoJoinA) hcgD
          have hp13 := hp12.trans hp3
          cases r3 with
          | Err e3 =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, trivial⟩
          | Ok bDom =>
            cases bDom with
            | false =>
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G3, hp13, fun hc => by cases hc⟩
            | true =>
              obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
              obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
              have hv4Eq : v4 = .Lam d1 env1 b1 :=
                Option.some.inj ((view_val_slot hvw3 hv4).symm.trans (hp13.ext.vals x _ hslot1))
              rw [hv4Eq] at h
              obtain ⟨⟨r4, self4, c4⟩, hunder, h⟩ := bind_eq_ok h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              have huDx3 : UsableBy oJoin (G3.handles.val dxV) := by
                rw [hp3.ghost.valOrigin (hdxR.mono hp2.ext)]; exact huDx2
              have huX3 : UsableBy oJoin (G3.handles.val x) := by
                rw [hp13.ghost.valOrigin hxR]; exact huX
              have huY3 : UsableBy oJoin (G3.handles.val y) := by
                rw [hp13.ghost.valOrigin hyR]; exact huY
              obtain ⟨G4, hp4, hunderPost⟩ := ih.under_congruent_step hp3.inv
                (hdxR.mono (hp2.ext.trans hp3.ext)) (hxR.mono hp13.ext) (hyR.mono hp13.ext)
                (fun hc => by cases hc)
                (hp3.sameD.symm ▸ hdxB2) (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
                hoJoinA huDx3 huX3 huY3 hunder
              have hp14 := hp13.trans hp4
              refine ⟨G4, hp14, ?_⟩
              cases r4 with
              | Err _ => trivial
              | Ok bBody =>
                intro hbBody
                obtain ⟨bx, by', hbxEv, hbyEv, hcgBody⟩ := hunderPost hbBody
                have hJoinD : ((G2.handles.val dxV).join (G2.handles.val dyV)).Refines oJoin :=
                  origin_join_refines_cg huDx2 huDy2
                have hCgD4 := CongruenceEvidence.mono_locals hp4.ghost.locals (hcgDPost rfl)
                have hDomX4 := Evidence.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals hdxEv
                have hDomY4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hdyEv
                have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
                have hσ1B : σ1.Below self3.d.val := by
                  have := hp13.sameD.symm ▸ haxB; cases this; assumption
                have hσ2B : σ2.Below self3.d.val := by
                  have := hp13.sameD.symm ▸ hayB; cases this; assumption
                intro Δ' hcur hal
                have hd1D := hDomX4 Δ' hcur (huX Δ' hal)
                have hd2D := hDomY4 Δ' hcur (hG1y ▸ huY Δ' hal)
                have ha1D := hbxEv Δ' hcur hal
                have ha2D := hbyEv Δ' hcur hal
                rcases hCgD4 Δ' hcur (hJoinD Δ' hal) with hD1 | hD2 <;>
                rcases hcgBody Δ' hcur hal with hB1 | hB2
                · exact .inl (.congBodyLam (dirD := true) (dirB := true) hd1D hd2D
                    (fun _ => hD1) (fun h => by cases h) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun _ => hB1) (fun h => by cases h))
                · exact .inl (.congBodyLam (dirD := true) (dirB := false) hd1D hd2D
                    (fun _ => hD1) (fun h => by cases h) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun h => by cases h) (fun _ => hB2))
                · exact .inl (.congBodyLam (dirD := false) (dirB := true) hd1D hd2D
                    (fun h => by cases h) (fun _ => hD2) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun _ => hB1) (fun h => by cases h))
                · exact .inl (.congBodyLam (dirD := false) (dirB := false) hd1D hd2D
                    (fun h => by cases h) (fun _ => hD2) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun h => by cases h) (fun _ => hB2))
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | Pi d1 env1 b1 =>
    cases v2 with
    | Pi d2 env2 b2 =>
      cases Result.ok_injective hs0
      obtain ⟨σ1, rfl⟩ : ∃ σ1, ax = .pi d1 σ1 b1 := by
        cases hxR with
        | pi hsv _ => rw [hslot1] at hsv; cases hsv; exact ⟨_, rfl⟩
        | neutral hsv _ _ | lam hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot1] at hsv; cases hsv
      obtain ⟨σ2, rfl⟩ : ∃ σ2, ay = .pi d2 σ2 b2 := by
        cases hyR with
        | pi hsv _ => rw [hslot2] at hsv; cases hsv; exact ⟨_, rfl⟩
        | neutral hsv _ _ | lam hsv _ | lamType hsv _ _ | sort hsv _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot2] at hsv; cases hsv
      obtain ⟨⟨r1, self1⟩, hdom1, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hdom1Post⟩ := ih.lam_domain hinv hxR (.inr trivial) haxB hxA hdom1
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok dxV =>
        obtain ⟨dx, hdxR, hdxSc, hdxU, hdxEv⟩ := hdom1Post
        have hyA1 : (G1.handles.val y).Allows Δ := by rw [hp1.ghost.valOrigin hyR]; exact hyA
        obtain ⟨⟨r2, self2⟩, hdom2, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hdom2Post⟩ := ih.lam_domain hp1.inv (hyR.mono hp1.ext) (.inr trivial)
          (hp1.sameD.symm ▸ hayB) hyA1 hdom2
        have hp12 := hp1.trans hp2
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok dyV =>
          obtain ⟨dy, hdyR, hdySc, hdyU, hdyEv⟩ := hdom2Post
          have huDx2 : UsableBy oJoin (G2.handles.val dxV) := by
            rw [hp2.ghost.valOrigin hdxR]; exact hdxU.trans huX
          have huDy2 : UsableBy oJoin (G2.handles.val dyV) := by
            have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
            exact (hG1y ▸ hdyU).trans huY
          have hdxB2 : dx.Below self2.d.val := hp12.sameD.symm ▸ hdxSc en.d.val haxB
          have hdyB2 : dy.Below self2.d.val := hp12.sameD.symm ▸ hdySc en.d.val hayB
          obtain ⟨⟨r3, self3, bud1⟩, hcgD, h⟩ := bind_eq_ok h
          obtain ⟨G3, hp3, hcgDPost⟩ := ih.congruent hp2.inv (hdxR.mono hp2.ext) hdyR
            hdxB2 hdyB2 (huDx2 Δ hoJoinA) (huDy2 Δ hoJoinA) hcgD
          have hp13 := hp12.trans hp3
          cases r3 with
          | Err e3 =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, trivial⟩
          | Ok bDom =>
            cases bDom with
            | false =>
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G3, hp13, fun hc => by cases hc⟩
            | true =>
              obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
              obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
              have hv4Eq : v4 = .Pi d1 env1 b1 :=
                Option.some.inj ((view_val_slot hvw3 hv4).symm.trans (hp13.ext.vals x _ hslot1))
              rw [hv4Eq] at h
              obtain ⟨⟨r4, self4, c4⟩, hunder, h⟩ := bind_eq_ok h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              have huDx3 : UsableBy oJoin (G3.handles.val dxV) := by
                rw [hp3.ghost.valOrigin (hdxR.mono hp2.ext)]; exact huDx2
              have huX3 : UsableBy oJoin (G3.handles.val x) := by
                rw [hp13.ghost.valOrigin hxR]; exact huX
              have huY3 : UsableBy oJoin (G3.handles.val y) := by
                rw [hp13.ghost.valOrigin hyR]; exact huY
              obtain ⟨G4, hp4, hunderPost⟩ := ih.under_congruent_step hp3.inv
                (hdxR.mono (hp2.ext.trans hp3.ext)) (hxR.mono hp13.ext) (hyR.mono hp13.ext)
                (fun _ => ⟨trivial, trivial⟩)
                (hp3.sameD.symm ▸ hdxB2) (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
                hoJoinA huDx3 huX3 huY3 hunder
              have hp14 := hp13.trans hp4
              refine ⟨G4, hp14, ?_⟩
              cases r4 with
              | Err _ => trivial
              | Ok bBody =>
                intro hbBody
                obtain ⟨bx, by', hbxEv, hbyEv, hcgBody⟩ := hunderPost hbBody
                have hJoinD : ((G2.handles.val dxV).join (G2.handles.val dyV)).Refines oJoin :=
                  origin_join_refines_cg huDx2 huDy2
                have hCgD4 := CongruenceEvidence.mono_locals hp4.ghost.locals (hcgDPost rfl)
                have hDomX4 := Evidence.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals hdxEv
                have hDomY4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hdyEv
                have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
                have hσ1B : σ1.Below self3.d.val := by
                  have := hp13.sameD.symm ▸ haxB; cases this; assumption
                have hσ2B : σ2.Below self3.d.val := by
                  have := hp13.sameD.symm ▸ hayB; cases this; assumption
                intro Δ' hcur hal
                have hd1D := hDomX4 Δ' hcur (huX Δ' hal)
                have hd2D := hDomY4 Δ' hcur (hG1y ▸ huY Δ' hal)
                have ha1D := hbxEv Δ' hcur hal
                have ha2D := hbyEv Δ' hcur hal
                rcases hCgD4 Δ' hcur (hJoinD Δ' hal) with hD1 | hD2 <;>
                rcases hcgBody Δ' hcur hal with hB1 | hB2
                · exact .inl (.congBodyPi (.congPi (dirD := true) (dirB := true) hd1D hd2D
                    (fun _ => hD1) (fun h => by cases h) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun _ => hB1) (fun h => by cases h)))
                · exact .inl (.congBodyPi (.congPi (dirD := true) (dirB := false) hd1D hd2D
                    (fun _ => hD1) (fun h => by cases h) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun h => by cases h) (fun _ => hB2)))
                · exact .inl (.congBodyPi (.congPi (dirD := false) (dirB := true) hd1D hd2D
                    (fun h => by cases h) (fun _ => hD2) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun _ => hB1) (fun h => by cases h)))
                · exact .inl (.congBodyPi (.congPi (dirD := false) (dirB := false) hd1D hd2D
                    (fun h => by cases h) (fun _ => hD2) hσ1B hσ2B
                    (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2)
                    ha1D ha2D (fun h => by cases h) (fun _ => hB2)))
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | «Sort» la =>
    cases v2 with
    | «Sort» lb =>
      obtain ⟨u, rfl, hu⟩ : ∃ u, ax = .sort u ∧ (EngineRd en).LvlReads la u := by
        cases hxR with
        | sort hsv hl => rw [hslot1] at hsv; cases hsv; exact ⟨_, rfl, hl⟩
        | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot1] at hsv; cases hsv
      obtain ⟨v, rfl, hv⟩ : ∃ v, ay = .sort v ∧ (EngineRd en).LvlReads lb v := by
        cases hyR with
        | sort hsv hl => rw [hslot2] at hsv; cases hsv; exact ⟨_, rfl, hl⟩
        | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | nat hsv _ | str hsv | unused hsv =>
          rw [hslot2] at hsv; cases hsv
      obtain ⟨⟨b1, self1⟩, hleq, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp1, htrue, _⟩ := Inv.of_level_eq hinv hu hv hleq
      refine ⟨G, hp1, fun hb => ?_⟩
      rw [htrue hb]
      exact fun _ _ _ => .inl .congBodyRefl
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | Nat na =>
    cases v2 with
    | Nat nb =>
      obtain ⟨ka, rfl, hna⟩ : ∃ ka, ax = .nat ka ∧ (EngineRd en).NatAt na ka := by
        cases hxR with
        | nat hsv hn => rw [hslot1] at hsv; cases hsv; exact ⟨_, rfl, hn⟩
        | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | str hsv | unused hsv =>
          rw [hslot1] at hsv; cases hsv
      obtain ⟨kb, rfl, hnb⟩ : ∃ kb, ay = .nat kb ∧ (EngineRd en).NatAt nb kb := by
        cases hyR with
        | nat hsv hn => rw [hslot2] at hsv; cases hsv; exact ⟨_, rfl, hn⟩
        | neutral hsv _ _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | sort hsv _ | str hsv | unused hsv =>
          rw [hslot2] at hsv; cases hsv
      obtain ⟨ia, hia, hs0⟩ := bind_eq_ok hs0
      obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨ib, hib, hs0⟩ := bind_eq_ok hs0
      obtain ⟨a2, ha2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨b1, hb1, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G, EnginePost.refl hinv, fun hb => ?_⟩
      subst hb
      have hiaV : ia.val = na.val := by
        simp only [lift] at hia; cases Result.ok_injective hia; exact usize_cast_u32_val_cg na
      have hibV : ib.val = nb.val := by
        simp only [lift] at hib; cases Result.ok_injective hib; exact usize_cast_u32_val_cg nb
      have haGet := vec_index_usize_cg ha1; rw [hiaV] at haGet
      have hbGet := vec_index_usize_cg ha2; rw [hibV] at hbGet
      obtain ⟨na0, hna0, hkaEq⟩ := hna
      obtain ⟨nb0, hnb0, hkbEq⟩ := hnb
      rw [haGet] at hna0; cases hna0
      rw [hbGet] at hnb0; cases hnb0
      unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint
        num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq at hb1
      have hEqBig : a1.val = a2.val := of_decide_eq_true (Result.ok_injective hb1)
      rw [← hkaEq, ← hkbEq, hEqBig]
      exact fun _ _ _ => .inl .congBodyRefl
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | _ =>
    cases Result.ok_injective hs0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

/-! ### 5. `congruent_body` -/

theorem congruent_body_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentBodySpec W (Proof.Core.congruent_body (Proof.Core.body fs)) := by
  unfold CongruentBodySpec
  intro G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.congruent_body.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_body.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hb
      exact of_decide_eq_true (Result.ok_injective hb)
    subst hxy
    have haEq : ax = ay := hxR.functional hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .congBodyRefl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbud0 : budget = 0#u32
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨bud1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, self1⟩, hsc, h⟩ := bind_eq_ok h
      obtain ⟨hself1Eq, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
      subst hself1Eq
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      | Ok bSc =>
        cases bSc with
        | true =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.congBodyClosure (hscSound rfl))⟩
        | false =>
          exact ih.congruent_step hinv hxR hyR haxB hayB hxA hyA h

/-! ### 6. `congruent` -/

theorem congruent_fn_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentSpec W (Proof.Core.congruent (Proof.Core.body fs)) := by
  unfold CongruentSpec
  intro G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.congruent.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hb
      exact of_decide_eq_true (Result.ok_injective hb)
    subst hxy
    have haEq : ax = ay := hxR.functional hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .congRefl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbud0 : budget = 0#u32
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨bud1, _, h⟩ := bind_eq_ok h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨eager, heager, h⟩ := bind_eq_ok h
      obtain ⟨tEq, htEq, h⟩ := bind_eq_ok h
      obtain ⟨oEq, hoEq, h⟩ := bind_eq_ok h
      have hKeyOrd := pack_ordered_spec hb1 hkey
      cases oEq with
      | some _ =>
        simp only [core.option.Option.is_some] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G, EnginePost.refl hinv, fun _ Δ' hcur hal => ?_⟩
        rcases hKeyOrd with ⟨_, hxyK⟩ | ⟨_, hyxK⟩
        · have hConv := array_equal_get_spec hinv htEq hoEq hxyK hxR hyR
          rcases hConv Δ' hcur hal with h1 | h2
          · exact .inl (.congConv (dir := true) (fun _ => h1) (fun h => by cases h))
          · exact .inl (.congConv (dir := false) (fun h => by cases h) (fun _ => h2))
        · have hConv := conv_evidence_comm hyA hxA (array_equal_get_spec hinv htEq hoEq hyxK hyR hxR)
          rcases hConv Δ' hcur hal with h1 | h2
          · exact .inl (.congConv (dir := true) (fun _ => h1) (fun h => by cases h))
          · exact .inl (.congConv (dir := false) (fun h => by cases h) (fun _ => h2))
      | none =>
        simp only [core.option.Option.is_some] at h
        obtain ⟨⟨r1, self1⟩, hsc, h⟩ := bind_eq_ok h
        obtain ⟨hself1Eq, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
        subst hself1Eq
        cases r1 with
        | Err e1 =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | Ok bSc =>
          cases bSc with
          | true =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.congClosure (hscSound rfl))⟩
          | false =>
            obtain ⟨tInc, _, h⟩ := bind_eq_ok h
            obtain ⟨oInc, _, h⟩ := bind_eq_ok h
            cases oInc with
            | some _ =>
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | none =>
              obtain ⟨⟨r2, self2, bud2⟩, hstep, h⟩ := bind_eq_ok h
              obtain ⟨G2, hp2, hstepPost⟩ := ih.congruent_step hinv hxR hyR haxB hayB hxA hyA hstep
              cases r2 with
              | Err e2 =>
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp2, trivial⟩
              | Ok val1 =>
                obtain ⟨s', hs', h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hrec := record_congruence_spec hp2.inv hs' (fun hval => by
                  have hBody := hstepPost hval
                  have hConvXY : ConversionEvidence W G2.locals ((G2.handles.val x).join (G2.handles.val y)) ax ay := by
                    rw [hp2.ghost.valOrigin hxR, hp2.ghost.valOrigin hyR]
                    intro Δ' hcur hal
                    rcases hBody Δ' hcur hal with h1 | h2
                    · exact .inl (.convCong (.congOfBody h1))
                    · exact .inr (.convCong (.congOfBody h2))
                  rcases hKeyOrd with ⟨_, hxyK⟩ | ⟨_, hyxK⟩
                  · exact ⟨x, y, ax, ay, hxyK, hxR.mono hp2.ext, hyR.mono hp2.ext, hConvXY⟩
                  · exact ⟨y, x, ay, ax, hyxK, hyR.mono hp2.ext, hxR.mono hp2.ext,
                      conv_evidence_comm (by rw [hp2.ghost.valOrigin hxR]; exact hxA)
                        (by rw [hp2.ghost.valOrigin hyR]; exact hyA) hConvXY⟩)
                refine ⟨G2, hp2.trans hrec, fun hval Δ' hcur hal => ?_⟩
                rcases hstepPost hval Δ' hcur hal with h1 | h2
                · exact .inl (.congOfBody h1)
                · exact .inr (.congOfBody h2)

end Layered.Nbe.Physical
