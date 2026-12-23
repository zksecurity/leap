import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC1
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L016_1

/-!
# Batch C1 (`StringsNats`): Byte-Array Data Expansion and `as_nat` / `nat_from_whnf`

Proves the `Proof.Core` step theorems (and Twin replays) for byte-array expansion and numerals:
- `byte_array_data_loop_step` / `byte_array_data_loop_stepP`
- `byte_array_data_step` / `byte_array_data_stepP`
- `as_nat_step` / `as_nat_stepP`
- `nat_from_whnf_loop_step` / `nat_from_whnf_loop_stepP` and `nat_from_whnf_loop1_spec`
- `nat_from_whnf_step` / `nat_from_whnf_stepP`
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

private theorem scopedBy_closed2 {a b c : CVal} (ha : Closed a) (hb : Closed b)
    (hc : ScopedBy (fun k => a.Below k ∧ b.Below k) c) : Closed c :=
  fun k => hc k ⟨ha k, hb k⟩

private theorem scopedBy_closed_args {f : CVal} {args : List CVal} {r : CVal}
    (hf : Closed f) (hargs : ∀ a ∈ args, Closed a)
    (hr : ScopedBy (fun k => f.Below k ∧ ∀ a ∈ args, a.Below k) r) : Closed r :=
  fun k => hr k ⟨hf k, fun a ha => hargs a ha k⟩

private theorem array_empty_to_slice_val :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem array_one_zero_to_slice_val :
    (Array.to_slice (Array.make 1#usize [0#u32])).val = [0#u32] := by
  simp [Array.to_slice, Array.make]

private theorem array_two_to_slice_val {α : Type} (a b : α) :
    (Array.to_slice (Array.make 2#usize [a, b])).val = [a, b] := by
  simp [Array.to_slice, Array.make]

private theorem evidence_of_usable {W L o₁ o₂ f}
    (hu : UsableBy o₁ o₂) (h : Evidence W L o₂ f) : Evidence W L o₁ f :=
  fun Δ hcur hal => h Δ hcur (hu Δ hal)

private theorem cast_u8_u32_toNat (b : U8) :
    (UScalar.cast .U32 b).val = (UInt8.ofNat b.val).toNat := by
  have hlt : b.val < 256 := by simpa [UScalarTy.U8_numBits_eq] using b.hBounds
  have hcast : (UScalar.cast .U32 b).val = b.val := by
    change (BitVec.setWidth 32 b.bv).toNat = b.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hcast]
  simp [UInt8.ofNat]

private theorem derives_applySpine_two_inv {W Δ f a b r}
    (h : Derives W Δ (.applySpine f [a, b] r)) :
    ∃ p, Derives W Δ (.apply f a p) ∧ Derives W Δ (.apply p b r) := by
  cases h with
  | applySpineCons h1 h2 =>
    cases h2 with
    | applySpineCons h3 h4 =>
      cases h4 with
      | applySpineNil => exact ⟨_, h1, h3⟩

/-! ### 2. `byte_array_data_loop` and `byte_array_data` -/

theorem byte_array_data_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ByteArrayDataLoopSpec W (Proof.Core.byte_array_data_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.byte_array_data_loop.eq_body]
  intro G Δ en bytes mk ty of_nat list cons i u8C vOfNat vList vCons u8 co cn coC out
    hinv hSch hile hTyR hTyCl hTyO hOfR hOfCl hOfO hListR hListCl hListO hConsR hConsCl hConsO
    hKnU8 hKnCo hKnCn hKnMk hNmU8 hNmCo hNmCn hConsEv hListEv hcall
  core_opaque dsimp only [Proof.Core.byte_array_data_loop.body] at hcall
  by_cases hi : i > 0#usize
  · rw [ite_eq_left hi] at hcall
    have hpos : 0 < i.val := hi
    obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
    have hi1Val : i1.val = i.val - 1 := by
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hcall
    obtain ⟨b8, hb8, hcall⟩ := bind_eq_ok hcall
    have hlt1 : i.val - 1 < bytes.val.length := by omega
    have hb8Eq : bytes.val[i.val - 1]'hlt1 = b8 := by
      have hg := vec_index_usize_eq hb8
      rw [hi1Val, List.getElem?_eq_getElem hlt1] at hg
      exact Option.some.inj hg
    have hdrop : (bytes.val.map fun b => UInt8.ofNat b.val).drop i1.val =
        UInt8.ofNat b8.val :: (bytes.val.map fun b => UInt8.ofNat b.val).drop i.val := by
      have hltM : i.val - 1 < (bytes.val.map fun b => UInt8.ofNat b.val).length := by simp; omega
      rw [hi1Val, List.drop_eq_getElem_cons hltM, List.getElem_map, hb8Eq, Nat.sub_add_cancel hpos]
    obtain ⟨bu, hbu, hcall⟩ := bind_eq_ok hcall
    have hbuVal : bu.val = (UInt8.ofNat b8.val).toNat := by
      simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec, Result.ok.injEq] at hbu
      rw [← hbu, cast_u8_u32_toNat]
    obtain ⟨⟨code, self1⟩, hnat, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hCodeR, hCodeO⟩ := Inv.of_nat hinv hnat
    rw [hbuVal] at hCodeR
    have hOfR1 : ReadsVal (EngineRd self1) of_nat vOfNat := hOfR.mono hp1.ext
    have hOfO1 : G1.handles.val of_nat = .independent := (hp1.ghost.valOrigin hOfR).trans hOfO
    obtain ⟨⟨r1, self2⟩, happ1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, happ1Post⟩ := hc.apply hp1.inv hOfR1 hCodeR (hOfCl _) .nat
      (by rw [hOfO1]; trivial) (by rw [hCodeO]; trivial) happ1
    have hp02 := hp1.trans hp2
    cases r1 with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by
        cases heq; exact ⟨G2, hp02, (show FailureIn W G2 Δ self2 err by receipt)⟩,
        fun _ _ heq => nomatch heq⟩
    | Ok val =>
      obtain ⟨Bv, hBvR, hBvSc, hBvU, hBvEv⟩ := happ1Post
      rw [hOfO1, hCodeO, LocalOrigin.join_independent_left] at hBvU hBvEv
      have hBvO : G2.handles.val val = .independent := usableBy_indep_eq hBvU
      have hBvCl : Closed Bv := scopedBy_closed2 hOfCl (fun _ => .nat) hBvSc
      have hConsR2 : ReadsVal (EngineRd self2) cons vCons := hConsR.mono hp02.ext
      have hConsO2 : G2.handles.val cons = .independent := (hp02.ghost.valOrigin hConsR).trans hConsO
      have hListR2 : ReadsVal (EngineRd self2) list vList := hListR.mono hp02.ext
      have hListO2 : G2.handles.val list = .independent := (hp02.ghost.valOrigin hListR).trans hListO
      obtain ⟨⟨r2, self3⟩, happM, hcall⟩ := bind_eq_ok hcall
      have hFor2 : List.Forall₂ (ReadsVal (EngineRd self2))
          (Array.to_slice (Array.make 2#usize [val, list])).val [Bv, vList] := by
        rw [array_two_to_slice_val]; exact .cons hBvR (.cons hListR2 .nil)
      obtain ⟨G3, hp3, happMPost⟩ := hc.apply_many hp2.inv hConsR2 hFor2 (hConsCl _)
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hBvCl _
          · rw [List.mem_singleton] at ha; subst ha; exact hListCl _)
        (by rw [hConsO2]; trivial)
        (fun u hu => by
          rw [array_two_to_slice_val] at hu
          rcases List.mem_cons.mp hu with rfl | hu
          · rw [hBvO]; trivial
          · rw [List.mem_singleton] at hu; subst hu; rw [hListO2]; trivial) happM
      have hp03 := hp02.trans hp3
      cases r2 with
      | Err err =>
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by
          cases heq; exact ⟨G3, hp03, (show FailureIn W G3 Δ self3 err by receipt)⟩,
          fun _ _ heq => nomatch heq⟩
      | Ok val1 =>
        obtain ⟨rVal', hR'R, hR'Sc, hR'U, hR'Ev⟩ := happMPost
        have hOrig2 : (G2.handles.val cons).join
            (LocalOrigin.joinList ((Array.to_slice (Array.make 2#usize [val, list])).val.map G2.handles.val)) =
            .independent := by
          rw [array_two_to_slice_val, List.map_cons, List.map_singleton, hConsO2, hBvO, hListO2]
          rfl
        rw [hOrig2] at hR'U hR'Ev
        have hR'O : G3.handles.val val1 = .independent := usableBy_indep_eq hR'U
        have hR'Cl : Closed rVal' := scopedBy_closed_args hConsCl
          (fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hBvCl
            · rw [List.mem_singleton] at ha; subst ha; exact hListCl)
          hR'Sc
        have hByteEv3 : Evidence W G3.locals .independent
            (.byteList ((bytes.val.map fun b => UInt8.ofNat b.val).drop i1.val) rVal') := by
          rw [hdrop]
          intro Δ' hcur _
          have hL3 := Evidence.mono_locals hp03.ghost.locals hListEv Δ' hcur trivial
          have hC3 := Evidence.mono_locals hp03.ghost.locals hConsEv Δ' hcur trivial
          have hB3 := Evidence.mono_locals hp3.ghost.locals hBvEv Δ' hcur trivial
          obtain ⟨P, hP1, hP2⟩ := derives_applySpine_two_inv (hR'Ev Δ' hcur trivial)
          exact .byteListCons hL3 hKnU8 hKnCo hKnCn hNmU8 hNmCo hNmCn hC3 hB3 hP1 hP2
        have hrec := hc.byte_array_data_loop hp3.inv hSch (by omega)
          (hTyR.mono hp03.ext) hTyCl ((hp03.ghost.valOrigin hTyR).trans hTyO)
          (hOfR.mono hp03.ext) hOfCl ((hp03.ghost.valOrigin hOfR).trans hOfO)
          hR'R hR'Cl hR'O
          (hConsR.mono hp03.ext) hConsCl ((hp03.ghost.valOrigin hConsR).trans hConsO)
          hKnU8 hKnCo hKnCn hKnMk hNmU8 hNmCo hNmCn
          (Evidence.mono_locals hp03.ghost.locals hConsEv) hByteEv3 hcall
        refine ⟨fun r en' heq => ?_, fun r en' heq => ?_⟩
        · obtain ⟨G', hp', hr⟩ := hrec.1 r en' heq
          exact ⟨G', hp03.trans hp', hr⟩
        · obtain ⟨G', hp', hr⟩ := hrec.2 r en' heq
          exact ⟨G', hp03.trans hp', hr⟩
  · rw [ite_eq_right hi] at hcall
    have hzero : i.val = 0 := by have : ¬ (0 < i.val) := hi; omega
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨mk1, self1⟩, hnm, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, cMk, hp1, hFitsMk, hMkR, hMkO⟩ :=
      Inv.of_named_one_zero hinv array_one_zero_to_slice_val hnm
    have hNmMk : W.Named mk [Lvl.zero] (.neutral (.const mk [Lvl.zero] cMk) []) := ⟨cMk, hFitsMk, rfl⟩
    have hMkCl : Closed (.neutral (.const mk [Lvl.zero] cMk) []) := closed_of_named hNmMk
    have hTyR1 : ReadsVal (EngineRd self1) ty u8C := hTyR.mono hp1.ext
    have hTyO1 : G1.handles.val ty = .independent := (hp1.ghost.valOrigin hTyR).trans hTyO
    have hListR1 : ReadsVal (EngineRd self1) list vList := hListR.mono hp1.ext
    have hListO1 : G1.handles.val list = .independent := (hp1.ghost.valOrigin hListR).trans hListO
    obtain ⟨⟨r1, self2⟩, happM, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    have hFor2 : List.Forall₂ (ReadsVal (EngineRd self1))
        (Array.to_slice (Array.make 2#usize [ty, list])).val [u8C, vList] := by
      rw [array_two_to_slice_val]; exact .cons hTyR1 (.cons hListR1 .nil)
    obtain ⟨G2, hp2, happMPost⟩ := hc.apply_many hp1.inv hMkR hFor2 (hMkCl _)
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hTyCl _
        · rw [List.mem_singleton] at ha; subst ha; exact hListCl _)
      (by rw [hMkO]; trivial)
      (fun u hu => by
        rw [array_two_to_slice_val] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [hTyO1]; trivial
        · rw [List.mem_singleton] at hu; subst hu; rw [hListO1]; trivial) happM
    have hp02 := hp1.trans hp2
    refine ⟨fun _ _ heq => (nomatch heq), fun r' en' heq => ?_⟩
    cases heq
    refine ⟨G2, hp02, ?_⟩
    cases r1 with
    | Err f => exact happMPost
    | Ok vOut =>
      obtain ⟨a, haR, haSc, haU, haEv⟩ := happMPost
      have hOrig2 : (G1.handles.val mk1).join
          (LocalOrigin.joinList ((Array.to_slice (Array.make 2#usize [ty, list])).val.map G1.handles.val)) =
          .independent := by
        rw [array_two_to_slice_val, List.map_cons, List.map_singleton, hMkO, hTyO1, hListO1]
        rfl
      rw [hOrig2] at haU haEv
      refine ⟨a, haR,
        scopedBy_closed_args hMkCl
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hTyCl
            · rw [List.mem_singleton] at hx; subst hx; exact hListCl)
          haSc,
        usableBy_indep_eq haU, ?_⟩
      intro Δ' hcur _
      have hL2 := Evidence.mono_locals hp02.ghost.locals hListEv Δ' hcur trivial
      rw [hzero, List.drop_zero] at hL2
      exact .byteArrayData hSch hKnU8 hKnMk hNmU8 hNmMk hL2 (haEv Δ' hcur trivial)

private def ByteArrayDataPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (bs : List UInt8) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok vOut =>
      ∃ a, ReadsVal (EngineRd en') vOut a ∧ Closed a ∧ G'.handles.val vOut = .independent ∧
        Evidence W G'.locals .independent (.byteArrayData bs a)

private theorem byte_array_data_build {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en en' : nbe.Engine}
    {bytes : alloc.sync.Arc (alloc.vec.Vec U8)} {bs : List UInt8}
    {u8 cn ni co mk : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hSch : W.ByteArrayTypeSchema)
    (hBytesEq : bytes.val.map (fun b => UInt8.ofNat b.val) = bs)
    (hKnU8 : W.Known W.known.uint8 u8) (hKnCn : W.Known W.known.uint8_of_nat cn)
    (hKnNi : W.Known W.known.list_nil ni) (hKnCo : W.Known W.known.list_cons co)
    (hKnMk : W.Known W.known.array_mk mk)
    (hcall : (do
      let (ty, self6) ← nbe.Engine.named en u8 (Array.to_slice (Std.Array.empty U32))
      let (nil1, self7) ← nbe.Engine.named self6 ni (Array.to_slice (Array.make 1#usize [0#u32]))
      let (cons1, self8) ← nbe.Engine.named self7 co (Array.to_slice (Array.make 1#usize [0#u32]))
      let (of_nat1, self9) ← nbe.Engine.named self8 cn (Array.to_slice (Std.Array.empty U32))
      let (r5, self10) ← Proof.Core.apply fs self9 nil1 ty
      match r5 with
      | core.result.Result.Ok val5 => do
        let (r6, self11) ← Proof.Core.apply fs self10 cons1 ty
        match r6 with
        | core.result.Result.Ok val6 => do
          let s4 ← Proof.Core.byte_array_data_loop fs self11 bytes mk ty of_nat1 val5 val6 (alloc.vec.Vec.len bytes)
          match s4 with
          | Sum.inl p => ok p
          | Sum.inr p => ok p
        | core.result.Result.Err _ => ok (r6, self11)
      | core.result.Result.Err _ => ok (r5, self10)) = ok (r, en')) :
    ByteArrayDataPost W G Δ en en' bs r := by
  unfold ByteArrayDataPost
  obtain ⟨⟨ty, self6⟩, hnm1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G6, cU8, hp6, hFitsU8, hTyR, hTyO⟩ :=
    Inv.of_named_empty hinv array_empty_to_slice_val hnm1
  obtain ⟨⟨nil1, self7⟩, hnm2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G7, cNi, hp7, hFitsNi, hNiR, hNiO⟩ :=
    Inv.of_named_one_zero hp6.inv array_one_zero_to_slice_val hnm2
  obtain ⟨⟨cons1, self8⟩, hnm3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G8, cCo, hp8, hFitsCo, hCoR, hCoO⟩ :=
    Inv.of_named_one_zero hp7.inv array_one_zero_to_slice_val hnm3
  obtain ⟨⟨of_nat1, self9⟩, hnm4, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G9, cCn, hp9, hFitsCn, hCnR, hCnO⟩ :=
    Inv.of_named_empty hp8.inv array_empty_to_slice_val hnm4
  have hp09 := hp6.trans (hp7.trans (hp8.trans hp9))
  have hNmU8 : W.Named u8 [] (.neutral (.const u8 [] cU8) []) := ⟨cU8, hFitsU8, rfl⟩
  have hNmNi : W.Named ni [Lvl.zero] (.neutral (.const ni [Lvl.zero] cNi) []) := ⟨cNi, hFitsNi, rfl⟩
  have hNmCo : W.Named co [Lvl.zero] (.neutral (.const co [Lvl.zero] cCo) []) := ⟨cCo, hFitsCo, rfl⟩
  have hNmCn : W.Named cn [] (.neutral (.const cn [] cCn) []) := ⟨cCn, hFitsCn, rfl⟩
  have hU8Cl : Closed (.neutral (.const u8 [] cU8) []) := closed_of_named hNmU8
  have hNiCl : Closed (.neutral (.const ni [Lvl.zero] cNi) []) := closed_of_named hNmNi
  have hCoCl : Closed (.neutral (.const co [Lvl.zero] cCo) []) := closed_of_named hNmCo
  have hTyR9 := hTyR.mono (hp7.trans (hp8.trans hp9)).ext
  have hTyO9 := ((hp7.trans (hp8.trans hp9)).ghost.valOrigin hTyR).trans hTyO
  have hNiR9 := hNiR.mono (hp8.trans hp9).ext
  have hNiO9 := ((hp8.trans hp9).ghost.valOrigin hNiR).trans hNiO
  obtain ⟨⟨r5, self10⟩, happ1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G10, hp10, happ1Post⟩ := hc.apply hp9.inv hNiR9 hTyR9 (hNiCl _) (hU8Cl _)
    (by rw [hNiO9]; trivial) (by rw [hTyO9]; trivial) happ1
  have hp010 := hp09.trans hp10
  cases r5 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G10, hp010, (by receipt)⟩
  | Ok val5 =>
    obtain ⟨l0, hl0R, hl0Sc, hl0U, hl0Ev⟩ := happ1Post
    rw [hNiO9, hTyO9, LocalOrigin.join_independent_left] at hl0U hl0Ev
    have hl0O : G10.handles.val val5 = .independent := usableBy_indep_eq hl0U
    have hl0Cl : Closed l0 := scopedBy_closed2 hNiCl hU8Cl hl0Sc
    have hByte0 : Evidence W G10.locals .independent (.byteList [] l0) := by
      intro Δ' hcur _
      exact .byteListNil hKnU8 hKnNi hNmU8 hNmNi (hl0Ev Δ' hcur trivial)
    have hp810 := hp9.trans hp10
    have hCoR10 := hCoR.mono hp810.ext
    have hCoO10 := (hp810.ghost.valOrigin hCoR).trans hCoO
    have hTyR10 := hTyR9.mono hp10.ext
    have hTyO10 := (hp10.ghost.valOrigin hTyR9).trans hTyO9
    obtain ⟨⟨r6, self11⟩, happ2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G11, hp11, happ2Post⟩ := hc.apply hp10.inv hCoR10 hTyR10 (hCoCl _) (hU8Cl _)
      (by rw [hCoO10]; trivial) (by rw [hTyO10]; trivial) happ2
    have hp011 := hp010.trans hp11
    cases r6 with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G11, hp011, (by receipt)⟩
    | Ok val6 =>
      obtain ⟨c1Val, hc1R, hc1Sc, hc1U, hc1Ev⟩ := happ2Post
      rw [hCoO10, hTyO10, LocalOrigin.join_independent_left] at hc1U hc1Ev
      have hc1O : G11.handles.val val6 = .independent := usableBy_indep_eq hc1U
      have hc1Cl : Closed c1Val := scopedBy_closed2 hCoCl hU8Cl hc1Sc
      obtain ⟨s4, hs4, hcall⟩ := bind_eq_ok hcall
      have hp911 := hp10.trans hp11
      have hByte011 := Evidence.mono_locals hp11.ghost.locals hByte0
      have hlen : (alloc.vec.Vec.len bytes).val = bytes.val.length := by
        simp [alloc.vec.Vec.len]
      have hloop := hc.byte_array_data_loop hp11.inv hSch (hlen ▸ Nat.le_refl _)
        (hTyR10.mono hp11.ext) hU8Cl ((hp11.ghost.valOrigin hTyR10).trans hTyO10)
        (hCnR.mono hp911.ext) (closed_of_named hNmCn) ((hp911.ghost.valOrigin hCnR).trans hCnO)
        (hl0R.mono hp11.ext) hl0Cl ((hp11.ghost.valOrigin hl0R).trans hl0O)
        hc1R hc1Cl hc1O
        hKnU8 hKnCo hKnCn hKnMk hNmU8 hNmCo hNmCn hc1Ev
        (by rw [hlen, List.drop_eq_nil_of_le (by simp)]; exact hByte011) hs4
      cases s4 with
      | inl p =>
        rcases p with ⟨rOut, eOut⟩
        obtain ⟨G12, hp12, hr12⟩ := hloop.1 rOut eOut rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        refine ⟨G12, hp011.trans hp12, ?_⟩
        cases rOut with
        | Err f => exact hr12
        | Ok vOut =>
          obtain ⟨a, h1, h2, h3, h4⟩ := hr12
          exact ⟨a, h1, h2, h3, hBytesEq ▸ h4⟩
      | inr p =>
        rcases p with ⟨rOut, eOut⟩
        obtain ⟨G12, hp12, hr12⟩ := hloop.2 rOut eOut rfl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        refine ⟨G12, hp011.trans hp12, ?_⟩
        cases rOut with
        | Err f => exact hr12
        | Ok vOut =>
          obtain ⟨a, h1, h2, h3, h4⟩ := hr12
          exact ⟨a, h1, h2, h3, hBytesEq ▸ h4⟩

private theorem prod_bind_eq_ok_sn {α β γ : Type} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do
      let (a, b) ← x
      f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  obtain ⟨⟨a, b⟩, hx, hf⟩ := bind_eq_ok h
  exact ⟨a, b, hx, hf⟩

theorem byte_array_data_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ByteArrayDataSpec W (Proof.Core.byte_array_data (Proof.Core.body fs)) := by
  rw [Proof.Core.byte_array_data.eq_body]
  intro G Δ en en' idx bs r hinv hSch hAt hcall
  core_opaque dsimp only [Proof.Core.byte_array_data.body] at hcall
  simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, bind_ok] at hcall
  obtain ⟨bytes, hbytes, hcall⟩ := bind_eq_ok hcall
  have hBytesEq : bytes.val.map (fun b => UInt8.ofNat b.val) = bs := by
    obtain ⟨b0, hb0, hbs0⟩ := hAt
    have hg := vec_index_usize_eq hbytes
    rw [cast_u32_usize_val, hb0] at hg
    cases Option.some.inj hg
    exact hbs0
  obtain ⟨r0, self1, hr0, hcall⟩ := prod_bind_eq_ok_sn hcall
  obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hp0, (by receipt)⟩
  | Ok u8 =>
    have := hok0 u8 rfl; subst self1
    obtain ⟨r1, self2, hr1, hcall⟩ := prod_bind_eq_ok_sn hcall
    obtain ⟨hp1, hok1⟩ := hinv.of_known hr1
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hp1, (by receipt)⟩
    | Ok cn =>
      have := hok1 cn rfl; subst self2
      obtain ⟨r2, self3, hr2, hcall⟩ := prod_bind_eq_ok_sn hcall
      obtain ⟨hp2, hok2⟩ := hinv.of_known hr2
      cases r2 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hp2, (by receipt)⟩
      | Ok ni =>
        have := hok2 ni rfl; subst self3
        obtain ⟨r3, self4, hr3, hcall⟩ := prod_bind_eq_ok_sn hcall
        obtain ⟨hp3, hok3⟩ := hinv.of_known hr3
        cases r3 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, hp3, (by receipt)⟩
        | Ok co =>
          have := hok3 co rfl; subst self4
          obtain ⟨r4, self5, hr4, hcall⟩ := prod_bind_eq_ok_sn hcall
          obtain ⟨hp4, hok4⟩ := hinv.of_known hr4
          cases r4 with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, hp4, (by receipt)⟩
          | Ok mk =>
            have := hok4 mk rfl; subst self5
            have hkn := hinv.world.known
            have hKnU8 : W.Known W.known.uint8 u8 :=
              hkn ▸ hinv.world.knownDecl en.known.uint8 _ u8 en (by simp) hr0
            have hKnCn : W.Known W.known.uint8_of_nat cn :=
              hkn ▸ hinv.world.knownDecl en.known.uint8_of_nat _ cn en (by simp) hr1
            have hKnNi : W.Known W.known.list_nil ni :=
              hkn ▸ hinv.world.knownDecl en.known.list_nil _ ni en (by simp) hr2
            have hKnCo : W.Known W.known.list_cons co :=
              hkn ▸ hinv.world.knownDecl en.known.list_cons _ co en (by simp) hr3
            have hKnMk : W.Known W.known.array_mk mk :=
              hkn ▸ hinv.world.knownDecl en.known.array_mk _ mk en (by simp) hr4
            exact byte_array_data_build hc hinv hSch hBytesEq hKnU8 hKnCn hKnNi hKnCo hKnMk hcall

/-! ### Twin replay of `byte_array_data_loop` and `byte_array_data` over the pure members -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev byteArrayDataLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data_loop.member

/-- `byte_array_data_loop_step` over the twin's pure member. -/
theorem byte_array_data_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hApplyMany : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ByteArrayDataLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8)))
    (hNamed : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {s : Slice U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.named en n s = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ByteArrayDataLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 =>
        atCursor (fun arg => (byteArrayDataLoopMember arg).evalWith cc (byteArrayDataLoopMember arg).entry)
          q (x1, x2, x3, x4, x5, x6, x7, x8)) := by
  intro q hleg G Δ en bytes mk ty of_nat list cons i u8C vOfNat vList vCons u8 co cn coC out
    hinv hSch hile hTyR hTyCl hTyO hOfR hOfCl hOfO hListR hListCl hListO hConsR hConsCl hConsO
    hKnU8 hKnCo hKnCn hKnMk hNmU8 hNmCo hNmCn hConsEv hListEv hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [byteArrayDataLoopMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data_loop.member.eq_body] at hcall
  by_cases hi : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hi] at hcall
    have hpos : 0 < i.val := hi
    obtain ⟨i1, hi1, hcall⟩ := bind_lift_ok hcall
    have hi1Val : i1.val = i.val - 1 := by
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
    obtain ⟨v0, hv0, hcall⟩ := bind_lift_ok hcall
    have hv0Eq : v0 = bytes := (Result.ok_injective hv0).symm
    subst v0
    obtain ⟨b8, hb8, hcall⟩ := bind_lift_ok hcall
    have hlt1 : i.val - 1 < bytes.val.length := by omega
    have hb8Eq : bytes.val[i.val - 1]'hlt1 = b8 := by
      have hg := vec_index_usize_eq hb8
      rw [hi1Val, List.getElem?_eq_getElem hlt1] at hg
      exact Option.some.inj hg
    have hdrop : (bytes.val.map fun b => UInt8.ofNat b.val).drop i1.val =
        UInt8.ofNat b8.val :: (bytes.val.map fun b => UInt8.ofNat b.val).drop i.val := by
      have hltM : i.val - 1 < (bytes.val.map fun b => UInt8.ofNat b.val).length := by simp; omega
      rw [hi1Val, List.drop_eq_getElem_cons hltM, List.getElem_map, hb8Eq, Nat.sub_add_cancel hpos]
    obtain ⟨i3, hi3, hcall⟩ := bind_lift_ok hcall
    obtain ⟨bu, hbu, hcall⟩ := bind_lift_ok hcall
    have hbuVal : bu.val = (UInt8.ofNat b8.val).toNat := by
      rw [← Result.ok_injective hi3] at hbu
      simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec, Result.ok.injEq] at hbu
      rw [← hbu, cast_u8_u32_toNat]
    obtain ⟨⟨code, self1⟩, hnat, hcall⟩ := bind_lift_ok hcall
    obtain ⟨G1, hp1, hCodeR, hCodeO⟩ := Inv.of_nat hinv hnat
    rw [hbuVal] at hCodeR
    have hOfR1 : ReadsVal (EngineRd self1) of_nat vOfNat := hOfR.mono hp1.ext
    have hOfO1 : G1.handles.val of_nat = .independent := (hp1.ghost.valOrigin hOfR).trans hOfO
    obtain ⟨⟨r1, self2⟩, q1, happ1, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ1; exact allReplies_suffix hleg
    obtain ⟨G2, hp2, happ1Post⟩ := hApply q hleg hp1.inv hOfR1 hCodeR (hOfCl _) .nat
      (by rw [hOfO1]; trivial) (by rw [hCodeO]; trivial) (atCursor_of happ1)
    have hp02 := hp1.trans hp2
    cases r1 with
    | Err err =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by
        cases heq; exact ⟨G2, hp02, (show FailureIn W G2 Δ self2 err by receipt)⟩,
        fun _ _ heq => nomatch heq⟩
    | Ok val =>
      obtain ⟨Bv, hBvR, hBvSc, hBvU, hBvEv⟩ := happ1Post
      rw [hOfO1, hCodeO, LocalOrigin.join_independent_left] at hBvU hBvEv
      have hBvO : G2.handles.val val = .independent := usableBy_indep_eq hBvU
      have hBvCl : Closed Bv := scopedBy_closed2 hOfCl (fun _ => .nat) hBvSc
      have hConsR2 : ReadsVal (EngineRd self2) cons vCons := hConsR.mono hp02.ext
      have hConsO2 : G2.handles.val cons = .independent := (hp02.ghost.valOrigin hConsR).trans hConsO
      have hListR2 : ReadsVal (EngineRd self2) list vList := hListR.mono hp02.ext
      have hListO2 : G2.handles.val list = .independent := (hp02.ghost.valOrigin hListR).trans hListO
      obtain ⟨sl, hsl, hcall⟩ := bind_lift_ok hcall
      obtain ⟨⟨r2, self3⟩, q2, happM, hcall⟩ := bind_call_ok hcall
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happM; exact allReplies_suffix hq1
      have hslVal : sl.val = [val, list] := by
        rw [← Result.ok_injective hsl]; exact array_two_to_slice_val val list
      have hFor2 : List.Forall₂ (ReadsVal (EngineRd self2)) sl.val [Bv, vList] := by
        rw [hslVal]; exact .cons hBvR (.cons hListR2 .nil)
      obtain ⟨G3, hp3, happMPost⟩ := hApplyMany q1 hq1 hp2.inv hConsR2 hFor2 (hConsCl _)
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hBvCl _
          · rw [List.mem_singleton] at ha; subst ha; exact hListCl _)
        (by rw [hConsO2]; trivial)
        (fun u hu => by
          rw [hslVal] at hu
          rcases List.mem_cons.mp hu with rfl | hu
          · rw [hBvO]; trivial
          · rw [List.mem_singleton] at hu; subst hu; rw [hListO2]; trivial) (atCursor_of happM)
      have hp03 := hp02.trans hp3
      cases r2 with
      | Err err =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by
          cases heq; exact ⟨G3, hp03, (show FailureIn W G3 Δ self3 err by receipt)⟩,
          fun _ _ heq => nomatch heq⟩
      | Ok val1 =>
        obtain ⟨rVal', hR'R, hR'Sc, hR'U, hR'Ev⟩ := happMPost
        have hOrig2 : (G2.handles.val cons).join
            (LocalOrigin.joinList (sl.val.map G2.handles.val)) = .independent := by
          rw [hslVal, List.map_cons, List.map_singleton, hConsO2, hBvO, hListO2]
          rfl
        rw [hOrig2] at hR'U hR'Ev
        have hR'O : G3.handles.val val1 = .independent := usableBy_indep_eq hR'U
        have hR'Cl : Closed rVal' := scopedBy_closed_args hConsCl
          (fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hBvCl
            · rw [List.mem_singleton] at ha; subst ha; exact hListCl)
          hR'Sc
        have hByteEv3 : Evidence W G3.locals .independent
            (.byteList ((bytes.val.map fun b => UInt8.ofNat b.val).drop i1.val) rVal') := by
          rw [hdrop]
          intro Δ' hcur _
          have hL3 := Evidence.mono_locals hp03.ghost.locals hListEv Δ' hcur trivial
          have hC3 := Evidence.mono_locals hp03.ghost.locals hConsEv Δ' hcur trivial
          have hB3 := Evidence.mono_locals hp3.ghost.locals hBvEv Δ' hcur trivial
          obtain ⟨P, hP1, hP2⟩ := derives_applySpine_two_inv (hR'Ev Δ' hcur trivial)
          exact .byteListCons hL3 hKnU8 hKnCo hKnCn hNmU8 hNmCo hNmCn hC3 hB3 hP1 hP2
        have hrec := hLoop q2 hq2 hp3.inv hSch (by omega)
          (hTyR.mono hp03.ext) hTyCl ((hp03.ghost.valOrigin hTyR).trans hTyO)
          (hOfR.mono hp03.ext) hOfCl ((hp03.ghost.valOrigin hOfR).trans hOfO)
          hR'R hR'Cl hR'O
          (hConsR.mono hp03.ext) hConsCl ((hp03.ghost.valOrigin hConsR).trans hConsO)
          hKnU8 hKnCo hKnCn hKnMk hNmU8 hNmCo hNmCn
          (Evidence.mono_locals hp03.ghost.locals hConsEv) hByteEv3 (atCursor_of (MBody.evalWith_call_ok hcall))
        refine ⟨fun r en' heq => ?_, fun r en' heq => ?_⟩
        · obtain ⟨G', hp', hr⟩ := hrec.1 r en' heq
          exact ⟨G', hp03.trans hp', hr⟩
        · obtain ⟨G', hp', hr⟩ := hrec.2 r en' heq
          exact ⟨G', hp03.trans hp', hr⟩
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hi] at hcall
    have hzero : i.val = 0 := by have : ¬ (0 < i.val) := hi; omega
    obtain ⟨s0, hs0, hcall⟩ := bind_lift_ok hcall
    obtain ⟨⟨mk1, self1⟩, q1, hnmT, hcall⟩ := bind_body_ok hcall
    have hnm := hNamed hinv hnmT hleg
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hnmT; exact allReplies_suffix hleg
    obtain ⟨G1, cMk, hp1, hFitsMk, hMkR, hMkO⟩ :=
      Inv.of_named_one_zero hinv (by rw [← Result.ok_injective hs0]; exact array_one_zero_to_slice_val) hnm
    have hNmMk : W.Named mk [Lvl.zero] (.neutral (.const mk [Lvl.zero] cMk) []) := ⟨cMk, hFitsMk, rfl⟩
    have hMkCl : Closed (.neutral (.const mk [Lvl.zero] cMk) []) := closed_of_named hNmMk
    have hTyR1 : ReadsVal (EngineRd self1) ty u8C := hTyR.mono hp1.ext
    have hTyO1 : G1.handles.val ty = .independent := (hp1.ghost.valOrigin hTyR).trans hTyO
    have hListR1 : ReadsVal (EngineRd self1) list vList := hListR.mono hp1.ext
    have hListO1 : G1.handles.val list = .independent := (hp1.ghost.valOrigin hListR).trans hListO
    obtain ⟨s1, hs1, hcall⟩ := bind_lift_ok hcall
    obtain ⟨⟨r1, self2⟩, q2, happM, hcall⟩ := bind_call_ok hcall
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall
    have hs1Val : s1.val = [ty, list] := by
      rw [← Result.ok_injective hs1]; exact array_two_to_slice_val ty list
    have hFor2 : List.Forall₂ (ReadsVal (EngineRd self1)) s1.val [u8C, vList] := by
      rw [hs1Val]; exact .cons hTyR1 (.cons hListR1 .nil)
    obtain ⟨G2, hp2, happMPost⟩ := hApplyMany q1 hq1 hp1.inv hMkR hFor2 (hMkCl _)
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hTyCl _
        · rw [List.mem_singleton] at ha; subst ha; exact hListCl _)
      (by rw [hMkO]; trivial)
      (fun u hu => by
        rw [hs1Val] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [hTyO1]; trivial
        · rw [List.mem_singleton] at hu; subst hu; rw [hListO1]; trivial) (atCursor_of happM)
    have hp02 := hp1.trans hp2
    refine ⟨fun _ _ heq => (nomatch heq), fun r' en' heq => ?_⟩
    cases heq
    refine ⟨G2, hp02, ?_⟩
    cases r1 with
    | Err f => exact happMPost
    | Ok vOut =>
      obtain ⟨a, haR, haSc, haU, haEv⟩ := happMPost
      have hOrig2 : (G1.handles.val mk1).join
          (LocalOrigin.joinList (s1.val.map G1.handles.val)) = .independent := by
        rw [hs1Val, List.map_cons, List.map_singleton, hMkO, hTyO1, hListO1]
        rfl
      rw [hOrig2] at haU haEv
      refine ⟨a, haR,
        scopedBy_closed_args hMkCl
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hTyCl
            · rw [List.mem_singleton] at hx; subst hx; exact hListCl)
          haSc,
        usableBy_indep_eq haU, ?_⟩
      intro Δ' hcur _
      have hL2 := Evidence.mono_locals hp02.ghost.locals hListEv Δ' hcur trivial
      rw [hzero, List.drop_zero] at hL2
      exact .byteArrayData hSch hKnU8 hKnMk hNmU8 hNmMk hL2 (haEv Δ' hcur trivial)

/-- The twin's pure member of `nbe.Engine.byte_array_data`. -/
noncomputable abbrev byteArrayDataMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data.member

/-- `byte_array_data_step` over the twin's pure member. -/
theorem byte_array_data_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply c own) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      ByteArrayDataLoopSpec W (fun x1 x2 x3 x4 x5 x6 x7 x8 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data_loop.index) q
          (x1, x2, x3, x4, x5, x6, x7, x8)))
    (hKnown : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {k : Option U32} {what : Str} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known en k what).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.impl.known en k what = ok out)
    (hNamed : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {s : Slice U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.named en n s = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      ByteArrayDataSpec W (fun en idx =>
        atCursor (fun x => (byteArrayDataMember x).evalWith cc (byteArrayDataMember x).entry) q (en, idx)) := by
  intro q hleg G Δ en en' idx bs r hinv hSch hAt h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [byteArrayDataMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.byte_array_data.member.eq_body] at h
  obtain ⟨i0, hi0, h⟩ := bind_lift_ok h
  obtain ⟨a0, ha0, h⟩ := bind_lift_ok h
  obtain ⟨bytes, hbytes, h⟩ := bind_lift_ok h
  have hBytesEq : bytes.val.map (fun b => UInt8.ofNat b.val) = bs := by
    obtain ⟨b0, hb0, hbs0⟩ := hAt
    rw [← Result.ok_injective hi0] at ha0
    have hg := vec_index_usize_eq ha0
    rw [cast_u32_usize_val, hb0] at hg
    have haEq : a0 = b0 := (Option.some.inj hg).symm
    have hbEq : bytes = a0 := (Result.ok_injective hbytes).symm
    rw [hbEq, haEq]; exact hbs0
  obtain ⟨⟨r0, self1⟩, q1, hr0T, h⟩ := bind_body_ok h
  have hr0 := hKnown hinv hr0T hleg
  have hleg1 : AllReplies (LegalReply c own) q1 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hr0T; exact allReplies_suffix hleg
  obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
  dsimp only at h
  cases r0 with
  | Err e =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, hp0, (by receipt)⟩
  | Ok u8 =>
    have := hok0 u8 rfl; subst self1
    obtain ⟨⟨r1, self2⟩, q2, hr1T, h⟩ := bind_body_ok h
    have hr1 := hKnown hinv hr1T hleg1
    have hleg2 : AllReplies (LegalReply c own) q2 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hr1T; exact allReplies_suffix hleg1
    obtain ⟨hp1, hok1⟩ := hinv.of_known hr1
    dsimp only at h
    cases r1 with
    | Err e =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hp1, (by receipt)⟩
    | Ok cn =>
      have := hok1 cn rfl; subst self2
      obtain ⟨⟨r2, self3⟩, q3, hr2T, h⟩ := bind_body_ok h
      have hr2 := hKnown hinv hr2T hleg2
      have hleg3 : AllReplies (LegalReply c own) q3 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hr2T; exact allReplies_suffix hleg2
      obtain ⟨hp2, hok2⟩ := hinv.of_known hr2
      dsimp only at h
      cases r2 with
      | Err e =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, hp2, (by receipt)⟩
      | Ok ni =>
        have := hok2 ni rfl; subst self3
        obtain ⟨⟨r3, self4⟩, q4, hr3T, h⟩ := bind_body_ok h
        have hr3 := hKnown hinv hr3T hleg3
        have hleg4 : AllReplies (LegalReply c own) q4 := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hr3T; exact allReplies_suffix hleg3
        obtain ⟨hp3, hok3⟩ := hinv.of_known hr3
        dsimp only at h
        cases r3 with
        | Err e =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, hp3, (by receipt)⟩
        | Ok co =>
          have := hok3 co rfl; subst self4
          obtain ⟨⟨r4, self5⟩, q5, hr4T, h⟩ := bind_body_ok h
          have hr4 := hKnown hinv hr4T hleg4
          have hleg5 : AllReplies (LegalReply c own) q5 := by
            obtain ⟨u, rfl⟩ := body_prefix _ _ hr4T; exact allReplies_suffix hleg4
          obtain ⟨hp4, hok4⟩ := hinv.of_known hr4
          dsimp only at h
          cases r4 with
          | Err e =>
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hp4, (by receipt)⟩
          | Ok mk =>
            have := hok4 mk rfl; subst self5
            have hkn := hinv.world.known
            have hKnU8 : W.Known W.known.uint8 u8 :=
              hkn ▸ hinv.world.knownDecl en.known.uint8 _ u8 en (by simp) hr0
            have hKnCn : W.Known W.known.uint8_of_nat cn :=
              hkn ▸ hinv.world.knownDecl en.known.uint8_of_nat _ cn en (by simp) hr1
            have hKnNi : W.Known W.known.list_nil ni :=
              hkn ▸ hinv.world.knownDecl en.known.list_nil _ ni en (by simp) hr2
            have hKnCo : W.Known W.known.list_cons co :=
              hkn ▸ hinv.world.knownDecl en.known.list_cons _ co en (by simp) hr3
            have hKnMk : W.Known W.known.array_mk mk :=
              hkn ▸ hinv.world.knownDecl en.known.array_mk _ mk en (by simp) hr4
            obtain ⟨sl1, hsl1, h⟩ := bind_lift_ok h
            obtain ⟨⟨ty, self6⟩, q6, hnm1T, h⟩ := bind_body_ok h
            have hnm1 := hNamed hinv hnm1T hleg5
            have hleg6 : AllReplies (LegalReply c own) q6 := by
              obtain ⟨u, rfl⟩ := body_prefix _ _ hnm1T; exact allReplies_suffix hleg5
            obtain ⟨G6, cU8, hp6, hFitsU8, hTyR, hTyO⟩ :=
              Inv.of_named_empty hinv (by rw [← Result.ok_injective hsl1]; exact array_empty_to_slice_val) hnm1
            obtain ⟨sl2, hsl2, h⟩ := bind_lift_ok h
            obtain ⟨⟨nil1, self7⟩, q7, hnm2T, h⟩ := bind_body_ok h
            have hnm2 := hNamed hp6.inv hnm2T hleg6
            have hleg7 : AllReplies (LegalReply c own) q7 := by
              obtain ⟨u, rfl⟩ := body_prefix _ _ hnm2T; exact allReplies_suffix hleg6
            obtain ⟨G7, cNi, hp7, hFitsNi, hNiR, hNiO⟩ :=
              Inv.of_named_one_zero hp6.inv (by rw [← Result.ok_injective hsl2]; exact array_one_zero_to_slice_val) hnm2
            obtain ⟨sl3, hsl3, h⟩ := bind_lift_ok h
            obtain ⟨⟨cons1, self8⟩, q8, hnm3T, h⟩ := bind_body_ok h
            have hnm3 := hNamed hp7.inv hnm3T hleg7
            have hleg8 : AllReplies (LegalReply c own) q8 := by
              obtain ⟨u, rfl⟩ := body_prefix _ _ hnm3T; exact allReplies_suffix hleg7
            obtain ⟨G8, cCo, hp8, hFitsCo, hCoR, hCoO⟩ :=
              Inv.of_named_one_zero hp7.inv (by rw [← Result.ok_injective hsl3]; exact array_one_zero_to_slice_val) hnm3
            obtain ⟨sl4, hsl4, h⟩ := bind_lift_ok h
            obtain ⟨⟨of_nat1, self9⟩, q9, hnm4T, h⟩ := bind_body_ok h
            have hnm4 := hNamed hp8.inv hnm4T hleg8
            have hleg9 : AllReplies (LegalReply c own) q9 := by
              obtain ⟨u, rfl⟩ := body_prefix _ _ hnm4T; exact allReplies_suffix hleg8
            obtain ⟨G9, cCn, hp9, hFitsCn, hCnR, hCnO⟩ :=
              Inv.of_named_empty hp8.inv (by rw [← Result.ok_injective hsl4]; exact array_empty_to_slice_val) hnm4
            have hp09 := hp6.trans (hp7.trans (hp8.trans hp9))
            have hNmU8 : W.Named u8 [] (.neutral (.const u8 [] cU8) []) := ⟨cU8, hFitsU8, rfl⟩
            have hNmNi : W.Named ni [Lvl.zero] (.neutral (.const ni [Lvl.zero] cNi) []) := ⟨cNi, hFitsNi, rfl⟩
            have hNmCo : W.Named co [Lvl.zero] (.neutral (.const co [Lvl.zero] cCo) []) := ⟨cCo, hFitsCo, rfl⟩
            have hNmCn : W.Named cn [] (.neutral (.const cn [] cCn) []) := ⟨cCn, hFitsCn, rfl⟩
            have hU8Cl : Closed (.neutral (.const u8 [] cU8) []) := closed_of_named hNmU8
            have hNiCl : Closed (.neutral (.const ni [Lvl.zero] cNi) []) := closed_of_named hNmNi
            have hCoCl : Closed (.neutral (.const co [Lvl.zero] cCo) []) := closed_of_named hNmCo
            have hTyR9 := hTyR.mono (hp7.trans (hp8.trans hp9)).ext
            have hTyO9 := ((hp7.trans (hp8.trans hp9)).ghost.valOrigin hTyR).trans hTyO
            have hNiR9 := hNiR.mono (hp8.trans hp9).ext
            have hNiO9 := ((hp8.trans hp9).ghost.valOrigin hNiR).trans hNiO
            obtain ⟨⟨r5, self10⟩, q10, happ1T, h⟩ := bind_call_ok h
            have hleg10 : AllReplies (LegalReply c own) q10 := by
              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ1T; exact allReplies_suffix hleg9
            obtain ⟨G10, hp10, happ1Post⟩ := (hApply q9 hleg9) hp9.inv hNiR9 hTyR9 (hNiCl _) (hU8Cl _)
              (by rw [hNiO9]; trivial) (by rw [hTyO9]; trivial) (atCursor_of happ1T)
            have hp010 := hp09.trans hp10
            dsimp only at h
            cases r5 with
            | Err err =>
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G10, hp010, happ1Post⟩
            | Ok val5 =>
              obtain ⟨l0, hl0R, hl0Sc, hl0U, hl0Ev⟩ := happ1Post
              rw [hNiO9, hTyO9, LocalOrigin.join_independent_left] at hl0U hl0Ev
              have hl0O : G10.handles.val val5 = .independent := usableBy_indep_eq hl0U
              have hl0Cl : Closed l0 := scopedBy_closed2 hNiCl hU8Cl hl0Sc
              have hByte0 : Evidence W G10.locals .independent (.byteList [] l0) := by
                intro Δ' hcur _
                exact .byteListNil hKnU8 hKnNi hNmU8 hNmNi (hl0Ev Δ' hcur trivial)
              have hp810 := hp9.trans hp10
              have hCoR10 := hCoR.mono hp810.ext
              have hCoO10 := (hp810.ghost.valOrigin hCoR).trans hCoO
              have hTyR10 := hTyR9.mono hp10.ext
              have hTyO10 := (hp10.ghost.valOrigin hTyR9).trans hTyO9
              obtain ⟨⟨r6, self11⟩, q11, happ2T, h⟩ := bind_call_ok h
              have hleg11 : AllReplies (LegalReply c own) q11 := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ2T; exact allReplies_suffix hleg10
              obtain ⟨G11, hp11, happ2Post⟩ := (hApply q10 hleg10) hp10.inv hCoR10 hTyR10 (hCoCl _) (hU8Cl _)
                (by rw [hCoO10]; trivial) (by rw [hTyO10]; trivial) (atCursor_of happ2T)
              have hp011 := hp010.trans hp11
              dsimp only at h
              cases r6 with
              | Err err =>
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G11, hp011, happ2Post⟩
              | Ok val6 =>
                obtain ⟨c1Val, hc1R, hc1Sc, hc1U, hc1Ev⟩ := happ2Post
                rw [hCoO10, hTyO10, LocalOrigin.join_independent_left] at hc1U hc1Ev
                have hc1O : G11.handles.val val6 = .independent := usableBy_indep_eq hc1U
                have hc1Cl : Closed c1Val := scopedBy_closed2 hCoCl hU8Cl hc1Sc
                obtain ⟨vDeref, hvDeref, h⟩ := bind_lift_ok h
                have hvEq : vDeref = bytes := (Result.ok_injective hvDeref).symm
                subst vDeref
                obtain ⟨s4, q12, hloopT, h⟩ := bind_call_ok h
                have hp911 := hp10.trans hp11
                have hByte011 := Evidence.mono_locals hp11.ghost.locals hByte0
                have hlen : (alloc.vec.Vec.len bytes).val = bytes.val.length := by
                  simp [alloc.vec.Vec.len]
                have hloop := (hLoop q11 hleg11) hp11.inv hSch (hlen ▸ Nat.le_refl _)
                  (hTyR10.mono hp11.ext) hU8Cl ((hp11.ghost.valOrigin hTyR10).trans hTyO10)
                  (hCnR.mono hp911.ext) (closed_of_named hNmCn) ((hp911.ghost.valOrigin hCnR).trans hCnO)
                  (hl0R.mono hp11.ext) hl0Cl ((hp11.ghost.valOrigin hl0R).trans hl0O)
                  hc1R hc1Cl hc1O
                  hKnU8 hKnCo hKnCn hKnMk hNmU8 hNmCo hNmCn hc1Ev
                  (by rw [hlen, List.drop_eq_nil_of_le (by simp)]; exact hByte011) (atCursor_of hloopT)
                cases s4 with
                | inl p =>
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  rcases p with ⟨rOut, eOut⟩
                  obtain ⟨G12, hp12, hr12⟩ := hloop.1 rOut eOut rfl
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  refine ⟨G12, hp011.trans hp12, ?_⟩
                  cases rOut with
                  | Err f => exact hr12
                  | Ok vOut =>
                    obtain ⟨a, h1, h2, h3, h4⟩ := hr12
                    exact ⟨a, h1, h2, h3, hBytesEq ▸ h4⟩
                | inr p =>
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  rcases p with ⟨rOut, eOut⟩
                  obtain ⟨G12, hp12, hr12⟩ := hloop.2 rOut eOut rfl
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  refine ⟨G12, hp011.trans hp12, ?_⟩
                  cases rOut with
                  | Err f => exact hr12
                  | Ok vOut =>
                    obtain ⟨a, h1, h2, h3, h4⟩ := hr12
                    exact ⟨a, h1, h2, h3, hBytesEq ▸ h4⟩

/-! ### 3. `as_nat`, `nat_from_whnf_loop0`, `nat_from_whnf` -/

theorem as_nat_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    AsNatSpec W (Proof.Core.as_nat (Proof.Core.body fs)) := by
  rw [Proof.Core.as_nat.eq_body]
  intro G Δ en en' v a r hinv hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.as_nat.body] at hcall
  obtain ⟨⟨r1, self1⟩, hwhnf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hwhnfPost⟩ := hc.whnf hinv hRead hBel hAllow hwhnf
  cases r1 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hBel)
    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hAllow
    obtain ⟨G2, hp2, hnatPost⟩ := hc.nat_from_whnf hp1.inv hbR hbBel hbAllow hcall
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu =>
        have hEv1 : Evidence W G2.locals (G.handles.val v) (.whnf a b) :=
          Evidence.mono_locals hp2.ghost.locals hbEv
        have hEv2 : Evidence W G2.locals (G.handles.val v) (.asNat b bu.val) :=
          evidence_of_usable hbU hnatPost.1
        exact Evidence.asNat_of_whnf hEv1 hEv2

/-- Publishing the scanned successors as stuck needs no evidence. -/
theorem nat_from_whnf_loop1_spec {W G Δ} :
    ∀ {pending : alloc.vec.Vec nbe.V} {en en' : nbe.Engine},
      Inv W G Δ en → nbe.Engine.nat_from_whnf_loop1 pending en = ok en' →
      EnginePost W G Δ en en' G := by
  partial_induct nbe.Engine.nat_from_whnf_loop1
  intro loop ih pending en en' hinv h
  dsimp only at h
  obtain ⟨⟨o, pending1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact EnginePost.refl hinv
  | some node =>
    simp only [lift, bind_ok] at h
    obtain ⟨s, -, h⟩ := bind_eq_ok h
    split at h
    · simp only [nbe_stuck_eq, bind_ok] at h
      obtain ⟨_, write, h⟩ := bind_eq_ok h
      have hp := hinv.recordStep write (fun _ hneSt => absurd rfl hneSt)
      exact hp.trans (ih hp.inv h)
    · exact ih hinv h

/-- A successful comparison of a known name slot against `some c` reads the slot as `c`. -/
private theorem known_slot_of_eq {k : Option U32} {c : U32}
    (hb : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 (some c) k = ok true) :
    k = some c := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
  cases k with
  | none => simp at hb
  | some z =>
    simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb
    rw [of_decide_eq_true hb]

/-- A nullary constructor value reads as the constructor with an empty spine. -/
private theorem nat_zero_shape {W G Δ} {en : nbe.Engine} {v : nbe.V} {a : CVal} {c : U32}
    {lvls : nbe.List} {sp : U32}
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) v a)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Const c lvls .Constructor) sp)) (hsp0 : sp = 0#u32) :
    ∃ us, a = .neutral (.const c us .Constructor) [] := by
  cases hRead with
  | neutral hsv0 hhd0 hspR =>
    rw [hsv] at hsv0; cases hsv0
    cases hhd0 with
    | const hlv =>
      rw [hsp0] at hspR
      have hnil : _ = [] := Reads.functional hspR (Reads.spine_zero hinv.cache.spines0)
      exact ⟨_, by rw [hnil]⟩
  | sort hsv0 | nat hsv0 | str hsv0 | byteArray hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
    rw [hsv] at hsv0; cases hsv0

/-- A one-argument constructor value reads as the constructor applied to its argument `pred`. -/
private theorem nat_succ_shape {W G Δ} {en : nbe.Engine} {v pred : nbe.V} {a : CVal} {c : U32}
    {lvls : nbe.List} {sp len1 : U32} {vw vw' : nbe.View} {slArgs : Slice nbe.V}
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) v a)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Const c lvls .Constructor) sp))
    (hvw : nbe.Engine.view en = ok vw) (hlen1 : nbe.View.spine_len vw sp = ok len1) (hlenEq1 : len1 = 1#u32)
    (hvw' : nbe.Engine.view en = ok vw') (hslArgs : nbe.View.args vw' sp = ok slArgs)
    (hpred : Slice.index_usize slArgs 0#usize = ok pred) :
    ∃ us aPred, a = .neutral (.const c us .Constructor) [aPred] ∧
      ReadsVal (EngineRd en) pred aPred ∧ UsableBy (G.handles.val v) (G.handles.val pred) := by
  cases hRead with
  | neutral hsv0 hhd0 hspR =>
    rw [hsv] at hsv0; cases hsv0
    cases hhd0 with
    | const hlv =>
      obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
      have hvsLen : vs.length = 1 := by
        have := view_spine_len_spec hvw hspH hlen1
        rw [hlenEq1] at this
        exact this.symm
      have hslVal : slArgs.val = vs := view_args_spec hvw' hspH hslArgs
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
              (hinv.neuOrigin v _ sp [pred] hsv hspH).2.1 pred (by simp)
            exact ⟨_, _, rfl, hpR, hUs⟩
  | sort hsv0 | nat hsv0 | str hsv0 | byteArray hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
    rw [hsv] at hsv0; cases hsv0

/-- A constructor neutral whose name sits in `known.nat_zero` or `known.nat_succ` is reserved-safe. -/
private theorem reservedSafe_of_ctor_known {W : World} {G Δ} {en : nbe.Engine}
    {v : nbe.V} {c : U32} {lvls : nbe.List} {sp : U32} {k : Option U32}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Const c lvls .Constructor) sp))
    (hkind : k = en.known.nat_zero ∨ k = en.known.nat_succ)
    (hk : k = some c) :
    W.ReservedSafe k c := by
  have hfit : W.ClassFits c .Constructor := hinv.valsClass v _ sp c lvls .Constructor hsv rfl
  have hcls : W.cls c = .Constructor := by
    rcases hfit with h | h
    · exact h.symm
    · cases h
  cases hd : W.decl c with
  | none => simp [World.cls, classOf, hd] at hcls
  | some d => exact hinv.world.reservedPresentSafe k c d hkind hk hd

/-- The conclusion of `NatFromWhnfLoopSpec` for one call. -/
private abbrev NatLoopOut (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (v : nbe.V) (succs : U64)
    (a : CVal)
    (out : _root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
      ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)) : Prop :=
  (∀ res en', out = .inr (res, en') →
    ∃ G' err, res = .Err err ∧ EnginePost W G Δ en en' G' ∧ FailureIn W G' Δ en' err) ∧
  (∀ en' v' succs' pending' number, out = .inl (en', v', succs', pending', number) →
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ bu, number = some bu →
        ∃ k, bu.val = k + succs.val ∧ Evidence W G'.locals (G.handles.val v) (.asNat a k) ∧
          (∀ s us aPred, a = .neutral (.const s us .Constructor) [aPred] →
            W.known.nat_succ = some s →
            ∃ kPred, k = kPred + 1 ∧
              Evidence W G'.locals (G.handles.val v) (.asNat aPred kPred)))

/-- A successor scan step that continues at `v1`, the predecessor of the successor `a`. -/
private theorem nat_from_whnf_loop_rec {W : World}
    {fn : nbe.Engine → nbe.V → U64 → alloc.vec.Vec nbe.V → env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
        ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine))}
    (hspec : NatFromWhnfLoopSpec W fn) {G G1 Δ} {en en1 : nbe.Engine} {v v1 : nbe.V} {succs succs1 : U64}
    {pending1 : alloc.vec.Vec nbe.V} {e' : env.Environment} {c' : synthetic.Context}
    {a a1 aPred : CVal} {c : U32} {us : List Lvl}
    {out : _root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
      ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)}
    (hp1 : EnginePost W G Δ en en1 G1) (hR1 : ReadsVal (EngineRd en1) v1 a1)
    (hB1 : a1.Below en1.d.val) (hA1 : (G1.handles.val v1).Allows Δ)
    (hU : UsableBy (G.handles.val v) (G1.handles.val v1))
    (hwh : Evidence W G1.locals (G.handles.val v) (.whnf aPred a1))
    (ha : a = .neutral (.const c us .Constructor) [aPred]) (hcS : W.ReservedSafe W.known.nat_succ c)
    (hsv : succs1.val = succs.val + 1)
    (hcall : fn en1 v1 succs1 pending1 e' c' = ok out) :
    NatLoopOut W G Δ en v succs a out := by
  obtain ⟨hrecErr, hrecOk⟩ := hspec hp1.inv hR1 hB1 hA1 hcall
  refine ⟨fun res en' h => ?_, fun en' v' s' p' num h => ?_⟩
  · obtain ⟨G2, err, rfl, hp2, hf⟩ := hrecErr res en' h
    exact ⟨G2, err, rfl, hp1.trans hp2, hf⟩
  · obtain ⟨G2, hp2, hnum⟩ := hrecOk en' v' s' p' num h
    refine ⟨G2, hp1.trans hp2, fun bu hbu => ?_⟩
    obtain ⟨k, hk, hkEv, _⟩ := hnum bu hbu
    have hEvWhnf : Evidence W G2.locals (G.handles.val v) (.whnf aPred a1) :=
      Evidence.mono_locals hp2.ghost.locals hwh
    have hEvAs : Evidence W G2.locals (G.handles.val v) (.asNat a1 k) := evidence_of_usable hU hkEv
    have hEvPred := Evidence.asNat_of_whnf hEvWhnf hEvAs
    subst ha
    refine ⟨k + 1, by omega, ?_, fun s us' aPred' heq _ => ?_⟩
    · intro Δ' hcur hAl
      exact .asNatSucc .whnfRefl hcS (hEvPred Δ' hcur hAl)
    · cases heq
      exact ⟨k, rfl, hEvPred⟩

/-- The literal-zero arm of `nat_from_whnf`: it stops at the folded count or refuses an oversized one. -/
private theorem nat_zero_arm {en : nbe.Engine} {v : nbe.V} {succs : U64} {pending : alloc.vec.Vec nbe.V}
    {b : Bool} {sp : U32}
    {t : _root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
      ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)}
    (h : (if b then
        if sp = 0#u32 then do
          let s3 : _root_.Sum limits.Config ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) ×
              nbe.Engine) ←
            if succs != 0#u64 then
              if en.config.nat_max_size < 8#u64 then do
                let (f, self1) ← nbe.Engine.oversized_nat en
                Result.ok (Sum.inr (core.result.Result.Err f, self1))
              else Result.ok (Sum.inl en.config)
            else Result.ok (Sum.inl en.config)
          match s3 with
          | Sum.inl c3 => do
            let bu ← num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from succs
            Result.ok (Sum.inr (Sum.inl ({ en with config := c3 }, v, succs, pending, some bu)))
          | Sum.inr p => Result.ok (Sum.inr (Sum.inr p))
        else Result.ok (Sum.inl ())
      else Result.ok (Sum.inl ())) = Result.ok (Sum.inr t)) :
    b = true ∧ sp = 0#u32 ∧
      ((∃ f self1, en.oversized_nat = Result.ok (f, self1) ∧ t = .inr (.Err f, self1)) ∨
        t = .inl (en, v, succs, pending, some ⟨succs.val⟩)) := by
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · rename_i hsp0
      refine ⟨rfl, hsp0, ?_⟩
      obtain ⟨gate, hgate, h⟩ := bind_eq_ok h
      split at hgate
      · split at hgate
        · obtain ⟨⟨f, self1⟩, hov, hgate⟩ := bind_eq_ok hgate
          cases Result.ok_injective hgate
          cases Result.ok_injective h
          exact .inl ⟨f, self1, hov, rfl⟩
        · cases Result.ok_injective hgate
          obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
          simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, Result.ok.injEq] at hbu
          subst hbu
          cases Result.ok_injective h
          exact .inr rfl
      · cases Result.ok_injective hgate
        obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
        simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, Result.ok.injEq] at hbu
        subst hbu
        cases Result.ok_injective h
        exact .inr rfl
    · simp at h

theorem nat_from_whnf_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf_loop0.eq_body]
  intro G Δ en v succs pending e1 c1 a out hinv hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf_loop0.body] at hcall
  change NatLoopOut W G Δ en v succs a out
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some n =>
    have haEq : a = .nat n.val := view_nat_value_spec hvw hRead ho
    subst haEq
    obtain ⟨res, hres, hs⟩ := bind_eq_ok hs
    simp only [Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec, Result.ok.injEq] at hres
    subst hres
    have hbreak : s = .inl (en, v, succs, pending, some ⟨n.val + succs.val⟩) →
        NatLoopOut W G Δ en v succs (.nat n.val) out := fun hsEq => by
      subst hsEq
      cases Result.ok_injective hcall
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
      cases h
      exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
        cases hbu
        exact ⟨n.val, rfl, (fun _ _ _ => .asNatLit .whnfRefl), fun _ _ _ heq _ => by cases heq⟩⟩
    split at hs
    · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      split at hs
      · obtain ⟨⟨f, self1⟩, hov, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        cases Result.ok_injective hcall
        obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
        exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
      · exact hbreak (Result.ok_injective hs).symm
    · exact hbreak (Result.ok_injective hs).symm
  | none =>
    have hstop : ∀ {en' : nbe.Engine} {v' : nbe.V} {succs' : U64} {pending' : alloc.vec.Vec nbe.V} {G'},
        EnginePost W G Δ en en' G' → out = .inl (en', v', succs', pending', none) →
        NatLoopOut W G Δ en v succs a out := by
      intro en' v' succs' pending' G' hp hout
      subst hout
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
      cases h
      exact ⟨G', hp, fun _ hbu => by cases hbu⟩
    obtain ⟨_, hview, hs⟩ := bind_eq_ok hs
    obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hview hv2
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hstop1 : s1 = .inl () → NatLoopOut W G Δ en v succs a out := fun h1 => by
      subst h1
      cases Result.ok_injective hs
      exact hstop (EnginePost.refl hinv) (Result.ok_injective hcall).symm
    cases v2 with
    | Neutral hd sp =>
      cases hd with
      | Const c lvls cls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inr t =>
            obtain ⟨rfl, hsp0, hcase⟩ := nat_zero_arm hs2
            have hcZero : W.known.nat_zero = some c := hinv.world.known ▸ known_slot_of_eq hb
            rcases hcase with ⟨f, self1, hov, rfl⟩ | rfl
            · obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              cases Result.ok_injective hcall
              exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
            · cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              cases Result.ok_injective hcall
              have hResZero : W.ReservedSafe W.known.nat_zero c :=
                reservedSafe_of_ctor_known hinv hsv (.inl (by rw [hinv.world.known])) hcZero
              obtain ⟨us, rfl⟩ := nat_zero_shape hinv hRead hsv hsp0
              refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
              cases h
              exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
                cases hbu
                exact ⟨0, by simp, (fun _ _ _ => .asNatZero .whnfRefl hResZero),
                  fun _ _ _ heq _ => by cases heq⟩⟩
          | inl u =>
            obtain ⟨b1, hb1, hs3⟩ := bind_eq_ok hs3
            obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
            have hstop4 : s4 = .inl () → NatLoopOut W G Δ en v succs a out := fun h4 => by
              subst h4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              exact hstop (EnginePost.refl hinv) (Result.ok_injective hcall).symm
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs4
              exact hstop4 (Result.ok_injective hs4).symm
            | true =>
              simp only [↓reduceIte] at hs4
              have hcSucc : W.known.nat_succ = some c :=
                hinv.world.known ▸ known_slot_of_eq hb1
              have hResSucc : W.ReservedSafe W.known.nat_succ c :=
                reservedSafe_of_ctor_known hinv hsv (.inr (by rw [hinv.world.known])) hcSucc
              obtain ⟨vw3, hvw3, hs4⟩ := bind_eq_ok hs4
              obtain ⟨len1, hlen1, hs4⟩ := bind_eq_ok hs4
              split at hs4
              · rename_i hlenEq1
                simp only [lift, bind_ok] at hs4
                obtain ⟨succs1, hsuccs1, hs4⟩ := bind_eq_ok hs4
                have hsuccs1Val : succs1.val = succs.val + 1 :=
                  Leap.Refinement.Models.uscalar_checked_add_expect_val hsuccs1
                obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
                obtain ⟨pending1, -, hs4⟩ := bind_eq_ok hs4
                simp only [hvw3, bind_ok] at hs4
                obtain ⟨slArgs, hslArgs, hs4⟩ := bind_eq_ok hs4
                obtain ⟨pred, hpred, hs4⟩ := bind_eq_ok hs4
                have haShape := nat_succ_shape hinv hRead hsv hvw3 hlen1 hlenEq1 hvw3 hslArgs hpred
                obtain ⟨us, aPred, haEq, hPredR, hPredUs⟩ := haShape
                have hPredBel : aPred.Below en.d.val := by
                  subst haEq
                  cases hBel with
                  | neutral _ hargs => exact hargs aPred (by simp)
                have hPredAllow : (G.handles.val pred).Allows Δ := hPredUs Δ hAllow
                obtain ⟨⟨bc, selfc⟩, hcl, hs4⟩ := bind_eq_ok hs4
                obtain ⟨hpc, -, -⟩ := Inv.of_closed hinv hcl
                have hPredBelc : aPred.Below selfc.d.val := hpc.sameD ▸ hPredBel
                have hPredRc : ReadsVal (EngineRd selfc) pred aPred := hPredR.mono hpc.ext
                cases bc with
                | false =>
                  cases Result.ok_injective hs4
                  cases Result.ok_injective hs3
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs
                  exact hstop hpc (Result.ok_injective hcall).symm
                | true =>
                  obtain ⟨vw6, hvw6, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨v7, hv7, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨slP, hgetP, hslP, _⟩ := view_val_spec hvw6 hv7
                  obtain ⟨b3, hb3, hs4⟩ := bind_eq_ok hs4
                  cases v7 with
                  | Neutral hdP spP =>
                    cases Result.ok_injective hb3
                    simp only [↓reduceIte] at hs4
                    obtain ⟨⟨r1, self2⟩, hwalk, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨G1, hp1, hwalkPost⟩ :=
                      hc.whnf_walk hpc.inv hgetP hslP hPredRc hPredBelc hPredAllow hwalk
                    cases r1 with
                    | Err err =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs3
                      cases Result.ok_injective hs1
                      cases Result.ok_injective hs
                      cases Result.ok_injective hcall
                      exact ⟨fun _ _ h => (by cases h; exact ⟨G1, err, rfl, hpc.trans hp1, hwalkPost⟩),
                        fun _ _ _ _ _ h => (by cases h)⟩
                    | Ok val =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs3
                      cases Result.ok_injective hs1
                      cases Result.ok_injective hs
                      obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwalkPost
                      dsimp only at hcall
                      exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                        hc.nat_from_whnf_loop (hpc.trans hp1) hbR (hbSc _ (hp1.sameD ▸ hPredBelc))
                        (hbU Δ hPredAllow) (LocalOrigin.Refines.trans hbU hPredUs)
                        (evidence_of_usable hPredUs hbEv) haEq hResSucc hsuccs1Val hcall
                  | «Sort» _ | Nat _ | Str _ | ByteArray _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
                    cases Result.ok_injective hb3
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs4
                    cases Result.ok_injective hs4
                    cases Result.ok_injective hs3
                    cases Result.ok_injective hs1
                    cases Result.ok_injective hs
                    dsimp only at hcall
                    exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                      hc.nat_from_whnf_loop hpc hPredRc hPredBelc hPredAllow hPredUs
                      (fun _ _ _ => .whnfRefl) haEq hResSucc hsuccs1Val hcall
              · exact hstop4 (Result.ok_injective hs4).symm
        | _ => exact hstop1 (Result.ok_injective hs1).symm
      | _ => exact hstop1 (Result.ok_injective hs1).symm
    | _ => exact hstop1 (Result.ok_injective hs1).symm

theorem nat_from_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NatFromWhnfSpec W (Proof.Core.nat_from_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf.eq_body]
  intro G Δ en en' v a r hinv hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf.body] at hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hErr, hOk⟩ := hc.nat_from_whnf_loop hinv hRead hBel hAllow hs
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨G1, err, rfl, hp1, hf1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, hf1⟩
  | inl t =>
    obtain ⟨e, v', succs', pending', number⟩ := t
    obtain ⟨G1, hp1, hnum⟩ := hOk e v' succs' pending' number rfl
    cases number with
    | none =>
      dsimp only [core.option.Option.is_none] at hcall
      obtain ⟨e2, hloop1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hp2 := nat_from_whnf_loop1_spec hp1.inv hloop1
      exact ⟨G1, hp1.trans hp2, trivial⟩
    | some bu =>
      dsimp only [core.option.Option.is_none] at hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨G1, hp1, ?_⟩
      obtain ⟨k, hk, hkEv, hPred⟩ := hnum bu rfl
      have hkEq : bu.val = k := by simpa using hk
      dsimp only
      rw [hkEq]
      refine ⟨hkEv, fun s us aPred ha hs => ?_⟩
      obtain ⟨kPred, hkPred, hkPredEv⟩ := hPred s us aPred ha hs
      exact ⟨kPred, hkPred, hkPredEv⟩


/-! ### Twin replay of `as_nat`, `nat_from_whnf_loop`, and `nat_from_whnf` -/

private noncomputable abbrev asNatMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.member

/-- `as_nat_step` over the twin's pure member. -/
theorem as_nat_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hNatFromWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfSpec W (fun en v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.index) q (en, v))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (fun arg => (asNatMember arg).evalWith cc (asNatMember arg).entry) q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hRead hBel hAllow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [asNatMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.member.eq_body] at hcall
  obtain ⟨⟨r1, self1⟩, q1, hwhnf, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhnf; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhnfPost⟩ := hWhnf q hleg hinv hRead hBel hAllow (atCursor_of hwhnf)
  cases r1 with
  | Err err =>
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hBel)
    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hAllow
    obtain ⟨G2, hp2, hnatPost⟩ := hNatFromWhnf q1 hq1 hp1.inv hbR hbBel hbAllow (atCursor_of (MBody.evalWith_call_ok hcall))
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu =>
        have hEv1 : Evidence W G2.locals (G.handles.val v) (.whnf a b) :=
          Evidence.mono_locals hp2.ghost.locals hbEv
        have hEv2 : Evidence W G2.locals (G.handles.val v) (.asNat b bu.val) :=
          evidence_of_usable hbU hnatPost.1
        exact Evidence.asNat_of_whnf hEv1 hEv2

private noncomputable abbrev natFromWhnfLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.member

/-- `nat_from_whnf_loop_step` over the twin's pure member. -/
theorem nat_from_whnf_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun en v b => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (en, v, b)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfLoopSpec W (fun en v succs pending e c =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.index) q
          (en, v, succs, pending, e, c))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfLoopSpec W (fun en v succs pending e c =>
        atCursor (fun arg => (natFromWhnfLoopMember arg).evalWith cc (natFromWhnfLoopMember arg).entry)
          q (en, v, succs, pending, e, c)) := by
  intro q hleg G Δ en v succs pending e1 c1 a out hinv hRead hBel hAllow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [natFromWhnfLoopMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.member.eq_body] at hcall
  change NatLoopOut W G Δ en v succs a out
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  obtain ⟨s, mid, h1, h2⟩ := MBody.evalWith_bind_ok hcall
  clear hcall hcall0
  have hlegMid : AllReplies (LegalReply cl own) mid := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ h1; exact allReplies_suffix hleg
  have finBreak : ∀ t, s = .inl t → out = .inl t := by
    intro t hs; subst hs
    obtain ⟨h2, _⟩ := MBody.evalWith_lift_ok h2
    exact (Result.ok_injective h2).symm
  have finErr : ∀ p, s = .inr (.inr p) → out = .inr p := by
    intro p hs; subst hs
    obtain ⟨h2, _⟩ := MBody.evalWith_lift_ok h2
    exact (Result.ok_injective h2).symm
  have finRec : ∀ t, s = .inr (.inl t) →
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.index) mid
        (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) = ok out := by
    intro t hs; subst hs
    exact atCursor_of (MBody.evalWith_call_ok h2)
  have hstop : ∀ {en' : nbe.Engine} {v' : nbe.V} {succs' : U64} {pending' : alloc.vec.Vec nbe.V} {G'},
      EnginePost W G Δ en en' G' → s = .inl (en', v', succs', pending', none) →
      NatLoopOut W G Δ en v succs a out := by
    intro en' v' succs' pending' G' hp hs
    rw [finBreak _ hs]
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
    cases h
    exact ⟨G', hp, fun _ hbu => by cases hbu⟩
  cases o with
  | some n =>
    obtain ⟨hs, _⟩ := MBody.evalWith_lift_ok h1
    have haEq : a = .nat n.val := view_nat_value_spec hvw hRead ho
    subst haEq
    obtain ⟨res, hres, hs⟩ := bind_eq_ok hs
    simp only [Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec, Result.ok.injEq] at hres
    subst hres
    have hbreak : s = .inl (en, v, succs, pending, some ⟨n.val + succs.val⟩) →
        NatLoopOut W G Δ en v succs (.nat n.val) out := fun hsEq => by
      rw [finBreak _ hsEq]
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
      cases h
      exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
        cases hbu
        exact ⟨n.val, rfl, (fun _ _ _ => .asNatLit .whnfRefl), fun _ _ _ heq _ => by cases heq⟩⟩
    split at hs
    · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      split at hs
      · obtain ⟨⟨f, self1⟩, hov, hs⟩ := bind_eq_ok hs
        rw [finErr _ (Result.ok_injective hs).symm]
        obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
        exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
      · exact hbreak (Result.ok_injective hs).symm
    · exact hbreak (Result.ok_injective hs).symm
  | none =>
    obtain ⟨_, hview, h1⟩ := bind_lift_ok h1
    obtain ⟨v2, hv2, h1⟩ := bind_lift_ok h1
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hview hv2
    obtain ⟨s1, mid1, h1a, h1b⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨hs1map, -⟩ := MBody.evalWith_lift_ok h1b
    have hstop1 : s1 = .inl () → NatLoopOut W G Δ en v succs a out := fun h => by
      subst h
      exact hstop (EnginePost.refl hinv) (Result.ok_injective hs1map).symm
    have hlift1 : ∀ {x : _root_.Sum Unit _}, (MBody.lift (ok x)).evalWith cc (MBody.lift (ok x)).entry q =
        ok (s1, mid1) → s1 = x := fun h => (Result.ok_injective (MBody.evalWith_lift_ok h).1).symm
    cases v2 with
    | Neutral hd sp =>
      cases hd with
      | Const c lvls cls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, h1a⟩ := bind_lift_ok h1a
          obtain ⟨s2, hs2, h1a⟩ := bind_lift_ok h1a
          obtain ⟨s3, mid3, h3a, h3b⟩ := MBody.evalWith_bind_ok h1a
          obtain ⟨hs3map, -⟩ := MBody.evalWith_lift_ok h3b
          cases s2 with
          | inr t =>
            obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok h3a
            obtain ⟨rfl, hsp0, hcase⟩ := nat_zero_arm hs2
            have hcZero : W.known.nat_zero = some c := hinv.world.known ▸ known_slot_of_eq hb
            rcases hcase with ⟨f, self1, hov, rfl⟩ | rfl
            · obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
              cases Result.ok_injective hs3
              cases Result.ok_injective hs3map
              rw [finErr _ (Result.ok_injective hs1map).symm]
              exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
            · cases Result.ok_injective hs3
              cases Result.ok_injective hs3map
              rw [finBreak _ (Result.ok_injective hs1map).symm]
              have hResZero : W.ReservedSafe W.known.nat_zero c :=
                reservedSafe_of_ctor_known hinv hsv (.inl (by rw [hinv.world.known])) hcZero
              obtain ⟨us, rfl⟩ := nat_zero_shape hinv hRead hsv hsp0
              refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
              cases h
              exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
                cases hbu
                exact ⟨0, by simp, (fun _ _ _ => .asNatZero .whnfRefl hResZero),
                  fun _ _ _ heq _ => by cases heq⟩⟩
          | inl u =>
            obtain ⟨b1, hb1, h3a⟩ := bind_lift_ok h3a
            obtain ⟨s4, mid4, h4a, h4b⟩ := MBody.evalWith_bind_ok h3a
            obtain ⟨hs4map, -⟩ := MBody.evalWith_lift_ok h4b
            have hstop4 : s4 = .inl () → NatLoopOut W G Δ en v succs a out := fun h => by
              subst h
              cases Result.ok_injective hs4map
              cases Result.ok_injective hs3map
              exact hstop (EnginePost.refl hinv) (Result.ok_injective hs1map).symm
            cases b1 with
            | false =>
              rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h4a
              exact hstop4 (Result.ok_injective (MBody.evalWith_lift_ok h4a).1).symm
            | true =>
              rw [evalWith_dite_pos (p := (true = true)) rfl] at h4a
              have hcSucc : W.known.nat_succ = some c :=
                hinv.world.known ▸ known_slot_of_eq hb1
              have hResSucc : W.ReservedSafe W.known.nat_succ c :=
                reservedSafe_of_ctor_known hinv hsv (.inr (by rw [hinv.world.known])) hcSucc
              obtain ⟨vw3, hvw3, h4a⟩ := bind_lift_ok h4a
              obtain ⟨len1, hlen1, h4a⟩ := bind_lift_ok h4a
              by_cases hlenEq1 : len1 = 1#u32
              · rw [evalWith_dite_pos (p := (len1 = 1#u32)) hlenEq1] at h4a
                obtain ⟨oAdd, hoAdd, h4a⟩ := bind_lift_ok h4a
                obtain ⟨succs1, hsuccs1, h4a⟩ := bind_lift_ok h4a
                have hsuccs1Val : succs1.val = succs.val + 1 := by
                  rw [← Result.ok_injective hoAdd] at hsuccs1
                  exact Leap.Refinement.Models.uscalar_checked_add_expect_val hsuccs1
                obtain ⟨_, -, h4a⟩ := bind_lift_ok h4a
                obtain ⟨_, -, h4a⟩ := bind_lift_ok h4a
                obtain ⟨pending1, -, h4a⟩ := bind_lift_ok h4a
                obtain ⟨vw4, hvw4, h4a⟩ := bind_lift_ok h4a
                obtain ⟨slArgs, hslArgs, h4a⟩ := bind_lift_ok h4a
                obtain ⟨pred, hpred, h4a⟩ := bind_lift_ok h4a
                have haShape := nat_succ_shape hinv hRead hsv hvw3 hlen1 hlenEq1 hvw4 hslArgs hpred
                obtain ⟨us, aPred, haEq, hPredR, hPredUs⟩ := haShape
                have hPredBel : aPred.Below en.d.val := by
                  subst haEq
                  cases hBel with
                  | neutral _ hargs => exact hargs aPred (by simp)
                have hPredAllow : (G.handles.val pred).Allows Δ := hPredUs Δ hAllow
                obtain ⟨⟨bc, selfc⟩, hcl, h4a⟩ := bind_lift_ok h4a
                obtain ⟨hpc, -, -⟩ := Inv.of_closed hinv hcl
                have hPredBelc : aPred.Below selfc.d.val := hpc.sameD ▸ hPredBel
                have hPredRc : ReadsVal (EngineRd selfc) pred aPred := hPredR.mono hpc.ext
                cases bc with
                | false =>
                  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h4a
                  cases Result.ok_injective (MBody.evalWith_lift_ok h4a).1
                  cases Result.ok_injective hs4map
                  cases Result.ok_injective hs3map
                  exact hstop hpc (Result.ok_injective hs1map).symm
                | true =>
                  rw [evalWith_dite_pos (p := (true = true)) rfl] at h4a
                  obtain ⟨vw6, hvw6, h4a⟩ := bind_lift_ok h4a
                  obtain ⟨v7, hv7, h4a⟩ := bind_lift_ok h4a
                  obtain ⟨slP, hgetP, hslP, _⟩ := view_val_spec hvw6 hv7
                  obtain ⟨b3, hb3, h4a⟩ := bind_lift_ok h4a
                  cases v7 with
                  | Neutral hdP spP =>
                    cases Result.ok_injective hb3
                    rw [evalWith_dite_pos (p := (true = true)) rfl] at h4a
                    obtain ⟨⟨r1, self2⟩, q1, hwalk, h4a⟩ := bind_call_ok h4a
                    have hq1 : AllReplies (LegalReply cl own) q1 := by
                      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwalk; exact allReplies_suffix hleg
                    obtain ⟨G1, hp1, hwalkPost⟩ :=
                      hWalk q hleg hpc.inv hgetP hslP hPredRc hPredBelc hPredAllow (atCursor_of hwalk)
                    obtain ⟨hs4, -⟩ := MBody.evalWith_lift_ok h4a
                    cases r1 with
                    | Err err =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs4map
                      cases Result.ok_injective hs3map
                      rw [finErr _ (Result.ok_injective hs1map).symm]
                      exact ⟨fun _ _ h => (by cases h; exact ⟨G1, err, rfl, hpc.trans hp1, hwalkPost⟩),
                        fun _ _ _ _ _ h => (by cases h)⟩
                    | Ok val =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs4map
                      cases Result.ok_injective hs3map
                      obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwalkPost
                      exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                        (hLoop mid hlegMid) (hpc.trans hp1) hbR
                        (hbSc _ (hp1.sameD ▸ hPredBelc)) (hbU Δ hPredAllow) (LocalOrigin.Refines.trans hbU hPredUs)
                        (evidence_of_usable hPredUs hbEv) haEq hResSucc hsuccs1Val
                        (finRec _ (Result.ok_injective hs1map).symm)
                  | «Sort» _ | Nat _ | Str _ | ByteArray _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
                    cases Result.ok_injective hb3
                    rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h4a
                    cases Result.ok_injective (MBody.evalWith_lift_ok h4a).1
                    cases Result.ok_injective hs4map
                    cases Result.ok_injective hs3map
                    exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                      (hLoop mid hlegMid) hpc hPredRc hPredBelc hPredAllow hPredUs
                      (fun _ _ _ => .whnfRefl) haEq hResSucc hsuccs1Val
                      (finRec _ (Result.ok_injective hs1map).symm)
              · rw [evalWith_dite_neg (p := (len1 = 1#u32)) hlenEq1] at h4a
                exact hstop4 (Result.ok_injective (MBody.evalWith_lift_ok h4a).1).symm
        | _ => exact hstop1 (hlift1 (x := .inl ()) h1a)
      | _ => exact hstop1 (hlift1 (x := .inl ()) h1a)
    | _ => exact hstop1 (hlift1 (x := .inl ()) h1a)

private noncomputable abbrev natFromWhnfMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member

/-- `nat_from_whnf_step` over the twin's pure member. -/
theorem nat_from_whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfLoopSpec W (fun en v succs pending e c =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.index) q
          (en, v, succs, pending, e, c))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfSpec W (fun en v =>
        atCursor (fun arg => (natFromWhnfMember arg).evalWith cc (natFromWhnfMember arg).entry) q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hRead hBel hAllow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [natFromWhnfMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member.eq_body] at hcall
  obtain ⟨s, q1, hs, hcall⟩ := bind_call_ok hcall
  obtain ⟨hErr, hOk⟩ := hLoop q hleg hinv hRead hBel hAllow (atCursor_of hs)
  obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨G1, err, rfl, hp1, hf1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, hf1⟩
  | inl t =>
    obtain ⟨e, v', succs', pending', number⟩ := t
    obtain ⟨G1, hp1, hnum⟩ := hOk e v' succs' pending' number rfl
    cases number with
    | none =>
      dsimp only [core.option.Option.is_none] at hcall
      obtain ⟨e2, hloop1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hp2 := nat_from_whnf_loop1_spec hp1.inv hloop1
      exact ⟨G1, hp1.trans hp2, trivial⟩
    | some bu =>
      dsimp only [core.option.Option.is_none] at hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨G1, hp1, ?_⟩
      obtain ⟨k, hk, hkEv, hPred⟩ := hnum bu rfl
      have hkEq : bu.val = k := by simpa using hk
      dsimp only
      rw [hkEq]
      refine ⟨hkEv, fun s us aPred ha hs => ?_⟩
      obtain ⟨kPred, hkPred, hkPredEv⟩ := hPred s us aPred ha hs
      exact ⟨kPred, hkPred, hkPredEv⟩

end Layered.Nbe.Physical
