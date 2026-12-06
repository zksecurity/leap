import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD

/-!
# Batch D: `spine_type_loop` and `spine_type` Step Theorems

Proves step preservation on `Proof.Core` for:
- `nbe.Engine.spine_type_loop` (`SpineTypeLoopSpec`),
- `nbe.Engine.spine_type` (`SpineTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem smallvec_from_slice_v_val {s : Slice nbe.V}
    {sv : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V} {s' : Slice nbe.V}
    (h1 : smallvec.SmallVec.from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
      nbe.V.Insts.CoreMarkerCopy s = ok sv)
    (h2 : smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
      (ArrayT8.Insts.SmallvecArray nbe.V) sv = ok s') :
    s'.val = s.val := by
  unfold smallvec.SmallVec.from_slice at h1
  cases Result.ok_injective h1
  unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at h2
  cases Result.ok_injective h2
  rfl

private theorem spineHandles_mono {R R' : Rd} (hx : StoreExtends R R') {sp : U32} {vs : List nbe.V}
    (h : SpineHandles R sp vs) : SpineHandles R' sp vs := by
  obtain ⟨nd, hnd, hlen, hat⟩ := h
  exact ⟨nd, hx.spines _ _ hnd, hlen, fun k hk => hx.spine_args _ _ (hat k hk)⟩

private theorem spine_forall2 {R : Rd} {sp : U32} {args : List CVal} {vs : List nbe.V}
    (hsp : Reads R .spine sp args) (hbvs : SpineHandles R sp vs) :
    List.Forall₂ (ReadsVal R) vs args := by
  cases hsp with
  | @spine _ nd0 vs0 _ hnd0 hvs0 hlen0 hall0 hreads0 =>
    obtain ⟨nd1, hnd1, hlen1, ha1⟩ := hbvs
    have hndEq : nd1 = nd0 := Option.some.inj (hnd1.symm.trans hnd0)
    subst hndEq
    have hvsEq : vs = vs0 := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < vs.length
      · have hk0 : k < vs0.length := by omega
        have h1 := ha1 k hk
        have h2 := hall0 k hk0
        have hEq : vs[k]'hk = vs0[k]'hk0 := Option.some.inj (h1.symm.trans h2)
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk0, hEq]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [hvsEq]
    exact List.forall₂_iff_get.mpr ⟨by omega, fun k hk1 hk2 => hreads0 k hk1⟩

private theorem forall₂_getElem {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) (k : Nat) (hx : k < xs.length) (hy : k < ys.length) :
    P (xs[k]'hx) (ys[k]'hy) := by
  induction h generalizing k with
  | nil => simp at hx
  | cons hp _ ih =>
    cases k with
    | zero => exact hp
    | succ k' => exact ih k' (by simpa using hx) (by simpa using hy)

private theorem forall₂_take {α β : Type} {P : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, List.Forall₂ P xs ys →
      List.Forall₂ P (xs.take n) (ys.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], .nil => by simp
  | n + 1, _ :: _, _ :: _, .cons hp hr => .cons hp (forall₂_take n hr)

private theorem joinList_allows_of_mem {Δ : Ctx} {H : nbe.V → LocalOrigin}
    {xs : List nbe.V} (hall : ∀ u ∈ xs, (H u).Allows Δ) :
    (LocalOrigin.joinList (xs.map H)).Allows Δ := by
  induction xs with
  | nil => trivial
  | cons y ys ihy =>
    simp only [List.map_cons, LocalOrigin.joinList]
    exact (LocalOrigin.join_allows_refines (hall y (.head _))
      (ihy (fun u hu => hall u (.tail _ hu)))).1

private theorem joinList_usable_of_mem {Δ : Ctx} {H : nbe.V → LocalOrigin}
    {xs : List nbe.V} (hall : ∀ u ∈ xs, (H u).Allows Δ) :
    ∀ u ∈ xs, UsableBy (LocalOrigin.joinList (xs.map H)) (H u) := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    have hxA : (H x).Allows Δ := hall x (.head _)
    have hxsA : ∀ u ∈ xs, (H u).Allows Δ := fun u hu => hall u (.tail _ hu)
    have hjlA : (LocalOrigin.joinList (xs.map H)).Allows Δ := joinList_allows_of_mem hxsA
    have hjr := LocalOrigin.join_allows_refines hxA hjlA
    intro u hu
    simp only [List.map_cons, LocalOrigin.joinList]
    rcases List.mem_cons.mp hu with rfl | htail
    · exact hjr.2.1
    · exact (ih hxsA u htail).trans hjr.2.2

private theorem spine_prefix_neutral_err {W G Δ} {en en' : nbe.Engine}
    {h : nbe.Head} {sp : U32} {start1 i : Usize} {pref : nbe.V}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {nd : nbe.Spine} {pos : Nat} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hh : Reads (EngineRd en) .head h ch)
    (hcls : ∀ n ls cls, h = .Const n ls cls → W.ClassFits n cls)
    (hsp : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp vs)
    (hnd : en.s.spines.val[sp.val]? = some nd)
    (hstart : start1.val = nd.start.val)
    (hpos : pos < nd.len.val)
    (hi : i.val = start1.val + pos)
    (hoA : o.Allows Δ)
    (hheadUs : UsableBy o (headOrigin G (EngineRd en) h))
    (hargUs : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hcall : (do
      let i1 ← i + 1#usize
      let s7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V)
        en.s.spine_args { start := start1, «end» := i1 }
      let prefix_args ← smallvec.SmallVec.from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
        nbe.V.Insts.CoreMarkerCopy s7
      let s8 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
        (ArrayT8.Insts.SmallvecArray nbe.V) prefix_args
      nbe.Engine.neutral_apply_slice en h 0#u32 s8) = ok (pref, en')) :
    ∃ G', EnginePost W G Δ en en' G' := by
  obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s7, hs7, hcall⟩ := bind_eq_ok hcall
  obtain ⟨pa, hpa, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s8, hs8, hnas⟩ := bind_eq_ok hcall
  have hi1Val : i1.val = i.val + 1 := by
    have hadd : UScalar.add i 1#usize = ok i1 := hi1
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
    split at hadd
    · cases Result.ok_injective hadd; rfl
    · simp at hadd
  obtain ⟨_, _, hs7Val⟩ := vec_index_range_spec hs7
  have hs8Val : s8.val = vs.take (pos + 1) := by
    rw [smallvec_from_slice_v_val hpa hs8, hs7Val, hi1Val, hi, Nat.add_assoc, Nat.add_sub_cancel_left]
    obtain ⟨nd0, hnd0, hlen0, ha0⟩ := hbvs
    rw [hnd] at hnd0; cases hnd0
    apply List.ext_getElem?
    intro k
    by_cases hk : k < pos + 1
    · have hkLt : k < vs.length := by omega
      rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
        hstart, ha0 k hkLt, List.getElem?_eq_getElem hkLt]
    · have hge1 : ((en.s.spine_args.val.drop start1.val).take (pos + 1)).length ≤ k := by
        simp only [List.length_take]; omega
      have hge2 : (vs.take (pos + 1)).length ≤ k := by
        simp only [List.length_take]; omega
      rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
  have hextra : List.Forall₂ (ReadsVal (EngineRd en)) s8.val (args.take (pos + 1)) := by
    rw [hs8Val]
    exact forall₂_take (pos + 1) hforAll
  obtain ⟨hsp0, hbvs0⟩ : Reads (EngineRd en) .spine 0#u32 [] ∧ SpineHandles (EngineRd en) 0#u32 [] :=
    ⟨Reads.spine (vs := []) hinv.cache.spines0 rfl rfl (fun _ hk => nomatch hk) (fun _ hk => nomatch hk),
     ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩⟩
  have hallS8 : ∀ u ∈ s8.val, (G.handles.val u).Allows Δ := fun u hu =>
    hargUs u (List.mem_of_mem_take (hs8Val ▸ hu)) Δ hoA
  have hjlA : (LocalOrigin.joinList (s8.val.map G.handles.val)).Allows Δ := by
    have haux : ∀ xs : List nbe.V, (∀ u ∈ xs, (G.handles.val u).Allows Δ) →
        (LocalOrigin.joinList (xs.map G.handles.val)).Allows Δ := by
      intro xs
      induction xs with
      | nil => intro _; trivial
      | cons y ys ihy =>
        intro hall
        exact (LocalOrigin.join_allows_refines (hall y (.head _))
          (ihy (fun u hu => hall u (.tail _ hu)))).1
    exact haux s8.val hallS8
  have hcompat : ∀ u ∈ ([] : List nbe.V) ++ s8.val,
      UsableBy (((headOrigin G (EngineRd en) h).join (LocalOrigin.joinList (([] : List nbe.V).map G.handles.val))).join
        (LocalOrigin.joinList (s8.val.map G.handles.val))) (G.handles.val u) := by
    intro u hu
    simp only [List.nil_append, List.map_nil, LocalOrigin.joinList, LocalOrigin.join_independent_right] at hu ⊢
    exact (joinList_usable_of_mem hallS8 u hu).trans
      (LocalOrigin.join_allows_refines (hheadUs Δ hoA) hjlA).2.2
  obtain ⟨G', hp', _, _⟩ := Inv.of_neutral_apply_slice hinv hh hsp0 hbvs0 hextra hcls hcompat hnas
  exact ⟨G', hp'⟩

/-- Batch D step theorem for `nbe.Engine.spine_type_loop` on `Proof.Core`. -/
theorem spine_type_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SpineTypeLoopSpec W (Proof.Core.spine_type_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.spine_type_loop.eq_body]
  intro G Δ iter en h sp check1 t start len start1 len1 ty s s1 e c e1 c1
    ch args vs tc o out hinv hh hcls hsp hbvs hspNd hle htyR hbel htcBel hoA hheadUs hargUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.spine_type_loop.body] at hcall
  obtain ⟨⟨opt, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hend⟩ := hspNd
  have ⟨nd', hnd', hvsLen, hargsAt⟩ := hbvs
  have hndEq : nd' = nd := Option.some.inj (hnd'.symm.trans hnd)
  subst nd'
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
  have hargsLen : args.length = iter.end.val := by
    rw [← hforAll.length_eq, hvsLen, hend]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨a, ha, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    have hiVal : i.val = start1.val + iter.start.val := by
      have hadd : UScalar.add start1 iter.start = ok i := hi
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    have hposVs : iter.start.val < vs.length := by omega
    have hposArgs : iter.start.val < args.length := by omega
    have haEq : a = vs[iter.start.val]'hposVs := by
      have hget := vec_index_usize_eq ha
      rw [hiVal, hstart, hargsAt iter.start.val hposVs] at hget
      exact Option.some.inj hget.symm
    have haR : ReadsVal (EngineRd en) a (args[iter.start.val]'hposArgs) := by
      rw [haEq]
      exact forall₂_getElem hforAll iter.start.val hposVs hposArgs
    have haMem : a ∈ vs := haEq ▸ List.getElem_mem hposVs
    have haBel : ∀ k, (CVal.neutral ch args).Below k → (args[iter.start.val]'hposArgs).Below k := by
      intro k hk
      cases hk with
      | neutral _ hargsK => exact hargsK _ (List.getElem_mem hposArgs)
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val hbel) htyA htypi
    have hnd1 : self1.s.spines.val[sp.val]? = some nd := hp1.ext.spines _ _ hnd
    have hh1 : Reads (EngineRd self1) .head h ch := hh.mono hp1.ext
    have hsp1 : Reads (EngineRd self1) .spine sp args := hsp.mono hp1.ext
    have hbvs1 : SpineHandles (EngineRd self1) sp vs := spineHandles_mono hp1.ext hbvs
    have hheadUs1 : UsableBy o (headOrigin G1 (EngineRd self1) h) := by
      rw [headOrigin_mono hp1.ext hp1.ghost (fun lid info hi0 => by
        obtain ⟨_, _, _, _, _, hsv0, _, _⟩ := hinv.localHead lid info hi0
        exact Option.isSome_iff_exists.mpr ⟨_, hsv0⟩) hh]
      exact hheadUs
    have hargUs1 : ∀ u ∈ vs, UsableBy o (G1.handles.val u) := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hkA : k < args.length := hforAll.length_eq ▸ hk
      have hru : ReadsVal (EngineRd en) (vs[k]'hk) (args[k]'hkA) :=
        forall₂_getElem hforAll k hk hkA
      rw [hp1.ghost.valOrigin hru]
      exact hargUs _ hu
    have haOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
    have haUs1 : UsableBy o (G1.handles.val a) := haOrig1.symm ▸ hargUs a haMem
    obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
    cases r0 with
    | Err failure =>
      obtain ⟨⟨f1, self2⟩, hfail, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      cases Result.ok_injective hcall
      have hpErr : ∃ G2, EnginePost W G1 Δ self1 self2 G2 := by
        cases failure with
        | Diagnostic _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfail)
          exact ⟨G1, EnginePost.refl hp1.inv⟩
        | Error error1 =>
          obtain ⟨ke, _, hfail⟩ := bind_eq_ok hfail
          obtain ⟨b, _, hfail⟩ := bind_eq_ok hfail
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hfail
            obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfail)
            exact ⟨G1, EnginePost.refl hp1.inv⟩
          | true =>
            simp only [↓reduceIte] at hfail
            obtain ⟨i1, hi1, hfail⟩ := bind_eq_ok hfail
            obtain ⟨s3, hs3, hfail⟩ := bind_eq_ok hfail
            obtain ⟨pa, hpa, hfail⟩ := bind_eq_ok hfail
            obtain ⟨s4, hs4, hfail⟩ := bind_eq_ok hfail
            obtain ⟨⟨pref, self3⟩, hnas, hfail⟩ := bind_eq_ok hfail
            obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfail)
            exact spine_prefix_neutral_err (pref := pref) (en' := self3) hp1.inv hh1 hcls hsp1 hbvs1 hnd1 hstart
              (by omega) hiVal hoA hheadUs1 hargUs1 (by simp only [hi1, hs3, hpa, hs4, hnas, bind_ok])
      obtain ⟨G2, hp2⟩ := hpErr
      exact ⟨G2, hp1.trans hp2, trivial⟩
    | Ok pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := by
        cases pi with
        | Term env1 d b =>
          obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpiR
          refine ⟨σ, henv, rfl, huE.trans htyUs, ?_, ?_⟩
          · intro hf
            obtain ⟨c0, hc0⟩ := hfd hf
            cases ho : o with
            | independent =>
              have hthis := htyUs { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
              rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
            | dependent c1 => exact ⟨c1, rfl⟩
          · intro hf
            obtain ⟨c0, hc0⟩ := hfb hf
            cases ho : o with
            | independent =>
              have hthis := htyUs { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
              rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
            | dependent c1 => exact ⟨c1, rfl⟩
        | Closure p env1 b =>
          obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpiR
          exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans htyUs⟩
        | Value p =>
          obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpiR
          exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans htyUs⟩
      have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
        hwh0 Δ' hcur (htyUs Δ' hΔ')
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      have hs3Spec :
          (∃ G2 self2, s3 = .inl (self2, iter1) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            (check1 = true →
              ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
                ScopedEvidence W G2 o Δ.scope (.vtype .full (args[iter.start.val]'hposArgs) ta) ∧
                ConversionEvidence W G2.locals o D ta)) ∨
          (∃ G2 rErr self2, s3 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            ∃ err, rErr = .Err err) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          cases Result.ok_injective hs3
          exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => nomatch hc0⟩
        | true =>
          simp only [↓reduceIte] at hs3
          obtain ⟨⟨r1, self2⟩, hdom, hs3⟩ := bind_eq_ok hs3
          obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
          obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
            (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hbel)) hoA hdom
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs4
            cases Result.ok_injective hs3
            exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl⟩
          | Ok valD =>
            obtain ⟨D, hDR, hscD, huD, hevD⟩ := hdomOut
            obtain ⟨⟨r2, self3⟩, hchk, hs4⟩ := bind_eq_ok hs4
            obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
            have haUs2 : UsableBy o (G2.handles.val a) := by
              rw [hp2.ghost.valOrigin (haR.mono hp1.ext)]; exact haUs1
            obtain ⟨G3, hp3, hchkOut⟩ := hc.checked_type hp2.inv (haR.mono (hp1.ext.trans hp2.ext))
              (hp2.sameD ▸ hp1.sameD ▸ haBel en.d.val hbel) (haUs2 Δ hoA) hchk
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err e2 =>
              cases Result.ok_injective hs5
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              exact .inr ⟨G3, .Err e2, self3, rfl, hp23, e2, rfl⟩
            | Ok valTa =>
              obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hchkOut
              obtain ⟨⟨r3, self4⟩, hconv, hs5⟩ := bind_eq_ok hs5
              obtain ⟨s6, hs6, hs5⟩ := bind_eq_ok hs5
              have hDUs3 : UsableBy o (G3.handles.val valD) := by
                rw [hp3.ghost.valOrigin hDR]; exact huD
              have htaUs3 : UsableBy o (G3.handles.val valTa) := huTa.trans haUs2
              obtain ⟨G4, hp4, hconvOut⟩ := hc.conv_types hp3.inv (hDR.mono hp3.ext) htaR
                (hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸ hscD en.d.val (hscP en.d.val (htcBel en.d.val hbel)))
                (hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸ hscTa en.d.val (haBel en.d.val hbel))
                (hDUs3 Δ hoA) (htaUs3 Δ hoA) hconv
              have hp24 := hp23.trans hp4
              cases r3 with
              | Err e3 =>
                cases Result.ok_injective hs6
                cases Result.ok_injective hs5
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact .inr ⟨G4, .Err e3, self4, rfl, hp24, e3, rfl⟩
              | Ok eqB =>
                cases eqB with
                | true =>
                  simp only [↓reduceIte] at hs6
                  cases Result.ok_injective hs6
                  cases Result.ok_injective hs5
                  cases Result.ok_injective hs4
                  cases Result.ok_injective hs3
                  have hjoinRef : ((G3.handles.val valD).join (G3.handles.val valTa)).Refines o := by
                    intro Δ' hΔ'
                    exact (LocalOrigin.join_allows_refines (hDUs3 Δ' hΔ') (htaUs3 Δ' hΔ')).1
                  refine .inl ⟨G4, self4, rfl, hp24, fun _ => ⟨D, ta,
                    Evidence.mono_locals (hp3.ghost.trans hp4.ghost hp3.ext).locals hevD, ?_, ?_⟩⟩
                  · obtain ⟨info, hinfo, hder⟩ := hevTa.mono hp4.ghost.locals hp4.ghost.scopes
                    exact ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
                      hder Δ' hcur hp' hsc' hu' hpa' (haUs2 Δ' hΔ')⟩
                  · exact fun Δ' hcur hΔ' => hconvOut rfl Δ' hcur (hjoinRef Δ' hΔ')
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs6
                  obtain ⟨i1, hi1, hs6⟩ := bind_eq_ok hs6
                  obtain ⟨s7, hs7, hs6⟩ := bind_eq_ok hs6
                  obtain ⟨pa, hpa, hs6⟩ := bind_eq_ok hs6
                  obtain ⟨s8, hs8, hs6⟩ := bind_eq_ok hs6
                  obtain ⟨⟨pref, self5⟩, hnas, hs6⟩ := bind_eq_ok hs6
                  obtain ⟨f0, _, hs6⟩ := bind_eq_ok hs6
                  cases Result.ok_injective hs6
                  cases Result.ok_injective hs5
                  cases Result.ok_injective hs4
                  cases Result.ok_injective hs3
                  have hp14 := hp1.trans hp24
                  have hheadUs4 : UsableBy o (headOrigin G4 (EngineRd self4) h) := by
                    rw [headOrigin_mono hp14.ext hp14.ghost (fun lid info hi0 => by
                      obtain ⟨_, _, _, _, _, hsv0, _, _⟩ := hinv.localHead lid info hi0
                      exact Option.isSome_iff_exists.mpr ⟨_, hsv0⟩) hh]
                    exact hheadUs
                  have hargUs4 : ∀ u ∈ vs, UsableBy o (G4.handles.val u) := by
                    intro u hu
                    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
                    have hkA : k < args.length := hforAll.length_eq ▸ hk
                    have hru : ReadsVal (EngineRd en) (vs[k]'hk) (args[k]'hkA) :=
                      forall₂_getElem hforAll k hk hkA
                    rw [hp14.ghost.valOrigin hru]
                    exact hargUs _ hu
                  obtain ⟨G5, hp5⟩ := spine_prefix_neutral_err (pref := pref) (en' := self5) hp4.inv
                    (hh.mono hp14.ext) hcls (hsp.mono hp14.ext) (spineHandles_mono hp14.ext hbvs)
                    (hp14.ext.spines _ _ hnd) hstart (by omega) hiVal hoA hheadUs4 hargUs4
                    (by simp only [hi1, hs7, hpa, hs8, hnas, bind_ok])
                  exact .inr ⟨G5, .Err f0, self5, rfl, hp24.trans hp5, f0, rfl⟩
      rcases hs3Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl⟩
      · have hp12 := hp1.trans hp2
        obtain ⟨⟨r1, self3⟩, hpia, hs2⟩ := bind_eq_ok hs2
        have hpiR2 : PiRep W G2 (EngineRd self2) pi P o := by
          cases pi with
          | Term env1 d b =>
            obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpiR_o
            exact ⟨σ, henv.mono hp2.ext, rfl, by rw [hp2.ghost.envOrigin henv]; exact huE, hfd, hfb⟩
          | Closure p env1 b =>
            obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpiR_o
            exact ⟨d, σ, hp2.ext.vals _ _ hsv, hpR.mono hp2.ext, rfl, henv.mono hp2.ext,
              by rw [hp2.ghost.valOrigin hpR]; exact huP⟩
          | Value p =>
            obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpiR_o
            exact ⟨d, D, env1, σ, b, hp2.ext.vals _ _ hsv, hpR.mono hp2.ext, rfl, henv.mono hp2.ext,
              by rw [hp2.ghost.valOrigin hpR]; exact huP⟩
        have haUs2 : UsableBy o (G2.handles.val a) := by
          rw [hp12.ghost.valOrigin haR]; exact hargUs a haMem
        obtain ⟨G3, hp3, hpiaOut⟩ := hc.pi_apply hp2.inv hpiR2 (haR.mono hp12.ext)
          (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val hbel))
          (hp12.sameD ▸ haBel en.d.val hbel) hoA (haUs2 Δ hoA) hpia
        have hp13 := hp12.trans hp3
        cases r1 with
        | Err e2 =>
          cases Result.ok_injective hs2
          cases Result.ok_injective hcall
          exact ⟨G3, hp13, trivial⟩
        | Ok tyNext =>
          cases Result.ok_injective hs2
          obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
          have hjoinRef : (o.join (G2.handles.val a)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines hΔ' (haUs2 Δ' hΔ')).1
          have hheadUs3 : UsableBy o (headOrigin G3 (EngineRd self3) h) := by
            rw [headOrigin_mono hp13.ext hp13.ghost (fun lid info hi0 => by
              obtain ⟨_, _, _, _, _, hsv0, _, _⟩ := hinv.localHead lid info hi0
              exact Option.isSome_iff_exists.mpr ⟨_, hsv0⟩) hh]
            exact hheadUs
          have hargUs3 : ∀ u ∈ vs, UsableBy o (G3.handles.val u) := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
            have hkA : k < args.length := hforAll.length_eq ▸ hk
            have hru : ReadsVal (EngineRd en) (vs[k]'hk) (args[k]'hkA) :=
              forall₂_getElem hforAll k hk hkA
            rw [hp13.ghost.valOrigin hru]
            exact hargUs _ hu
          have htcNextBelFull : ∀ k, (CVal.neutral ch args).Below k → tcNext.Below k := fun k hk =>
            htcNextBel k (hscP k (htcBel k hk)) (haBel k hk)
          have hrec := hc.spine_type_loop hp3.inv (hh.mono hp13.ext) hcls
            (hsp.mono hp13.ext) (spineHandles_mono hp13.ext hbvs)
            ⟨nd, hp13.ext.spines _ _ hnd, hstart, hiter1End.symm ▸ hend⟩
            (by rw [hiter1Start, hiter1End]; omega) htcNextR (hp13.sameD ▸ hbel) htcNextBelFull hoA
            hheadUs3 hargUs3 (htyNextUs.trans hjoinRef) htyNextA hcall
          obtain ⟨G4, hp4, hrecOut⟩ := hrec
          have hp14 := hp13.trans hp4
          refine ⟨G4, hp14, ?_⟩
          cases out with
          | inl p | inr p =>
            rcases p with ⟨rOut, enOut⟩
            cases rOut with
            | Err _ => trivial
            | Ok outV =>
              obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', hspEv⟩ := hrecOut
              have htyEv'_join : TyEvalEv W G4.locals (o.join (G2.handles.val a)) tcNext T' :=
                htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
              have hinstEv : Evidence W G4.locals o (.inst P (args[iter.start.val]'hposArgs) T') :=
                fun Δ' hcur hΔ' =>
                  hinstBridge G4.locals T' hp4.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
              have htyEv0_4 : TyEvalEv W G4.locals o tc T0 :=
                htyEv0_o.mono_locals ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
              have hwh0_4 : Evidence W G4.locals o (.whnf T0 P) :=
                Evidence.mono_locals ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals hwh0_o
              have hdropEq : args.drop iter.start.val = (args[iter.start.val]'hposArgs) :: args.drop iter1.start.val := by
                rw [hiter1Start]; exact List.drop_eq_getElem_cons hposArgs
              have htakeEq : args.take iter1.start.val = args.take iter.start.val ++ [args[iter.start.val]'hposArgs] := by
                rw [hiter1Start]; exact List.take_succ_eq_append_getElem hposArgs
              have hsnocEq : (CVal.neutral ch (args.take iter.start.val)).snocApp (args[iter.start.val]'hposArgs) =
                  CVal.neutral ch (args.take iter1.start.val) := by
                simp [CVal.snocApp, htakeEq]
              refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_4, ?_⟩
              cases check1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hspEv ⊢
                rw [hdropEq]
                intro Δ' hcur hΔ'
                exact .spineAppIO (hwh0_4 Δ' hcur hΔ') hpiR_o.isPi (hinstEv Δ' hcur hΔ')
                  (hsnocEq.symm ▸ hspEv Δ' hcur hΔ')
              | true =>
                simp only [↓reduceIte] at hspEv ⊢
                obtain ⟨D, ta, hdomEv, hvtEv, hconvEv⟩ := hchkEv rfl
                have hg24 : LocalTable.Grows G2.locals G4.locals :=
                  (hp3.ghost.trans hp4.ghost hp3.ext).locals
                have hsc24 := (hp3.ghost.trans hp4.ghost hp3.ext).scopes
                obtain ⟨info, hinfo, hderSp⟩ := hspEv
                obtain ⟨infoVt, hinfoVt, hderVt⟩ := hvtEv.mono hg24 hsc24
                have hinfoEq : infoVt = info := Option.some.inj (hinfoVt.symm.trans hinfo)
                subst infoVt
                have hdom4 := Evidence.mono_locals hg24 hdomEv
                have hconv4 := ConversionEvidence.mono_locals hg24 hconvEv
                refine ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
                rw [hdropEq]
                have hvtD := hderVt Δ' hcur hp' hsc' hu' hpa' hΔ'
                rcases hconv4 Δ' hcur hΔ' with hlr | hrl
                · exact .spineAppFull (dir := true) (hwh0_4 Δ' hcur hΔ') hpiR_o.isPi
                    (hdom4 Δ' hcur hΔ') hvtD (fun _ => hlr) (fun hc0 => nomatch hc0)
                    (hinstEv Δ' hcur hΔ') (hsnocEq.symm ▸ hderSp Δ' hcur hp' hsc' hu' hpa' hΔ')
                · exact .spineAppFull (dir := false) (hwh0_4 Δ' hcur hΔ') hpiR_o.isPi
                    (hdom4 Δ' hcur hΔ') hvtD (fun hc0 => nomatch hc0) (fun _ => hrl)
                    (hinstEv Δ' hcur hΔ') (hsnocEq.symm ▸ hderSp Δ' hcur hp' hsc' hu' hpa' hΔ')
      · cases Result.ok_injective hs2
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, trivial⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨⟨r1, self1⟩, htyv, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, hp1, htyvOut⟩ := hc.ty_value hinv htyR (htcBel en.d.val hbel) htyA htyv
    refine ⟨G1, hp1, ?_⟩
    cases r1 with
    | Err _ => trivial
    | Ok outV =>
      obtain ⟨b, hbR, hscB, huB, htyEv⟩ := htyvOut
      have hdropNil : args.drop iter.start.val = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨b, b, hbR, fun k hk => hscB k (htcBel k hk), huB.trans htyUs, htyEv.mono_origin htyUs, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdropNil]
        exact fun _ _ _ => .spineNil
      | true =>
        simp only [↓reduceIte]
        rw [hdropNil]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry, fun _ _ _ _ _ _ _ => .spineNil⟩

/-- Batch D step theorem for `nbe.Engine.spine_type` on `Proof.Core`. -/
theorem spine_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SpineTypeSpec W (Proof.Core.spine_type (Proof.Core.body fs)) := by
  rw [Proof.Core.spine_type.eq_body]
  intro G Δ en en' h sp check1 ch args vs o r hinv hh hcls hsp hbvs hbel hoA hheadUs hargUs hcall
  core_opaque dsimp only [Proof.Core.spine_type.body] at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  have hheadBel : (CVal.neutral ch []).Below en.d.val := by
    cases hbel with | neutral h1 _ => exact .neutral h1 (fun _ hm => nomatch hm)
  have hs0Spec :
      (∃ G1 self1 t1 T_hd, s0 = .inl (self1, t1, en.env, en.context) ∧
        EnginePost W G Δ en self1 G1 ∧
        ReadsVal (EngineRd self1) t1 T_hd ∧
        ScopedBy (CVal.neutral ch []).Below T_hd ∧
        UsableBy o (G1.handles.val t1) ∧
        (if check1 then ScopedEvidence W G1 o Δ.scope (.headTy .full ch T_hd)
         else Evidence W G1.locals o (.headTy .io ch T_hd))) ∨
      (∃ G1 rErr self1, s0 = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err) := by
    cases check1 with
    | true =>
      simp only [↓reduceIte] at hs0
      obtain ⟨⟨r1, self1⟩, hcht, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G1, hp1, hchtOut⟩ := hc.checked_head_type hinv hh hheadBel (hheadUs Δ hoA) hcht
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs0
        exact .inr ⟨G1, .Err e1, self1, rfl, hp1, e1, rfl⟩
      | Ok t1 =>
        cases Result.ok_injective hs0
        obtain ⟨T_hd, ht1R, hscT, huT, hevT⟩ := hchtOut
        refine .inl ⟨G1, self1, t1, T_hd, rfl, hp1, ht1R, hscT, huT.trans hheadUs, ?_⟩
        simp only [↓reduceIte]
        obtain ⟨info, hinfo, hder⟩ := hevT
        exact ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          hder Δ' hcur hp' hsc' hu' hpa' (hheadUs Δ' hΔ')⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      obtain ⟨⟨r1, self1⟩, hht, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv hh hheadBel (hheadUs Δ hoA) hht
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs0
        exact .inr ⟨G1, .Err e1, self1, rfl, hp1, e1, rfl⟩
      | Ok t1 =>
        cases Result.ok_injective hs0
        obtain ⟨T_hd, ht1R, hscT, huT, hevT⟩ := hhtOut
        refine .inl ⟨G1, self1, t1, T_hd, rfl, hp1, ht1R, hscT, huT.trans hheadUs, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun Δ' hcur hΔ' => hevT Δ' hcur (hheadUs Δ' hΔ')
  rcases hs0Spec with ⟨G1, self1, t1, T_hd, rfl, hp1, ht1R, hscT, huT, hhdEv⟩ |
      ⟨G1, rErr, self1, rfl, hp1, err, rfl⟩
  · simp only [lift, bind_ok] at hcall
    obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s2, hloop, hcall⟩ := bind_eq_ok hcall
    have hndGet : self1.s.spines.val[sp.val]? = some nd := by
      have hg := vec_index_usize_eq hnd
      rw [cast_u32_usize_val] at hg; exact hg
    have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
    have hheadUs1 : UsableBy o (headOrigin G1 (EngineRd self1) h) := by
      rw [headOrigin_mono hp1.ext hp1.ghost (fun lid info hi0 => by
        obtain ⟨_, _, _, _, _, hsv0, _, _⟩ := hinv.localHead lid info hi0
        exact Option.isSome_iff_exists.mpr ⟨_, hsv0⟩) hh]
      exact hheadUs
    have hargUs1 : ∀ u ∈ vs, UsableBy o (G1.handles.val u) := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hkA : k < args.length := hforAll.length_eq ▸ hk
      have hru : ReadsVal (EngineRd en) (vs[k]'hk) (args[k]'hkA) :=
        forall₂_getElem hforAll k hk hkA
      rw [hp1.ghost.valOrigin hru]
      exact hargUs _ hu
    have htcBel : ∀ k, (CVal.neutral ch args).Below k → (TyCode.val T_hd).Below k := by
      intro k hk
      cases hk with | neutral h1 _ => exact hscT k (.neutral h1 (fun _ hm => nomatch hm))
    have hrec := hc.spine_type_loop hp1.inv (hh.mono hp1.ext) hcls
      (hsp.mono hp1.ext) (spineHandles_mono hp1.ext hbvs)
      ⟨nd, hndGet, cast_u32_usize_val nd.start, cast_u32_usize_val nd.len⟩
      (Nat.zero_le _) (.val ht1R) (hp1.sameD ▸ hbel) htcBel hoA
      hheadUs1 hargUs1 huT (huT Δ hoA) hloop
    have hrec' : ∃ G2, EnginePost W G1 Δ self1 en' G2 ∧
        match (generalizing := false) r with
        | .Err _ => True
        | .Ok outV =>
          ∃ τ T0, ReadsVal (EngineRd en') outV τ ∧
            ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy o (G2.handles.val outV) ∧
            TyEvalEv W G2.locals o (.val T_hd) T0 ∧
            (if check1 then ScopedEvidence W G2 o Δ.scope (.spine .full (.neutral ch []) T0 args τ)
             else Evidence W G2.locals o (.spine .io (.neutral ch []) T0 args τ)) := by
      cases s2 with
      | inl p =>
        cases Result.ok_injective hcall
        obtain ⟨G2, hp2, hrecOut⟩ := hrec
        refine ⟨G2, hp2, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok outV =>
          obtain ⟨τ, T0, h1, h2, h3, h4, h5⟩ := hrecOut
          exact ⟨τ, T0, h1, h2, h3, h4, by simpa [UScalar.ofNatCore_val_eq] using h5⟩
      | inr p =>
        cases Result.ok_injective hcall
        obtain ⟨G2, hp2, hrecOut⟩ := hrec
        refine ⟨G2, hp2, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok outV =>
          obtain ⟨τ, T0, h1, h2, h3, h4, h5⟩ := hrecOut
          exact ⟨τ, T0, h1, h2, h3, h4, by simpa [UScalar.ofNatCore_val_eq] using h5⟩
    obtain ⟨G2, hp2, hrecOut⟩ := hrec'
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok outV =>
      obtain ⟨τ, T0, houtR, hscτ, huτ, htyEv0, hspEv⟩ := hrecOut
      change T0 = T_hd at htyEv0
      subst T0
      refine ⟨τ, houtR, hscτ, huτ, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hhdEv hspEv ⊢
        intro Δ' hcur hΔ'
        exact .vNeutral (Evidence.mono_locals hp2.ghost.locals hhdEv Δ' hcur hΔ')
          (by simpa [CHead.bare] using hspEv Δ' hcur hΔ')
      | true =>
        simp only [↓reduceIte] at hhdEv hspEv ⊢
        obtain ⟨info1, hinfo1, hder1⟩ := hhdEv.mono hp2.ghost.locals hp2.ghost.scopes
        obtain ⟨info2, hinfo2, hder2⟩ := hspEv
        have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
        subst info1
        refine ⟨info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
        exact .vNeutral (hder1 Δ' hcur hp' hsc' hu' hpa' hΔ')
          (by simpa [CHead.bare] using hder2 Δ' hcur hp' hsc' hu' hpa' hΔ')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, trivial⟩

end Layered.Nbe.Physical
