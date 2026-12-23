import Layered.Nbe.Physical.PureHelpers
import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L016_1
import Layered.Nbe.Physical.CoreBodiesC2

/-!
# Batch C2 Group 1: Iota & Quotient Helper Step Theorems (`IotaHelpers`)

Proves all 13 helper `Proof.Core` step theorems for `iota` and `quot`:
- `k_constructor_step`
- `structure_eta_loop_step`, `structure_eta_step`
- `fields_are_proofs_closure_step`, `fields_are_proofs_step`
- `proof_only_structure_loop_step`, `proof_only_structure_step`
- `major_premise_loop_step`, `major_premise_step`
- `constructor_of_family_loop_step`, `constructor_of_family_step`
- `same_family_instance_loop_step`, `same_family_instance_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem origin_join_refines_of_parts {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) :
    (a.join b).Refines o := fun Δ' hΔ' =>
  (LocalOrigin.join_allows_refines (ha Δ' hΔ') (hb Δ' hΔ')).1

private theorem origin_joinList_refines_of_parts {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) :
    (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines_of_parts (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

private theorem origin_join_refines_left (o0 o1 : LocalOrigin) :
    o0.Refines (o0.join o1) := fun _ h => LocalOrigin.join_allows_left h

private theorem origin_join_refines_right_of_allows {Δ : Ctx} {o0 o1 : LocalOrigin}
    (h0 : o0.Allows Δ) (h1 : o1.Allows Δ) :
    o1.Refines (o0.join o1) := fun _ h =>
  LocalOrigin.join_allows_right h (fun c1 c2 hc1 hc2 => by
    rw [hc1] at h0; rw [hc2] at h1; exact h0.symm.trans h1)

private theorem usableBy_trans {o1 o2 o3 : LocalOrigin}
    (h12 : UsableBy o1 o2) (h23 : UsableBy o2 o3) : UsableBy o1 o3 :=
  fun Δ hΔ => h23 Δ (h12 Δ hΔ)

private theorem list_take_drop_cons {α : Type} {xs : List α} {i m : Nat}
    (him : i < m) (hm : m ≤ xs.length) :
    (xs.take m).drop i = xs[i]'(Nat.lt_of_lt_of_le him hm) :: (xs.take m).drop (i + 1) := by
  have hlt : i < (xs.take m).length := by simp [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlt, List.getElem_take]

private theorem list_take_drop_nil {α : Type} (xs : List α) (m : Nat) :
    (xs.take m).drop m = [] :=
  List.drop_eq_nil_of_le (by simp [List.length_take])

private theorem neutral_args_below {hd : CHead} {args : List CVal} {k : Nat}
    (h : (CVal.neutral hd args).Below k) : ∀ a ∈ args, a.Below k := by
  cases h with
  | neutral _ ha => exact ha

private theorem spineHandles_get {en : nbe.Engine} {sp : U32} {bvs : List nbe.V}
    {nd : nbe.Spine}
    (hsp : SpineHandles (EngineRd en) sp bvs)
    (hget : en.s.spines.val[sp.val]? = some nd) :
    nd.len.val = bvs.length ∧
    ∀ j < bvs.length, en.s.spine_args.val[nd.start.val + j]? = bvs[j]? := by
  obtain ⟨nd0, hnd0, hlen0, ha0⟩ := hsp
  change en.s.spines.val[sp.val]? = some nd0 at hnd0
  rw [hget] at hnd0; cases hnd0
  refine ⟨hlen0.symm, fun j hj => ?_⟩
  rw [ha0 j hj, List.getElem?_eq_getElem hj]

private theorem scopedEvidence_to_rescope {W G' o stamp f}
    (h : ScopedEvidence W G' o stamp f) :
    ∀ Δ' : Ctx, FrameCurrent Δ' G'.locals → o.Allows Δ' →
      ∃ ps sc u pa, Derives W (Δ'.rescope ps sc u pa) f := by
  obtain ⟨info, _, hder⟩ := h
  intro Δ' hcur hallow
  refine ⟨info.params, stamp, info.unsafe_, info.partial_, ?_⟩
  exact hder (Δ'.rescope info.params stamp info.unsafe_ info.partial_) hcur rfl rfl rfl rfl
    (by cases o <;> exact hallow)

private theorem forall₂_take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simp
    | succ n => exact List.Forall₂.cons hr (ih n)

private theorem forall₂_getElem_of_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {j : Nat} {x : α} (hj : j < xs.length) (hx : xs[j]? = some x) :
    R x (ys[j]'(h.length_eq ▸ hj)) := by
  rw [List.getElem?_eq_getElem hj] at hx
  cases hx
  exact (List.forall₂_iff_get.mp h).2 j hj (h.length_eq ▸ hj)

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

private theorem forall₂_mem_readsVal {R : Rd} {vs : List nbe.V} {vals : List CVal}
    (h : List.Forall₂ (ReadsVal R) vs vals) {u : nbe.V} (hu : u ∈ vs) :
    ∃ a, ReadsVal R u a := by
  induction h with
  | nil => cases hu
  | cons ha _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, ha⟩
    · exact ih hu'

private theorem decl_info_spec {W G Δ} {en : nbe.Engine} {vw : nbe.View} {n : U32} {d : env.Decl}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hd : env.Environment.get_opt en.env n = ok (some d)) :
    ∃ di, W.decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
      di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» :=
  hinv.world.decl vw n d hvw (by unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hd)

private theorem lvlsReads_mono {R R' : Rd} {l : nbe.List} {us : List Lvl}
    (h : R.LvlsReads l us) (hx : StoreExtends R R') : R'.LvlsReads l us := by
  obtain ⟨sl, hsl, hfor⟩ := h
  exact ⟨sl, hx.lists _ _ hsl, hfor.imp (fun _ _ hl => hl.mono hx.levels)⟩

private theorem range_next_cases {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter')) :
    (iter.«end».val ≤ iter.start.val ∧ o = none ∧ iter = iter') ∨
    (iter.start.val < iter.«end».val ∧ o = some iter.start ∧
      iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end») := by
  have hs := Leap.Refinement.Models.range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨hlt, ho, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, hi'⟩ := hs.2 hge
    exact .inl ⟨hge, ho, hi'.symm⟩

theorem enumerate_next_cases {α : Type}
    {iter iter' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)}
    {o : Option (Usize × α)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) iter = ok (o, iter')) :
    (iter.iter.slice.val.length ≤ iter.iter.i ∧ o = none) ∨
    (∃ hlt : iter.iter.i < iter.iter.slice.val.length,
      o = some (iter.count, iter.iter.slice.val[iter.iter.i]'hlt) ∧
      iter'.iter.slice = iter.iter.slice ∧
      iter'.iter.i = iter.iter.i + 1 ∧
      iter'.count.val = iter.count.val + 1) := by
  have hs := enumerate_slice_next_spec h
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · obtain ⟨x, hx, ho, hsl, hi, hc⟩ := hs.1 hlt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨hlt, ho, hsl, hi, hc⟩
  · have hge : iter.iter.slice.val.length ≤ iter.iter.i := Nat.le_of_not_lt hlt
    exact .inl ⟨hge, hs.2 hge⟩

private theorem view_is_pi_true {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_pi vw v = ok true) : IsPi a :=
  (view_is_pi_spec hvw hr h).mp rfl

/-! ### 1. `k_constructor` -/

theorem k_constructor_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    KConstructorSpec W (Proof.Core.k_constructor (Proof.Core.body fs)) := by
  unfold KConstructorSpec
  intro G Δ en en' induct params major m r hinv hRead hmB hmA h
  rw [Proof.Core.k_constructor.eq_body] at h
  core_opaque dsimp only [Proof.Core.k_constructor.body] at h
  obtain ⟨⟨r0, self1⟩, hvt, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hvtPost⟩ := ih.value_type hinv hRead hmB hmA hvt
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hvtPost⟩
  | Ok tyV =>
    obtain ⟨ty, htyR, htySc, htyU, htyEv⟩ := hvtPost
    obtain ⟨⟨r1, self2⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htyR (htySc _ (hp1.sameD.symm ▸ hmB)) (htyU Δ hmA) hwh
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hwhPost⟩
    | Ok tyW =>
      obtain ⟨ty', hty'R, hty'Sc, hty'U, hty'Ev⟩ := hwhPost
      have hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW) := by
        have h1 : G1.handles.val tyV = G2.handles.val tyV := by
          have := hp2.ghost.valOrigin (htyR)
          exact this.symm
        exact usableBy_trans htyU (h1 ▸ hty'U)
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      simp only [hvw, bind_ok] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
      cases v1 with
      | Neutral hd sp =>
        cases hd with
        | Const i ls ci =>
          by_cases hne : (i != induct) = true
          · dsimp only at h; rw [ite_eq_left hne] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
          · dsimp only at h; rw [ite_eq_right hne] at h
            have hiEq : i = induct := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
            -- Extract `ty' = .neutral (.const i us ci) targs` and spine handles
            cases hty'R with
            | neutral hsv' hhR hspR =>
              rw [hsv] at hsv'; cases hsv'
              cases hhR with
              | const hlvls =>
                rename_i targs us
                obtain ⟨bvs, hbvs, hforBvs⟩ := SpineHandles.of_reads hspR
                obtain ⟨_, hNeuU, _⟩ := hp2.inv.neuOrigin tyW (.Const i ls ci) sp bvs hsv hbvs
                obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                simp only [lift, bind_ok] at h
                have hi1Eq : i1.val = bvs.length := view_spine_len_spec hvw hbvs hi1
                by_cases hlt : UScalar.cast .Usize i1 < params
                · rw [ite_eq_left hlt] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp12, trivial⟩
                · rw [ite_eq_right hlt] at h
                  have hparamsLe : params.val ≤ bvs.length := by
                    have hnot : ¬ (UScalar.cast .Usize i1).val < params.val := by
                      rwa [UScalar.lt_equiv] at hlt
                    rw [cast_u32_usize_val, hi1Eq] at hnot; omega
                  obtain ⟨⟨r2, enD⟩, hr2, h⟩ := bind_eq_ok h
                  obtain ⟨hpD, hokD⟩ := hp2.inv.of_decl hr2
                  cases r2 with
                  | Err e =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G2, hp12.trans hpD, FailureIn.of_plain (engine_decl_err hr2)⟩
                  | Ok declI =>
                    obtain ⟨henD, hgetI⟩ := hokD declI rfl
                    subst enD
                    dsimp only [uncurry] at h
                    cases hkind : declI.kind with
                    | Inductive inp ini ctors rec nst all res idx isImp isK hasProj hasEta hasLarge =>
                      rw [hkind] at h
                      obtain ⟨oCtor, hoCtor, h⟩ := bind_eq_ok h
                      cases oCtor with
                      | none =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G2, hp12, trivial⟩
                      | some ctor =>
                        have hHead : ctors.val.head? = some ctor := by
                          have := slice_first_spec hoCtor
                          simpa [alloc.vec.Vec.deref] using this.symm
                        obtain ⟨di, hdi, _, _, hdiKind, _, _⟩ := decl_info_spec hp2.inv hvw hgetI
                        rw [hkind] at hdiKind
                        obtain ⟨⟨cV, self3⟩, hconst, h⟩ := bind_eq_ok h
                        obtain ⟨G3, cCls, hp3, hFitsC, hcR, hcO⟩ :=
                          Inv.of_constant hp2.inv hlvls hconst
                        have hp13 := hp12.trans hp3
                        obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
                        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
                        obtain ⟨typeArgs, hta, h⟩ := bind_eq_ok h
                        obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                        have hs1Val : s1.val = bvs :=
                          view_args_spec hvw2 (hbvs.mono hp3.ext) hs1
                        obtain ⟨hs2Val, _⟩ := slice_range_to_val hs2
                        have hs3Val : s3.val = bvs.take params.val := by
                          rw [smallvec_deref_val hs3, smallvec_from_slice_val hta, hs2Val, hs1Val]
                        have hforTake : List.Forall₂ (ReadsVal (EngineRd self3)) s3.val
                            (targs.take params.val) := by
                          rw [hs3Val]
                          exact forall₂_take (hforBvs.imp (fun _ _ hr => hr.mono hp3.ext)) params.val
                        have htargsB : ∀ k, m.Below k → ∀ a ∈ targs, a.Below k := fun k hk =>
                          neutral_args_below (hty'Sc k (htySc k hk))
                        have htakeB : ∀ a ∈ targs.take params.val, a.Below self3.d.val := fun a ha =>
                          htargsB self3.d.val (hp13.sameD.symm ▸ hmB) a (List.mem_of_mem_take ha)
                        have htakeU : ∀ u ∈ s3.val,
                            UsableBy (G.handles.val major) (G3.handles.val u) := fun u hu => by
                          rw [hs3Val] at hu
                          have huBvs := List.mem_of_mem_take hu
                          have huRead2 : ∃ a, ReadsVal (EngineRd self2) u a := by
                            obtain ⟨idx, hltIdx, hEq⟩ := List.mem_iff_getElem.mp huBvs
                            exact ⟨targs[idx]'(hforBvs.length_eq ▸ hltIdx),
                              hEq ▸ (List.forall₂_iff_get.mp hforBvs).2 idx hltIdx (hforBvs.length_eq ▸ hltIdx)⟩
                          obtain ⟨_, hru2⟩ := huRead2
                          have hG3u : G3.handles.val u = G2.handles.val u := hp3.ghost.valOrigin hru2
                          rw [hG3u]
                          exact usableBy_trans hty'U0 (hNeuU u huBvs)
                        have hcClosed : Closed (.neutral (.const ctor us cCls) []) := fun _ =>
                          .neutral .const (fun _ h => by cases h)
                        obtain ⟨⟨r3, self4⟩, ham, h⟩ := bind_eq_ok h
                        obtain ⟨G4, hp4, hamPost⟩ := ih.apply_many hp3.inv hcR hforTake (hcClosed _) htakeB
                          (by rw [hcO]; exact trivial)
                          (fun u hu => htakeU u hu Δ hmA) ham
                        have hp14 := hp13.trans hp4
                        cases r3 with
                        | Err e =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G4, hp14, hamPost⟩
                        | Ok val3 =>
                          obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := hamPost
                          have hJoinRef :
                              ((G3.handles.val cV).join (LocalOrigin.joinList (s3.val.map G3.handles.val))).Refines
                                (G.handles.val major) := by
                            rw [hcO, LocalOrigin.join_independent_left]
                            exact origin_joinList_refines_of_parts (fun o' ho' => by
                              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
                              exact htakeU u hu)
                          have hvcU0 : UsableBy (G.handles.val major) (G4.handles.val val3) :=
                            usableBy_trans hJoinRef hvcU
                          have hvcSc0 : ScopedBy m.Below vc := fun k hk =>
                            hvcSc k ⟨hcClosed k, fun a ha => htargsB k hk a (List.mem_of_mem_take ha)⟩
                          obtain ⟨⟨r4, self5⟩, hvt3, h⟩ := bind_eq_ok h
                          obtain ⟨G5, hp5, hvt3Post⟩ := ih.value_type hp4.inv hvcR
                            (hvcSc0 _ (hp14.sameD.symm ▸ hmB)) (hvcU0 Δ hmA) hvt3
                          have hp15 := hp14.trans hp5
                          cases r4 with
                          | Err e =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G5, hp15, hvt3Post⟩
                          | Ok val4 =>
                            obtain ⟨ct, hctR, hctSc, hctU, hctEv⟩ := hvt3Post
                            have hctU0 : UsableBy (G.handles.val major) (G5.handles.val val4) :=
                              usableBy_trans hvcU0 hctU
                            have hty'R5 : ReadsVal (EngineRd self5) tyW (.neutral (.const i us ci) targs) :=
                              (Reads.neutral hsv (.const hlvls) hspR).mono ((hp3.trans (hp4.trans hp5)).ext)
                            have hG5tyW : G5.handles.val tyW = G2.handles.val tyW :=
                              (hp3.trans (hp4.trans hp5)).ghost.valOrigin
                                (Reads.neutral hsv (.const hlvls) hspR)
                            have hty'U5 : UsableBy (G.handles.val major) (G5.handles.val tyW) :=
                              hG5tyW ▸ hty'U0
                            obtain ⟨⟨r5, self6⟩, hconv, h⟩ := bind_eq_ok h
                            obtain ⟨G6, hp6, hconvPost⟩ := ih.conv_types hp5.inv hctR hty'R5
                              (hctSc _ (hvcSc0 _ (hp15.sameD.symm ▸ hmB)))
                              (hty'Sc _ (htySc _ (hp15.sameD.symm ▸ hmB)))
                              (hctU0 Δ hmA) (hty'U5 Δ hmA) hconv
                            have hp16 := hp15.trans hp6
                            cases r5 with
                            | Err e =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G6, hp16, hconvPost⟩
                            | Ok eqB =>
                              cases eqB with
                              | false =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                exact ⟨G6, hp16, trivial⟩
                              | true =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                have hG6val3 : G6.handles.val val3 = G4.handles.val val3 :=
                                  (hp5.trans hp6).ghost.valOrigin hvcR
                                refine ⟨G6, hp16, vc, hvcR.mono (hp5.trans hp6).ext, hvcSc0,
                                  hG6val3 ▸ hvcU0, fun Δ' hcur hallow => ?_⟩
                                have h1 : Derives W Δ' (.vtype .io m ty) :=
                                  (htyEv.mono_locals (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))).ghost.locals)
                                    Δ' hcur hallow
                                have h2 : Derives W Δ' (.whnf ty (.neutral (.const i us ci) targs)) :=
                                  (hty'Ev.mono_locals (hp3.trans (hp4.trans (hp5.trans hp6))).ghost.locals)
                                    Δ' hcur (htyU Δ' hallow)
                                have h3 : Derives W Δ' (.applySpine (.neutral (.const ctor us cCls) []) (targs.take params.val) vc) :=
                                  (hvcEv.mono_locals (hp5.trans hp6).ghost.locals)
                                    Δ' hcur (hJoinRef Δ' hallow)
                                have h4 : Derives W Δ' (.vtype .io vc ct) :=
                                  (hctEv.mono_locals hp6.ghost.locals) Δ' hcur (hvcU0 Δ' hallow)
                                have hConvRef :
                                    ((G5.handles.val val4).join (G5.handles.val tyW)).Refines
                                      (G.handles.val major) :=
                                  origin_join_refines_of_parts hctU0 hty'U5
                                rcases hconvPost rfl Δ' hcur (hConvRef Δ' hallow) with hdirT | hdirF
                                · exact .kCtor (dir := true) h1 h2 hiEq (hforBvs.length_eq ▸ hparamsLe) hdi hdiKind
                                    hHead ⟨cCls, hFitsC, rfl⟩ h3 h4 (fun _ => hdirT) (fun h => by cases h)
                                · exact .kCtor (dir := false) h1 h2 hiEq (hforBvs.length_eq ▸ hparamsLe) hdi hdiKind
                                    hHead ⟨cCls, hFitsC, rfl⟩ h3 h4 (fun h => by cases h) (fun _ => hdirF)
                    | _ =>
                      rw [hkind] at h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12, trivial⟩
            | _ =>
              rename_i hsv'
              rw [hsv] at hsv'; cases hsv'
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩

/-! ### Twin replay of `k_constructor_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.k_constructor`. -/
noncomputable abbrev kConstructorMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.k_constructor.member

/-- `k_constructor_step` over the twin's pure member. -/
theorem k_constructor_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hValueType : ∀ q, AllReplies (LegalReply c own) q →
      ValueTypeSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (x1, x2)))
    (hWhnf : ∀ q, AllReplies (LegalReply c own) q →
      WhnfSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hApplyMany : ∀ q, AllReplies (LegalReply c own) q →
      ApplyManySpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many.index) q (x1, x2, x3)))
    (hConvTypes : ∀ q, AllReplies (LegalReply c own) q →
      ConvTypesSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (x1, x2, x3)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.decl en n = ok out)
    (hConstant : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {ctor : U32} {ls : nbe.List}
      {out : nbe.V × nbe.Engine} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant en ctor ls).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant en ctor ls).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.constant en ctor ls = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      KConstructorSpec W (fun en induct params major =>
        atCursor (fun x => (kConstructorMember x).evalWith cc (kConstructorMember x).entry) q
          (en, induct, params, major)) := by
  unfold KConstructorSpec
  intro q hleg G Δ en en' induct params major m r hinv hRead hmB hmA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [kConstructorMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.k_constructor.member.eq_body] at h
  obtain ⟨⟨r0, self1⟩, q2, hvtT, h⟩ := bind_call_ok h
  have hleg2 : AllReplies (LegalReply c own) q2 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtT
    exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hvtPost⟩ := (hValueType q hleg) hinv hRead hmB hmA (atCursor_of hvtT)
  dsimp only at h
  cases r0 with
  | Err e =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hvtPost⟩
  | Ok tyV =>
    simp only at h
    obtain ⟨ty, htyR, htySc, htyU, htyEv⟩ := hvtPost
    obtain ⟨⟨r1, self2⟩, q3, hwhT, h⟩ := bind_call_ok h
    have hleg3 : AllReplies (LegalReply c own) q3 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT
      exact allReplies_suffix hleg2
    obtain ⟨G2, hp2, hwhPost⟩ := (hWhnf q2 hleg2) hp1.inv htyR
      (htySc _ (hp1.sameD.symm ▸ hmB)) (htyU Δ hmA) (atCursor_of hwhT)
    have hp12 := hp1.trans hp2
    dsimp only at h
    cases r1 with
    | Err e =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hwhPost⟩
    | Ok tyW =>
      simp only at h
      obtain ⟨ty', hty'R, hty'Sc, hty'U, hty'Ev⟩ := hwhPost
      have hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW) := by
        have h1 : G1.handles.val tyV = G2.handles.val tyV := by
          have := hp2.ghost.valOrigin (htyR)
          exact this.symm
        exact usableBy_trans htyU (h1 ▸ hty'U)
      obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
      obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
      obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
      cases v1 with
      | Neutral hd sp =>
        cases hd with
        | Const i ls ci =>
          by_cases hne : (i != induct) = true
          · dsimp only at h
            replace h := (evalWith_dite_pos hne).symm.trans h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
          · dsimp only at h
            replace h := (evalWith_dite_neg hne).symm.trans h
            have hiEq : i = induct := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
            cases hty'R with
            | neutral hsv' hhR hspR =>
              rw [hsv] at hsv'
              cases hsv'
              cases hhR with
              | const hlvls =>
                rename_i targs us
                obtain ⟨bvs, hbvs, hforBvs⟩ := SpineHandles.of_reads hspR
                obtain ⟨_, hNeuU, _⟩ := hp2.inv.neuOrigin tyW (.Const i ls ci) sp bvs hsv hbvs
                obtain ⟨vwB, hvwB, h⟩ := bind_lift_ok h
                have hvwBv : vwB = vw := Result.ok_injective (hvwB.symm.trans hvw)
                obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
                rw [hvwBv] at hi1
                obtain ⟨j1, hj1, h⟩ := bind_lift_ok h
                have hj1v : UScalar.cast .Usize i1 = j1 := Result.ok_injective hj1
                have hi1Eq : i1.val = bvs.length := view_spine_len_spec hvw hbvs hi1
                by_cases hlt : j1 < params
                · replace h := (evalWith_dite_pos hlt).symm.trans h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp12, trivial⟩
                · replace h := (evalWith_dite_neg hlt).symm.trans h
                  have hparamsLe : params.val ≤ bvs.length := by
                    have hnot : ¬ j1.val < params.val := by
                      rwa [UScalar.lt_equiv] at hlt
                    rw [← hj1v, cast_u32_usize_val, hi1Eq] at hnot
                    omega
                  obtain ⟨⟨r2, enD⟩, q4, hr2T, h⟩ := bind_body_ok h
                  have hleg4 : AllReplies (LegalReply c own) q4 := by
                    obtain ⟨u, rfl⟩ := body_prefix _ _ hr2T
                    exact allReplies_suffix hleg3
                  have hr2 : nbe.Engine.decl self2 i = ok (r2, enD) := hDecl hp2.inv hr2T hleg3
                  obtain ⟨hpD, hokD⟩ := hp2.inv.of_decl hr2
                  dsimp only at h
                  cases r2 with
                  | Err e =>
                    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G2, hp12.trans hpD, FailureIn.of_plain (engine_decl_err hr2)⟩
                  | Ok declI =>
                    simp only at h
                    obtain ⟨henD, hgetI⟩ := hokD declI rfl
                    subst enD
                    cases hkind : declI.kind with
                    | Inductive inp ini ctors rec nst all res idx isImp isK hasProj hasEta hasLarge =>
                      rw [hkind] at h
                      obtain ⟨oCtor, hoCtor, h⟩ := bind_lift_ok h
                      cases oCtor with
                      | none =>
                        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G2, hp12, trivial⟩
                      | some ctor =>
                        have hHead : ctors.val.head? = some ctor := by
                          have := slice_first_spec hoCtor
                          simpa [alloc.vec.Vec.deref] using this.symm
                        obtain ⟨di, hdi, _, _, hdiKind, _, _⟩ := decl_info_spec hp2.inv hvw hgetI
                        rw [hkind] at hdiKind
                        obtain ⟨⟨cV, self3⟩, q5, hconstT, h⟩ := bind_body_ok h
                        have hleg5 : AllReplies (LegalReply c own) q5 := by
                          obtain ⟨u, rfl⟩ := body_prefix _ _ hconstT
                          exact allReplies_suffix hleg4
                        have hconst : nbe.Engine.constant self2 ctor ls = ok (cV, self3) :=
                          hConstant hp2.inv hconstT hleg4
                        obtain ⟨G3, cCls, hp3, hFitsC, hcR, hcO⟩ :=
                          Inv.of_constant hp2.inv hlvls hconst
                        have hp13 := hp12.trans hp3
                        obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
                        obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
                        obtain ⟨s2, hs2, h⟩ := bind_lift_ok h
                        obtain ⟨typeArgs, hta, h⟩ := bind_lift_ok h
                        obtain ⟨s3, hs3, h⟩ := bind_lift_ok h
                        have hs1Val : s1.val = bvs :=
                          view_args_spec hvw2 (hbvs.mono hp3.ext) hs1
                        obtain ⟨hs2Val, _⟩ := slice_range_to_val hs2
                        have hs3Val : s3.val = bvs.take params.val := by
                          rw [smallvec_deref_val hs3, smallvec_from_slice_val hta, hs2Val, hs1Val]
                        have hforTake : List.Forall₂ (ReadsVal (EngineRd self3)) s3.val
                            (targs.take params.val) := by
                          rw [hs3Val]
                          exact forall₂_take (hforBvs.imp (fun _ _ hr => hr.mono hp3.ext)) params.val
                        have htargsB : ∀ k, m.Below k → ∀ a ∈ targs, a.Below k := fun k hk =>
                          neutral_args_below (hty'Sc k (htySc k hk))
                        have htakeB : ∀ a ∈ targs.take params.val, a.Below self3.d.val := fun a ha =>
                          htargsB self3.d.val (hp13.sameD.symm ▸ hmB) a (List.mem_of_mem_take ha)
                        have htakeU : ∀ u ∈ s3.val,
                            UsableBy (G.handles.val major) (G3.handles.val u) := fun u hu => by
                          rw [hs3Val] at hu
                          have huBvs := List.mem_of_mem_take hu
                          have huRead2 : ∃ a, ReadsVal (EngineRd self2) u a := by
                            obtain ⟨idx, hltIdx, hEq⟩ := List.mem_iff_getElem.mp huBvs
                            exact ⟨targs[idx]'(hforBvs.length_eq ▸ hltIdx),
                              hEq ▸ (List.forall₂_iff_get.mp hforBvs).2 idx hltIdx (hforBvs.length_eq ▸ hltIdx)⟩
                          obtain ⟨_, hru2⟩ := huRead2
                          have hG3u : G3.handles.val u = G2.handles.val u := hp3.ghost.valOrigin hru2
                          rw [hG3u]
                          exact usableBy_trans hty'U0 (hNeuU u huBvs)
                        have hcClosed : Closed (.neutral (.const ctor us cCls) []) := fun _ =>
                          .neutral .const (fun _ h => by cases h)
                        obtain ⟨⟨r3, self4⟩, q6, hamT, h⟩ := bind_call_ok h
                        have hleg6 : AllReplies (LegalReply c own) q6 := by
                          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hamT
                          exact allReplies_suffix hleg5
                        obtain ⟨G4, hp4, hamPost⟩ := (hApplyMany q5 hleg5) hp3.inv hcR hforTake (hcClosed _) htakeB
                          (by rw [hcO]; exact trivial)
                          (fun u hu => htakeU u hu Δ hmA) (atCursor_of hamT)
                        have hp14 := hp13.trans hp4
                        dsimp only at h
                        cases r3 with
                        | Err e =>
                          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G4, hp14, hamPost⟩
                        | Ok val3 =>
                          simp only at h
                          obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := hamPost
                          have hJoinRef :
                              ((G3.handles.val cV).join (LocalOrigin.joinList (s3.val.map G3.handles.val))).Refines
                                (G.handles.val major) := by
                            rw [hcO, LocalOrigin.join_independent_left]
                            exact origin_joinList_refines_of_parts (fun o' ho' => by
                              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
                              exact htakeU u hu)
                          have hvcU0 : UsableBy (G.handles.val major) (G4.handles.val val3) :=
                            usableBy_trans hJoinRef hvcU
                          have hvcSc0 : ScopedBy m.Below vc := fun k hk =>
                            hvcSc k ⟨hcClosed k, fun a ha => htargsB k hk a (List.mem_of_mem_take ha)⟩
                          obtain ⟨⟨r4, self5⟩, q7, hvt3T, h⟩ := bind_call_ok h
                          have hleg7 : AllReplies (LegalReply c own) q7 := by
                            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvt3T
                            exact allReplies_suffix hleg6
                          obtain ⟨G5, hp5, hvt3Post⟩ := (hValueType q6 hleg6) hp4.inv hvcR
                            (hvcSc0 _ (hp14.sameD.symm ▸ hmB)) (hvcU0 Δ hmA) (atCursor_of hvt3T)
                          have hp15 := hp14.trans hp5
                          dsimp only at h
                          cases r4 with
                          | Err e =>
                            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G5, hp15, hvt3Post⟩
                          | Ok val4 =>
                            simp only at h
                            obtain ⟨ct, hctR, hctSc, hctU, hctEv⟩ := hvt3Post
                            have hctU0 : UsableBy (G.handles.val major) (G5.handles.val val4) :=
                              usableBy_trans hvcU0 hctU
                            have hty'R5 : ReadsVal (EngineRd self5) tyW (.neutral (.const i us ci) targs) :=
                              (Reads.neutral hsv (.const hlvls) hspR).mono ((hp3.trans (hp4.trans hp5)).ext)
                            have hG5tyW : G5.handles.val tyW = G2.handles.val tyW :=
                              (hp3.trans (hp4.trans hp5)).ghost.valOrigin
                                (Reads.neutral hsv (.const hlvls) hspR)
                            have hty'U5 : UsableBy (G.handles.val major) (G5.handles.val tyW) :=
                              hG5tyW ▸ hty'U0
                            obtain ⟨⟨r5, self6⟩, q8, hconvT, h⟩ := bind_call_ok h
                            have hleg8 : AllReplies (LegalReply c own) q8 := by
                              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconvT
                              exact allReplies_suffix hleg7
                            obtain ⟨G6, hp6, hconvPost⟩ := (hConvTypes q7 hleg7) hp5.inv hctR hty'R5
                              (hctSc _ (hvcSc0 _ (hp15.sameD.symm ▸ hmB)))
                              (hty'Sc _ (htySc _ (hp15.sameD.symm ▸ hmB)))
                              (hctU0 Δ hmA) (hty'U5 Δ hmA) (atCursor_of hconvT)
                            have hp16 := hp15.trans hp6
                            obtain ⟨hvl, -⟩ := MBody.evalWith_lift_ok h
                            cases r5 with
                            | Err e =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hvl)
                              exact ⟨G6, hp16, hconvPost⟩
                            | Ok eqB =>
                              cases eqB with
                              | false =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hvl)
                                exact ⟨G6, hp16, trivial⟩
                              | true =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hvl)
                                have hG6val3 : G6.handles.val val3 = G4.handles.val val3 :=
                                  (hp5.trans hp6).ghost.valOrigin hvcR
                                refine ⟨G6, hp16, vc, hvcR.mono (hp5.trans hp6).ext, hvcSc0,
                                  hG6val3 ▸ hvcU0, fun Δ' hcur hallow => ?_⟩
                                have h1 : Derives W Δ' (.vtype .io m ty) :=
                                  (htyEv.mono_locals (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))).ghost.locals)
                                    Δ' hcur hallow
                                have h2 : Derives W Δ' (.whnf ty (.neutral (.const i us ci) targs)) :=
                                  (hty'Ev.mono_locals (hp3.trans (hp4.trans (hp5.trans hp6))).ghost.locals)
                                    Δ' hcur (htyU Δ' hallow)
                                have h3 : Derives W Δ' (.applySpine (.neutral (.const ctor us cCls) []) (targs.take params.val) vc) :=
                                  (hvcEv.mono_locals (hp5.trans hp6).ghost.locals)
                                    Δ' hcur (hJoinRef Δ' hallow)
                                have h4 : Derives W Δ' (.vtype .io vc ct) :=
                                  (hctEv.mono_locals hp6.ghost.locals) Δ' hcur (hvcU0 Δ' hallow)
                                have hConvRef :
                                    ((G5.handles.val val4).join (G5.handles.val tyW)).Refines
                                      (G.handles.val major) :=
                                  origin_join_refines_of_parts hctU0 hty'U5
                                rcases hconvPost rfl Δ' hcur (hConvRef Δ' hallow) with hdirT | hdirF
                                · exact .kCtor (dir := true) h1 h2 hiEq (hforBvs.length_eq ▸ hparamsLe) hdi hdiKind
                                    hHead ⟨cCls, hFitsC, rfl⟩ h3 h4 (fun _ => hdirT) (fun h => by cases h)
                                · exact .kCtor (dir := false) h1 h2 hiEq (hforBvs.length_eq ▸ hparamsLe) hdi hdiKind
                                    hHead ⟨cCls, hFitsC, rfl⟩ h3 h4 (fun h => by cases h) (fun _ => hdirF)
                    | _ =>
                      rw [hkind] at h
                      dsimp only at h
                      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12, trivial⟩
            | _ =>
              rename_i hsv''
              rw [hsv] at hsv''
              cases hsv''
        | _ =>
          dsimp only at h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
      | _ =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩

private theorem cast_usize_u32_val {x : Usize} (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

/-! ### 2. `structure_eta_loop` and `structure_eta` -/

theorem structure_eta_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    StructureEtaLoopSpec W (Proof.Core.structure_eta_loop (Proof.Core.body fs)) := by
  unfold StructureEtaLoopSpec
  intro G Δ iter en induct major ctor_args m out hinv hRead hmB hmA hle hfit h
  rw [Proof.Core.structure_eta_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.structure_eta_loop.body] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    refine ⟨(fun _ _ hc => by cases hc), fun en' ca' hc => ?_⟩
    cases hc
    have hsub0 : iter.«end».val - iter.start.val = 0 := by omega
    refine ⟨G, [], [], EnginePost.refl hinv, by simp, .nil, hsub0.symm,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun j hj => by simp at hj)⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨⟨r, self1⟩, hproj, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hprojPost⟩ := ih.project hinv hRead hmB hmA hproj
    cases r with
    | Err e =>
      cases Result.ok_injective h
      refine ⟨fun res en' hc => ?_, (fun _ _ hc => by cases hc)⟩
      cases hc
      exact ⟨G1, e, rfl, hp1, hprojPost⟩
    | Ok pV =>
      obtain ⟨vp, hvpR, hvpSc, hvpU, hvpEv⟩ := hprojPost
      obtain ⟨ca1, hpush, h⟩ := bind_eq_ok h
      have hG1m : G1.handles.val major = G.handles.val major := hp1.ghost.valOrigin hRead
      have hrec := ih.structure_eta_loop hp1.inv (hRead.mono hp1.ext)
        (hp1.sameD.symm ▸ hmB) (hG1m ▸ hmA) (by rw [hiter1S, hiter1E]; omega) (hiter1E ▸ hfit) h
      refine ⟨fun res en' hc => ?_, fun en' ca' hc => ?_⟩
      · obtain ⟨G2, err, hres, hp2, hf2⟩ := hrec.1 res en' hc
        exact ⟨G2, err, hres, hp1.trans hp2, hf2⟩
      · obtain ⟨G2, projVs, projVals, hp2, hcaEq, hfor2, hlen2, hU2, hSc2, hEv2⟩ :=
          hrec.2 en' ca' hc
        have hp12 := hp1.trans hp2
        have hG2p : G2.handles.val pV = G1.handles.val pV := hp2.ghost.valOrigin hvpR
        refine ⟨G2, pV :: projVs, vp :: projVals, hp12, ?_,
          List.Forall₂.cons (hvpR.mono hp2.ext) hfor2, by simp [hlen2, hiter1S, hiter1E]; omega,
          fun v hv => ?_, fun a ha => ?_, fun j hj => ?_⟩
        · rw [hcaEq, smallvec_push_val_c2 hpush, List.append_assoc]; rfl
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact hG2p ▸ hvpU
          · exact hG1m ▸ hU2 v hv'
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact hvpSc
          · exact hSc2 a ha'
        · cases j with
          | zero =>
            have hcast : (UScalar.cast .U32 iter.start).val = iter.start.val :=
              cast_usize_u32_val (Nat.lt_of_lt_of_le hlt hfit)
            simpa [hcast] using hvpEv.mono_locals hp2.ghost.locals
          | succ j' =>
            have hj' : j' < projVals.length := by simpa using hj
            have hev := hEv2 j' hj'
            rw [hiter1S, hG1m] at hev
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hev

private def etaProjectionTest (head : nbe.Head) : Result Bool :=
  match head with
  | .Proj .. => ok true
  | _ => ok false

private theorem etaGrade_of_projection_test {en : nbe.Engine} {major : nbe.V} {m : CVal}
    {head : nbe.Head} {sp : U32} {isProj : Bool}
    (read : ReadsVal (EngineRd en) major m)
    (observed : (EngineRd en).slotVal major = some (.Neutral head sp))
    (tested : etaProjectionTest head = ok isProj) :
    m.EtaGrade (if isProj then .full else .io) := by
  cases read with
  | neutral hsv hh hsp =>
    rw [observed] at hsv
    cases hsv
    cases hh <;> cases Result.ok_injective tested <;> exact .inl ⟨_, _, rfl, rfl⟩
  | sort hsv | nat hsv _ | str hsv | byteArray hsv _ | lam hsv _ | pi hsv _ | lamType hsv _ _ | unused hsv =>
    rw [observed] at hsv
    cases hsv

private abbrev EtaTypingResult := (nbe.Engine × nbe.V) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)

private def etaTypingResult (r : core.result.Result nbe.V nbe.Fail) (en : nbe.Engine) : EtaTypingResult :=
  match r with
  | .Err _ => .inr (r, en)
  | .Ok ty => .inl (en, ty)

private def EtaTypingPost (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (major : nbe.V) (m : CVal) (state : EtaTypingResult) : Prop :=
  (∀ res en', state = .inr (res, en') →
    ∃ G' err, res = .Err err ∧ EnginePost W G Δ en en' G' ∧ FailureIn W G' Δ en' err) ∧
  (∀ en' tyV, state = .inl (en', tyV) →
    ∃ G' grade ty, EnginePost W G Δ en en' G' ∧
      m.EtaGrade grade ∧ ReadsVal (EngineRd en') tyV ty ∧ ScopedBy m.Below ty ∧
      UsableBy (G.handles.val major) (G'.handles.val tyV) ∧
      (∀ Δ' : Ctx, FrameCurrent Δ' G'.locals → (G.handles.val major).Allows Δ' →
        ∃ ps sc u pa, Derives W (Δ'.rescope ps sc u pa) (.vtype grade m ty)))

private theorem checked_type_etaTypingPost {W G Δ en en' major m r}
    {fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Fail) × nbe.Engine)}
    (grade : m.EtaGrade .full) (step : CheckedTypeSpec W fn)
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) major m)
    (hmB : m.Below en.d.val) (hmA : (G.handles.val major).Allows Δ)
    (run : fn en major = ok (r, en')) :
    EtaTypingPost W G Δ en major m (etaTypingResult r en') := by
  obtain ⟨G', post, result⟩ := step hinv hRead hmB hmA run
  cases r with
  | Err err =>
    exact ⟨(fun _ _ h => by cases h; exact ⟨G', err, rfl, post, result⟩), fun _ _ h => by cases h⟩
  | Ok tyV =>
    obtain ⟨ty, reads, scopeOK, usable, ev⟩ := result
    refine ⟨(fun _ _ h => by cases h), fun _ _ h => ?_⟩
    cases h
    exact ⟨G', .full, ty, post, grade, reads, scopeOK, usable, scopedEvidence_to_rescope ev⟩

private theorem value_type_etaTypingPost {W G Δ en en' major m r}
    {fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Fail) × nbe.Engine)}
    (grade : m.EtaGrade .io) (step : ValueTypeSpec W fn)
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) major m)
    (hmB : m.Below en.d.val) (hmA : (G.handles.val major).Allows Δ)
    (run : fn en major = ok (r, en')) :
    EtaTypingPost W G Δ en major m (etaTypingResult r en') := by
  obtain ⟨G', post, result⟩ := step hinv hRead hmB hmA run
  cases r with
  | Err err =>
    exact ⟨(fun _ _ h => by cases h; exact ⟨G', err, rfl, post, result⟩), fun _ _ h => by cases h⟩
  | Ok tyV =>
    obtain ⟨ty, reads, scopeOK, usable, ev⟩ := result
    refine ⟨(fun _ _ h => by cases h), fun _ _ h => ?_⟩
    cases h
    refine ⟨G', .io, ty, post, grade, reads, scopeOK, usable, fun Δ' hcur hallow => ?_⟩
    refine ⟨Δ'.params, Δ'.scope, Δ'.unsafe_, Δ'.partial_, ?_⟩
    have same : Δ'.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
      cases Δ'; rfl
    rw [same]
    exact ev Δ' hcur hallow

private theorem eta_spines_of_applySpine {W Δ m i params n start out} {targs projections : List CVal}
    (length : projections.length = n)
    (spine : Derives W Δ (.applySpine start (targs.take params ++ projections) out))
    (project : ∀ j (hj : j < projections.length),
      Derives W Δ (.project m i (0 + j) projections[j])) :
    ∃ middle, Derives W Δ (.applySpine start (targs.take params) middle) ∧
      Derives W Δ (.etaFields m i 0 n middle out) := by
  obtain ⟨middle, pre, suffix⟩ := Derives.applySpine_split_append spine
  refine ⟨middle, pre, ?_⟩
  have hn : 0 + projections.length = n := by simpa using length
  rw [← hn]
  exact Derives.etaFields_of_applySpine project suffix

private theorem rescopeEvidence_mono_locals {W T T' f} {o : LocalOrigin}
    (growth : LocalTable.Grows T T')
    (ev : ∀ Δ : Ctx, FrameCurrent Δ T → o.Allows Δ →
      ∃ ps sc u pa, Derives W (Δ.rescope ps sc u pa) f) :
    ∀ Δ : Ctx, FrameCurrent Δ T' → o.Allows Δ →
      ∃ ps sc u pa, Derives W (Δ.rescope ps sc u pa) f := by
  intro Δ current allowed
  let old := { Δ with locals := T Δ.context }
  have allowedOld : o.Allows old := by cases o <;> exact allowed
  obtain ⟨ps, sc, u, pa, deriv⟩ := ev old (fun _ => rfl) allowedOld
  have extendsLocals : LocalsExtends (T Δ.context) Δ.locals := fun i l h => by
    rw [current i]
    exact growth Δ.context i l h
  exact ⟨ps, sc, u, pa, deriv.mono_locals (L' := Δ.locals) extendsLocals⟩

private def EtaStepResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (i : U32) (major : nbe.V) (m : CVal) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok out => ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy m.Below b ∧
        UsableBy (G.handles.val major) (G'.handles.val out) ∧
        (b = m ∨ Evidence W G'.locals (G.handles.val major) (.structEta i m b))

private theorem eta_decline_result {W G Δ en en' i major m}
    (reads : ReadsVal (EngineRd en) major m)
    {enX Gx} {rX : core.result.Result nbe.V nbe.Fail}
    (post : EnginePost W G Δ en enX Gx)
    (returned : rX = .Ok major ∧ en' = enX) :
    EtaStepResult W G Δ en en' i major m rX := by
  obtain ⟨rfl, rfl⟩ := returned
  exact ⟨Gx, post, m, reads.mono post.ext, fun _ hk => hk,
    (post.ghost.valOrigin reads).symm ▸ (fun _ h => h), .inl rfl⟩

theorem structure_eta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    StructureEtaSpec W (Proof.Core.structure_eta (Proof.Core.body fs)) := by
  unfold StructureEtaSpec
  intro G Δ en en' induct major m r hinv hRead hmB hmA h
  rw [Proof.Core.structure_eta.eq_body] at h
  core_opaque dsimp only [Proof.Core.structure_eta.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsGrade :
      (∀ projected, s = .inl projected → m.EtaGrade (if projected then .full else .io)) ∧
      (∀ r0 en0, s = .inr (r0, en0) → r0 = .Ok major ∧ en0 = en) := by
    cases v1 with
    | Neutral majorHead majorSp =>
      obtain ⟨bProj, hbProj, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact ⟨(fun _ hc => by cases hc; exact etaGrade_of_projection_test hRead hsv hbProj),
        (fun _ _ hc => by cases hc)⟩
    | Str e =>
      cases Result.ok_injective hs
      refine ⟨fun _ hc => ?_, fun _ _ hc => by cases hc⟩
      cases hc
      cases hRead with
      | str hv => rw [hsv] at hv; cases hv; exact .inr ⟨.inl ⟨e, rfl⟩, rfl⟩
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv | nat hv _ | byteArray hv _ | unused hv =>
        rw [hsv] at hv; cases hv
    | ByteArray idx =>
      cases Result.ok_injective hs
      refine ⟨fun _ hc => ?_, fun _ _ hc => by cases hc⟩
      cases hc
      cases hRead with
      | byteArray hv _ => rw [hsv] at hv; cases hv; exact .inr ⟨.inr ⟨_, rfl⟩, rfl⟩
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv | nat hv _ | str hv | unused hv =>
        rw [hsv] at hv; cases hv
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Unused =>
      cases Result.ok_injective hs
      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩)⟩
  cases s with
  | inr p =>
    rcases p with ⟨r0, en0⟩
    obtain ⟨rfl, rfl⟩ := hsGrade.2 r0 en0 rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, m, hRead, fun _ hk => hk, fun _ h => h, .inl rfl⟩
  | inl bProj =>
    have hGrade := hsGrade.1 bProj rfl
    obtain ⟨vw0, hvw0, h⟩ := bind_eq_ok h
    have hvwEq : vw0 = vw := Result.ok_injective (hvw0.symm.trans hvw)
    subst vw0
    obtain ⟨bNonrec, hbNonrec, h⟩ := bind_eq_ok h
    cases bNonrec with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, m, hRead, fun _ hk => hk, fun _ h => h, .inl rfl⟩
    | true =>
      simp only [↓reduceIte] at h
      have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw induct hvw hbNonrec
      obtain ⟨sTy, hsTy, h⟩ := bind_eq_ok h
      have hTyStep : EtaTypingPost W G Δ en major m sTy := by
        cases bProj with
        | true =>
          simp only [↓reduceIte] at hsTy
          obtain ⟨⟨r0, self1⟩, hct, hsTy⟩ := bind_eq_ok hsTy
          have packed : ok (etaTypingResult r0 self1) = ok sTy := by
            cases r0 <;> exact hsTy
          rw [← Result.ok_injective packed]
          exact checked_type_etaTypingPost hGrade ih.checked_type hinv hRead hmB hmA hct
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hsTy
          obtain ⟨⟨r0, self1⟩, hvt, hsTy⟩ := bind_eq_ok hsTy
          have packed : ok (etaTypingResult r0 self1) = ok sTy := by
            cases r0 <;> exact hsTy
          rw [← Result.ok_injective packed]
          exact value_type_etaTypingPost hGrade ih.value_type hinv hRead hmB hmA hvt
      unfold EtaTypingPost at hTyStep
      cases sTy with
      | inr p =>
        rcases p with ⟨res1, en1⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, err, rfl, hp1, hf_hp1⟩ := hTyStep.1 _ _ rfl
        exact ⟨G1, hp1, hf_hp1⟩
      | inl p =>
        rcases p with ⟨self1, tyV⟩
        obtain ⟨G1, g, ty, hp1, hGrade, htyR, htySc, htyU, htyEv⟩ := hTyStep.2 self1 tyV rfl
        obtain ⟨⟨rWh, self2⟩, hwh, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htyR
          (htySc _ (hp1.sameD.symm ▸ hmB)) (htyU Δ hmA) hwh
        have hp12 := hp1.trans hp2
        cases rWh with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, hwhPost⟩
        | Ok tyW =>
          obtain ⟨ty', hty'R, hty'Sc, hty'U, hty'Ev⟩ := hwhPost
          have hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW) :=
            usableBy_trans htyU ((hp2.ghost.valOrigin htyR).symm ▸ hty'U)
          let hdecline2 := @eta_decline_result W G Δ en en' induct major m hRead
          obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
          obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
          obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
          cases v3 with
          | Neutral hd sp =>
            cases hd with
            | Const i ls ci =>
              by_cases hne : (i != induct) = true
              · dsimp only at h; rw [ite_eq_left hne] at h
                exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
              · dsimp only at h; rw [ite_eq_right hne] at h
                have hiEq : i = induct := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
                subst hiEq
                cases hty'R with
                | neutral hsv3' hhR hspR =>
                  rw [hsv3] at hsv3'; cases hsv3'
                  cases hhR with
                  | const hlvls =>
                    rename_i targs us
                    obtain ⟨bvs, hbvs, hforBvs⟩ := SpineHandles.of_reads hspR
                    obtain ⟨_, hNeuU, _⟩ := hp2.inv.neuOrigin tyW (.Const i ls ci) sp bvs hsv3 hbvs
                    obtain ⟨⟨rDecl, enD⟩, hrDecl, h⟩ := bind_eq_ok h
                    obtain ⟨hpD, hokD⟩ := hp2.inv.of_decl hrDecl
                    cases rDecl with
                    | Err e =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G2, hp12.trans hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
                    | Ok dInd =>
                      obtain ⟨henD, hgetInd⟩ := hokD dInd rfl
                      subst enD
                      dsimp only [uncurry] at h
                      cases hkind : dInd.kind with
                      | Inductive params ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge =>
                        rw [hkind] at h
                        obtain ⟨di, hdi, _, _, hdiKind, _, _⟩ := decl_info_spec hp2.inv hvw2 hgetInd
                        rw [hkind] at hdiKind
                        cases hasEta with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at h
                          exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
                        | true =>
                          simp only [↓reduceIte] at h
                          obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
                          have hctorAt : ctors.val[0]? = some ctor := vec_index_usize_eq hctor
                          obtain ⟨⟨rCtor, enC⟩, hrCtor, h⟩ := bind_eq_ok h
                          obtain ⟨hpC, hokC⟩ := hp2.inv.of_decl hrCtor
                          cases rCtor with
                          | Err e =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G2, hp12.trans hpC, FailureIn.of_plain (engine_decl_err hrCtor)⟩
                          | Ok dCtor =>
                            obtain ⟨henC, hgetCtor⟩ := hokC dCtor rfl
                            subst enC
                            dsimp only [uncurry] at h
                            cases hckind : dCtor.kind with
                            | Constructor cparent cparams fields =>
                              rw [hckind] at h
                              obtain ⟨cd, hcd, _, _, hcdKind, _, _⟩ :=
                                decl_info_spec hp2.inv hvw2 hgetCtor
                              rw [hckind] at hcdKind
                              obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
                              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                              simp only [lift, bind_ok] at h
                              have hi1Eq : i1.val = bvs.length :=
                                view_spine_len_spec hvw3 hbvs hi1
                              by_cases hneLen : (UScalar.cast .Usize i1 != params) = true
                              · rw [ite_eq_left hneLen] at h
                                exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
                              · rw [ite_eq_right hneLen] at h
                                have hparamsEq : bvs.length = params.val := by
                                  have heq : (UScalar.cast .Usize i1).val = params.val := by
                                    simpa [bne_iff_ne, UScalar.eq_equiv] using hneLen
                                  rw [cast_u32_usize_val, hi1Eq] at heq; exact heq
                                obtain ⟨⟨cV, self5⟩, hconst, h⟩ := bind_eq_ok h
                                obtain ⟨G5, cCls, hp5, hFitsC, hcR, hcO⟩ :=
                                  Inv.of_constant hp2.inv hlvls hconst
                                have hp15 := hp12.trans hp5
                                obtain ⟨i2, _, h⟩ := bind_eq_ok h
                                obtain ⟨ca0, hca0, h⟩ := bind_eq_ok h
                                obtain ⟨vw5, hvw5, h⟩ := bind_eq_ok h
                                obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                                obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
                                obtain ⟨ca1, hca1, h⟩ := bind_eq_ok h
                                have hs4Val : s4.val = bvs :=
                                  view_args_spec hvw5 (hbvs.mono hp5.ext) hs4
                                obtain ⟨hs5Val, _⟩ := slice_range_to_val hs5
                                have hca1Val : ca1.data.val = bvs.take params.val := by
                                  rw [smallvec_extend_from_slice_val hca1,
                                    smallvec_with_capacity_val_c2 hca0, List.nil_append,
                                    hs5Val, hs4Val]
                                have hG5m : G5.handles.val major = G.handles.val major :=
                                  hp15.ghost.valOrigin hRead
                                have hfitU32 : fields.val ≤ 2 ^ 32 :=
                                  hp5.inv.world.ctorFieldsFitU32 ctor cd cparent cparams fields hcd hcdKind
                                obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
                                have hloop := ih.structure_eta_loop hp5.inv
                                  (hRead.mono hp15.ext) (hp15.sameD.symm ▸ hmB)
                                  (hG5m ▸ hmA) (Nat.zero_le _) hfitU32 hs6
                                cases s6 with
                                | inr p1 =>
                                  rcases p1 with ⟨r1, en1⟩
                                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                  obtain ⟨G6, err, rfl, hp6, hf_hp6⟩ := hloop.1 _ _ rfl
                                  exact ⟨G6, hp15.trans hp6, hf_hp6⟩
                                | inl p1 =>
                                  rcases p1 with ⟨self6, ca2⟩
                                  obtain ⟨G6, projVs, projVals, hp6, hca2Val, hforProj, hlenProj,
                                    hProjU, hProjSc, hProjEv⟩ := hloop.2 self6 ca2 rfl
                                  have hp26 := hp5.trans hp6
                                  have hp16 := hp15.trans hp6
                                  obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                                  have hs7Val : s7.val = bvs.take params.val ++ projVs := by
                                    rw [smallvec_deref_val hs7, hca2Val, hca1Val]
                                  have hforPre6 : List.Forall₂ (ReadsVal (EngineRd self6))
                                      (bvs.take params.val) (targs.take params.val) :=
                                    forall₂_take (hforBvs.imp (fun _ _ hr => hr.mono hp26.ext)) params.val
                                  have hforAll : List.Forall₂ (ReadsVal (EngineRd self6)) s7.val
                                      (targs.take params.val ++ projVals) := by
                                    rw [hs7Val]
                                    exact forall₂_append hforPre6 hforProj
                                  have htargsB : ∀ k, m.Below k → ∀ a ∈ targs, a.Below k :=
                                    fun k hk => neutral_args_below (hty'Sc k (htySc k hk))
                                  have hallB : ∀ a ∈ targs.take params.val ++ projVals, a.Below self6.d.val := by
                                    intro a ha
                                    rcases List.mem_append.mp ha with h1 | h2
                                    · exact htargsB _ (hp16.sameD.symm ▸ hmB) a (List.mem_of_mem_take h1)
                                    · exact hProjSc a h2 _ (hp16.sameD.symm ▸ hmB)
                                  have hallU : ∀ u ∈ s7.val,
                                      UsableBy (G.handles.val major) (G6.handles.val u) := by
                                    intro u hu
                                    rw [hs7Val] at hu
                                    rcases List.mem_append.mp hu with h1 | h2
                                    · have huBvs := List.mem_of_mem_take h1
                                      obtain ⟨_, hru2⟩ := forall₂_mem_readsVal hforBvs huBvs
                                      rw [hp26.ghost.valOrigin hru2]
                                      exact usableBy_trans hty'U0 (hNeuU u huBvs)
                                    · exact hG5m ▸ hProjU u h2
                                  have hcClosed : Closed (.neutral (.const ctor us cCls) []) := fun _ =>
                                    .neutral .const (fun _ h => by cases h)
                                  have hG6c : G6.handles.val cV = .independent := by
                                    rw [hp6.ghost.valOrigin hcR, hcO]
                                  obtain ⟨G7, hp7, hamPost⟩ := ih.apply_many hp6.inv
                                    (hcR.mono hp6.ext) hforAll (hcClosed _) hallB
                                    (by rw [hG6c]; exact trivial)
                                    (fun u hu => hallU u hu Δ hmA) h
                                  have hp17 := hp16.trans hp7
                                  refine ⟨G7, hp17, ?_⟩
                                  cases r with
                                  | Err _ => exact hamPost
                                  | Ok outV =>
                                    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hamPost
                                    have hJoinRef :
                                        ((G6.handles.val cV).join (LocalOrigin.joinList (s7.val.map G6.handles.val))).Refines
                                          (G.handles.val major) := by
                                      rw [hG6c, LocalOrigin.join_independent_left]
                                      exact origin_joinList_refines_of_parts (fun o' ho' => by
                                        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
                                        exact hallU u hu)
                                    have hbSc0 : ScopedBy m.Below b := by
                                      intro k hk
                                      refine hbSc k ⟨hcClosed k, fun a ha => ?_⟩
                                      rcases List.mem_append.mp ha with h1 | h2
                                      · exact htargsB k hk a (List.mem_of_mem_take h1)
                                      · exact hProjSc a h2 k hk
                                    refine ⟨b, hbR, hbSc0, usableBy_trans hJoinRef hbU, .inr (fun Δ' hcur hallow => ?_)⟩
                                    have hAppAll : Derives W Δ'
                                        (.applySpine (.neutral (.const ctor us cCls) [])
                                          (targs.take params.val ++ projVals) b) :=
                                      hbEv Δ' hcur (hJoinRef Δ' hallow)
                                    obtain ⟨_, hAppPre, hEtaFields⟩ :=
                                      eta_spines_of_applySpine hlenProj hAppAll (fun j hj => by
                                        have hev := (hProjEv j hj).mono_locals hp7.ghost.locals
                                        rw [hG5m] at hev
                                        exact hev Δ' hcur hallow)
                                    have hloc17 : LocalTable.Grows G1.locals G7.locals :=
                                      (hp2.trans (hp26.trans hp7)).ghost.locals
                                    have hloc27 : LocalTable.Grows G2.locals G7.locals :=
                                      (hp26.trans hp7).ghost.locals
                                    obtain ⟨ps, sc, u, pa, htyDer⟩ :=
                                      rescopeEvidence_mono_locals hloc17 htyEv Δ' hcur hallow
                                    exact .structEta hNonrec hGrade htyDer
                                      ((hty'Ev.mono_locals hloc27) Δ' hcur (htyU Δ' hallow))
                                      hdi hdiKind hctorAt hcd hcdKind
                                      (hforBvs.length_eq ▸ hparamsEq) ⟨cCls, hFitsC, rfl⟩
                                      hAppPre hEtaFields
                            | _ =>
                              rw [hckind] at h
                              exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
                      | _ =>
                        rw [hkind] at h
                        exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
                | _ =>
                  rename_i hsv3'
                  rw [hsv3] at hsv3'; cases hsv3'
            | _ =>
              exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
          | _ =>
            exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)

/-! ### 5. `major_premise_loop` and `major_premise` -/

theorem major_premise_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    MajorPremiseLoopSpec W (Proof.Core.major_premise_loop (Proof.Core.body fs)) := by
  unfold MajorPremiseLoopSpec
  intro G Δ pre iter en n levels ty us preVals T o out
    hinv hlvls hSliceEq hCountEq hiLe hfor hpreB htyR hTB hoA htyU hpreU h
  rw [Proof.Core.major_premise_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.major_premise_loop.body] at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases enumerate_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1I, hiter1C⟩
  · have hiEq : iter.iter.i = pre.val.length := by rw [hSliceEq] at hge; omega
    have hdropNil : preVals.drop iter.iter.i = [] :=
      List.drop_eq_nil_of_le (by rw [← hfor.length_eq, hiEq])
    obtain ⟨⟨rWh, self1⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv htyR hTB (htyU Δ hoA) hwh
    cases rWh with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, hwhPost⟩)⟩
    | Ok pV =>
      obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
      cases bPi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨f, self2⟩, hmfe, h⟩ := bind_eq_ok h
        have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) pre.val preVals :=
          hfor.imp (fun _ _ hr => hr.mono hp1.ext)
        have hallow1 : ∀ u ∈ pre.val, (G1.handles.val u).Allows Δ := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
          rw [hp1.ghost.valOrigin hru]; exact hpreU u hu Δ hoA
        obtain ⟨G2, hp2, hf2⟩ := Inv.of_major_function_expected hp1.inv (lvlsReads_mono hlvls hp1.ext) hfor1 hallow1
          (fun a ha => hp1.sameD.symm ▸ hpreB a ha) hmfe
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G2, hp1.trans hp2, hf2⟩)⟩
      | true =>
        simp only [↓reduceIte] at h
        have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
        have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
        obtain ⟨⟨rDom, self2⟩, hdom, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hdomPost⟩ := ih.lam_domain hp1.inv hPR (.inr hIsPi)
          (hPSc _ (hp1.sameD.symm ▸ hTB)) (hPUo Δ hoA) hdom
        have hp12 := hp1.trans hp2
        cases Result.ok_injective h
        refine ⟨fun _ _ hc => ?_, (fun _ _ hc => by cases hc)⟩
        cases hc
        refine ⟨G2, hp12, ?_⟩
        cases rDom with
        | Err _ => exact hdomPost
        | Ok domV =>
          obtain ⟨D, hDR, hDSc, hDU, hDEv⟩ := hdomPost
          rw [hdropNil]
          refine ⟨T, P, D, hDR, fun k ⟨hTk, _⟩ => hDSc k (hPSc k hTk),
            usableBy_trans hPUo hDU,
            fun _ _ _ => .instManyNil,
            fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow),
            hIsPi,
            fun Δ' hcur hallow => hDEv Δ' hcur (hPUo Δ' hallow)⟩
  · have hltPre : iter.iter.i < pre.val.length := hSliceEq ▸ hlt
    have hltVals : iter.iter.i < preVals.length := hfor.length_eq ▸ hltPre
    let aV := iter.iter.slice.val[iter.iter.i]'hlt
    have haVEqPre : aV = pre.val[iter.iter.i]'hltPre := by
      simp only [aV]; grind
    have haVRead : ReadsVal (EngineRd en) aV (preVals[iter.iter.i]'hltVals) := by
      rw [haVEqPre]
      exact (List.forall₂_iff_get.mp hfor).2 iter.iter.i hltPre hltVals
    have haVMem : aV ∈ pre.val := by rw [haVEqPre]; exact List.getElem_mem hltPre
    have haValMem : preVals[iter.iter.i]'hltVals ∈ preVals := List.getElem_mem hltVals
    obtain ⟨⟨rWh, self1⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv htyR hTB (htyU Δ hoA) hwh
    cases rWh with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, hwhPost⟩)⟩
    | Ok pV =>
      obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
      cases bPi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨hs1Val, _⟩ := slice_range_to_val hs1
        obtain ⟨⟨f, self2⟩, hmfe, h⟩ := bind_eq_ok h
        have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) s1.val
            (preVals.take iter.count.val) := by
          rw [hs1Val]
          exact forall₂_take (hfor.imp (fun _ _ hr => hr.mono hp1.ext)) iter.count.val
        have hallow1 : ∀ u ∈ s1.val, (G1.handles.val u).Allows Δ := fun u hu => by
          rw [hs1Val] at hu
          have huPre := List.mem_of_mem_take hu
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor huPre
          rw [hp1.ghost.valOrigin hru]; exact hpreU u huPre Δ hoA
        obtain ⟨G2, hp2, hf2⟩ := Inv.of_major_function_expected hp1.inv (lvlsReads_mono hlvls hp1.ext) hfor1 hallow1
          (fun a ha => hp1.sameD.symm ▸ hpreB a (List.mem_of_mem_take ha)) hmfe
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G2, hp1.trans hp2, hf2⟩)⟩
      | true =>
        simp only [↓reduceIte] at h
        have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
        have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
        have haVU1 : UsableBy o (G1.handles.val aV) :=
          (hp1.ghost.valOrigin haVRead).symm ▸ hpreU aV haVMem
        obtain ⟨⟨rInst, self2⟩, hinst, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hinstPost⟩ := ih.instantiate hp1.inv hPR hIsPi
          (haVRead.mono hp1.ext) (hPSc _ (hp1.sameD.symm ▸ hTB))
          (hp1.sameD.symm ▸ hpreB _ haValMem) (hPUo Δ hoA) (haVU1 Δ hoA) hinst
        have hp12 := hp1.trans hp2
        cases rInst with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp12, hinstPost⟩)⟩
        | Ok val1 =>
          obtain ⟨T', hT'R, hT'Sc0, hT'U0, hT'Ev⟩ := hinstPost
          have hJoinRef : ((G1.handles.val pV).join (G1.handles.val aV)).Refines o :=
            origin_join_refines_of_parts hPUo haVU1
          have hT'Sc : ScopedBy (fun k => T.Below k ∧ (preVals[iter.iter.i]'hltVals).Below k) T' :=
            fun k ⟨hTk, haK⟩ => hT'Sc0 k ⟨hPSc k hTk, haK⟩
          have hT'U : UsableBy o (G2.handles.val val1) := usableBy_trans hJoinRef hT'U0
          have hWhEv : Evidence W G2.locals o (.whnf T P) :=
            fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow)
          have hInstEv : Evidence W G2.locals o (.inst P (preVals[iter.iter.i]'hltVals) T') :=
            fun Δ' hcur hallow => hT'Ev Δ' hcur (hJoinRef Δ' hallow)
          have hpreU2 : ∀ u ∈ pre.val, UsableBy o (G2.handles.val u) := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
            rw [hp12.ghost.valOrigin hru]; exact hpreU u hu
          have hrec := ih.major_premise_loop hp12.inv (lvlsReads_mono hlvls hp12.ext)
            (by rw [hiter1S]; exact hSliceEq) (by omega) (by omega)
            (hfor.imp (fun _ _ hr => hr.mono hp12.ext))
            (fun a ha => hp12.sameD.symm ▸ hpreB a ha)
            hT'R (hT'Sc _ ⟨hp12.sameD.symm ▸ hTB, hp12.sameD.symm ▸ hpreB _ haValMem⟩)
            hoA hT'U hpreU2 h
          have hcombine : ∀ res en',
              MajorPremiseLoopPost W G2 Δ self2 en' o T' (preVals.drop iter1.iter.i) res →
              MajorPremiseLoopPost W G Δ en en' o T (preVals.drop iter.iter.i) res := by
            intro res en' ⟨G3, hp3, hpost⟩
            have hp13 := hp12.trans hp3
            refine ⟨G3, hp13, ?_⟩
            cases res with
            | Err _ => exact hpost
            | Ok domV =>
              obtain ⟨Tf, P', D, hDR, hDSc, hDU, hMany, hWh', hPi', hDom'⟩ := hpost
              rw [hiter1I] at hDSc hMany
              have hDropCons : preVals.drop iter.iter.i =
                  (preVals[iter.iter.i]'hltVals) :: preVals.drop (iter.iter.i + 1) :=
                List.drop_eq_getElem_cons hltVals
              rw [hDropCons]
              refine ⟨Tf, P', D, hDR, ?_, hDU, fun Δ' hcur hallow => ?_, hWh', hPi', hDom'⟩
              · intro k ⟨hTk, hall⟩
                exact hDSc k ⟨hT'Sc k ⟨hTk, hall _ (List.mem_cons_self ..)⟩,
                  fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩
              · exact .instManyCons
                  ((hWhEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
                  hIsPi
                  ((hInstEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
                  (hMany Δ' hcur hallow)
          exact ⟨fun res en' hc => hcombine res en' (hrec.1 res en' hc),
            fun res en' hc => hcombine res en' (hrec.2 res en' hc)⟩

/-! ### Twin replay of `major_premise_loop_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.major_premise_loop`. -/
noncomputable abbrev majorPremiseLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise_loop.member

/-- `major_premise_loop_step` over the twin's pure member. -/
theorem major_premise_loop_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply c own) q →
      WhnfSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hLamDomain : ∀ q, AllReplies (LegalReply c own) q →
      LamDomainSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hInstantiate : ∀ q, AllReplies (LegalReply c own) q →
      InstantiateSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      MajorPremiseLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise_loop.index) q
          (x1, x2, x3, x4, x5, x6)))
    (hMajorFunctionExpected : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {levels : nbe.List}
      {args : Slice nbe.V} {out : nbe.Fail × nbe.Engine} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected en n levels args).entry q =
        ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.major_function_expected en n levels args = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      MajorPremiseLoopSpec W (fun pre iter en n levels ty =>
        atCursor (fun x => (majorPremiseLoopMember x).evalWith cc (majorPremiseLoopMember x).entry) q
          (pre, iter, en, n, levels, ty)) := by
  unfold MajorPremiseLoopSpec
  intro q hleg G Δ pre iter en n levels ty us preVals T o out
    hinv hlvls hSliceEq hCountEq hiLe hfor hpreB htyR hTB hoA htyU hpreU h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [majorPremiseLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise_loop.member.eq_body] at h
  simp only at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases enumerate_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1I, hiter1C⟩
  · have hiEq : iter.iter.i = pre.val.length := by rw [hSliceEq] at hge; omega
    have hdropNil : preVals.drop iter.iter.i = [] :=
      List.drop_eq_nil_of_le (by rw [← hfor.length_eq, hiEq])
    dsimp only at h
    obtain ⟨⟨rWh, self1⟩, q2, hwhT, h⟩ := bind_call_ok h
    have hleg2 : AllReplies (LegalReply c own) q2 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT
      exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hwhPost⟩ := (hWhnf q hleg) hinv htyR hTB (htyU Δ hoA) (atCursor_of hwhT)
    dsimp only at h
    cases rWh with
    | Err err =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, hwhPost⟩)⟩
    | Ok pV =>
      simp only at h
      obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
      obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_lift_ok h
      cases bPi with
      | false =>
        replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
        obtain ⟨⟨f, self2⟩, q3, hmfeT, h⟩ := bind_body_ok h
        have hmfe : nbe.Engine.major_function_expected self1 n levels pre = ok (f, self2) :=
          hMajorFunctionExpected hp1.inv hmfeT hleg2
        have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) pre.val preVals :=
          hfor.imp (fun _ _ hr => hr.mono hp1.ext)
        have hallow1 : ∀ u ∈ pre.val, (G1.handles.val u).Allows Δ := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
          rw [hp1.ghost.valOrigin hru]; exact hpreU u hu Δ hoA
        obtain ⟨G2, hp2, hf2⟩ := Inv.of_major_function_expected hp1.inv (lvlsReads_mono hlvls hp1.ext) hfor1 hallow1
          (fun a ha => hp1.sameD.symm ▸ hpreB a ha) hmfe
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G2, hp1.trans hp2, hf2⟩)⟩
      | true =>
        replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
        have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
        have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
        obtain ⟨⟨rDom, self2⟩, q3, hdomT, h⟩ := bind_call_ok h
        have hleg3 : AllReplies (LegalReply c own) q3 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomT
          exact allReplies_suffix hleg2
        obtain ⟨G2, hp2, hdomPost⟩ := (hLamDomain q2 hleg2) hp1.inv hPR (.inr hIsPi)
          (hPSc _ (hp1.sameD.symm ▸ hTB)) (hPUo Δ hoA) (atCursor_of hdomT)
        have hp12 := hp1.trans hp2
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        refine ⟨fun _ _ hc => ?_, (fun _ _ hc => by cases hc)⟩
        cases hc
        refine ⟨G2, hp12, ?_⟩
        cases rDom with
        | Err _ => exact hdomPost
        | Ok domV =>
          obtain ⟨D, hDR, hDSc, hDU, hDEv⟩ := hdomPost
          rw [hdropNil]
          refine ⟨T, P, D, hDR, fun k ⟨hTk, _⟩ => hDSc k (hPSc k hTk),
            usableBy_trans hPUo hDU,
            fun _ _ _ => .instManyNil,
            fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow),
            hIsPi,
            fun Δ' hcur hallow => hDEv Δ' hcur (hPUo Δ' hallow)⟩
  · have hltPre : iter.iter.i < pre.val.length := hSliceEq ▸ hlt
    have hltVals : iter.iter.i < preVals.length := hfor.length_eq ▸ hltPre
    let aV := iter.iter.slice.val[iter.iter.i]'hlt
    have haVEqPre : aV = pre.val[iter.iter.i]'hltPre := by
      simp only [aV]; grind
    have haVRead : ReadsVal (EngineRd en) aV (preVals[iter.iter.i]'hltVals) := by
      rw [haVEqPre]
      exact (List.forall₂_iff_get.mp hfor).2 iter.iter.i hltPre hltVals
    have haVMem : aV ∈ pre.val := by rw [haVEqPre]; exact List.getElem_mem hltPre
    have haValMem : preVals[iter.iter.i]'hltVals ∈ preVals := List.getElem_mem hltVals
    dsimp only at h
    obtain ⟨⟨rWh, self1⟩, q2, hwhT, h⟩ := bind_call_ok h
    have hleg2 : AllReplies (LegalReply c own) q2 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT
      exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hwhPost⟩ := (hWhnf q hleg) hinv htyR hTB (htyU Δ hoA) (atCursor_of hwhT)
    dsimp only at h
    cases rWh with
    | Err err =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, hwhPost⟩)⟩
    | Ok pV =>
      simp only at h
      obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
      obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
      obtain ⟨bPi, hbPi, h⟩ := bind_lift_ok h
      cases bPi with
      | false =>
        replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
        obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
        obtain ⟨hs1Val, _⟩ := slice_range_to_val hs1
        obtain ⟨⟨f, self2⟩, q3, hmfeT, h⟩ := bind_body_ok h
        have hmfe : nbe.Engine.major_function_expected self1 n levels s1 = ok (f, self2) :=
          hMajorFunctionExpected hp1.inv hmfeT hleg2
        have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) s1.val
            (preVals.take iter.count.val) := by
          rw [hs1Val]
          exact forall₂_take (hfor.imp (fun _ _ hr => hr.mono hp1.ext)) iter.count.val
        have hallow1 : ∀ u ∈ s1.val, (G1.handles.val u).Allows Δ := fun u hu => by
          rw [hs1Val] at hu
          have huPre := List.mem_of_mem_take hu
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor huPre
          rw [hp1.ghost.valOrigin hru]; exact hpreU u huPre Δ hoA
        obtain ⟨G2, hp2, hf2⟩ := Inv.of_major_function_expected hp1.inv (lvlsReads_mono hlvls hp1.ext) hfor1 hallow1
          (fun a ha => hp1.sameD.symm ▸ hpreB a (List.mem_of_mem_take ha)) hmfe
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G2, hp1.trans hp2, hf2⟩)⟩
      | true =>
        replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
        have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
        have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
        have haVU1 : UsableBy o (G1.handles.val aV) :=
          (hp1.ghost.valOrigin haVRead).symm ▸ hpreU aV haVMem
        obtain ⟨⟨rInst, self2⟩, q3, hinstT, h⟩ := bind_call_ok h
        have hleg3 : AllReplies (LegalReply c own) q3 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstT
          exact allReplies_suffix hleg2
        obtain ⟨G2, hp2, hinstPost⟩ := (hInstantiate q2 hleg2) hp1.inv hPR hIsPi
          (haVRead.mono hp1.ext) (hPSc _ (hp1.sameD.symm ▸ hTB))
          (hp1.sameD.symm ▸ hpreB _ haValMem) (hPUo Δ hoA) (haVU1 Δ hoA) (atCursor_of hinstT)
        have hp12 := hp1.trans hp2
        dsimp only at h
        cases rInst with
        | Err err =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          cases Result.ok_injective h
          exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G2, hp12, hinstPost⟩)⟩
        | Ok val1 =>
          simp only at h
          obtain ⟨T', hT'R, hT'Sc0, hT'U0, hT'Ev⟩ := hinstPost
          have hJoinRef : ((G1.handles.val pV).join (G1.handles.val aV)).Refines o :=
            origin_join_refines_of_parts hPUo haVU1
          have hT'Sc : ScopedBy (fun k => T.Below k ∧ (preVals[iter.iter.i]'hltVals).Below k) T' :=
            fun k ⟨hTk, haK⟩ => hT'Sc0 k ⟨hPSc k hTk, haK⟩
          have hT'U : UsableBy o (G2.handles.val val1) := usableBy_trans hJoinRef hT'U0
          have hWhEv : Evidence W G2.locals o (.whnf T P) :=
            fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow)
          have hInstEv : Evidence W G2.locals o (.inst P (preVals[iter.iter.i]'hltVals) T') :=
            fun Δ' hcur hallow => hT'Ev Δ' hcur (hJoinRef Δ' hallow)
          have hpreU2 : ∀ u ∈ pre.val, UsableBy o (G2.handles.val u) := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
            rw [hp12.ghost.valOrigin hru]; exact hpreU u hu
          have hrecT : cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise_loop.index
              (pre, iter1, self2, n, levels, val1) q3 = ok (out, rest) :=
            MBody.evalWith_call_ok h
          have hrec := (hLoop q3 hleg3) hp12.inv (lvlsReads_mono hlvls hp12.ext)
            (by rw [hiter1S]; exact hSliceEq) (by omega) (by omega)
            (hfor.imp (fun _ _ hr => hr.mono hp12.ext))
            (fun a ha => hp12.sameD.symm ▸ hpreB a ha)
            hT'R (hT'Sc _ ⟨hp12.sameD.symm ▸ hTB, hp12.sameD.symm ▸ hpreB _ haValMem⟩)
            hoA hT'U hpreU2 (atCursor_of hrecT)
          have hcombine : ∀ res en',
              MajorPremiseLoopPost W G2 Δ self2 en' o T' (preVals.drop iter1.iter.i) res →
              MajorPremiseLoopPost W G Δ en en' o T (preVals.drop iter.iter.i) res := by
            intro res en' ⟨G3, hp3, hpost⟩
            have hp13 := hp12.trans hp3
            refine ⟨G3, hp13, ?_⟩
            cases res with
            | Err _ => exact hpost
            | Ok domV =>
              obtain ⟨Tf, P', D, hDR, hDSc, hDU, hMany, hWh', hPi', hDom'⟩ := hpost
              rw [hiter1I] at hDSc hMany
              have hDropCons : preVals.drop iter.iter.i =
                  (preVals[iter.iter.i]'hltVals) :: preVals.drop (iter.iter.i + 1) :=
                List.drop_eq_getElem_cons hltVals
              rw [hDropCons]
              refine ⟨Tf, P', D, hDR, ?_, hDU, fun Δ' hcur hallow => ?_, hWh', hPi', hDom'⟩
              · intro k ⟨hTk, hall⟩
                exact hDSc k ⟨hT'Sc k ⟨hTk, hall _ (List.mem_cons_self ..)⟩,
                  fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩
              · exact .instManyCons
                  ((hWhEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
                  hIsPi
                  ((hInstEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
                  (hMany Δ' hcur hallow)
          exact ⟨fun res en' hc => hcombine res en' (hrec.1 res en' hc),
            fun res en' hc => hcombine res en' (hrec.2 res en' hc)⟩

theorem major_premise_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    MajorPremiseSpec W (Proof.Core.major_premise (Proof.Core.body fs)) := by
  unfold MajorPremiseSpec
  intro G Δ en en' n levels pre us preVals o r hinv hlvls hfor hpreB hoA hpreU h
  rw [Proof.Core.major_premise.eq_body] at h
  core_opaque dsimp only [Proof.Core.major_premise.body] at h
  obtain ⟨⟨rCt, self1⟩, hct, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hctPost⟩ := ih.const_type hinv hlvls hct
  cases rCt with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hctPost⟩
  | Ok ty0 =>
    obtain ⟨T0, hT0R, hT0Cl, hT0O, hT0Ev⟩ := hctPost
    obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
    obtain ⟨iter0, hiter0, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hit0
    cases Result.ok_injective hit0
    unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter0
    cases Result.ok_injective hiter0
    have hpreU1 : ∀ u ∈ pre.val, UsableBy o (G1.handles.val u) := fun u hu => by
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
      rw [hp1.ghost.valOrigin hru]; exact hpreU u hu
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    have hloop := ih.major_premise_loop (iter := { iter := { slice := pre, i := 0 }, count := 0#usize }) hp1.inv (lvlsReads_mono hlvls hp1.ext) rfl rfl (Nat.zero_le _)
      (hfor.imp (fun _ _ hr => hr.mono hp1.ext))
      (fun a ha => hp1.sameD.symm ▸ hpreB a ha) hT0R (hT0Cl _)
      hoA (by rw [hT0O]; exact fun _ _ => trivial) hpreU1 hs0
    have hfinish : ∀ {rX : core.result.Result nbe.V nbe.Fail},
        MajorPremiseLoopPost W G1 Δ self1 en' o T0 preVals rX →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match rX with
          | .Err f => FailureIn W G' Δ en' f
          | .Ok dom =>
            ∃ D, ReadsVal (EngineRd en') dom D ∧
              ScopedBy (fun k => ∀ a ∈ preVals, a.Below k) D ∧
              UsableBy o (G'.handles.val dom) ∧
              Evidence W G'.locals o (.majorPremise n us preVals D) := by
      intro rX ⟨G2, hp2, hpost⟩
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases rX with
      | Err _ => exact hpost
      | Ok domV =>
        obtain ⟨Tf, P, D, hDR, hDSc, hDU, hMany, hWh, hPi, hDom⟩ := hpost
        refine ⟨D, hDR, fun k hk => hDSc k ⟨hT0Cl k, hk⟩, hDU, fun Δ' hcur hallow => ?_⟩
        exact .majorPremise
          ((hT0Ev.mono_locals hp2.ghost.locals) Δ' hcur trivial)
          (hMany Δ' hcur hallow) (hWh Δ' hcur hallow) hPi (hDom Δ' hcur hallow)
    cases s0 with
    | inl p =>
      rcases p with ⟨r0, en0⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hfinish (by simpa using hloop.1 _ _ rfl)
    | inr p =>
      rcases p with ⟨r0, en0⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hfinish (by simpa using hloop.2 _ _ rfl)

/-! ### 6. `constructor_of_family_loop` and `constructor_of_family` -/

theorem constructor_of_family_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConstructorOfFamilyLoopSpec W (Proof.Core.constructor_of_family_loop (Proof.Core.body fs)) := by
  unfold ConstructorOfFamilyLoopSpec
  intro G Δ iter en cs es cVs eVs cArgs eArgs o out
    hinv hle hEndC hEndE hCArgs hEArgs hforC hforE hcB heB hoA hcU heU h
  rw [Proof.Core.constructor_of_family_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.constructor_of_family_loop.body] at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun en' hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil, list_take_drop_nil]
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .convArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨caV, hcaV, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨eaV, heaV, h⟩ := bind_eq_ok h
    have hltCVs : iter.start.val < cVs.length := Nat.lt_of_lt_of_le hlt hEndC
    have hltEVs : iter.start.val < eVs.length := Nat.lt_of_lt_of_le hlt hEndE
    have hi1Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
      (by rw [hCArgs iter.start.val hlt, List.getElem?_eq_getElem hltCVs])
    have hi2Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
      (by rw [hEArgs iter.start.val hlt, List.getElem?_eq_getElem hltEVs])
    have hltCArgs : iter.start.val < cArgs.length := hforC.length_eq ▸ hltCVs
    have hltEArgs : iter.start.val < eArgs.length := hforE.length_eq ▸ hltEVs
    have hcaEq : cVs[iter.start.val]? = some caV := by
      have hg := vec_index_usize_eq hcaV
      rw [hi1Val] at hg
      rw [← hCArgs iter.start.val hlt, hg]
    have heaEq : eVs[iter.start.val]? = some eaV := by
      have hg := vec_index_usize_eq heaV
      rw [hi2Val] at hg
      rw [← hEArgs iter.start.val hlt, hg]
    have hcaR : ReadsVal (EngineRd en) caV (cArgs[iter.start.val]'hltCArgs) :=
      forall₂_getElem_of_eq hforC hltCVs hcaEq
    have heaR : ReadsVal (EngineRd en) eaV (eArgs[iter.start.val]'hltEArgs) :=
      forall₂_getElem_of_eq hforE hltEVs heaEq
    have hcaMem : caV ∈ cVs := by
      rw [List.getElem?_eq_getElem hltCVs, Option.some.injEq] at hcaEq
      rw [← hcaEq]; exact List.getElem_mem hltCVs
    have heaMem : eaV ∈ eVs := by
      rw [List.getElem?_eq_getElem hltEVs, Option.some.injEq] at heaEq
      rw [← heaEq]; exact List.getElem_mem hltEVs
    obtain ⟨⟨rConv, self1⟩, hconv, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hconvPost⟩ := ih.conv_types hinv hcaR heaR
      (hcB _ (List.getElem_mem hltCArgs)) (heB _ (List.getElem_mem hltEArgs))
      (hcU caV hcaMem Δ hoA) (heU eaV heaMem Δ hoA) hconv
    dsimp only [uncurry] at h
    cases rConv with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h), (fun _ hf => by cases hf; exact hconvPost)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases Result.ok_injective h
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩)⟩
      | true =>
        simp only [↓reduceIte] at h
        have hCArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[cs.val + j]? = cVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < cVs.length := Nat.lt_of_lt_of_le hj' hEndC
          have hg0 := hCArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hEArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[es.val + j]? = eVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < eVs.length := Nat.lt_of_lt_of_le hj' hEndE
          have hg0 := hEArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hcU1 : ∀ u ∈ cVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforC hu
          rw [hp1.ghost.valOrigin hru]; exact hcU u hu
        have heU1 : ∀ u ∈ eVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
          rw [hp1.ghost.valOrigin hru]; exact heU u hu
        have hrec := ih.constructor_of_family_loop hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndC) (hiter1E ▸ hEndE) hCArgs1 hEArgs1
          (hforC.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforE.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hcB a ha) (fun a ha => hp1.sameD.symm ▸ heB a ha)
          hoA hcU1 heU1 h
        refine ⟨fun en' hc => ?_, fun res en' it' bk hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' hc
          have hp12 := hp1.trans hp2
          rw [hiter1E, hiter1S] at hEvRest
          rw [list_take_drop_cons hlt (hforC.length_eq ▸ hEndC),
              list_take_drop_cons hlt (hforE.length_eq ▸ hEndE)]
          have hJoinRef : ((G.handles.val caV).join (G.handles.val eaV)).Refines o :=
            origin_join_refines_of_parts (hcU caV hcaMem) (heU eaV heaMem)
          have hConv1 := hconvPost rfl
          refine ⟨G2, hp12, fun Δ' hcur hallow => ?_⟩
          rcases ConversionEvidence.mono_locals hp2.ghost.locals hConv1 Δ' hcur (hJoinRef Δ' hallow) with hdirT | hdirF
          · exact .convArgsCons (dir := true) (fun _ => hdirT) (fun h => by cases h) (hEvRest Δ' hcur hallow)
          · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => hdirF) (hEvRest Δ' hcur hallow)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 res en' it' bk hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

theorem constructor_of_family_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ConstructorOfFamilySpec W (Proof.Core.constructor_of_family (Proof.Core.body fs)) := by
  unfold ConstructorOfFamilySpec
  intro G Δ en en' induct levels sp params expected us cVs cArgs E o r
    hinv hlvls hspR hcVs hparamsLe hcB hER hEB hoA hEU hcU h
  rw [Proof.Core.constructor_of_family.eq_body] at h
  core_opaque dsimp only [Proof.Core.constructor_of_family.body] at h
  obtain ⟨⟨rWh, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv hER hEB (hEU Δ hoA) hwh
  cases rWh with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hwhPost⟩
  | Ok expW =>
    obtain ⟨E', hE'R, hE'Sc, hE'U, hE'Ev⟩ := hwhPost
    have hE'Uo : UsableBy o (G1.handles.val expW) := usableBy_trans hEU hE'U
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    simp only [hvw, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd esp =>
      cases hd with
      | Const en_ el cls =>
        by_cases hne : (en_ != induct) = true
        · dsimp only at h; rw [ite_eq_left hne] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, trivial⟩
        · dsimp only at h; rw [ite_eq_right hne] at h
          have henEq : en_ = induct := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
          subst en_
          cases hE'R with
          | neutral hsv' hhR hespR =>
            rw [hsv] at hsv'; cases hsv'
            cases hhR with
            | const helR =>
              rename_i iargs eus
              obtain ⟨eVs, heVs, hforE⟩ := SpineHandles.of_reads hespR
              obtain ⟨_, hNeuU, _⟩ := hp1.inv.neuOrigin expW (.Const induct el cls) esp eVs hsv heVs
              obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
              simp only [lift, bind_ok] at h
              have hiLenEq : iLen.val = eVs.length := view_spine_len_spec hvw heVs hiLen
              by_cases hlt : UScalar.cast .Usize iLen < params
              · rw [ite_eq_left hlt] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G1, hp1, trivial⟩
              · rw [ite_eq_right hlt] at h
                have hparamsLeE : params.val ≤ eVs.length := by
                  have hnot : ¬ (UScalar.cast .Usize iLen).val < params.val := by
                    rwa [UScalar.lt_equiv] at hlt
                  rw [cast_u32_usize_val, hiLenEq] at hnot; omega
                obtain ⟨⟨bEq, self2⟩, hleq, h⟩ := bind_eq_ok h
                obtain ⟨hp2, hUsEq⟩ := Inv.of_levels_eq hp1.inv (lvlsReads_mono hlvls hp1.ext) helR hleq
                let G2 := G1
                have hp12 := hp1.trans hp2
                cases bEq with
                | false =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp12, trivial⟩
                | true =>
                  have heusEq : us = eus := hUsEq rfl
                  subst heusEq
                  obtain ⟨cSpNode, hcSpNode, h⟩ := bind_eq_ok h
                  obtain ⟨eSpNode, heSpNode, h⟩ := bind_eq_ok h
                  have hcSpGet : self2.s.spines.val[sp.val]? = some cSpNode := by
                    have := vec_index_usize_eq hcSpNode; rwa [cast_u32_usize_val] at this
                  have heSpGet : self2.s.spines.val[esp.val]? = some eSpNode := by
                    have := vec_index_usize_eq heSpNode; rwa [cast_u32_usize_val] at this
                  have hforC0 : List.Forall₂ (ReadsVal (EngineRd en)) cVs cArgs := by
                    obtain ⟨cVs', hcVs', hfor'⟩ := SpineHandles.of_reads hspR
                    exact (SpineHandles.functional hcVs hcVs') ▸ hfor'
                  have hcVs2 := hcVs.mono hp12.ext
                  have heVs2 := heVs.mono hp2.ext
                  obtain ⟨_, hCArgs2⟩ := spineHandles_get hcVs2 hcSpGet
                  obtain ⟨_, hEArgs2⟩ := spineHandles_get heVs2 heSpGet
                  have hparamsLeC : params.val ≤ cVs.length := hforC0.length_eq ▸ hparamsLe
                  have hcU2 : ∀ u ∈ cVs, UsableBy o (G2.handles.val u) := fun u hu => by
                    obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforC0 hu
                    rw [hp12.ghost.valOrigin hru]; exact hcU u hu
                  have heU2 : ∀ u ∈ eVs, UsableBy o (G2.handles.val u) := fun u hu => by
                    obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
                    rw [hp2.ghost.valOrigin hru]; exact usableBy_trans hE'Uo (hNeuU u hu)
                  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
                  have hloop := ih.constructor_of_family_loop hp12.inv (Nat.zero_le _)
                    hparamsLeC hparamsLeE
                    (fun j hj => by
                      have := hCArgs2 j (Nat.lt_of_lt_of_le hj hparamsLeC)
                      simpa [cast_u32_usize_val] using this)
                    (fun j hj => by
                      have := hEArgs2 j (Nat.lt_of_lt_of_le hj hparamsLeE)
                      simpa [cast_u32_usize_val] using this)
                    (hforC0.imp (fun _ _ hr => hr.mono hp12.ext))
                    (hforE.imp (fun _ _ hr => hr.mono hp2.ext))
                    (fun a ha => hp12.sameD.symm ▸ hcB a ha)
                    (neutral_args_below (hE'Sc _ (hp12.sameD.symm ▸ hEB)))
                    hoA hcU2 heU2 hs2
                  cases s2 with
                  | inl enFinal =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hConvEv⟩ := hloop.1 enFinal rfl
                    have hp13 := hp12.trans hp3
                    refine ⟨G3, hp13, cls, iargs, ?_, hforE.length_eq ▸ hparamsLeE, by simpa using hConvEv⟩
                    exact fun Δ' hcur hallow =>
                      (hE'Ev.mono_locals (hp2.trans hp3).ghost.locals) Δ' hcur (hEU Δ' hallow)
                  | inr p =>
                    rcases p with ⟨r0, en0, it, bk⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hfalse, hferr⟩ := hloop.2 r0 en0 it bk rfl
                    refine ⟨G3, hp12.trans hp3, ?_⟩
                    cases r0 with
                    | Err _ => exact hferr _ rfl
                    | Ok b =>
                      have hb : b = false := hfalse b rfl
                      subst hb; trivial
          | _ =>
            rename_i hsv'
            rw [hsv] at hsv'; cases hsv'
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩

/-! ### Twin replay of `constructor_of_family_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.constructor_of_family`. -/
noncomputable abbrev constructorOfFamilyMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.member

/-- `constructor_of_family_step` over the twin's pure member. -/
theorem constructor_of_family_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply c own) q →
      WhnfSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      ConstructorOfFamilyLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family_loop.index) q
          (x1, x2, x3, x4)))
    (hLevelsEq : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {xs ys : nbe.List}
      {out : Bool × nbe.Engine} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en xs ys).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en xs ys).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.levels_eq en xs ys = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      ConstructorOfFamilySpec W (fun en induct levels sp params expected =>
        atCursor (fun x => (constructorOfFamilyMember x).evalWith cc (constructorOfFamilyMember x).entry) q
          (en, induct, levels, sp, params, expected)) := by
  unfold ConstructorOfFamilySpec
  intro q hleg G Δ en en' induct levels sp params expected us cVs cArgs E o r
    hinv hlvls hspR hcVs hparamsLe hcB hER hEB hoA hEU hcU h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [constructorOfFamilyMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family.member.eq_body] at h
  simp only at h
  obtain ⟨⟨rWh, self1⟩, q2, hwhT, h⟩ := bind_call_ok h
  have hleg2 : AllReplies (LegalReply c own) q2 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT
    exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhPost⟩ := (hWhnf q hleg) hinv hER hEB (hEU Δ hoA) (atCursor_of hwhT)
  dsimp only at h
  cases rWh with
  | Err e =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hwhPost⟩
  | Ok expW =>
    simp only at h
    obtain ⟨E', hE'R, hE'Sc, hE'U, hE'Ev⟩ := hwhPost
    have hE'Uo : UsableBy o (G1.handles.val expW) := usableBy_trans hEU hE'U
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd esp =>
      cases hd with
      | Const en_ el cls =>
        by_cases hne : (en_ != induct) = true
        · dsimp only at h
          replace h := (evalWith_dite_pos hne).symm.trans h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, trivial⟩
        · dsimp only at h
          replace h := (evalWith_dite_neg hne).symm.trans h
          have henEq : en_ = induct := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
          subst en_
          cases hE'R with
          | neutral hsv' hhR hespR =>
            rw [hsv] at hsv'
            cases hsv'
            cases hhR with
            | const helR =>
              rename_i iargs eus
              obtain ⟨eVs, heVs, hforE⟩ := SpineHandles.of_reads hespR
              obtain ⟨_, hNeuU, _⟩ := hp1.inv.neuOrigin expW (.Const induct el cls) esp eVs hsv heVs
              obtain ⟨vwB, hvwB, h⟩ := bind_lift_ok h
              have hvwBv : vwB = vw := Result.ok_injective (hvwB.symm.trans hvw)
              obtain ⟨iLen, hiLen, h⟩ := bind_lift_ok h
              rw [hvwBv] at hiLen
              obtain ⟨uLen, huLen, h⟩ := bind_lift_ok h
              have huLenv : UScalar.cast .Usize iLen = uLen := Result.ok_injective huLen
              have hiLenEq : iLen.val = eVs.length := view_spine_len_spec hvw heVs hiLen
              by_cases hlt : uLen < params
              · replace h := (evalWith_dite_pos hlt).symm.trans h
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G1, hp1, trivial⟩
              · replace h := (evalWith_dite_neg hlt).symm.trans h
                have hparamsLeE : params.val ≤ eVs.length := by
                  have hnot : ¬ uLen.val < params.val := by
                    rwa [UScalar.lt_equiv] at hlt
                  rw [← huLenv, cast_u32_usize_val, hiLenEq] at hnot
                  omega
                obtain ⟨⟨bEq, self2⟩, q3, hleqT, h⟩ := bind_body_ok h
                have hleg3 : AllReplies (LegalReply c own) q3 := by
                  obtain ⟨u, rfl⟩ := body_prefix _ _ hleqT
                  exact allReplies_suffix hleg2
                have hleq : nbe.Engine.levels_eq self1 levels el = ok (bEq, self2) :=
                  hLevelsEq hp1.inv hleqT hleg2
                obtain ⟨hp2, hUsEq⟩ := Inv.of_levels_eq hp1.inv (lvlsReads_mono hlvls hp1.ext) helR hleq
                let G2 := G1
                have hp12 := hp1.trans hp2
                dsimp only at h
                cases bEq with
                | false =>
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G2, hp12, trivial⟩
                | true =>
                  have heusEq : us = eus := hUsEq rfl
                  subst heusEq
                  obtain ⟨spU, hspU, h⟩ := bind_lift_ok h
                  obtain ⟨cSpNode, hcSpNode, h⟩ := bind_lift_ok h
                  obtain ⟨cStart, hcStart, h⟩ := bind_lift_ok h
                  obtain ⟨spU2, hspU2, h⟩ := bind_lift_ok h
                  obtain ⟨eSpNode, heSpNode, h⟩ := bind_lift_ok h
                  obtain ⟨eStart, heStart, h⟩ := bind_lift_ok h
                  have hcStartv : UScalar.cast .Usize cSpNode.start = cStart :=
                    Result.ok_injective hcStart
                  have heStartv : UScalar.cast .Usize eSpNode.start = eStart :=
                    Result.ok_injective heStart
                  have hspUv : spU.val = sp.val := by
                    rw [← Result.ok_injective hspU]; exact cast_u32_usize_val sp
                  have hespUv : spU2.val = esp.val := by
                    rw [← Result.ok_injective hspU2]; exact cast_u32_usize_val esp
                  have hcSpGet : self2.s.spines.val[sp.val]? = some cSpNode := by
                    rw [← hspUv]; exact vec_index_usize_eq hcSpNode
                  have heSpGet : self2.s.spines.val[esp.val]? = some eSpNode := by
                    rw [← hespUv]; exact vec_index_usize_eq heSpNode
                  have hforC0 : List.Forall₂ (ReadsVal (EngineRd en)) cVs cArgs := by
                    obtain ⟨cVs', hcVs', hfor'⟩ := SpineHandles.of_reads hspR
                    exact (SpineHandles.functional hcVs hcVs') ▸ hfor'
                  have hcVs2 := hcVs.mono hp12.ext
                  have heVs2 := heVs.mono hp2.ext
                  obtain ⟨_, hCArgs2⟩ := spineHandles_get hcVs2 hcSpGet
                  obtain ⟨_, hEArgs2⟩ := spineHandles_get heVs2 heSpGet
                  have hparamsLeC : params.val ≤ cVs.length := hforC0.length_eq ▸ hparamsLe
                  have hcU2 : ∀ u ∈ cVs, UsableBy o (G2.handles.val u) := fun u hu => by
                    obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforC0 hu
                    rw [hp12.ghost.valOrigin hru]; exact hcU u hu
                  have heU2 : ∀ u ∈ eVs, UsableBy o (G2.handles.val u) := fun u hu => by
                    obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
                    rw [hp2.ghost.valOrigin hru]; exact usableBy_trans hE'Uo (hNeuU u hu)
                  obtain ⟨s2, q4, hs2T, h⟩ := bind_call_ok h
                  have hloop := (hLoop q3 hleg3) hp12.inv (Nat.zero_le _)
                    hparamsLeC hparamsLeE
                    (fun j hj => by
                      have := hCArgs2 j (Nat.lt_of_lt_of_le hj hparamsLeC)
                      simpa [← hcStartv, cast_u32_usize_val] using this)
                    (fun j hj => by
                      have := hEArgs2 j (Nat.lt_of_lt_of_le hj hparamsLeE)
                      simpa [← heStartv, cast_u32_usize_val] using this)
                    (hforC0.imp (fun _ _ hr => hr.mono hp12.ext))
                    (hforE.imp (fun _ _ hr => hr.mono hp2.ext))
                    (fun a ha => hp12.sameD.symm ▸ hcB a ha)
                    (neutral_args_below (hE'Sc _ (hp12.sameD.symm ▸ hEB)))
                    hoA hcU2 heU2 (atCursor_of hs2T)
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  cases s2 with
                  | inl enFinal =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hConvEv⟩ := hloop.1 enFinal rfl
                    have hp13 := hp12.trans hp3
                    refine ⟨G3, hp13, cls, iargs, ?_, hforE.length_eq ▸ hparamsLeE, by simpa using hConvEv⟩
                    exact fun Δ' hcur hallow =>
                      (hE'Ev.mono_locals (hp2.trans hp3).ghost.locals) Δ' hcur (hEU Δ' hallow)
                  | inr p =>
                    rcases p with ⟨r0, en0, it, bk⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hfalse, hferr⟩ := hloop.2 r0 en0 it bk rfl
                    refine ⟨G3, hp12.trans hp3, ?_⟩
                    cases r0 with
                    | Err _ => exact hferr _ rfl
                    | Ok b =>
                      have hb : b = false := hfalse b rfl
                      subst hb; trivial
          | _ =>
            rename_i hsv''
            rw [hsv] at hsv''
            cases hsv''
      | _ =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
    | _ =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩

/-! ### 7. `same_family_instance_loop` and `same_family_instance` -/

theorem same_family_instance_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    SameFamilyLoopSpec W (Proof.Core.same_family_instance_loop (Proof.Core.body fs)) := by
  unfold SameFamilyLoopSpec
  intro G Δ iter en as_ es aVs eVs aArgs eArgs o out
    hinv hle hEndA hEndE hAArgs hEArgs hforA hforE haB heB hoA haU heU h
  rw [Proof.Core.same_family_instance_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.same_family_instance_loop.body] at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun en' hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil, list_take_drop_nil]
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .convArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨aV, haV, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨eV, heV, h⟩ := bind_eq_ok h
    have hltAVs : iter.start.val < aVs.length := Nat.lt_of_lt_of_le hlt hEndA
    have hltEVs : iter.start.val < eVs.length := Nat.lt_of_lt_of_le hlt hEndE
    have hi1Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
      (by rw [hAArgs iter.start.val hlt, List.getElem?_eq_getElem hltAVs])
    have hi2Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
      (by rw [hEArgs iter.start.val hlt, List.getElem?_eq_getElem hltEVs])
    have hltAArgs : iter.start.val < aArgs.length := hforA.length_eq ▸ hltAVs
    have hltEArgs : iter.start.val < eArgs.length := hforE.length_eq ▸ hltEVs
    have haEq : aVs[iter.start.val]? = some aV := by
      have hg := vec_index_usize_eq haV
      rw [hi1Val] at hg
      rw [← hAArgs iter.start.val hlt, hg]
    have heEq : eVs[iter.start.val]? = some eV := by
      have hg := vec_index_usize_eq heV
      rw [hi2Val] at hg
      rw [← hEArgs iter.start.val hlt, hg]
    have haR : ReadsVal (EngineRd en) aV (aArgs[iter.start.val]'hltAArgs) :=
      forall₂_getElem_of_eq hforA hltAVs haEq
    have heR : ReadsVal (EngineRd en) eV (eArgs[iter.start.val]'hltEArgs) :=
      forall₂_getElem_of_eq hforE hltEVs heEq
    have haMem : aV ∈ aVs := by
      rw [List.getElem?_eq_getElem hltAVs, Option.some.injEq] at haEq
      rw [← haEq]; exact List.getElem_mem hltAVs
    have heMem : eV ∈ eVs := by
      rw [List.getElem?_eq_getElem hltEVs, Option.some.injEq] at heEq
      rw [← heEq]; exact List.getElem_mem hltEVs
    obtain ⟨⟨rConv, self1⟩, hconv, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hconvPost⟩ := ih.conv_types hinv haR heR
      (haB _ (List.getElem_mem hltAArgs)) (heB _ (List.getElem_mem hltEArgs))
      (haU aV haMem Δ hoA) (heU eV heMem Δ hoA) hconv
    dsimp only [uncurry] at h
    cases rConv with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h), (fun _ hf => by cases hf; exact hconvPost)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases Result.ok_injective h
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩)⟩
      | true =>
        simp only [↓reduceIte] at h
        have hAArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[as_.val + j]? = aVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < aVs.length := Nat.lt_of_lt_of_le hj' hEndA
          have hg0 := hAArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hEArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[es.val + j]? = eVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < eVs.length := Nat.lt_of_lt_of_le hj' hEndE
          have hg0 := hEArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have haU1 : ∀ u ∈ aVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforA hu
          rw [hp1.ghost.valOrigin hru]; exact haU u hu
        have heU1 : ∀ u ∈ eVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
          rw [hp1.ghost.valOrigin hru]; exact heU u hu
        have hrec := ih.same_family_instance_loop hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndA) (hiter1E ▸ hEndE) hAArgs1 hEArgs1
          (hforA.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforE.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ haB a ha) (fun a ha => hp1.sameD.symm ▸ heB a ha)
          hoA haU1 heU1 h
        refine ⟨fun en' hc => ?_, fun res en' it' bk hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' hc
          have hp12 := hp1.trans hp2
          rw [hiter1E, hiter1S] at hEvRest
          rw [list_take_drop_cons hlt (hforA.length_eq ▸ hEndA),
              list_take_drop_cons hlt (hforE.length_eq ▸ hEndE)]
          have hJoinRef : ((G.handles.val aV).join (G.handles.val eV)).Refines o :=
            origin_join_refines_of_parts (haU aV haMem) (heU eV heMem)
          have hConv1 := hconvPost rfl
          refine ⟨G2, hp12, fun Δ' hcur hallow => ?_⟩
          rcases ConversionEvidence.mono_locals hp2.ghost.locals hConv1 Δ' hcur (hJoinRef Δ' hallow) with hdirT | hdirF
          · exact .convArgsCons (dir := true) (fun _ => hdirT) (fun h => by cases h) (hEvRest Δ' hcur hallow)
          · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => hdirF) (hEvRest Δ' hcur hallow)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 res en' it' bk hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

theorem same_family_instance_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    SameFamilySpec W (Proof.Core.same_family_instance (Proof.Core.body fs)) := by
  unfold SameFamilySpec
  intro G Δ en en' actual expected A E r hinv hAR hAB hAA hER hEB hEA h
  rw [Proof.Core.same_family_instance.eq_body] at h
  core_opaque dsimp only [Proof.Core.same_family_instance.body] at h
  obtain ⟨⟨r1, self1⟩, hwh1, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwh1Post⟩ := ih.whnf hinv hAR hAB hAA hwh1
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hwh1Post⟩
  | Ok actW =>
    obtain ⟨A', hA'R, hA'Sc, hA'U, hA'Ev⟩ := hwh1Post
    have hG1e : G1.handles.val expected = G.handles.val expected := hp1.ghost.valOrigin hER
    obtain ⟨⟨r2, self2⟩, hwh2, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hwh2Post⟩ := ih.whnf hp1.inv (hER.mono hp1.ext)
      (hp1.sameD.symm ▸ hEB) (hG1e ▸ hEA) hwh2
    have hp12 := hp1.trans hp2
    cases r2 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hwh2Post⟩
    | Ok expW =>
      obtain ⟨E', hE'R, hE'Sc, hE'U, hE'Ev⟩ := hwh2Post
      let o := (G.handles.val actual).join (G.handles.val expected)
      have hoA : o.Allows Δ := (LocalOrigin.join_allows_refines hAA hEA).1
      have hRefL : (G.handles.val actual).Refines o := origin_join_refines_left _ _
      have hRefR : (G.handles.val expected).Refines o := origin_join_refines_right_of_allows hAA hEA
      have hA'Uo : UsableBy o (G2.handles.val actW) := by
        rw [hp2.ghost.valOrigin hA'R]
        exact usableBy_trans hRefL hA'U
      have hE'Uo : UsableBy o (G2.handles.val expW) :=
        usableBy_trans hRefR (hG1e ▸ hE'U)
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      simp only [hvw, bind_ok] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      obtain ⟨_, _, _, hsv1⟩ := view_val_spec hvw hv1
      obtain ⟨_, _, _, hsv2⟩ := view_val_spec hvw hv2
      cases v1 with
      | Neutral hd1 asp =>
        cases v2 with
        | Neutral hd2 esp =>
          cases hd1 with
          | Const an al c1 =>
            cases hd2 with
            | Const en_ el c2 =>
              by_cases hne : (an != en_) = true
              · dsimp only at h; rw [ite_eq_left hne] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp12, trivial⟩
              · dsimp only at h; rw [ite_eq_right hne] at h
                have hanEq : an = en_ := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
                subst hanEq
                have hA'R2 := hA'R.mono hp2.ext
                cases hA'R2 with
                | neutral hsv1' hh1R haspR =>
                  rw [hsv1] at hsv1'; cases hsv1'
                  cases hh1R with
                  | const halR =>
                    rename_i aargs aus
                    cases hE'R with
                    | neutral hsv2' hh2R hespR =>
                      rw [hsv2] at hsv2'; cases hsv2'
                      cases hh2R with
                      | const helR =>
                        rename_i eargs eus
                        obtain ⟨aVs, haVs, hforA⟩ := SpineHandles.of_reads haspR
                        obtain ⟨eVs, heVs, hforE⟩ := SpineHandles.of_reads hespR
                        obtain ⟨_, hNeuAU, _⟩ := hp2.inv.neuOrigin actW (.Const an al c1) asp aVs hsv1 haVs
                        obtain ⟨_, hNeuEU, _⟩ := hp2.inv.neuOrigin expW (.Const an el c2) esp eVs hsv2 heVs
                        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                        have hi1Eq : i1.val = aVs.length := view_spine_len_spec hvw haVs hi1
                        have hi2Eq : i2.val = eVs.length := view_spine_len_spec hvw heVs hi2
                        by_cases hneLen : (i1 != i2) = true
                        · rw [ite_eq_left hneLen] at h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G2, hp12, trivial⟩
                        · rw [ite_eq_right hneLen] at h
                          have hlenEq : aVs.length = eVs.length := by
                            have : i1 = i2 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hneLen)
                            subst this; omega
                          obtain ⟨⟨bEq, self3⟩, hleq, h⟩ := bind_eq_ok h
                          obtain ⟨hp3, hUsEq⟩ := Inv.of_levels_eq hp2.inv halR helR hleq
                          let G3 := G2
                          have hp13 := hp12.trans hp3
                          cases bEq with
                          | false =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G3, hp13, trivial⟩
                          | true =>
                            have hausEq : aus = eus := hUsEq rfl
                            subst hausEq
                            obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                            cases Result.ok_injective hi2
                            obtain ⟨aSpNode, haSpNode, h⟩ := bind_eq_ok h
                            obtain ⟨as_, has_, h⟩ := bind_eq_ok h
                            cases Result.ok_injective has_
                            obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
                            cases Result.ok_injective hi3
                            obtain ⟨eSpNode, heSpNode, h⟩ := bind_eq_ok h
                            obtain ⟨es, hes, h⟩ := bind_eq_ok h
                            cases Result.ok_injective hes
                            obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
                            cases Result.ok_injective hi4
                            obtain ⟨aSpNode2, haSpNode2, h⟩ := bind_eq_ok h
                            obtain ⟨len, hlen, h⟩ := bind_eq_ok h
                            cases Result.ok_injective hlen
                            have haSpGet : self3.s.spines.val[asp.val]? = some aSpNode := by
                              have := vec_index_usize_eq haSpNode; rwa [cast_u32_usize_val] at this
                            have heSpGet : self3.s.spines.val[esp.val]? = some eSpNode := by
                              have := vec_index_usize_eq heSpNode; rwa [cast_u32_usize_val] at this
                            have haSpGet2 : self3.s.spines.val[asp.val]? = some aSpNode2 := by
                              have := vec_index_usize_eq haSpNode2; rwa [cast_u32_usize_val] at this
                            rw [haSpGet] at haSpGet2; cases haSpGet2
                            obtain ⟨haLen, hAArgs3⟩ := spineHandles_get (haVs.mono hp3.ext) haSpGet
                            obtain ⟨_, hEArgs3⟩ := spineHandles_get (heVs.mono hp3.ext) heSpGet
                            have haU3 : ∀ u ∈ aVs, UsableBy o (G3.handles.val u) := fun u hu => by
                              obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforA hu
                              rw [hp3.ghost.valOrigin hru]; exact usableBy_trans hA'Uo (hNeuAU u hu)
                            have heU3 : ∀ u ∈ eVs, UsableBy o (G3.handles.val u) := fun u hu => by
                              obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
                              rw [hp3.ghost.valOrigin hru]; exact usableBy_trans hE'Uo (hNeuEU u hu)
                            have hCastLen : (UScalar.cast .Usize aSpNode.len).val = aVs.length := by
                              rw [cast_u32_usize_val, haLen]
                            obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                            have hloop := ih.same_family_instance_loop hp3.inv (Nat.zero_le _)
                              (by dsimp only; omega) (by dsimp only; omega)
                              (fun j hj => by
                                have := hAArgs3 j (by dsimp only at hj; omega)
                                simpa [cast_u32_usize_val] using this)
                              (fun j hj => by
                                have := hEArgs3 j (by dsimp only at hj; omega)
                                simpa [cast_u32_usize_val] using this)
                              (hforA.imp (fun _ _ hr => hr.mono hp3.ext))
                              (hforE.imp (fun _ _ hr => hr.mono hp3.ext))
                              (neutral_args_below (hA'Sc _ (hp13.sameD.symm ▸ hAB)))
                              (neutral_args_below (hE'Sc _ (hp13.sameD.symm ▸ hEB)))
                              hoA haU3 heU3 hs3
                            cases s3 with
                            | inl enFinal =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              obtain ⟨G4, hp4, hConvEv⟩ := hloop.1 enFinal rfl
                              have hp14 := hp13.trans hp4
                              have hLenArgs : aargs.length = eargs.length := by
                                rw [← hforA.length_eq, ← hforE.length_eq, hlenEq]
                              have hTakeA : aargs.take aSpNode.len.val = aargs := by
                                rw [haLen, hforA.length_eq, List.take_length]
                              have hTakeE : eargs.take aSpNode.len.val = eargs := by
                                rw [haLen, hlenEq, hforE.length_eq, List.take_length]
                              refine ⟨G4, hp14, fun Δ' hcur hallow => ?_⟩
                              have hConvEv' : Derives W Δ' (.convArgs aargs eargs) := by
                                have := hConvEv Δ' hcur hallow
                                simpa [cast_u32_usize_val, hTakeA, hTakeE] using this
                              exact .sameFamily
                                ((hA'Ev.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals) Δ' hcur (hRefL Δ' hallow))
                                ((hE'Ev.mono_locals (hp3.trans hp4).ghost.locals) Δ' hcur (hG1e ▸ hRefR Δ' hallow))
                                hLenArgs hConvEv'
                            | inr p =>
                              rcases p with ⟨r0, en0, it, bk⟩
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              obtain ⟨G4, hp4, hfalse, hferr⟩ := hloop.2 r0 en0 it bk rfl
                              refine ⟨G4, hp13.trans hp4, ?_⟩
                              cases r0 with
                              | Err _ => exact hferr _ rfl
                              | Ok b =>
                                have hb : b = false := hfalse b rfl
                                subst hb; trivial
                    | _ =>
                      rename_i hsv2'
                      rw [hsv2] at hsv2'; cases hsv2'
                | _ =>
                  rename_i hsv1'
                  rw [hsv1] at hsv1'; cases hsv1'
            | _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, trivial⟩
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩

private noncomputable abbrev structureEtaMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.structure_eta.member

private theorem eta_apply_finish {W : World} {G G1 G2 G5 G6 G7 : Ghost} {Δ : Ctx}
    {en self1 self2 self5 self6 en' : nbe.Engine}
    {induct ctor : U32} {major tyV tyW cV : nbe.V} {m ty : CVal} {g : Grade} {us : List Lvl}
    {ci cCls : nbe.Class} {bvs projVs : List nbe.V} {targs projVals : List CVal}
    {s7 : Slice nbe.V} {di cd : DeclInfo}
    {params ni nst cparams fields : Usize} {ctors all : alloc.vec.Vec U32}
    {rec isImp isK hasProj hasLarge : Bool} {res idx cparent : U32}
    (hp2 : EnginePost W G1 Δ self1 self2 G2)
    (hp26 : EnginePost W G2 Δ self2 self6 G6)
    (hp16 : EnginePost W G Δ en self6 G6)
    (hp6 : EnginePost W G5 Δ self5 self6 G6)
    (hp7 : EnginePost W G6 Δ self6 en' G7)
    (hNonrec : NonrecStructure W induct)
    (hGrade : m.EtaGrade g)
    (hG5m : G5.handles.val major = G.handles.val major)
    (hcR : ReadsVal (EngineRd self5) cV (.neutral (.const ctor us cCls) []))
    (hcO : G5.handles.val cV = .independent)
    (hFitsC : W.ClassFits ctor cCls)
    (hs7Val : s7.val = bvs.take params.val ++ projVs)
    (hforBvs : List.Forall₂ (ReadsVal (EngineRd self2)) bvs targs)
    (hparamsEq : bvs.length = params.val)
    (hlenProj : projVals.length = fields.val)
    (hNeuU : ∀ u ∈ bvs, UsableBy (G2.handles.val tyW) (G2.handles.val u))
    (htySc : ScopedBy m.Below ty)
    (hty'Sc : ScopedBy ty.Below (.neutral (.const induct us ci) targs))
    (htyU : UsableBy (G.handles.val major) (G1.handles.val tyV))
    (hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW))
    (hProjU : ∀ u ∈ projVs, UsableBy (G5.handles.val major) (G6.handles.val u))
    (hProjSc : ∀ a ∈ projVals, ScopedBy m.Below a)
    (hProjEv : ∀ j (hj : j < projVals.length),
      Evidence W G6.locals (G5.handles.val major) (.project m induct (0 + j) (projVals[j]'hj)))
    (htyEv : ∀ Δ' : Ctx, FrameCurrent Δ' G1.locals → (G.handles.val major).Allows Δ' →
      ∃ ps sc u pa, Derives W (Δ'.rescope ps sc u pa) (.vtype g m ty))
    (hty'Ev : Evidence W G2.locals (G1.handles.val tyV) (.whnf ty (.neutral (.const induct us ci) targs)))
    (hdi : W.decl induct = some di)
    (hdiKind : di.kind = .Inductive params ni ctors rec nst all res idx isImp isK hasProj true hasLarge)
    (hctorAt : ctors.val[0]? = some ctor)
    (hcd : W.decl ctor = some cd)
    (hcdKind : cd.kind = .Constructor cparent cparams fields)
    (r : core.result.Result nbe.V nbe.Fail)
    (hamPost : match (generalizing := false) r with
      | .Err f => FailureIn W G7 Δ en' f
      | .Ok outV =>
        ∃ b, ReadsVal (EngineRd en') outV b ∧
          ScopedBy (fun k => CVal.Below k (.neutral (.const ctor us cCls) []) ∧
            ∀ a ∈ targs.take params.val ++ projVals, a.Below k) b ∧
          UsableBy ((G6.handles.val cV).join (LocalOrigin.joinList (s7.val.map G6.handles.val)))
            (G7.handles.val outV) ∧
          Evidence W G7.locals ((G6.handles.val cV).join (LocalOrigin.joinList (s7.val.map G6.handles.val)))
            (.applySpine (.neutral (.const ctor us cCls) []) (targs.take params.val ++ projVals) b)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok out =>
        ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy m.Below b ∧
          UsableBy (G.handles.val major) (G'.handles.val out) ∧
          (b = m ∨ Evidence W G'.locals (G.handles.val major) (.structEta induct m b)) := by
  have hp17 := hp16.trans hp7
  refine ⟨G7, hp17, ?_⟩
  cases r with
  | Err _ => exact hamPost
  | Ok outV =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hamPost
    have hcClosed : Closed (.neutral (.const ctor us cCls) []) := fun _ =>
      .neutral .const (fun _ h => by cases h)
    have hG6c : G6.handles.val cV = .independent := by
      rw [hp6.ghost.valOrigin hcR, hcO]
    have htargsB : ∀ k, m.Below k → ∀ a ∈ targs, a.Below k :=
      fun k hk => neutral_args_below (hty'Sc k (htySc k hk))
    have hallU : ∀ u ∈ s7.val, UsableBy (G.handles.val major) (G6.handles.val u) := by
      intro u hu
      rw [hs7Val] at hu
      rcases List.mem_append.mp hu with h1 | h2
      · have huBvs := List.mem_of_mem_take h1
        obtain ⟨_, hru2⟩ := forall₂_mem_readsVal hforBvs huBvs
        rw [hp26.ghost.valOrigin hru2]
        exact usableBy_trans hty'U0 (hNeuU u huBvs)
      · exact hG5m ▸ hProjU u h2
    have hJoinRef :
        ((G6.handles.val cV).join (LocalOrigin.joinList (s7.val.map G6.handles.val))).Refines
          (G.handles.val major) := by
      rw [hG6c, LocalOrigin.join_independent_left]
      exact origin_joinList_refines_of_parts (fun o' ho' => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'
        exact hallU u hu)
    have hbSc0 : ScopedBy m.Below b := by
      intro k hk
      refine hbSc k ⟨hcClosed k, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with h1 | h2
      · exact htargsB k hk a (List.mem_of_mem_take h1)
      · exact hProjSc a h2 k hk
    refine ⟨b, hbR, hbSc0, usableBy_trans hJoinRef hbU, .inr (fun Δ' hcur hallow => ?_)⟩
    have hAppAll : Derives W Δ'
        (.applySpine (.neutral (.const ctor us cCls) [])
          (targs.take params.val ++ projVals) b) :=
      hbEv Δ' hcur (hJoinRef Δ' hallow)
    obtain ⟨_, hAppPre, hEtaFields⟩ :=
      eta_spines_of_applySpine hlenProj hAppAll (fun j hj => by
        have hev := (hProjEv j hj).mono_locals hp7.ghost.locals
        rw [hG5m] at hev
        exact hev Δ' hcur hallow)
    have hloc17 : LocalTable.Grows G1.locals G7.locals :=
      (hp2.trans (hp26.trans hp7)).ghost.locals
    have hloc27 : LocalTable.Grows G2.locals G7.locals :=
      (hp26.trans hp7).ghost.locals
    obtain ⟨ps, sc, u, pa, htyDer⟩ :=
      rescopeEvidence_mono_locals hloc17 htyEv Δ' hcur hallow
    exact .structEta hNonrec hGrade htyDer
      ((hty'Ev.mono_locals hloc27) Δ' hcur (htyU Δ' hallow))
      hdi hdiKind hctorAt hcd hcdKind
      (hforBvs.length_eq ▸ hparamsEq) ⟨cCls, hFitsC, rfl⟩
      hAppPre hEtaFields

#decompose Leap.Host.Twin.Body.Kernel.nbe.Engine.structure_eta.member EtaT.split
  argArg 7 (lam 1 (argArg 7 (lam 1 (argArg 6 (full))))) => EtaT.grade

private theorem structure_eta_grade_spec
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    {q qS : Cursor pureSignature}
    {en : nbe.Engine} {induct : U32} {major : nbe.V} {m : CVal}
    {v1 : nbe.Val} {s : Bool ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hRead : ReadsVal (EngineRd en) major m)
    (hsv : (EngineRd en).slotVal major = some v1)
    (hs : (EtaT.grade (en, induct, major) v1).evalWith cc
      (EtaT.grade (en, induct, major) v1).entry q = ok (s, qS)) :
    qS = q ∧
    (∀ projected, s = .inl projected → m.EtaGrade (if projected then .full else .io)) ∧
    (∀ r0 en0, s = .inr (r0, en0) → r0 = .Ok major ∧ en0 = en) := by
  unfold EtaT.grade at hs
  dsimp only at hs
  obtain ⟨hs, hqEq⟩ := MBody.evalWith_lift_ok hs
  refine ⟨hqEq, ?_⟩
  cases v1 with
  | Neutral majorHead majorSp =>
    obtain ⟨bProj, hbProj, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    have hbProj' : etaProjectionTest majorHead = ok bProj := by
      cases majorHead <;> exact hbProj
    exact ⟨(fun _ hc => by cases hc; exact etaGrade_of_projection_test hRead hsv hbProj'),
      (fun _ _ hc => by cases hc)⟩
  | Str e =>
    cases Result.ok_injective hs
    refine ⟨fun _ hc => ?_, fun _ _ hc => by cases hc⟩
    cases hc
    cases hRead with
    | str hv => rw [hsv] at hv; cases hv; exact .inr ⟨.inl ⟨e, rfl⟩, rfl⟩
    | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv | nat hv _ | byteArray hv _ | unused hv =>
      rw [hsv] at hv; cases hv
  | ByteArray idx =>
    cases Result.ok_injective hs
    refine ⟨fun _ hc => ?_, fun _ _ hc => by cases hc⟩
    cases hc
    cases hRead with
    | byteArray hv _ => rw [hsv] at hv; cases hv; exact .inr ⟨.inr ⟨_, rfl⟩, rfl⟩
    | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv | nat hv _ | str hv | unused hv =>
      rw [hsv] at hv; cases hv
  | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | «Sort» _ | Nat _ | Unused =>
    cases Result.ok_injective hs
    exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩)⟩

/-- Replay the structure eta expansion and its early returns over the generated member. -/
theorem structure_eta_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hChecked : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      StructureEtaLoopSpec W (fun iter en n major args =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.structure_eta_loop.index) q (iter, en, n, major, args)))
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplyManySpec W (fun en v args =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.apply_many.index) q (en, v, args)))
    (hNonrecSrc : ∀ {G Δ en vw n q out}, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.View.nonrec_structure vw n) q = ok out →
        nbe.View.nonrec_structure vw n = ok out)
    (hDeclSrc : ∀ {G Δ en n q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.decl en n) q = ok out → nbe.Engine.decl en n = ok out)
    (hConstantSrc : ∀ {G Δ en n ls q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.constant en n ls) q = ok out → nbe.Engine.constant en n ls = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      StructureEtaSpec W (fun en n major =>
        atCursor (fun arg => (structureEtaMember arg).evalWith cc (structureEtaMember arg).entry)
          q (en, n, major)) := by
  intro q hq G Δ en en' induct major m r hinv hRead hmB hmA h
  obtain ⟨rest, h⟩ := of_atCursor h
  dsimp only [structureEtaMember] at h
  rw [EtaT.split] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, startRun⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s, qS, hs, startRun⟩ := MBody.evalWith_bind_ok startRun
  obtain ⟨rfl, hsGrade⟩ := structure_eta_grade_spec hRead hsv hs
  cases s with
  | inr p =>
    rcases p with ⟨r0, en0⟩
    obtain ⟨rfl, rfl⟩ := hsGrade.2 r0 en0 rfl
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok startRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, m, hRead, fun _ hk => hk, fun _ h => h, .inl rfl⟩
  | inl bProj =>
    have hGrade := hsGrade.1 bProj rfl
    obtain ⟨vw0, hvw0, startRun⟩ := bind_lift_ok startRun
    have hvwEq : vw0 = vw := Result.ok_injective (hvw0.symm.trans hvw)
    subst vw0
    obtain ⟨bNonrec, qN, nonrecRun, h⟩ := bind_body_ok startRun
    have hbNonrec := hNonrecSrc hinv hvw hq (bodyAt_of nonrecRun)
    have legalN : AllReplies (LegalReply cl own) qN := by
      obtain ⟨front, rfl⟩ := body_prefix _ _ nonrecRun
      exact allReplies_suffix hq
    cases bNonrec with
    | false =>
      replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, m, hRead, fun _ hk => hk, fun _ h => h, .inl rfl⟩
    | true =>
      replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
      have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw induct hvw hbNonrec
      obtain ⟨sTy, qTy, hsTy, h⟩ := MBody.evalWith_bind_ok h
      have legalTy : AllReplies (LegalReply cl own) qTy := by
        obtain ⟨front, rfl⟩ := member_prefix hpre _ _ hsTy
        exact allReplies_suffix legalN
      have hTyStep : EtaTypingPost W G Δ en major m sTy := by
        cases bProj with
        | true =>
          replace hsTy := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hsTy
          obtain ⟨⟨r0, self1⟩, _, hct, hsTy⟩ := bind_call_ok hsTy
          have packed : ok (etaTypingResult r0 self1) = ok sTy := by
            cases r0 <;> exact (MBody.evalWith_lift_ok hsTy).1
          rw [← Result.ok_injective packed]
          exact checked_type_etaTypingPost hGrade (hChecked qN legalN) hinv hRead hmB hmA (atCursor_of hct)
        | false =>
          replace hsTy := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hsTy
          obtain ⟨⟨r0, self1⟩, _, hvt, hsTy⟩ := bind_call_ok hsTy
          have packed : ok (etaTypingResult r0 self1) = ok sTy := by
            cases r0 <;> exact (MBody.evalWith_lift_ok hsTy).1
          rw [← Result.ok_injective packed]
          exact value_type_etaTypingPost hGrade (hValueType qN legalN) hinv hRead hmB hmA (atCursor_of hvt)
      unfold EtaTypingPost at hTyStep
      cases sTy with
      | inr p =>
        rcases p with ⟨res1, en1⟩
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, err, rfl, hp1, hf_hp1⟩ := hTyStep.1 _ _ rfl
        exact ⟨G1, hp1, hf_hp1⟩
      | inl p =>
        rcases p with ⟨self1, tyV⟩
        obtain ⟨G1, g, ty, hp1, hGrade, htyR, htySc, htyU, htyEv⟩ := hTyStep.2 self1 tyV rfl
        obtain ⟨⟨rWh, self2⟩, qWh, hwh, afterWhnf⟩ := bind_call_ok h
        have legalWh : AllReplies (LegalReply cl own) qWh := by
          obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hwh
          exact allReplies_suffix legalTy
        obtain ⟨G2, hp2, hwhPost⟩ := hWhnf qTy legalTy hp1.inv htyR
          (htySc _ (hp1.sameD.symm ▸ hmB)) (htyU Δ hmA) (atCursor_of hwh)
        have hp12 := hp1.trans hp2
        cases rWh with
        | Err e =>
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterWhnf
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, hwhPost⟩
        | Ok tyW =>
          obtain ⟨ty', hty'R, hty'Sc, hty'U, hty'Ev⟩ := hwhPost
          have hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW) :=
            usableBy_trans htyU ((hp2.ghost.valOrigin htyR).symm ▸ hty'U)
          let hdecline2 := @eta_decline_result W G Δ en en' induct major m hRead
          have hdeclineP : ∀ {q0},
              (MBody.lift (ok (core.result.Result.Ok major, self2)) :
                MBody pureSignature _ _ _ (core.result.Result nbe.V nbe.Fail × nbe.Engine)).evalWith cc
                (MBody.lift (ok (core.result.Result.Ok major, self2)) :
                  MBody pureSignature _ _ _ (core.result.Result nbe.V nbe.Fail × nbe.Engine)).entry q0 =
                ok ((r, en'), rest) →
              EtaStepResult W G Δ en en' induct major m r := fun h0 =>
            hdecline2 hp12 (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok h0).1).symm)
          obtain ⟨vw2, hvw2, afterWhnf⟩ := bind_lift_ok afterWhnf
          obtain ⟨v3, hv3, whnfView⟩ := bind_lift_ok afterWhnf
          obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
          cases v3 with
          | Neutral hd sp =>
            cases hd with
            | Const i ls ci =>
              by_cases hne : (i != induct) = true
              · replace whnfView := (evalWith_dite_pos hne).symm.trans whnfView
                obtain ⟨out, _⟩ := MBody.evalWith_lift_ok whnfView
                exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective out).symm)
              · replace whnfView := (evalWith_dite_neg hne).symm.trans whnfView
                have hiEq : i = induct := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
                subst induct
                cases hty'R with
                | neutral hsv3' hhR hspR =>
                  rw [hsv3] at hsv3'; cases hsv3'
                  cases hhR with
                  | const hlvls =>
                    rename_i targs us
                    obtain ⟨bvs, hbvs, hforBvs⟩ := SpineHandles.of_reads hspR
                    obtain ⟨_, hNeuU, _⟩ := hp2.inv.neuOrigin tyW (.Const i ls ci) sp bvs hsv3 hbvs
                    obtain ⟨⟨rDecl, enD⟩, qDecl, declRun, afterDecl⟩ := bind_body_ok whnfView
                    have hrDecl := hDeclSrc hp2.inv legalWh (bodyAt_of declRun)
                    have legalDecl : AllReplies (LegalReply cl own) qDecl := by
                      obtain ⟨front, rfl⟩ := body_prefix _ _ declRun
                      exact allReplies_suffix legalWh
                    obtain ⟨hpD, hokD⟩ := hp2.inv.of_decl hrDecl
                    cases rDecl with
                    | Err e =>
                      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterDecl
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
                      exact ⟨G2, hp12.trans hpD, FailureIn.of_plain (engine_decl_err hrDecl)⟩
                    | Ok dInd =>
                      obtain ⟨henD, hgetInd⟩ := hokD dInd rfl
                      subst enD
                      dsimp only at afterDecl
                      cases hkind : dInd.kind with
                      | Inductive params ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge =>
                        rw [hkind] at afterDecl
                        dsimp only at afterDecl
                        obtain ⟨di, hdi, _, _, hdiKind, _, _⟩ := decl_info_spec hp2.inv hvw2 hgetInd
                        rw [hkind] at hdiKind
                        cases hasEta with
                        | false =>
                          replace afterDecl := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans afterDecl
                          obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterDecl
                          exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective out).symm)
                        | true =>
                          replace afterDecl := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans afterDecl
                          obtain ⟨ctor, hctor, afterDecl⟩ := bind_lift_ok afterDecl
                          have hctorAt : ctors.val[0]? = some ctor := vec_index_usize_eq hctor
                          obtain ⟨⟨rCtor, enC⟩, qCtor, ctorRun, afterCtor⟩ := bind_body_ok afterDecl
                          have hrCtor := hDeclSrc hp2.inv legalDecl (bodyAt_of ctorRun)
                          have legalCtor : AllReplies (LegalReply cl own) qCtor := by
                            obtain ⟨front, rfl⟩ := body_prefix _ _ ctorRun
                            exact allReplies_suffix legalDecl
                          obtain ⟨hpC, hokC⟩ := hp2.inv.of_decl hrCtor
                          cases rCtor with
                          | Err e =>
                            obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterCtor
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
                            exact ⟨G2, hp12.trans hpC, FailureIn.of_plain (engine_decl_err hrCtor)⟩
                          | Ok dCtor =>
                            obtain ⟨henC, hgetCtor⟩ := hokC dCtor rfl
                            subst enC
                            dsimp only at afterCtor
                            cases hckind : dCtor.kind with
                            | Constructor cparent cparams fields =>
                              rw [hckind] at afterCtor
                              dsimp only at afterCtor
                              obtain ⟨cd, hcd, _, _, hcdKind, _, _⟩ :=
                                decl_info_spec hp2.inv hvw2 hgetCtor
                              rw [hckind] at hcdKind
                              obtain ⟨vw3, hvw3, afterCtor⟩ := bind_lift_ok afterCtor
                              obtain ⟨i1, hi1, afterCtor⟩ := bind_lift_ok afterCtor
                              obtain ⟨spLen, hspLen, afterCtor⟩ := bind_lift_ok afterCtor
                              have hspLenEq : spLen = UScalar.cast .Usize i1 := (Result.ok_injective hspLen).symm
                              subst hspLenEq
                              have hi1Eq : i1.val = bvs.length :=
                                view_spine_len_spec hvw3 hbvs hi1
                              by_cases hneLen : (UScalar.cast .Usize i1 != params) = true
                              · replace afterCtor := (evalWith_dite_pos hneLen).symm.trans afterCtor
                                obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterCtor
                                exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective out).symm)
                              · replace afterCtor := (evalWith_dite_neg hneLen).symm.trans afterCtor
                                have hparamsEq : bvs.length = params.val := by
                                  have heq : (UScalar.cast .Usize i1).val = params.val := by
                                    simpa [bne_iff_ne, UScalar.eq_equiv] using hneLen
                                  rw [cast_u32_usize_val, hi1Eq] at heq; exact heq
                                obtain ⟨⟨cV, self5⟩, qConst, constRun, h⟩ := bind_body_ok afterCtor
                                have hconst := hConstantSrc hp2.inv legalCtor (bodyAt_of constRun)
                                have legalConst : AllReplies (LegalReply cl own) qConst := by
                                  obtain ⟨front, rfl⟩ := body_prefix _ _ constRun
                                  exact allReplies_suffix legalCtor
                                obtain ⟨G5, cCls, hp5, hFitsC, hcR, hcO⟩ :=
                                  Inv.of_constant hp2.inv hlvls hconst
                                have hp15 := hp12.trans hp5
                                obtain ⟨i2, _, h⟩ := bind_lift_ok h
                                obtain ⟨ca0, hca0, h⟩ := bind_lift_ok h
                                obtain ⟨vw5, hvw5, h⟩ := bind_lift_ok h
                                obtain ⟨s4, hs4, h⟩ := bind_lift_ok h
                                obtain ⟨s5, hs5, h⟩ := bind_lift_ok h
                                obtain ⟨ca1, hca1, h⟩ := bind_lift_ok h
                                have hs4Val : s4.val = bvs :=
                                  view_args_spec hvw5 (hbvs.mono hp5.ext) hs4
                                obtain ⟨hs5Val, _⟩ := slice_range_to_val hs5
                                have hca1Val : ca1.data.val = bvs.take params.val := by
                                  rw [smallvec_extend_from_slice_val hca1,
                                    smallvec_with_capacity_val_c2 hca0, List.nil_append,
                                    hs5Val, hs4Val]
                                have hG5m : G5.handles.val major = G.handles.val major :=
                                  hp15.ghost.valOrigin hRead
                                have hfitU32 : fields.val ≤ 2 ^ 32 :=
                                  hp5.inv.world.ctorFieldsFitU32 ctor cd cparent cparams fields hcd hcdKind
                                obtain ⟨s6, qLoop, hs6, afterLoop⟩ := bind_call_ok h
                                have legalLoop : AllReplies (LegalReply cl own) qLoop := by
                                  obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hs6
                                  exact allReplies_suffix legalConst
                                have hloop := hLoop qConst legalConst hp5.inv
                                  (hRead.mono hp15.ext) (hp15.sameD.symm ▸ hmB)
                                  (hG5m ▸ hmA) (Nat.zero_le _) hfitU32 (atCursor_of hs6)
                                cases s6 with
                                | inr p1 =>
                                  rcases p1 with ⟨r1, en1⟩
                                  obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterLoop
                                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
                                  obtain ⟨G6, err, rfl, hp6, hf_hp6⟩ := hloop.1 _ _ rfl
                                  exact ⟨G6, hp15.trans hp6, hf_hp6⟩
                                | inl p1 =>
                                  rcases p1 with ⟨self6, ca2⟩
                                  obtain ⟨G6, projVs, projVals, hp6, hca2Val, hforProj, hlenProj,
                                    hProjU, hProjSc, hProjEv⟩ := hloop.2 self6 ca2 rfl
                                  have hp26 := hp5.trans hp6
                                  have hp16 := hp15.trans hp6
                                  obtain ⟨s7, hs7, h⟩ := bind_lift_ok afterLoop
                                  have hs7Val : s7.val = bvs.take params.val ++ projVs := by
                                    rw [smallvec_deref_val hs7, hca2Val, hca1Val]
                                  have hforPre6 : List.Forall₂ (ReadsVal (EngineRd self6))
                                      (bvs.take params.val) (targs.take params.val) :=
                                    forall₂_take (hforBvs.imp (fun _ _ hr => hr.mono hp26.ext)) params.val
                                  have hforAll : List.Forall₂ (ReadsVal (EngineRd self6)) s7.val
                                      (targs.take params.val ++ projVals) := by
                                    rw [hs7Val]
                                    exact forall₂_append hforPre6 hforProj
                                  have htargsB : ∀ k, m.Below k → ∀ a ∈ targs, a.Below k :=
                                    fun k hk => neutral_args_below (hty'Sc k (htySc k hk))
                                  have hallB : ∀ a ∈ targs.take params.val ++ projVals, a.Below self6.d.val := by
                                    intro a ha
                                    rcases List.mem_append.mp ha with h1 | h2
                                    · exact htargsB _ (hp16.sameD.symm ▸ hmB) a (List.mem_of_mem_take h1)
                                    · exact hProjSc a h2 _ (hp16.sameD.symm ▸ hmB)
                                  have hallU : ∀ u ∈ s7.val,
                                      UsableBy (G.handles.val major) (G6.handles.val u) := by
                                    intro u hu
                                    rw [hs7Val] at hu
                                    rcases List.mem_append.mp hu with h1 | h2
                                    · have huBvs := List.mem_of_mem_take h1
                                      obtain ⟨_, hru2⟩ := forall₂_mem_readsVal hforBvs huBvs
                                      rw [hp26.ghost.valOrigin hru2]
                                      exact usableBy_trans hty'U0 (hNeuU u huBvs)
                                    · exact hG5m ▸ hProjU u h2
                                  have hcClosed : Closed (.neutral (.const ctor us cCls) []) := fun _ =>
                                    .neutral .const (fun _ h => by cases h)
                                  have hG6c : G6.handles.val cV = .independent := by
                                    rw [hp6.ghost.valOrigin hcR, hcO]
                                  obtain ⟨G7, hp7, hamPost⟩ := hApply qLoop legalLoop hp6.inv
                                    (hcR.mono hp6.ext) hforAll (hcClosed _) hallB
                                    (by rw [hG6c]; exact trivial)
                                    (fun u hu => hallU u hu Δ hmA) (atCursor_of (MBody.evalWith_call_ok h))
                                  exact eta_apply_finish hp2 hp26 hp16 hp6 hp7 hNonrec hGrade hG5m hcR hcO
                                    hFitsC hs7Val hforBvs hparamsEq hlenProj hNeuU htySc hty'Sc htyU hty'U0
                                    hProjU hProjSc hProjEv htyEv hty'Ev hdi hdiKind hctorAt hcd hcdKind r hamPost
                            | _ =>
                              rw [hckind] at afterCtor
                              exact hdeclineP afterCtor
                      | _ =>
                        rw [hkind] at afterDecl
                        exact hdeclineP afterDecl
                | _ =>
                  rename_i hsv3'
                  rw [hsv3] at hsv3'; cases hsv3'
            | _ => exact hdeclineP whnfView
          | _ => exact hdeclineP whnfView

/-! ### Twin replay of `same_family_instance_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.same_family_instance`. -/
noncomputable abbrev sameFamilyInstanceMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.member

/-- `same_family_instance_step` over the twin's pure member. -/
theorem same_family_instance_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply c own) q →
      WhnfSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      SameFamilyLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance_loop.index) q
          (x1, x2, x3, x4)))
    (hLevelsEq : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {xs ys : nbe.List}
      {out : Bool × nbe.Engine} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en xs ys).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq en xs ys).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.levels_eq en xs ys = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      SameFamilySpec W (fun en actual expected =>
        atCursor (fun x => (sameFamilyInstanceMember x).evalWith cc (sameFamilyInstanceMember x).entry) q
          (en, actual, expected)) := by
  unfold SameFamilySpec
  intro q hleg G Δ en en' actual expected A E r hinv hAR hAB hAA hER hEB hEA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [sameFamilyInstanceMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance.member.eq_body] at h
  simp only at h
  obtain ⟨⟨r1, self1⟩, q2, hwh1T, h⟩ := bind_call_ok h
  have hleg2 : AllReplies (LegalReply c own) q2 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh1T
    exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwh1Post⟩ := (hWhnf q hleg) hinv hAR hAB hAA (atCursor_of hwh1T)
  dsimp only at h
  cases r1 with
  | Err e =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hwh1Post⟩
  | Ok actW =>
    simp only at h
    obtain ⟨A', hA'R, hA'Sc, hA'U, hA'Ev⟩ := hwh1Post
    have hG1e : G1.handles.val expected = G.handles.val expected := hp1.ghost.valOrigin hER
    obtain ⟨⟨r2, self2⟩, q3, hwh2T, h⟩ := bind_call_ok h
    have hleg3 : AllReplies (LegalReply c own) q3 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh2T
      exact allReplies_suffix hleg2
    obtain ⟨G2, hp2, hwh2Post⟩ := (hWhnf q2 hleg2) hp1.inv (hER.mono hp1.ext)
      (hp1.sameD.symm ▸ hEB) (hG1e ▸ hEA) (atCursor_of hwh2T)
    have hp12 := hp1.trans hp2
    dsimp only at h
    cases r2 with
    | Err e =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, hwh2Post⟩
    | Ok expW =>
      simp only at h
      obtain ⟨E', hE'R, hE'Sc, hE'U, hE'Ev⟩ := hwh2Post
      let o := (G.handles.val actual).join (G.handles.val expected)
      have hoA : o.Allows Δ := (LocalOrigin.join_allows_refines hAA hEA).1
      have hRefL : (G.handles.val actual).Refines o := origin_join_refines_left _ _
      have hRefR : (G.handles.val expected).Refines o := origin_join_refines_right_of_allows hAA hEA
      have hA'Uo : UsableBy o (G2.handles.val actW) := by
        rw [hp2.ghost.valOrigin hA'R]
        exact usableBy_trans hRefL hA'U
      have hE'Uo : UsableBy o (G2.handles.val expW) :=
        usableBy_trans hRefR (hG1e ▸ hE'U)
      obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
      obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
      obtain ⟨vwB, hvwB, h⟩ := bind_lift_ok h
      have hvwBv : vwB = vw := Result.ok_injective (hvwB.symm.trans hvw)
      obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
      rw [hvwBv] at hv2
      obtain ⟨_, _, _, hsv1⟩ := view_val_spec hvw hv1
      obtain ⟨_, _, _, hsv2⟩ := view_val_spec hvw hv2
      cases v1 with
      | Neutral hd1 asp =>
        cases v2 with
        | Neutral hd2 esp =>
          cases hd1 with
          | Const an al c1 =>
            cases hd2 with
            | Const en_ el c2 =>
              by_cases hne : (an != en_) = true
              · dsimp only at h
                replace h := (evalWith_dite_pos hne).symm.trans h
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp12, trivial⟩
              · dsimp only at h
                replace h := (evalWith_dite_neg hne).symm.trans h
                have hanEq : an = en_ := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
                subst en_
                have hA'R2 := hA'R.mono hp2.ext
                cases hA'R2 with
                | neutral hsv1' hh1R haspR =>
                  rw [hsv1] at hsv1'
                  cases hsv1'
                  cases hh1R with
                  | const halR =>
                    rename_i aargs aus
                    cases hE'R with
                    | neutral hsv2' hh2R hespR =>
                      rw [hsv2] at hsv2'
                      cases hsv2'
                      cases hh2R with
                      | const helR =>
                        rename_i eargs eus
                        obtain ⟨aVs, haVs, hforA⟩ := SpineHandles.of_reads haspR
                        obtain ⟨eVs, heVs, hforE⟩ := SpineHandles.of_reads hespR
                        obtain ⟨_, hNeuAU, _⟩ := hp2.inv.neuOrigin actW (.Const an al c1) asp aVs hsv1 haVs
                        obtain ⟨_, hNeuEU, _⟩ := hp2.inv.neuOrigin expW (.Const an el c2) esp eVs hsv2 heVs
                        obtain ⟨vwC, hvwC, h⟩ := bind_lift_ok h
                        have hvwCv : vwC = vw := Result.ok_injective (hvwC.symm.trans hvw)
                        obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
                        rw [hvwCv] at hi1
                        obtain ⟨vwD, hvwD, h⟩ := bind_lift_ok h
                        have hvwDv : vwD = vw := Result.ok_injective (hvwD.symm.trans hvw)
                        obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
                        rw [hvwDv] at hi2
                        have hi1Eq : i1.val = aVs.length := view_spine_len_spec hvw haVs hi1
                        have hi2Eq : i2.val = eVs.length := view_spine_len_spec hvw heVs hi2
                        by_cases hneLen : (i1 != i2) = true
                        · replace h := (evalWith_dite_pos hneLen).symm.trans h
                          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          exact ⟨G2, hp12, trivial⟩
                        · replace h := (evalWith_dite_neg hneLen).symm.trans h
                          have hlenEq : aVs.length = eVs.length := by
                            have hii : i1 = i2 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hneLen)
                            rw [hii] at hi1Eq
                            omega
                          obtain ⟨⟨bEq, self3⟩, q4, hleqT, h⟩ := bind_body_ok h
                          have hleg4 : AllReplies (LegalReply c own) q4 := by
                            obtain ⟨u, rfl⟩ := body_prefix _ _ hleqT
                            exact allReplies_suffix hleg3
                          have hleq : nbe.Engine.levels_eq self2 al el = ok (bEq, self3) :=
                            hLevelsEq hp2.inv hleqT hleg3
                          obtain ⟨hp3, hUsEq⟩ := Inv.of_levels_eq hp2.inv halR helR hleq
                          let G3 := G2
                          have hp13 := hp12.trans hp3
                          dsimp only at h
                          cases bEq with
                          | false =>
                            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G3, hp13, trivial⟩
                          | true =>
                            have hausEq : aus = eus := hUsEq rfl
                            subst eus
                            obtain ⟨i2', hi2', h⟩ := bind_lift_ok h
                            cases Result.ok_injective hi2'
                            obtain ⟨aSpNode, haSpNode, h⟩ := bind_lift_ok h
                            obtain ⟨as_, has_, h⟩ := bind_lift_ok h
                            cases Result.ok_injective has_
                            obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
                            cases Result.ok_injective hi3
                            obtain ⟨eSpNode, heSpNode, h⟩ := bind_lift_ok h
                            obtain ⟨es, hes, h⟩ := bind_lift_ok h
                            cases Result.ok_injective hes
                            obtain ⟨i4, hi4, h⟩ := bind_lift_ok h
                            cases Result.ok_injective hi4
                            obtain ⟨aSpNode2, haSpNode2, h⟩ := bind_lift_ok h
                            obtain ⟨len, hlen, h⟩ := bind_lift_ok h
                            cases Result.ok_injective hlen
                            have haSpGet : self3.s.spines.val[asp.val]? = some aSpNode := by
                              have := vec_index_usize_eq haSpNode; rwa [cast_u32_usize_val] at this
                            have heSpGet : self3.s.spines.val[esp.val]? = some eSpNode := by
                              have := vec_index_usize_eq heSpNode; rwa [cast_u32_usize_val] at this
                            have haSpGet2 : self3.s.spines.val[asp.val]? = some aSpNode2 := by
                              have := vec_index_usize_eq haSpNode2; rwa [cast_u32_usize_val] at this
                            rw [haSpGet] at haSpGet2; cases haSpGet2
                            obtain ⟨haLen, hAArgs3⟩ := spineHandles_get (haVs.mono hp3.ext) haSpGet
                            obtain ⟨_, hEArgs3⟩ := spineHandles_get (heVs.mono hp3.ext) heSpGet
                            have haU3 : ∀ u ∈ aVs, UsableBy o (G3.handles.val u) := fun u hu => by
                              obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforA hu
                              rw [hp3.ghost.valOrigin hru]; exact usableBy_trans hA'Uo (hNeuAU u hu)
                            have heU3 : ∀ u ∈ eVs, UsableBy o (G3.handles.val u) := fun u hu => by
                              obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
                              rw [hp3.ghost.valOrigin hru]; exact usableBy_trans hE'Uo (hNeuEU u hu)
                            have hCastLen : (UScalar.cast .Usize aSpNode.len).val = aVs.length := by
                              rw [cast_u32_usize_val, haLen]
                            obtain ⟨s3, q5, hs3T, h⟩ := bind_call_ok h
                            have hloop := (hLoop q4 hleg4) hp3.inv (Nat.zero_le _)
                              (by dsimp only; omega) (by dsimp only; omega)
                              (fun j hj => by
                                have := hAArgs3 j (by dsimp only at hj; omega)
                                simpa [cast_u32_usize_val] using this)
                              (fun j hj => by
                                have := hEArgs3 j (by dsimp only at hj; omega)
                                simpa [cast_u32_usize_val] using this)
                              (hforA.imp (fun _ _ hr => hr.mono hp3.ext))
                              (hforE.imp (fun _ _ hr => hr.mono hp3.ext))
                              (neutral_args_below (hA'Sc _ (hp13.sameD.symm ▸ hAB)))
                              (neutral_args_below (hE'Sc _ (hp13.sameD.symm ▸ hEB)))
                              hoA haU3 heU3 (atCursor_of hs3T)
                            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                            cases s3 with
                            | inl enFinal =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              obtain ⟨G4, hp4, hConvEv⟩ := hloop.1 enFinal rfl
                              have hp14 := hp13.trans hp4
                              have hLenArgs : aargs.length = eargs.length := by
                                rw [← hforA.length_eq, ← hforE.length_eq, hlenEq]
                              have hTakeA : aargs.take aSpNode.len.val = aargs := by
                                rw [haLen, hforA.length_eq, List.take_length]
                              have hTakeE : eargs.take aSpNode.len.val = eargs := by
                                rw [haLen, hlenEq, hforE.length_eq, List.take_length]
                              refine ⟨G4, hp14, fun Δ' hcur hallow => ?_⟩
                              have hConvEv' : Derives W Δ' (.convArgs aargs eargs) := by
                                have := hConvEv Δ' hcur hallow
                                simpa [cast_u32_usize_val, hTakeA, hTakeE] using this
                              exact .sameFamily
                                ((hA'Ev.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals) Δ' hcur (hRefL Δ' hallow))
                                ((hE'Ev.mono_locals (hp3.trans hp4).ghost.locals) Δ' hcur (hG1e ▸ hRefR Δ' hallow))
                                hLenArgs hConvEv'
                            | inr p =>
                              rcases p with ⟨r0, en0, it, bk⟩
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              obtain ⟨G4, hp4, hfalse, hferr⟩ := hloop.2 r0 en0 it bk rfl
                              refine ⟨G4, hp13.trans hp4, ?_⟩
                              cases r0 with
                              | Err _ => exact hferr _ rfl
                              | Ok b =>
                                have hb : b = false := hfalse b rfl
                                subst hb; trivial
                    | _ =>
                      rename_i hsv2''
                      rw [hsv2] at hsv2''
                      cases hsv2''
                | _ =>
                  rename_i hsv1''
                  rw [hsv1] at hsv1''
                  cases hsv1''
            | _ =>
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, trivial⟩
          | _ =>
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
        | _ =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
      | _ =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩

/-! ### Twin replay of the remaining 7 `IotaHelpers` members -/

private noncomputable abbrev structureEtaLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.structure_eta_loop.member

/-- `structure_eta_loop_step` over the twin's pure member. -/
theorem structure_eta_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hProject : ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v n i =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.project.index) q (en, v, n, i)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      StructureEtaLoopSpec W (fun iter en n major args =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.structure_eta_loop.index) q
          (iter, en, n, major, args))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      StructureEtaLoopSpec W (fun iter en n major args =>
        atCursor (fun arg => (structureEtaLoopMember arg).evalWith cc (structureEtaLoopMember arg).entry) q
          (iter, en, n, major, args)) := by
  intro q hleg
  unfold StructureEtaLoopSpec
  intro G Δ iter en induct major ctor_args m out hinv hRead hmB hmA hle hfit h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [structureEtaLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.structure_eta_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    refine ⟨(fun _ _ hc => by cases hc), fun en' ca' hc => ?_⟩
    cases hc
    have hsub0 : iter.«end».val - iter.start.val = 0 := by omega
    refine ⟨G, [], [], EnginePost.refl hinv, by simp, .nil, hsub0.symm,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun j hj => by simp at hj)⟩
  · obtain ⟨iu, hiu, h⟩ := bind_lift_ok h
    have hiuEq : iu = UScalar.cast .U32 iter.start := (Result.ok_injective hiu).symm
    subst hiuEq
    obtain ⟨⟨r, self1⟩, q1, hproj, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hproj; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hprojPost⟩ := hProject q hleg hinv hRead hmB hmA (atCursor_of hproj)
    cases r with
    | Err e =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h'
      refine ⟨fun res en' hc => ?_, (fun _ _ hc => by cases hc)⟩
      cases hc
      exact ⟨G1, e, rfl, hp1, hprojPost⟩
    | Ok pV =>
      obtain ⟨vp, hvpR, hvpSc, hvpU, hvpEv⟩ := hprojPost
      obtain ⟨ca1, hpush, h⟩ := bind_lift_ok h
      have hG1m : G1.handles.val major = G.handles.val major := hp1.ghost.valOrigin hRead
      have hrec := hLoop q1 hq1 hp1.inv (hRead.mono hp1.ext)
        (hp1.sameD.symm ▸ hmB) (hG1m ▸ hmA) (by rw [hiter1S, hiter1E]; omega) (hiter1E ▸ hfit)
        (atCursor_of (MBody.evalWith_call_ok h))
      refine ⟨fun res en' hc => ?_, fun en' ca' hc => ?_⟩
      · obtain ⟨G2, err, hres, hp2, hf2⟩ := hrec.1 res en' hc
        exact ⟨G2, err, hres, hp1.trans hp2, hf2⟩
      · obtain ⟨G2, projVs, projVals, hp2, hcaEq, hfor2, hlen2, hU2, hSc2, hEv2⟩ :=
          hrec.2 en' ca' hc
        have hp12 := hp1.trans hp2
        have hG2p : G2.handles.val pV = G1.handles.val pV := hp2.ghost.valOrigin hvpR
        refine ⟨G2, pV :: projVs, vp :: projVals, hp12, ?_,
          List.Forall₂.cons (hvpR.mono hp2.ext) hfor2, by simp [hlen2, hiter1S, hiter1E]; omega,
          fun v hv => ?_, fun a ha => ?_, fun j hj => ?_⟩
        · rw [hcaEq, smallvec_push_val_c2 hpush, List.append_assoc]; rfl
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact hG2p ▸ hvpU
          · exact hG1m ▸ hU2 v hv'
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact hvpSc
          · exact hSc2 a ha'
        · cases j with
          | zero =>
            have hcast : (UScalar.cast .U32 iter.start).val = iter.start.val :=
              cast_usize_u32_val (Nat.lt_of_lt_of_le hlt hfit)
            simpa [hcast] using hvpEv.mono_locals hp2.ghost.locals
          | succ j' =>
            have hj' : j' < projVals.length := by simpa using hj
            have hev := hEv2 j' hj'
            rw [hiter1S, hG1m] at hev
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hev

private noncomputable abbrev majorPremiseMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.member

/-- `major_premise_step` over the twin's pure member. -/
theorem major_premise_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun en n lvls =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.index) q (en, n, lvls)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise_loop.index) q
          (x1, x2, x3, x4, x5, x6))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      MajorPremiseSpec W (fun en n lvls pre =>
        atCursor (fun arg => (majorPremiseMember arg).evalWith cc (majorPremiseMember arg).entry)
          q (en, n, lvls, pre)) := by
  intro q hleg
  unfold MajorPremiseSpec
  intro G Δ en en' n levels pre us preVals o r hinv hlvls hfor hpreB hoA hpreU h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [majorPremiseMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.major_premise.member.eq_body] at h
  obtain ⟨⟨rCt, self1⟩, q1, hct, h⟩ := bind_call_ok h
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hctPost⟩ := hConstType q hleg hinv hlvls (atCursor_of hct)
  cases rCt with
  | Err e =>
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
    exact ⟨G1, hp1, hctPost⟩
  | Ok ty0 =>
    obtain ⟨T0, hT0R, hT0Cl, hT0O, hT0Ev⟩ := hctPost
    obtain ⟨it0, hit0, h⟩ := bind_lift_ok h
    obtain ⟨iter0, hiter0, h⟩ := bind_lift_ok h
    unfold core.slice.Slice.iter at hit0
    cases Result.ok_injective hit0
    unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter0
    cases Result.ok_injective hiter0
    have hpreU1 : ∀ u ∈ pre.val, UsableBy o (G1.handles.val u) := fun u hu => by
      obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
      rw [hp1.ghost.valOrigin hru]; exact hpreU u hu
    obtain ⟨s0, q2, hs0, h⟩ := bind_call_ok h
    obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    have hloop := hLoop q1 hq1 (iter := { iter := { slice := pre, i := 0 }, count := 0#usize }) hp1.inv
      (lvlsReads_mono hlvls hp1.ext) rfl rfl (Nat.zero_le _)
      (hfor.imp (fun _ _ hr => hr.mono hp1.ext))
      (fun a ha => hp1.sameD.symm ▸ hpreB a ha) hT0R (hT0Cl _)
      hoA (by rw [hT0O]; exact fun _ _ => trivial) hpreU1 (atCursor_of hs0)
    have hfinish : ∀ {rX : core.result.Result nbe.V nbe.Fail},
        MajorPremiseLoopPost W G1 Δ self1 en' o T0 preVals rX →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match rX with
          | .Err f => FailureIn W G' Δ en' f
          | .Ok dom =>
            ∃ D, ReadsVal (EngineRd en') dom D ∧
              ScopedBy (fun k => ∀ a ∈ preVals, a.Below k) D ∧
              UsableBy o (G'.handles.val dom) ∧
              Evidence W G'.locals o (.majorPremise n us preVals D) := by
      intro rX ⟨G2, hp2, hpost⟩
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases rX with
      | Err _ => exact hpost
      | Ok domV =>
        obtain ⟨Tf, P, D, hDR, hDSc, hDU, hMany, hWh, hPi, hDom⟩ := hpost
        refine ⟨D, hDR, fun k hk => hDSc k ⟨hT0Cl k, hk⟩, hDU, fun Δ' hcur hallow => ?_⟩
        exact .majorPremise
          ((hT0Ev.mono_locals hp2.ghost.locals) Δ' hcur trivial)
          (hMany Δ' hcur hallow) (hWh Δ' hcur hallow) hPi (hDom Δ' hcur hallow)
    cases s0 with
    | inl p =>
      rcases p with ⟨r0, en0⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact hfinish (by simpa using hloop.1 _ _ rfl)
    | inr p =>
      rcases p with ⟨r0, en0⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h')
      exact hfinish (by simpa using hloop.2 _ _ rfl)

private noncomputable abbrev constructorOfFamilyLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family_loop.member

/-- `constructor_of_family_loop_step` over the twin's pure member. -/
theorem constructor_of_family_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilyLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family_loop.index) q
          (x1, x2, x3, x4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ConstructorOfFamilyLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (fun arg => (constructorOfFamilyLoopMember arg).evalWith cc (constructorOfFamilyLoopMember arg).entry)
          q (x1, x2, x3, x4)) := by
  intro q hleg
  unfold ConstructorOfFamilyLoopSpec
  intro G Δ iter en cs es cVs eVs cArgs eArgs o out
    hinv hle hEndC hEndE hCArgs hEArgs hforC hforE hcB heB hoA hcU heU h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [constructorOfFamilyLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.constructor_of_family_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun en' hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil, list_take_drop_nil]
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .convArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨caV, hcaV, h⟩ := bind_lift_ok h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨eaV, heaV, h⟩ := bind_lift_ok h
    have hltCVs : iter.start.val < cVs.length := Nat.lt_of_lt_of_le hlt hEndC
    have hltEVs : iter.start.val < eVs.length := Nat.lt_of_lt_of_le hlt hEndE
    have hi1Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
      (by rw [hCArgs iter.start.val hlt, List.getElem?_eq_getElem hltCVs])
    have hi2Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
      (by rw [hEArgs iter.start.val hlt, List.getElem?_eq_getElem hltEVs])
    have hltCArgs : iter.start.val < cArgs.length := hforC.length_eq ▸ hltCVs
    have hltEArgs : iter.start.val < eArgs.length := hforE.length_eq ▸ hltEVs
    have hcaEq : cVs[iter.start.val]? = some caV := by
      have hg := vec_index_usize_eq hcaV
      rw [hi1Val] at hg
      rw [← hCArgs iter.start.val hlt, hg]
    have heaEq : eVs[iter.start.val]? = some eaV := by
      have hg := vec_index_usize_eq heaV
      rw [hi2Val] at hg
      rw [← hEArgs iter.start.val hlt, hg]
    have hcaR : ReadsVal (EngineRd en) caV (cArgs[iter.start.val]'hltCArgs) :=
      forall₂_getElem_of_eq hforC hltCVs hcaEq
    have heaR : ReadsVal (EngineRd en) eaV (eArgs[iter.start.val]'hltEArgs) :=
      forall₂_getElem_of_eq hforE hltEVs heaEq
    have hcaMem : caV ∈ cVs := by
      rw [List.getElem?_eq_getElem hltCVs, Option.some.injEq] at hcaEq
      rw [← hcaEq]; exact List.getElem_mem hltCVs
    have heaMem : eaV ∈ eVs := by
      rw [List.getElem?_eq_getElem hltEVs, Option.some.injEq] at heaEq
      rw [← heaEq]; exact List.getElem_mem hltEVs
    obtain ⟨⟨rConv, self1⟩, q1, hconv, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hconvPost⟩ := hConvTypes q hleg hinv hcaR heaR
      (hcB _ (List.getElem_mem hltCArgs)) (heB _ (List.getElem_mem hltEArgs))
      (hcU caV hcaMem Δ hoA) (heU eaV heaMem Δ hoA) (atCursor_of hconv)
    cases rConv with
    | Err err =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h'
      exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h), (fun _ hf => by cases hf; exact hconvPost)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        dsimp only [Bool.false_eq_true, ↓reduceDIte] at h
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h'
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩)⟩
      | true =>
        dsimp only [↓reduceDIte] at h
        have hCArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[cs.val + j]? = cVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < cVs.length := Nat.lt_of_lt_of_le hj' hEndC
          have hg0 := hCArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hEArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[es.val + j]? = eVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < eVs.length := Nat.lt_of_lt_of_le hj' hEndE
          have hg0 := hEArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hcU1 : ∀ u ∈ cVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforC hu
          rw [hp1.ghost.valOrigin hru]; exact hcU u hu
        have heU1 : ∀ u ∈ eVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
          rw [hp1.ghost.valOrigin hru]; exact heU u hu
        have hrec := hLoop q1 hq1 hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndC) (hiter1E ▸ hEndE) hCArgs1 hEArgs1
          (hforC.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforE.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hcB a ha) (fun a ha => hp1.sameD.symm ▸ heB a ha)
          hoA hcU1 heU1 (atCursor_of (MBody.evalWith_call_ok h))
        refine ⟨fun en' hc => ?_, fun res en' it' bk hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' hc
          have hp12 := hp1.trans hp2
          rw [hiter1E, hiter1S] at hEvRest
          rw [list_take_drop_cons hlt (hforC.length_eq ▸ hEndC),
              list_take_drop_cons hlt (hforE.length_eq ▸ hEndE)]
          have hJoinRef : ((G.handles.val caV).join (G.handles.val eaV)).Refines o :=
            origin_join_refines_of_parts (hcU caV hcaMem) (heU eaV heaMem)
          have hConv1 := hconvPost rfl
          refine ⟨G2, hp12, fun Δ' hcur hallow => ?_⟩
          rcases ConversionEvidence.mono_locals hp2.ghost.locals hConv1 Δ' hcur (hJoinRef Δ' hallow) with hdirT | hdirF
          · exact .convArgsCons (dir := true) (fun _ => hdirT) (fun h => by cases h) (hEvRest Δ' hcur hallow)
          · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => hdirF) (hEvRest Δ' hcur hallow)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 res en' it' bk hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

private noncomputable abbrev sameFamilyInstanceLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance_loop.member

/-- `same_family_instance_loop_step` over the twin's pure member. -/
theorem same_family_instance_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilyLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance_loop.index) q
          (x1, x2, x3, x4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      SameFamilyLoopSpec W (fun x1 x2 x3 x4 =>
        atCursor (fun arg => (sameFamilyInstanceLoopMember arg).evalWith cc (sameFamilyInstanceLoopMember arg).entry)
          q (x1, x2, x3, x4)) := by
  intro q hleg
  unfold SameFamilyLoopSpec
  intro G Δ iter en as_ es aVs eVs aArgs eArgs o out
    hinv hle hEndA hEndE hAArgs hEArgs hforA hforE haB heB hoA haU heU h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [sameFamilyInstanceLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.same_family_instance_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h'
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun en' hc => ?_, (fun _ _ _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil, list_take_drop_nil]
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .convArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨aV, haV, h⟩ := bind_lift_ok h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨eV, heV, h⟩ := bind_lift_ok h
    have hltAVs : iter.start.val < aVs.length := Nat.lt_of_lt_of_le hlt hEndA
    have hltEVs : iter.start.val < eVs.length := Nat.lt_of_lt_of_le hlt hEndE
    have hi1Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
      (by rw [hAArgs iter.start.val hlt, List.getElem?_eq_getElem hltAVs])
    have hi2Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
      (by rw [hEArgs iter.start.val hlt, List.getElem?_eq_getElem hltEVs])
    have hltAArgs : iter.start.val < aArgs.length := hforA.length_eq ▸ hltAVs
    have hltEArgs : iter.start.val < eArgs.length := hforE.length_eq ▸ hltEVs
    have haEq : aVs[iter.start.val]? = some aV := by
      have hg := vec_index_usize_eq haV
      rw [hi1Val] at hg
      rw [← hAArgs iter.start.val hlt, hg]
    have heEq : eVs[iter.start.val]? = some eV := by
      have hg := vec_index_usize_eq heV
      rw [hi2Val] at hg
      rw [← hEArgs iter.start.val hlt, hg]
    have haR : ReadsVal (EngineRd en) aV (aArgs[iter.start.val]'hltAArgs) :=
      forall₂_getElem_of_eq hforA hltAVs haEq
    have heR : ReadsVal (EngineRd en) eV (eArgs[iter.start.val]'hltEArgs) :=
      forall₂_getElem_of_eq hforE hltEVs heEq
    have haMem : aV ∈ aVs := by
      rw [List.getElem?_eq_getElem hltAVs, Option.some.injEq] at haEq
      rw [← haEq]; exact List.getElem_mem hltAVs
    have heMem : eV ∈ eVs := by
      rw [List.getElem?_eq_getElem hltEVs, Option.some.injEq] at heEq
      rw [← heEq]; exact List.getElem_mem hltEVs
    obtain ⟨⟨rConv, self1⟩, q1, hconv, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hconv; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hconvPost⟩ := hConvTypes q hleg hinv haR heR
      (haB _ (List.getElem_mem hltAArgs)) (heB _ (List.getElem_mem hltEArgs))
      (haU aV haMem Δ hoA) (heU eV heMem Δ hoA) (atCursor_of hconv)
    cases rConv with
    | Err err =>
      obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h'
      exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h), (fun _ hf => by cases hf; exact hconvPost)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        dsimp only [Bool.false_eq_true, ↓reduceDIte] at h
        obtain ⟨h', _⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h'
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩)⟩
      | true =>
        dsimp only [↓reduceDIte] at h
        have hAArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[as_.val + j]? = aVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < aVs.length := Nat.lt_of_lt_of_le hj' hEndA
          have hg0 := hAArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hEArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[es.val + j]? = eVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < eVs.length := Nat.lt_of_lt_of_le hj' hEndE
          have hg0 := hEArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have haU1 : ∀ u ∈ aVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforA hu
          rw [hp1.ghost.valOrigin hru]; exact haU u hu
        have heU1 : ∀ u ∈ eVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hforE hu
          rw [hp1.ghost.valOrigin hru]; exact heU u hu
        have hrec := hLoop q1 hq1 hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndA) (hiter1E ▸ hEndE) hAArgs1 hEArgs1
          (hforA.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforE.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ haB a ha) (fun a ha => hp1.sameD.symm ▸ heB a ha)
          hoA haU1 heU1 (atCursor_of (MBody.evalWith_call_ok h))
        refine ⟨fun en' hc => ?_, fun res en' it' bk hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' hc
          have hp12 := hp1.trans hp2
          rw [hiter1E, hiter1S] at hEvRest
          rw [list_take_drop_cons hlt (hforA.length_eq ▸ hEndA),
              list_take_drop_cons hlt (hforE.length_eq ▸ hEndE)]
          have hJoinRef : ((G.handles.val aV).join (G.handles.val eV)).Refines o :=
            origin_join_refines_of_parts (haU aV haMem) (heU eV heMem)
          have hConv1 := hconvPost rfl
          refine ⟨G2, hp12, fun Δ' hcur hallow => ?_⟩
          rcases ConversionEvidence.mono_locals hp2.ghost.locals hConv1 Δ' hcur (hJoinRef Δ' hallow) with hdirT | hdirF
          · exact .convArgsCons (dir := true) (fun _ => hdirT) (fun h => by cases h) (hEvRest Δ' hcur hallow)
          · exact .convArgsCons (dir := false) (fun h => by cases h) (fun _ => hdirF) (hEvRest Δ' hcur hallow)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 res en' it' bk hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

end Layered.Nbe.Physical
