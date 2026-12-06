import Layered.Nbe.Physical.Contracts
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

private theorem usize_add_val {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have hadd : UScalar.add a b = ok c := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
  split at hadd
  · cases Result.ok_injective hadd; rfl
  · simp at hadd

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
    (hd : nbe.View.decl vw n = ok (.Ok d)) :
    ∃ di, W.decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
      di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» :=
  hinv.world.decl vw n d hvw hd

private theorem lvlsReads_mono {R R' : Rd} {l : nbe.List} {us : List Lvl}
    (h : R.LvlsReads l us) (hx : StoreExtends R R') : R'.LvlsReads l us := by
  obtain ⟨sl, hsl, hfor⟩ := h
  exact ⟨sl, hx.lists _ _ hsl, hfor.imp (fun _ _ hl => hl.mono hx.levels)⟩

private theorem range_next_cases {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter')) :
    (iter.«end».val ≤ iter.start.val ∧ o = none ∧ iter = iter') ∨
    (iter.start.val < iter.«end».val ∧ o = some iter.start ∧
      iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end») := by
  have hs := range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨hlt, ho, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, hi'⟩ := hs.2 hge
    exact .inl ⟨hge, ho, hi'.symm⟩

private theorem enumerate_next_cases {α : Type}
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

private theorem view_is_pi_false {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hr : ReadsVal (EngineRd en) v a)
    (h : nbe.View.is_pi vw v = ok false) : ¬ IsPi a := fun hpi =>
  Bool.false_ne_true ((view_is_pi_spec hvw hr h).mpr hpi)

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
    exact ⟨G1, hp1, trivial⟩
  | Ok tyV =>
    obtain ⟨ty, htyR, htySc, htyU, htyEv⟩ := hvtPost
    obtain ⟨⟨r1, self2⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hwhPost⟩ := ih.whnf hp1.inv htyR (htySc _ (hp1.sameD.symm ▸ hmB)) (htyU Δ hmA) hwh
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp12, trivial⟩
    | Ok tyW =>
      obtain ⟨ty', hty'R, hty'Sc, hty'U, hty'Ev⟩ := hwhPost
      have hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW) := by
        have h1 : G1.handles.val tyV = G2.handles.val tyV := by
          have := hp2.ghost.valOrigin (htyR)
          exact this.symm
        exact usableBy_trans htyU (h1 ▸ hty'U)
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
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
                obtain ⟨_, hNeuU⟩ := hp2.inv.neuOrigin tyW (.Const i ls ci) sp bvs hsv hbvs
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
                  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
                  cases r2 with
                  | Err e =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G2, hp12, trivial⟩
                  | Ok declI =>
                    dsimp only at h
                    cases hkind : declI.kind with
                    | Inductive inp ini ctors rec refl nst all res idx =>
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
                        obtain ⟨di, hdi, _, _, hdiKind, _, _⟩ := decl_info_spec hp2.inv hvw hr2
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
                          exact ⟨G4, hp14, trivial⟩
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
                            exact ⟨G5, hp15, trivial⟩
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
                              exact ⟨G6, hp16, trivial⟩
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
      exact ⟨G1, e, rfl, hp1⟩
    | Ok pV =>
      obtain ⟨vp, hvpR, hvpSc, hvpU, hvpEv⟩ := hprojPost
      obtain ⟨ca1, hpush, h⟩ := bind_eq_ok h
      have hG1m : G1.handles.val major = G.handles.val major := hp1.ghost.valOrigin hRead
      have hrec := ih.structure_eta_loop hp1.inv (hRead.mono hp1.ext)
        (hp1.sameD.symm ▸ hmB) (hG1m ▸ hmA) (by rw [hiter1S, hiter1E]; omega) (hiter1E ▸ hfit) h
      refine ⟨fun res en' hc => ?_, fun en' ca' hc => ?_⟩
      · obtain ⟨G2, err, hres, hp2⟩ := hrec.1 res en' hc
        exact ⟨G2, err, hres, hp1.trans hp2⟩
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

theorem structure_eta_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    StructureEtaSpec W (Proof.Core.structure_eta (Proof.Core.body fs)) := by
  unfold StructureEtaSpec
  intro G Δ en en' induct major singleRule m r hinv hRead hmB hmA h
  rw [Proof.Core.structure_eta.eq_body] at h
  core_opaque dsimp only [Proof.Core.structure_eta.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral majorHead majorSp =>
    obtain ⟨bNonrec, hbNonrec, h⟩ := bind_eq_ok h
    cases bNonrec with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, m, hRead, fun _ hk => hk, fun _ h => h, .inl rfl⟩
    | true =>
      simp only [↓reduceIte] at h
      have hNonrec : NonrecStructure W induct := hinv.world.nonrecStructure vw induct hvw hbNonrec
      -- Determine typing grade `g` and run `checked_type` / `value_type`
      obtain ⟨bProj, hbProj, h⟩ := bind_eq_ok h
      obtain ⟨sTy, hsTy, h⟩ := bind_eq_ok h
      have hTyStep :
          (∀ res1 en1, sTy = .inr (res1, en1) →
            ∃ G1 err, res1 = .Err err ∧ EnginePost W G Δ en en1 G1) ∧
          (∀ self1 tyV, sTy = .inl (self1, tyV) →
            ∃ G1 g ty, EnginePost W G Δ en self1 G1 ∧
              m.EtaGrade g ∧ ReadsVal (EngineRd self1) tyV ty ∧ ScopedBy m.Below ty ∧
              UsableBy (G.handles.val major) (G1.handles.val tyV) ∧
              (∀ Δ' : Ctx, FrameCurrent Δ' G1.locals → (G.handles.val major).Allows Δ' →
                ∃ ps sc u pa, Derives W (Δ'.rescope ps sc u pa) (.vtype g m ty))) := by
        -- Extract `m = .neutral ch margs` from `hRead` and `hsv`
        cases hRead with
        | neutral hsvM hhM hspM =>
          rw [hsv] at hsvM; cases hsvM
          cases majorHead with
          | Proj po pf pr =>
            cases Result.ok_injective hbProj
            simp only [↓reduceIte] at hsTy
            obtain ⟨⟨r0, self1⟩, hct, hsTy⟩ := bind_eq_ok hsTy
            obtain ⟨G1, hp1, hctPost⟩ := ih.checked_type hinv
              (.neutral hsv hhM hspM) hmB hmA hct
            cases r0 with
            | Err e =>
              cases Result.ok_injective hsTy
              exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, e, rfl, hp1⟩), (fun _ _ hc => by cases hc)⟩
            | Ok tyV =>
              cases Result.ok_injective hsTy
              obtain ⟨ty, htyR, htySc, htyU, htyScEv⟩ := hctPost
              refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
              cases hc
              exact ⟨G1, .full, ty, hp1, (by cases hhM; exact ⟨_, _, rfl, rfl⟩), htyR, htySc, htyU,
                scopedEvidence_to_rescope htyScEv⟩
          | Var _ _ | Local _ | Const _ _ _ =>
            cases Result.ok_injective hbProj
            simp only [Bool.false_eq_true, ↓reduceIte] at hsTy
            obtain ⟨⟨r0, self1⟩, hvt, hsTy⟩ := bind_eq_ok hsTy
            obtain ⟨G1, hp1, hvtPost⟩ := ih.value_type hinv
              (.neutral hsv hhM hspM) hmB hmA hvt
            cases r0 with
            | Err e =>
              cases Result.ok_injective hsTy
              exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, e, rfl, hp1⟩), (fun _ _ hc => by cases hc)⟩
            | Ok tyV =>
              cases Result.ok_injective hsTy
              obtain ⟨ty, htyR, htySc, htyU, htyEv⟩ := hvtPost
              refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
              cases hc
              refine ⟨G1, .io, ty, hp1, (by cases hhM; exact ⟨_, _, rfl, rfl⟩), htyR, htySc, htyU, fun Δ' hcur hallow => ?_⟩
              refine ⟨Δ'.params, Δ'.scope, Δ'.unsafe_, Δ'.partial_, ?_⟩
              have hresEq : Δ'.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
                cases Δ'; rfl
              rw [hresEq]
              exact htyEv Δ' hcur hallow
        | sort hsvM | nat hsvM _ | str hsvM | lam hsvM _ | pi hsvM _ | lamType hsvM _ _ | unused hsvM =>
          rw [hsv] at hsvM; cases hsvM
      cases sTy with
      | inr p =>
        rcases p with ⟨res1, en1⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, err, rfl, hp1⟩ := hTyStep.1 _ _ rfl
        exact ⟨G1, hp1, trivial⟩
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
          exact ⟨G2, hp12, trivial⟩
        | Ok tyW =>
          obtain ⟨ty', hty'R, hty'Sc, hty'U, hty'Ev⟩ := hwhPost
          have hty'U0 : UsableBy (G.handles.val major) (G2.handles.val tyW) :=
            usableBy_trans htyU ((hp2.ghost.valOrigin htyR).symm ▸ hty'U)
          have hG2m : G2.handles.val major = G.handles.val major :=
            hp12.ghost.valOrigin hRead
          have hdecline2 : ∀ {enX Gx} {rX : core.result.Result nbe.V nbe.Failure},
              EnginePost W G Δ en enX Gx →
              (rX = .Ok major ∧ en' = enX) →
              ∃ G', EnginePost W G Δ en en' G' ∧
                match rX with
                | .Err _ => True
                | .Ok out => ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy m.Below b ∧
                    UsableBy (G.handles.val major) (G'.handles.val out) ∧
                    (b = m ∨ Evidence W G'.locals (G.handles.val major) (.structEta induct m b)) := by
            intro enX Gx rX hpX ⟨hr, henX⟩
            subst hr; subst henX
            exact ⟨Gx, hpX, m, hRead.mono hpX.ext, fun _ hk => hk,
              (hpX.ghost.valOrigin hRead).symm ▸ (fun _ h => h), .inl rfl⟩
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
                    obtain ⟨_, hNeuU⟩ := hp2.inv.neuOrigin tyW (.Const i ls ci) sp bvs hsv3 hbvs
                    obtain ⟨⟨rProp, self3⟩, hisProp, h⟩ := bind_eq_ok h
                    obtain ⟨G3, hp3, hisPropPost⟩ := ih.is_prop_type hp2.inv
                      (.neutral hsv3 (.const hlvls) hspR)
                      (hty'Sc _ (htySc _ (hp12.sameD.symm ▸ hmB)))
                      (hty'U0 Δ hmA) hisProp
                    have hp13 := hp12.trans hp3
                    cases rProp with
                    | Err e =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G3, hp13, trivial⟩
                    | Ok isProp =>
                      obtain ⟨vw4, hvw4, h⟩ := bind_eq_ok h
                      obtain ⟨rDecl, hrDecl, h⟩ := bind_eq_ok h
                      cases rDecl with
                      | Err e =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G3, hp13, trivial⟩
                      | Ok dInd =>
                        dsimp only at h
                        cases hkind : dInd.kind with
                        | Inductive params ni ctors rec refl nst all res idx =>
                          rw [hkind] at h
                          obtain ⟨di, hdi, hdiParams, _, hdiKind, _, _⟩ := decl_info_spec hp3.inv hvw4 hrDecl
                          rw [hkind] at hdiKind
                          obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
                          have hs1Post :
                              (∀ res1 en1, s1 = .inr (res1, en1) →
                                res1 = .Ok major ∧ en1 = self3) := by
                            cases isProp with
                            | true =>
                              simp only [↓reduceIte] at hs1
                              cases Result.ok_injective hs1
                              intro _ _ hc; cases hc
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                              obtain ⟨b2, _, hs1⟩ := bind_eq_ok hs1
                              cases b2 with
                              | true =>
                                simp only [↓reduceIte] at hs1
                                cases Result.ok_injective hs1
                                intro _ _ hc; cases hc; exact ⟨rfl, rfl⟩
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                                cases Result.ok_injective hs1
                                intro _ _ hc; cases hc
                          cases s1 with
                          | inr p1 =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact hdecline2 hp13 (hs1Post _ _ rfl)
                          | inl _ =>
                            obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
                            have hs2Post :
                                (∀ res1 en1, s2 = .inr (res1, en1) →
                                  res1 = .Ok major ∧ en1 = self3) ∧
                                (s2 = .inl () →
                                  isProp = true ∨
                                    ∃ lv, W.level res = some lv ∧
                                      (lv.under (CEnv.root di.params us)).Positive) := by
                              cases isProp with
                              | true =>
                                simp only [↓reduceIte] at hs2
                                cases Result.ok_injective hs2
                                exact ⟨(fun _ _ hc => by cases hc), fun _ => .inl rfl⟩
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                                obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
                                obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                                obtain ⟨hreslt, hsome⟩ :=
                                  hp3.inv.world.indResLevel i di params ni ctors rec refl nst all res idx hdi hdiKind
                                obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hsome
                                cases b2 with
                                | true =>
                                  simp only [↓reduceIte] at hs3
                                  cases Result.ok_injective hs3
                                  cases Result.ok_injective hs2
                                  have hpos : lv.Positive := terms_positive_sound hp3.inv hreslt hlv hb2
                                  exact ⟨(fun _ _ hc => by cases hc),
                                    fun _ => .inr ⟨lv, hlv, fun φ => hpos _⟩⟩
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                                  obtain ⟨b3, hb3, hs3⟩ := bind_eq_ok hs3
                                  cases b3 with
                                  | true =>
                                    simp only [↓reduceIte] at hs3
                                    cases Result.ok_injective hs3
                                    cases Result.ok_injective hs2
                                    have hpos := positive_instance_sound hp3.inv hreslt hlv
                                      (lvlsReads_mono hlvls hp3.ext) hb3
                                    refine ⟨(fun _ _ hc => by cases hc), fun _ => .inr ⟨lv, hlv, ?_⟩⟩
                                    simpa [hdiParams, alloc.vec.Vec.deref] using hpos
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                                    cases Result.ok_injective hs3
                                    cases Result.ok_injective hs2
                                    exact ⟨(fun _ _ hc => by cases hc; exact ⟨rfl, rfl⟩),
                                      fun hc => by cases hc⟩
                            cases s2 with
                            | inr p1 =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact hdecline2 hp13 (hs2Post.1 _ _ rfl)
                            | inl _ =>
                              have hPosOrProp := hs2Post.2 rfl
                              obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
                              have hctorAt : ctors.val[0]? = some ctor := vec_index_usize_eq hctor
                              obtain ⟨rCtor, hrCtor, h⟩ := bind_eq_ok h
                              cases rCtor with
                              | Err e =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                exact ⟨G3, hp13, trivial⟩
                              | Ok dCtor =>
                                dsimp only at h
                                cases hckind : dCtor.kind with
                                | Constructor cparent cparams fields =>
                                  rw [hckind] at h
                                  obtain ⟨cd, hcd, _, _, hcdKind, _, _⟩ :=
                                    decl_info_spec hp3.inv hvw4 hrCtor
                                  rw [hckind] at hcdKind
                                  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                                  simp only [lift, bind_ok] at h
                                  have hi1Eq : i1.val = bvs.length :=
                                    view_spine_len_spec hvw4 (hbvs.mono hp3.ext) hi1
                                  by_cases hlt : UScalar.cast .Usize i1 < params
                                  · rw [ite_eq_left hlt] at h
                                    exact hdecline2 hp13 (Prod.mk.inj (Result.ok_injective h).symm)
                                  · rw [ite_eq_right hlt] at h
                                    have hparamsLe : params.val ≤ bvs.length := by
                                      have hnot : ¬ (UScalar.cast .Usize i1).val < params.val := by
                                        rwa [UScalar.lt_equiv] at hlt
                                      rw [cast_u32_usize_val, hi1Eq] at hnot; omega
                                    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                                    have hty'U3 : UsableBy (G.handles.val major) (G3.handles.val tyW) :=
                                      (hp3.ghost.valOrigin (Reads.neutral hsv3 (.const hlvls) hspR)).symm ▸ hty'U0
                                    have hG3bvsU : ∀ u ∈ bvs,
                                        UsableBy (G.handles.val major) (G3.handles.val u) := fun u hu => by
                                      obtain ⟨_, hru2⟩ := forall₂_mem_readsVal hforBvs hu
                                      rw [hp3.ghost.valOrigin hru2]
                                      exact usableBy_trans hty'U0 (hNeuU u hu)
                                    have hs3Post :
                                        (∀ res1 en1, s3 = .inr (res1, en1) →
                                          ∃ G4, EnginePost W G Δ en en1 G4 ∧
                                            (res1 = .Ok major ∨ ∃ e, res1 = .Err e)) ∧
                                        (∀ self4, s3 = .inl self4 →
                                          ∃ G4, EnginePost W G3 Δ self3 self4 G4 ∧
                                            Evidence W G4.locals (G.handles.val major)
                                              (.etaProp (.neutral (.const i us ci) targs) i us targs isProp)) := by
                                      cases isProp with
                                      | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                                        cases Result.ok_injective hs3
                                        refine ⟨(fun _ _ hc => by cases hc), fun self4 hc => ?_⟩
                                        cases hc
                                        refine ⟨G3, EnginePost.refl hp3.inv, fun Δ' hcur hallow => ?_⟩
                                        exact .etaNotProp (hisPropPost Δ' hcur (hty'U0 Δ' hallow))
                                      | true =>
                                        simp only [↓reduceIte] at hs3
                                        cases singleRule with
                                        | false =>
                                          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                                          cases Result.ok_injective hs3
                                          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                            fun _ hc => by cases hc⟩
                                        | true =>
                                          simp only [↓reduceIte] at hs3
                                          obtain ⟨b2, _, hs3⟩ := bind_eq_ok hs3
                                          cases b2 with
                                          | true =>
                                            simp only [↓reduceIte] at hs3
                                            cases Result.ok_injective hs3
                                            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                              fun _ hc => by cases hc⟩
                                          | false =>
                                            simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                                            obtain ⟨b3, _, hs3⟩ := bind_eq_ok hs3
                                            cases b3 with
                                            | false =>
                                              simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                                              cases Result.ok_injective hs3
                                              exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                                fun _ hc => by cases hc⟩
                                            | true =>
                                              simp only [↓reduceIte] at hs3
                                              split at hs3
                                              · cases Result.ok_injective hs3
                                                exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                                  fun _ hc => by cases hc⟩
                                              · split at hs3
                                                · cases Result.ok_injective hs3
                                                  exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                                    fun _ hc => by cases hc⟩
                                                · split at hs3
                                                  · cases Result.ok_injective hs3
                                                    exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                                      fun _ hc => by cases hc⟩
                                                  · split at hs3
                                                    · cases Result.ok_injective hs3
                                                      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                                        fun _ hc => by cases hc⟩
                                                    · obtain ⟨vw5, _, hs3⟩ := bind_eq_ok hs3
                                                      obtain ⟨s4, _, hs3⟩ := bind_eq_ok hs3
                                                      split at hs3
                                                      · cases Result.ok_injective hs3
                                                        exact ⟨(fun _ _ hc => by cases hc; exact ⟨G3, hp13, .inl rfl⟩),
                                                          fun _ hc => by cases hc⟩
                                                      · obtain ⟨⟨r4, self4⟩, hpo, hs3⟩ := bind_eq_ok hs3
                                                        have htargsB3 : ∀ a ∈ targs, a.Below self3.d.val :=
                                                          neutral_args_below (hty'Sc _ (htySc _ (hp13.sameD.symm ▸ hmB)))
                                                        have hparamsPre : ∀ d' params' ni' ctors' rec' refl' nst' all' res' idx',
                                                            W.decl i = some d' →
                                                            d'.kind = .Inductive params' ni' ctors' rec' refl' nst' all' res' idx' →
                                                            params'.val ≤ targs.length := by
                                                          intro d' params' ni' ctors' rec' refl' nst' all' res' idx' hd' hk'
                                                          rw [hdi] at hd'; cases hd'
                                                          rw [hdiKind] at hk'; cases hk'
                                                          exact hforBvs.length_eq ▸ hparamsLe
                                                        obtain ⟨G4, hp4, hpoPost⟩ := ih.proof_only_structure hp3.inv
                                                          (lvlsReads_mono hlvls hp3.ext) (hspR.mono hp3.ext) (hbvs.mono hp3.ext)
                                                          htargsB3 hparamsPre hmA hG3bvsU hpo
                                                        have hp14 := hp13.trans hp4
                                                        cases r4 with
                                                        | Err e =>
                                                          cases Result.ok_injective hs3
                                                          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G4, hp14, .inr ⟨e, rfl⟩⟩),
                                                            fun _ hc => by cases hc⟩
                                                        | Ok val4 =>
                                                          cases val4 with
                                                          | false =>
                                                            cases Result.ok_injective hs3
                                                            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G4, hp14, .inl rfl⟩),
                                                              fun _ hc => by cases hc⟩
                                                          | true =>
                                                            cases Result.ok_injective hs3
                                                            refine ⟨(fun _ _ hc => by cases hc), fun _ hc => ?_⟩
                                                            cases hc
                                                            refine ⟨G4, hp4, fun Δ' hcur hallow => ?_⟩
                                                            exact .etaProofOnly
                                                              ((hisPropPost.mono_locals hp4.ghost.locals) Δ' hcur (hty'U0 Δ' hallow))
                                                              (hpoPost Δ' hcur hallow)
                                    cases s3 with
                                    | inr p1 =>
                                      rcases p1 with ⟨r1, en1⟩
                                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                      obtain ⟨G4, hp14, hok | ⟨e, rfl⟩⟩ := hs3Post.1 _ _ rfl
                                      · exact hdecline2 hp14 ⟨hok, rfl⟩
                                      · exact ⟨G4, hp14, trivial⟩
                                    | inl self4 =>
                                      obtain ⟨G4, hp34, hEtaPropEv⟩ := hs3Post.2 self4 rfl
                                      have hp24 := hp3.trans hp34
                                      have hp14 := hp13.trans hp34
                                      obtain ⟨⟨cV, self5⟩, hconst, h⟩ := bind_eq_ok h
                                      obtain ⟨G5, cCls, hp5, hFitsC, hcR, hcO⟩ :=
                                        Inv.of_constant hp34.inv (lvlsReads_mono hlvls hp24.ext) hconst
                                      have hp25 := hp24.trans hp5
                                      have hp15 := hp14.trans hp5
                                      obtain ⟨i2, _, h⟩ := bind_eq_ok h
                                      obtain ⟨ca0, hca0, h⟩ := bind_eq_ok h
                                      obtain ⟨vw5, hvw5, h⟩ := bind_eq_ok h
                                      obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                                      obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
                                      obtain ⟨ca1, hca1, h⟩ := bind_eq_ok h
                                      have hs4Val : s4.val = bvs :=
                                        view_args_spec hvw5 (hbvs.mono hp25.ext) hs4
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
                                        obtain ⟨G6, err, rfl, hp6⟩ := hloop.1 _ _ rfl
                                        exact ⟨G6, hp15.trans hp6, trivial⟩
                                      | inl p1 =>
                                        rcases p1 with ⟨self6, ca2⟩
                                        obtain ⟨G6, projVs, projVals, hp6, hca2Val, hforProj, hlenProj,
                                          hProjU, hProjSc, hProjEv⟩ := hloop.2 self6 ca2 rfl
                                        have hp26 := hp25.trans hp6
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
                                        have htargsB : ∀ k, m.Below k → ∀ a ∈ targs, a.Below k := fun k hk =>
                                          neutral_args_below (hty'Sc k (htySc k hk))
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
                                        | Err _ => trivial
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
                                          obtain ⟨r0, hAppPre, hAppProj⟩ := Derives.applySpine_split_append hAppAll
                                          have hEtaFields : Derives W Δ' (.etaFields m i 0 fields.val r0 b) := by
                                            have hlenF : 0 + projVals.length = fields.val := by simpa using hlenProj
                                            rw [← hlenF]
                                            refine Derives.etaFields_of_applySpine (fun j hj => ?_) hAppProj
                                            have hev := (hProjEv j hj).mono_locals hp7.ghost.locals
                                            rw [hG5m] at hev
                                            exact hev Δ' hcur hallow
                                          have hloc17 : LocalTable.Grows G1.locals G7.locals :=
                                            (hp2.trans (hp26.trans hp7)).ghost.locals
                                          have hloc27 : LocalTable.Grows G2.locals G7.locals :=
                                            (hp26.trans hp7).ghost.locals
                                          have hloc47 : LocalTable.Grows G4.locals G7.locals :=
                                            (hp5.trans (hp6.trans hp7)).ghost.locals
                                          have htyDer : ∃ ps sc u pa, Derives W (Δ'.rescope ps sc u pa) (.vtype g m ty) := by
                                            have hcur1 : FrameCurrent { Δ' with locals := G1.locals Δ'.context } G1.locals := fun _ => rfl
                                            have hallow1 : (G.handles.val major).Allows { Δ' with locals := G1.locals Δ'.context } := by
                                              cases hO : G.handles.val major <;> (rw [hO] at hallow; exact hallow)
                                            obtain ⟨ps, sc, u, pa, hd1⟩ := htyEv { Δ' with locals := G1.locals Δ'.context }
                                              hcur1 hallow1
                                            have hExt : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun idx0 l hl => by
                                              rw [hcur idx0]; exact hloc17 Δ'.context idx0 l hl
                                            have hd1' : Derives W ({ Δ' with locals := G1.locals Δ'.context }.rescope ps sc u pa) (.vtype g m ty) := hd1
                                            exact ⟨ps, sc, u, pa, hd1'.mono_locals (L' := Δ'.locals) hExt⟩
                                          obtain ⟨ps, sc, u, pa, htyDer⟩ := htyDer
                                          exact .structEta hNonrec hGrade htyDer
                                            ((hty'Ev.mono_locals hloc27) Δ' hcur (htyU Δ' hallow))
                                            ((hEtaPropEv.mono_locals hloc47) Δ' hcur hallow)
                                            hdi hdiKind hPosOrProp hctorAt hcd hcdKind
                                            (hforBvs.length_eq ▸ hparamsLe) ⟨cCls, hFitsC, rfl⟩
                                            hAppPre hEtaFields
                                | _ =>
                                  rw [hckind] at h
                                  exact hdecline2 hp13 (Prod.mk.inj (Result.ok_injective h).symm)
                        | _ =>
                          rw [hkind] at h
                          exact hdecline2 hp13 (Prod.mk.inj (Result.ok_injective h).symm)
                | _ =>
                  rename_i hsv3'
                  rw [hsv3] at hsv3'; cases hsv3'
            | _ =>
              exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
          | _ =>
            exact hdecline2 hp12 (Prod.mk.inj (Result.ok_injective h).symm)
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, m, hRead, fun _ hk => hk, fun _ h => h, .inl rfl⟩

/-! ### 3. `fields_are_proofs.closure` and `fields_are_proofs` -/

theorem fields_are_proofs_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    FieldsAreProofsClosureSpec W
      (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once (Proof.Core.body fs)) := by
  unfold FieldsAreProofsClosureSpec
  intro G Δ en en' p x P a r hinv hpR hPi hpB hxR hxB hpA hxA h
  rw [Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.eq_body] at h
  core_opaque dsimp only [Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstPost⟩ := ih.instantiate hinv hpR hPi hxR hpB hxB hpA hxA hinst
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨B, hBR, hBSc, hBU, hBEv⟩ := hinstPost
    have hJoinA : ((G.handles.val p).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hpA hxA).1
    obtain ⟨G2, hp2, hfPost⟩ := ih.fields_are_proofs hp1.inv hBR
      (hBSc _ ⟨hp1.sameD.symm ▸ hpB, hp1.sameD.symm ▸ hxB⟩) (hBU Δ hJoinA) h
    have hp12 := hp1.trans hp2
    cases r with
    | Err e => exact ⟨G2, hp12, trivial⟩
    | Ok b =>
      cases b with
      | false => exact ⟨G2, hp12, trivial⟩
      | true =>
        refine ⟨G2, hp12, B, hBEv.mono_locals hp2.ghost.locals, fun Δ' hcur hallow => ?_⟩
        exact hfPost Δ' hcur (hBU Δ' hallow)

theorem fields_are_proofs_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    FieldsAreProofsSpec W (Proof.Core.fields_are_proofs (Proof.Core.body fs)) := by
  unfold FieldsAreProofsSpec
  intro G Δ en en' ty T r hinv hRead hTB hTA h
  rw [Proof.Core.fields_are_proofs.eq_body] at h
  core_opaque dsimp only [Proof.Core.fields_are_proofs.body] at h
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv hRead hTB hTA hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok pV =>
    obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨bPi, hbPi, h⟩ := bind_eq_ok h
    cases bPi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      cases v1 with
      | Neutral hd sp =>
        cases hd with
        | Const cn ls cls =>
          cases cls with
          | Inductive =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
            cases hPR with
            | neutral hsv' hh hsp =>
              rw [hsv] at hsv'; cases hsv'
              cases hh with
              | const hl =>
                refine ⟨G1, hp1, fun Δ' hcur hallow => .fieldsEnd (hPEv Δ' hcur hallow) (.inl rfl)⟩
            | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' | str hsv' | unused hsv' =>
              rw [hsv] at hsv'; cases hsv'
          | _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, trivial⟩
        | _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, trivial⟩
      | _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
    | true =>
      simp only [↓reduceIte] at h
      have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
      obtain ⟨⟨r1, self2⟩, hdom, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hdomPost⟩ := ih.lam_domain hp1.inv hPR (.inr hIsPi)
        (hPSc _ (hp1.sameD.symm ▸ hTB)) (hPU Δ hTA) hdom
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩
      | Ok dV =>
        obtain ⟨D, hDR, hDSc, hDU, hDEv⟩ := hdomPost
        have hDU0 : UsableBy (G.handles.val ty) (G2.handles.val dV) :=
          usableBy_trans hPU hDU
        obtain ⟨⟨r2, self3⟩, hisProp, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hisPropPost⟩ := ih.is_prop_type hp2.inv hDR
          (hDSc _ (hPSc _ (hp12.sameD.symm ▸ hTB))) (hDU0 Δ hTA) hisProp
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, trivial⟩
        | Ok isProp =>
          cases isProp with
          | false =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, trivial⟩
          | true =>
            have hDR3 : ReadsVal (EngineRd self3) dV D := hDR.mono hp3.ext
            obtain ⟨G4, en4, x, d1, r0c, en5, hp4, hxR, hxO, hd1, hinv4d, hcall, hfinish⟩ :=
              under_spec hp3.inv hDR3 h
            have hPR4 : ReadsVal (EngineRd en4) pV P := hPR.mono (hp2.trans (hp3.trans hp4)).ext
            have hG4p : G4.handles.val pV = G1.handles.val pV :=
              (hp2.trans (hp3.trans hp4)).ghost.valOrigin hPR
            have hG3d : G3.handles.val dV = G2.handles.val dV := hp3.ghost.valOrigin hDR
            have hPB4 : P.Below self3.d.val := hPSc _ (hp13.sameD.symm ▸ hTB)
            have hDB4 : D.Below self3.d.val := hDSc _ hPB4
            have hPBd1 : P.Below d1.val := CVal.Below.mono (by omega) hPB4
            have hxBd1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
              .neutral (.rigid (by omega) (CVal.Below.mono (by omega) hDB4)) (fun _ h => by cases h)
            have hPU4 : UsableBy (G.handles.val ty) (G4.handles.val pV) := hG4p ▸ hPU
            have hxU4 : UsableBy (G.handles.val ty) (G4.handles.val x) := by
              rw [hxO, hG3d]; exact hDU0
            obtain ⟨G5, hp5, hcallPost⟩ := ih.fields_are_proofs_c hinv4d
              hPR4 hIsPi hPBd1 hxR hxBd1 (hPU4 Δ hTA) (hxU4 Δ hTA) hcall
            obtain ⟨hp35, _, hres⟩ := hfinish G5 hp5
            have hp15 := hp13.trans hp35
            cases r0c with
            | Err _ =>
              obtain ⟨e, rfl⟩ := hres
              exact ⟨G5, hp15, trivial⟩
            | Ok b =>
              subst hres
              cases b with
              | false => exact ⟨G5, hp15, trivial⟩
              | true =>
                obtain ⟨B, hInstEv, hFieldsEv⟩ := hcallPost
                have hJoinRef :
                    ((G4.handles.val pV).join (G4.handles.val x)).Refines (G.handles.val ty) :=
                  origin_join_refines_of_parts hPU4 hxU4
                have hp25Loc : LocalTable.Grows G2.locals G5.locals :=
                  (hp3.trans hp35).ghost.locals
                have hp15Loc : LocalTable.Grows G1.locals G5.locals :=
                  (hp2.trans (hp3.trans hp35)).ghost.locals
                refine ⟨G5, hp15, fun Δ' hcur hallow => ?_⟩
                exact .fieldsStep
                  ((hPEv.mono_locals hp15Loc) Δ' hcur hallow)
                  hIsPi
                  ((hDEv.mono_locals hp25Loc) Δ' hcur (hPU Δ' hallow))
                  ((hisPropPost.mono_locals hp35.ghost.locals) Δ' hcur (hDU0 Δ' hallow))
                  hPB4 hDB4
                  (hInstEv Δ' hcur (hJoinRef Δ' hallow))
                  (hFieldsEv Δ' hcur (hJoinRef Δ' hallow))

/-! ### 4. `proof_only_structure_loop` and `proof_only_structure` -/

theorem proof_only_structure_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ProofOnlyLoopSpec W (Proof.Core.proof_only_structure_loop (Proof.Core.body fs)) := by
  unfold ProofOnlyLoopSpec
  intro G Δ iter en induct ls sp params ctors i v i1 params1 i2 b b1 i3 v1 i4 i5 b2 b3 oId
    ty start s s1 e c e1 c1 s2 s3 e2 c2 bvs targs T o out
    hinv hle hEndLe hSpArgs hfor htargsB htyR hTB hoA htyU hbvsU h
  rw [Proof.Core.proof_only_structure_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.proof_only_structure_loop.body] at h
  obtain ⟨⟨o1, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · obtain ⟨⟨r0, self1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hfPost⟩ := ih.fields_are_proofs hinv htyR hTB (htyU Δ hoA) hf
    cases Result.ok_injective h
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun res en' hc => ?_, (fun _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil]
    cases r0 with
    | Err _ => exact ⟨G1, hp1, trivial⟩
    | Ok b =>
      cases b with
      | false => exact ⟨G1, hp1, trivial⟩
      | true =>
        refine ⟨G1, hp1, T, fun _ _ _ => .instManyNil, fun Δ' hcur hallow => ?_⟩
        exact hfPost Δ' hcur (htyU Δ' hallow)
  · obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
    obtain ⟨aV, haV, h⟩ := bind_eq_ok h
    have hi7Val : i7.val = start.val + iter.start.val := usize_add_val hi7
    have haVGet : en.s.spine_args.val[start.val + iter.start.val]? = some aV := by
      have := vec_index_usize_eq haV
      rwa [hi7Val] at this
    have hltBvs : iter.start.val < bvs.length := Nat.lt_of_lt_of_le hlt hEndLe
    have hltTargs : iter.start.val < targs.length := hfor.length_eq ▸ hltBvs
    have haVEq : bvs[iter.start.val]? = some aV := by
      rw [← hSpArgs iter.start.val hlt, haVGet]
    have haVRead : ReadsVal (EngineRd en) aV (targs[iter.start.val]'hltTargs) :=
      forall₂_getElem_of_eq hfor hltBvs haVEq
    have haVMem : aV ∈ bvs := by
      rw [List.getElem?_eq_getElem hltBvs, Option.some.injEq] at haVEq
      rw [← haVEq]; exact List.getElem_mem hltBvs
    have haValMem : targs[iter.start.val]'hltTargs ∈ targs := List.getElem_mem hltTargs
    obtain ⟨⟨rWh, self1⟩, hwh, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hwhPost⟩ := ih.whnf hinv htyR hTB (htyU Δ hoA) hwh
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    have hStep :
        (∀ res en1, s4 = .inl (res, en1) →
          ProofOnlyLoopPost W G Δ en en1 o T ((targs.take iter.«end».val).drop iter.start.val) res) ∧
        (∀ self2 val1,
          s4 = .inr (self2, induct, ls, sp, params, ctors, i, v, i1, params1, i2, b, b1, i3, v1,
            i4, i5, b2, b3, oId, val1, start, iter1, s, s1, e, c, e1, c1, s2, s3, e2, c2) →
          ∃ G2 P T', EnginePost W G Δ en self2 G2 ∧
            IsPi P ∧ ReadsVal (EngineRd self2) val1 T' ∧ T'.Below self2.d.val ∧
            UsableBy o (G2.handles.val val1) ∧
            Evidence W G2.locals o (.whnf T P) ∧
            Evidence W G2.locals o (.inst P (targs[iter.start.val]'hltTargs) T')) := by
      cases rWh with
      | Err err =>
        cases Result.ok_injective hs4
        exact ⟨fun _ _ hc => by cases hc; exact ⟨G1, hp1, trivial⟩, (fun _ _ hc => by cases hc)⟩
      | Ok pV =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
        obtain ⟨vw2, hvw2, hs4⟩ := bind_eq_ok hs4
        obtain ⟨b4, hb4, hs4⟩ := bind_eq_ok hs4
        cases b4 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          cases Result.ok_injective hs4
          exact ⟨fun _ _ hc => by cases hc; exact ⟨G1, hp1, trivial⟩, (fun _ _ hc => by cases hc)⟩
        | true =>
          simp only [↓reduceIte] at hs4
          have hIsPi : IsPi P := view_is_pi_true hvw2 hPR hb4
          have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
          have haVU1 : UsableBy o (G1.handles.val aV) :=
            (hp1.ghost.valOrigin haVRead).symm ▸ hbvsU aV haVMem
          obtain ⟨⟨rInst, self2⟩, hinst, hs4⟩ := bind_eq_ok hs4
          obtain ⟨G2, hp2, hinstPost⟩ := ih.instantiate hp1.inv hPR hIsPi
            (haVRead.mono hp1.ext) (hPSc _ (hp1.sameD.symm ▸ hTB))
            (hp1.sameD.symm ▸ htargsB _ haValMem) (hPUo Δ hoA) (haVU1 Δ hoA) hinst
          have hp12 := hp1.trans hp2
          cases rInst with
          | Err err =>
            cases Result.ok_injective hs4
            exact ⟨fun _ _ hc => by cases hc; exact ⟨G2, hp12, trivial⟩, (fun _ _ hc => by cases hc)⟩
          | Ok val1 =>
            cases Result.ok_injective hs4
            obtain ⟨T', hT'R, hT'Sc, hT'U, hT'Ev⟩ := hinstPost
            have hJoinRef : ((G1.handles.val pV).join (G1.handles.val aV)).Refines o :=
              origin_join_refines_of_parts hPUo haVU1
            refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
            cases hc
            exact ⟨G2, P, T', hp12, hIsPi, hT'R,
              hT'Sc _ ⟨hPSc _ (hp12.sameD.symm ▸ hTB), hp12.sameD.symm ▸ htargsB _ haValMem⟩,
              usableBy_trans hJoinRef hT'U,
              fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow),
              fun Δ' hcur hallow => hT'Ev Δ' hcur (hJoinRef Δ' hallow)⟩
    cases s4 with
    | inl p1 =>
      rcases p1 with ⟨res, en1⟩
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact hStep.1 res en1 rfl)⟩
    | inr t =>
      rcases t with ⟨self2, induct', ls', sp', params', ctors', i', v', i1', params1', i2',
        b', b1', i3', v1', i4', i5', b2', b3', oId', val1, start', iter1', s', s1', e', c',
        e1', c1', s2', s3', e2', c2'⟩
      -- Note: all fields of `t` match the original ones except `self2, val1, iter1`
      have htEq : (self2, induct', ls', sp', params', ctors', i', v', i1', params1', i2',
          b', b1', i3', v1', i4', i5', b2', b3', oId', val1, start', iter1', s', s1', e', c',
          e1', c1', s2', s3', e2', c2') =
          (self2, induct, ls, sp, params, ctors, i, v, i1, params1, i2, b, b1, i3, v1,
            i4, i5, b2, b3, oId, val1, start, iter1, s, s1, e, c, e1, c1, s2, s3, e2, c2) := by
        cases rWh with
        | Err _ => cases Result.ok_injective hs4
        | Ok pV =>
          obtain ⟨vw2, _, hs4⟩ := bind_eq_ok hs4
          obtain ⟨b4, _, hs4⟩ := bind_eq_ok hs4
          cases b4 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs4; cases Result.ok_injective hs4
          | true =>
            simp only [↓reduceIte] at hs4
            obtain ⟨⟨rInst, _⟩, _, hs4⟩ := bind_eq_ok hs4
            cases rInst with
            | Err _ => cases Result.ok_injective hs4
            | Ok _ => cases Sum.inr.inj (Result.ok_injective hs4); rfl
      cases htEq
      obtain ⟨G2, P, T', hp12, hIsPi, hT'R, hT'B, hT'U, hWhEv, hInstEv⟩ := hStep.2 self2 val1 rfl
      have hSpArgs2 : ∀ j < iter1.«end».val, self2.s.spine_args.val[start.val + j]? = bvs[j]? := by
        intro j hj
        have hj' : j < iter.«end».val := hiter1E ▸ hj
        have hltJ : j < bvs.length := Nat.lt_of_lt_of_le hj' hEndLe
        have hg0 := hSpArgs j hj'
        rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
        exact hp12.ext.spine_args _ _ hg0
      have hbvsU2 : ∀ u ∈ bvs, UsableBy o (G2.handles.val u) := fun u hu => by
        obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
        rw [hp12.ghost.valOrigin hru]; exact hbvsU u hu
      have hrec := ih.proof_only_structure_loop hp12.inv (by rw [hiter1S, hiter1E]; omega) (hiter1E ▸ hEndLe) hSpArgs2
        (hfor.imp (fun _ _ hr => hr.mono hp12.ext))
        (fun a ha => hp12.sameD.symm ▸ htargsB a ha) hT'R hT'B hoA hT'U hbvsU2 h
      have hcombine : ∀ res en',
          ProofOnlyLoopPost W G2 Δ self2 en' o T' ((targs.take iter1.«end».val).drop iter1.start.val) res →
          ProofOnlyLoopPost W G Δ en en' o T ((targs.take iter.«end».val).drop iter.start.val) res := by
        intro res en' ⟨G3, hp3, hpost⟩
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases res with
        | Err _ => trivial
        | Ok bRes =>
          cases bRes with
          | false => trivial
          | true =>
            obtain ⟨Tf, hMany, hFields⟩ := hpost
            rw [hiter1E, hiter1S] at hMany
            rw [list_take_drop_cons hlt (hfor.length_eq ▸ hEndLe)]
            refine ⟨Tf, fun Δ' hcur hallow => ?_, hFields⟩
            exact .instManyCons
              ((hWhEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
              hIsPi
              ((hInstEv.mono_locals hp3.ghost.locals) Δ' hcur hallow)
              (hMany Δ' hcur hallow)
      exact ⟨fun res en' hc => hcombine res en' (hrec.1 res en' hc),
        fun res en' hc => hcombine res en' (hrec.2 res en' hc)⟩

theorem proof_only_structure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    ProofOnlySpec W (Proof.Core.proof_only_structure (Proof.Core.body fs)) := by
  unfold ProofOnlySpec
  intro G Δ en en' induct ls sp us bvs targs o r hinv hlvls hspR hbvs htargsB hparamsLe hoA hbvsU h
  rw [Proof.Core.proof_only_structure.eq_body] at h
  core_opaque dsimp only [Proof.Core.proof_only_structure.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨rDecl, hrDecl, h⟩ := bind_eq_ok h
  cases rDecl with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  | Ok dInd =>
    dsimp only at h
    cases hkind : dInd.kind with
    | Inductive params ni ctors rec refl nst all res idx =>
      rw [hkind] at h
      obtain ⟨di, hdi, _, _, hdiKind, _, _⟩ := decl_info_spec hinv hvw hrDecl
      rw [hkind] at hdiKind
      obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
      have hctorAt : ctors.val[0]? = some ctor := vec_index_usize_eq hctor
      obtain ⟨⟨rCt, self1⟩, hct, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hctPost⟩ := ih.const_type hinv hlvls hct
      cases rCt with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok ty0 =>
        obtain ⟨T0, hT0R, hT0Cl, hT0O, hT0Ev⟩ := hctPost
        simp only [lift, bind_ok] at h
        obtain ⟨spNode, hspNode, h⟩ := bind_eq_ok h
        have hspGet : self1.s.spines.val[sp.val]? = some spNode := by
          have := vec_index_usize_eq hspNode
          rwa [cast_u32_usize_val] at this
        have hbvs1 := hbvs.mono hp1.ext
        have hfor0 : List.Forall₂ (ReadsVal (EngineRd en)) bvs targs := by
          obtain ⟨bvs', hbvs', hfor'⟩ := SpineHandles.of_reads hspR
          have : bvs = bvs' := SpineHandles.functional hbvs hbvs'
          exact this ▸ hfor'
        have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) bvs targs :=
          hfor0.imp (fun _ _ hr => hr.mono hp1.ext)
        obtain ⟨_, hSpArgs1⟩ := spineHandles_get hbvs1 hspGet
        have hparamsLeTargs : params.val ≤ targs.length := hparamsLe di params ni ctors rec refl nst all res idx hdi hdiKind
        have hparamsLeBvs : params.val ≤ bvs.length := hfor0.length_eq ▸ hparamsLeTargs
        have hbvsU1 : ∀ u ∈ bvs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor0 hu
          rw [hp1.ghost.valOrigin hru]; exact hbvsU u hu
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        have hloop := ih.proof_only_structure_loop hp1.inv (Nat.zero_le _) hparamsLeBvs
          (fun j hj => by
            have := hSpArgs1 j (Nat.lt_of_lt_of_le hj hparamsLeBvs)
            simpa [cast_u32_usize_val] using this)
          hfor1 (fun a ha => hp1.sameD.symm ▸ htargsB a ha) hT0R (hT0Cl _)
          hoA (by rw [hT0O]; exact fun _ _ => trivial) hbvsU1 hs1
        have hfinish : ∀ {rX : core.result.Result Bool nbe.Failure},
            ProofOnlyLoopPost W G1 Δ self1 en' o T0 (targs.take params.val) rX →
            ∃ G', EnginePost W G Δ en en' G' ∧
              match rX with
              | .Err _ => True
              | .Ok false => True
              | .Ok true => Evidence W G'.locals o (.proofOnly induct us targs) := by
          intro rX ⟨G2, hp2, hpost⟩
          have hp12 := hp1.trans hp2
          refine ⟨G2, hp12, ?_⟩
          cases rX with
          | Err _ => trivial
          | Ok b =>
            cases b with
            | false => trivial
            | true =>
              obtain ⟨Tf, hMany, hFields⟩ := hpost
              refine fun Δ' hcur hallow => ?_
              exact .proofOnly hdi hdiKind hctorAt hparamsLeTargs
                ((hT0Ev.mono_locals hp2.ghost.locals) Δ' hcur trivial)
                (hMany Δ' hcur hallow) (hFields Δ' hcur hallow)
        cases s1 with
        | inl p =>
          rcases p with ⟨r0, en0⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact hfinish (by simpa using hloop.1 _ _ rfl)
        | inr p =>
          rcases p with ⟨r0, en0⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact hfinish (by simpa using hloop.2 _ _ rfl)
    | _ =>
      rw [hkind] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, trivial⟩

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
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    have hs0Post :
        (∀ res en1, s0 = .inl (res, en1) →
          MajorPremiseLoopPost W G Δ en en1 o T (preVals.drop iter.iter.i) res) ∧
        (∀ res en1, s0 = .inr (res, en1) →
          MajorPremiseLoopPost W G Δ en en1 o T (preVals.drop iter.iter.i) res) := by
      cases rWh with
      | Err err =>
        cases Result.ok_injective hs0
        exact ⟨fun _ _ hc => by cases hc; exact ⟨G1, hp1, trivial⟩, (fun _ _ hc => by cases hc)⟩
      | Ok pV =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
        obtain ⟨vw, hvw, hs0⟩ := bind_eq_ok hs0
        obtain ⟨bPi, hbPi, hs0⟩ := bind_eq_ok hs0
        cases bPi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs0
          obtain ⟨⟨f, self2⟩, hmfe, hs0⟩ := bind_eq_ok hs0
          have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) pre.val preVals :=
            hfor.imp (fun _ _ hr => hr.mono hp1.ext)
          have hallow1 : ∀ u ∈ pre.val, (G1.handles.val u).Allows Δ := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor hu
            rw [hp1.ghost.valOrigin hru]; exact hpreU u hu Δ hoA
          obtain ⟨G2, hp2⟩ := Inv.of_major_function_expected hp1.inv (lvlsReads_mono hlvls hp1.ext) hfor1 hallow1 hmfe
          cases Result.ok_injective hs0
          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G2, hp1.trans hp2, trivial⟩),
            fun _ _ hc => by cases hc⟩
        | true =>
          simp only [↓reduceIte] at hs0
          have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
          have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
          obtain ⟨⟨rDom, self2⟩, hdom, hs0⟩ := bind_eq_ok hs0
          obtain ⟨G2, hp2, hdomPost⟩ := ih.lam_domain hp1.inv hPR (.inr hIsPi)
            (hPSc _ (hp1.sameD.symm ▸ hTB)) (hPUo Δ hoA) hdom
          have hp12 := hp1.trans hp2
          cases Result.ok_injective hs0
          refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
          cases hc
          refine ⟨G2, hp12, ?_⟩
          cases rDom with
          | Err _ => trivial
          | Ok domV =>
            obtain ⟨D, hDR, hDSc, hDU, hDEv⟩ := hdomPost
            rw [hdropNil]
            refine ⟨T, P, D, hDR, fun k ⟨hTk, _⟩ => hDSc k (hPSc k hTk),
              usableBy_trans hPUo hDU,
              fun _ _ _ => .instManyNil,
              fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow),
              hIsPi,
              fun Δ' hcur hallow => hDEv Δ' hcur (hPUo Δ' hallow)⟩
    cases s0 with
    | inl p =>
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc; exact hs0Post.1 _ _ rfl), (fun _ _ hc => by cases hc)⟩
    | inr p =>
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc; exact hs0Post.2 _ _ rfl)⟩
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
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    have hs0Post :
        (∀ res en1, s0 = .inl (res, en1) →
          MajorPremiseLoopPost W G Δ en en1 o T (preVals.drop iter.iter.i) res) ∧
        (∀ self2 val1, s0 = .inr (self2, n, levels, val1, iter1) →
          ∃ G2 P T', EnginePost W G Δ en self2 G2 ∧
            IsPi P ∧ ReadsVal (EngineRd self2) val1 T' ∧
            ScopedBy (fun k => T.Below k ∧ (preVals[iter.iter.i]'hltVals).Below k) T' ∧
            UsableBy o (G2.handles.val val1) ∧
            Evidence W G2.locals o (.whnf T P) ∧
            Evidence W G2.locals o (.inst P (preVals[iter.iter.i]'hltVals) T')) := by
      cases rWh with
      | Err err =>
        cases Result.ok_injective hs0
        exact ⟨fun _ _ hc => by cases hc; exact ⟨G1, hp1, trivial⟩, (fun _ _ hc => by cases hc)⟩
      | Ok pV =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := hwhPost
        obtain ⟨vw, hvw, hs0⟩ := bind_eq_ok hs0
        obtain ⟨bPi, hbPi, hs0⟩ := bind_eq_ok hs0
        cases bPi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs0
          obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
          obtain ⟨hs1Val, _⟩ := slice_range_to_val hs1
          obtain ⟨⟨f, self2⟩, hmfe, hs0⟩ := bind_eq_ok hs0
          have hfor1 : List.Forall₂ (ReadsVal (EngineRd self1)) s1.val
              (preVals.take iter.count.val) := by
            rw [hs1Val]
            exact forall₂_take (hfor.imp (fun _ _ hr => hr.mono hp1.ext)) iter.count.val
          have hallow1 : ∀ u ∈ s1.val, (G1.handles.val u).Allows Δ := fun u hu => by
            rw [hs1Val] at hu
            have huPre := List.mem_of_mem_take hu
            obtain ⟨_, hru⟩ := forall₂_mem_readsVal hfor huPre
            rw [hp1.ghost.valOrigin hru]; exact hpreU u huPre Δ hoA
          obtain ⟨G2, hp2⟩ := Inv.of_major_function_expected hp1.inv (lvlsReads_mono hlvls hp1.ext) hfor1 hallow1 hmfe
          cases Result.ok_injective hs0
          exact ⟨(fun _ _ hc => by cases hc; exact ⟨G2, hp1.trans hp2, trivial⟩),
            fun _ _ hc => by cases hc⟩
        | true =>
          simp only [↓reduceIte] at hs0
          have hIsPi : IsPi P := view_is_pi_true hvw hPR hbPi
          have hPUo : UsableBy o (G1.handles.val pV) := usableBy_trans htyU hPU
          have haVU1 : UsableBy o (G1.handles.val aV) :=
            (hp1.ghost.valOrigin haVRead).symm ▸ hpreU aV haVMem
          obtain ⟨⟨rInst, self2⟩, hinst, hs0⟩ := bind_eq_ok hs0
          obtain ⟨G2, hp2, hinstPost⟩ := ih.instantiate hp1.inv hPR hIsPi
            (haVRead.mono hp1.ext) (hPSc _ (hp1.sameD.symm ▸ hTB))
            (hp1.sameD.symm ▸ hpreB _ haValMem) (hPUo Δ hoA) (haVU1 Δ hoA) hinst
          have hp12 := hp1.trans hp2
          cases rInst with
          | Err err =>
            cases Result.ok_injective hs0
            exact ⟨fun _ _ hc => by cases hc; exact ⟨G2, hp12, trivial⟩, (fun _ _ hc => by cases hc)⟩
          | Ok val1 =>
            cases Result.ok_injective hs0
            obtain ⟨T', hT'R, hT'Sc, hT'U, hT'Ev⟩ := hinstPost
            have hJoinRef : ((G1.handles.val pV).join (G1.handles.val aV)).Refines o :=
              origin_join_refines_of_parts hPUo haVU1
            refine ⟨(fun _ _ hc => by cases hc), fun _ _ hc => ?_⟩
            cases hc
            exact ⟨G2, P, T', hp12, hIsPi, hT'R,
              fun k ⟨hTk, haK⟩ => hT'Sc k ⟨hPSc k hTk, haK⟩,
              usableBy_trans hJoinRef hT'U,
              fun Δ' hcur hallow => (hPEv.mono_locals hp2.ghost.locals) Δ' hcur (htyU Δ' hallow),
              fun Δ' hcur hallow => hT'Ev Δ' hcur (hJoinRef Δ' hallow)⟩
    cases s0 with
    | inl p =>
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc; exact hs0Post.1 _ _ rfl), (fun _ _ hc => by cases hc)⟩
    | inr t =>
      rcases t with ⟨self2, n', levels', val1, iter1'⟩
      have htEq : (self2, n', levels', val1, iter1') = (self2, n, levels, val1, iter1) := by
        cases rWh with
        | Err _ => cases Result.ok_injective hs0
        | Ok _ =>
          obtain ⟨vw, _, hs0⟩ := bind_eq_ok hs0
          obtain ⟨bPi, _, hs0⟩ := bind_eq_ok hs0
          cases bPi with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs0
            obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
            cases Result.ok_injective hs0
          | true =>
            simp only [↓reduceIte] at hs0
            obtain ⟨⟨rInst, _⟩, _, hs0⟩ := bind_eq_ok hs0
            cases rInst with
            | Err _ => cases Result.ok_injective hs0
            | Ok _ => cases Sum.inr.inj (Result.ok_injective hs0); rfl
      cases htEq
      obtain ⟨G2, P, T', hp12, hIsPi, hT'R, hT'Sc, hT'U, hWhEv, hInstEv⟩ := hs0Post.2 self2 val1 rfl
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
        | Err _ => trivial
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
    exact ⟨G1, hp1, trivial⟩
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
    have hfinish : ∀ {rX : core.result.Result nbe.V nbe.Failure},
        MajorPremiseLoopPost W G1 Δ self1 en' o T0 preVals rX →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match rX with
          | .Err _ => True
          | .Ok dom =>
            ∃ D, ReadsVal (EngineRd en') dom D ∧
              ScopedBy (fun k => ∀ a ∈ preVals, a.Below k) D ∧
              UsableBy o (G'.handles.val dom) ∧
              Evidence W G'.locals o (.majorPremise n us preVals D) := by
      intro rX ⟨G2, hp2, hpost⟩
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases rX with
      | Err _ => trivial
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
  intro G Δ iter en induct levels sp params expected expected1 en_ el esp cs es
    s s1 e c s2 s3 e1 c1 cVs eVs cArgs eArgs o out
    hinv hle hEndC hEndE hCArgs hEArgs hforC hforE hcB heB hoA hcU heU h
  rw [Proof.Core.constructor_of_family_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.constructor_of_family_loop.body] at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun en' hc => ?_, (fun _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil, list_take_drop_nil]
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .convArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨caV, hcaV, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨eaV, heaV, h⟩ := bind_eq_ok h
    have hi1Val : i1.val = cs.val + iter.start.val := usize_add_val hi1
    have hi2Val : i2.val = es.val + iter.start.val := usize_add_val hi2
    have hltCVs : iter.start.val < cVs.length := Nat.lt_of_lt_of_le hlt hEndC
    have hltEVs : iter.start.val < eVs.length := Nat.lt_of_lt_of_le hlt hEndE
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
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    cases rConv with
    | Err err =>
      cases Result.ok_injective hs4
      cases Result.ok_injective h
      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs4
        cases Result.ok_injective hs4
        cases Result.ok_injective h
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h; rfl)⟩)⟩
      | true =>
        simp only [↓reduceIte] at hs4
        cases Result.ok_injective hs4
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
        refine ⟨fun en' hc => ?_, fun res en' hc => ?_⟩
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
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 res en' hc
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
    exact ⟨G1, hp1, trivial⟩
  | Ok expW =>
    obtain ⟨E', hE'R, hE'Sc, hE'U, hE'Ev⟩ := hwhPost
    have hE'Uo : UsableBy o (G1.handles.val expW) := usableBy_trans hEU hE'U
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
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
          subst henEq
          cases hE'R with
          | neutral hsv' hhR hespR =>
            rw [hsv] at hsv'; cases hsv'
            cases hhR with
            | const helR =>
              rename_i iargs eus
              obtain ⟨eVs, heVs, hforE⟩ := SpineHandles.of_reads hespR
              obtain ⟨_, hNeuU⟩ := hp1.inv.neuOrigin expW (.Const en_ el cls) esp eVs hsv heVs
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
                    rcases p with ⟨r0, en0⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨G3, hp3, hfalse⟩ := hloop.2 r0 en0 rfl
                    refine ⟨G3, hp12.trans hp3, ?_⟩
                    cases r0 with
                    | Err _ => trivial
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

/-! ### 7. `same_family_instance_loop` and `same_family_instance` -/

theorem same_family_instance_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    SameFamilyLoopSpec W (Proof.Core.same_family_instance_loop (Proof.Core.body fs)) := by
  unfold SameFamilyLoopSpec
  intro G Δ iter en actual expected actual1 expected1 an al asp en_ el esp as_ es len
    s s1 e c s2 s3 e1 c1 s4 s5 e2 c2 aVs eVs aArgs eArgs o out
    hinv hle hEndA hEndE hAArgs hEArgs hforA hforE haB heB hoA haU heU h
  rw [Proof.Core.same_family_instance_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.same_family_instance_loop.body] at h
  obtain ⟨⟨oNext, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    have heqSE : iter.start.val = iter.«end».val := by omega
    refine ⟨fun en' hc => ?_, (fun _ _ hc => by cases hc)⟩
    cases hc
    rw [heqSE, list_take_drop_nil, list_take_drop_nil]
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .convArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨aV, haV, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨eV, heV, h⟩ := bind_eq_ok h
    have hi1Val : i1.val = as_.val + iter.start.val := usize_add_val hi1
    have hi2Val : i2.val = es.val + iter.start.val := usize_add_val hi2
    have hltAVs : iter.start.val < aVs.length := Nat.lt_of_lt_of_le hlt hEndA
    have hltEVs : iter.start.val < eVs.length := Nat.lt_of_lt_of_le hlt hEndE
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
    obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
    cases rConv with
    | Err err =>
      cases Result.ok_injective hs6
      cases Result.ok_injective h
      exact ⟨(fun _ hc => by cases hc), (fun _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs6
        cases Result.ok_injective hs6
        cases Result.ok_injective h
        exact ⟨(fun _ hc => by cases hc),
          (fun _ _ hc => by cases hc; exact ⟨G1, hp1, (fun _ h => by cases h; rfl)⟩)⟩
      | true =>
        simp only [↓reduceIte] at hs6
        cases Result.ok_injective hs6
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
        refine ⟨fun en' hc => ?_, fun res en' hc => ?_⟩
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
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 res en' hc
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
    exact ⟨G1, hp1, trivial⟩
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
      exact ⟨G2, hp12, trivial⟩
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
                        obtain ⟨_, hNeuAU⟩ := hp2.inv.neuOrigin actW (.Const an al c1) asp aVs hsv1 haVs
                        obtain ⟨_, hNeuEU⟩ := hp2.inv.neuOrigin expW (.Const an el c2) esp eVs hsv2 heVs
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
                              rcases p with ⟨r0, en0⟩
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              obtain ⟨G4, hp4, hfalse⟩ := hloop.2 r0 en0 rfl
                              refine ⟨G4, hp13.trans hp4, ?_⟩
                              cases r0 with
                              | Err _ => trivial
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

end Layered.Nbe.Physical
