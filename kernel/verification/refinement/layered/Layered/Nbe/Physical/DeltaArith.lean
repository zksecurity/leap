import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC1

/-!
# Batch C1 Group 3: Delta Unfolding and Native Arithmetic (`DeltaArith`)

Proves all 8 `Proof.Core` step theorems for delta reduction and native `Nat` arithmetic:
- `definition_step`
- `delta_step_closure_step`
- `unfold_body_step`
- `delta_step_step`
- `increment_operand_loop_step`
- `increment_operand_step`
- `native_arithmetic_step`
- `unfold_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem lvlsReads_functional {R : Rd} {l : nbe.List} {us₁ us₂ : List Lvl}
    (h₁ : R.LvlsReads l us₁) (h₂ : R.LvlsReads l us₂) : us₁ = us₂ := by
  obtain ⟨sl₁, hsl₁, hf₁⟩ := h₁
  obtain ⟨sl₂, hsl₂, hf₂⟩ := h₂
  rw [hsl₁] at hsl₂; cases hsl₂
  generalize hslv : sl₁.val = ls at hf₁ hf₂
  clear hslv
  induction hf₁ generalizing us₂ with
  | nil => cases hf₂; rfl
  | cons ha _ ih =>
    cases hf₂ with
    | cons hb hrest => rw [ha.functional hb, ih hrest]

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h1 := h { depth := 0, params := [], scope := 0, context := c + 1, unsafe_ := false, partial_ := false, locals := fun _ => none } trivial
    change c + 1 = c at h1
    omega

private theorem scopedBy_closed {a b : CVal} (ha : Closed a) (hsc : ScopedBy a.Below b) :
    Closed b := fun k => hsc k (ha k)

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

private theorem origin_joinList_pair (o0 o1 : LocalOrigin) :
    LocalOrigin.joinList [o0, o1] = o0.join o1 := by
  simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]

private theorem origin_join_refines_left (o0 o1 : LocalOrigin) :
    o0.Refines (o0.join o1) := fun _ h => LocalOrigin.join_allows_left h

private theorem origin_join_refines_right_of_allows {Δ : Ctx} {o0 o1 : LocalOrigin}
    (h0 : o0.Allows Δ) (h1 : o1.Allows Δ) :
    o1.Refines (o0.join o1) := fun _ h =>
  LocalOrigin.join_allows_right h (fun c1 c2 hc1 hc2 => by
    rw [hc1] at h0; rw [hc2] at h1; exact h0.symm.trans h1)

private theorem array_empty_to_slice_val_da :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem slice_index_0_2 {α : Type} {sl : Slice α} {x0 x1 y : α}
    (hsl : sl.val = [x0, x1]) (h : Slice.index_usize sl 0#usize = ok y) : y = x0 := by
  have hsp := Slice.index_usize_spec sl 0#usize (by simp [hsl])
  rw [h, WP.spec_ok] at hsp
  simp only [hsl] at hsp
  exact hsp

private theorem slice_index_1_2 {α : Type} {sl : Slice α} {x0 x1 y : α}
    (hsl : sl.val = [x0, x1]) (h : Slice.index_usize sl 1#usize = ok y) : y = x1 := by
  have hsp := Slice.index_usize_spec sl 1#usize (by simp [hsl])
  rw [h, WP.spec_ok] at hsp
  simp only [hsl] at hsp
  exact hsp

private theorem list_len_two_elim {α : Type} {l : List α} (h : l.length = 2) :
    ∃ x0 x1, l = [x0, x1] := by
  cases l with
  | nil => simp at h
  | cons x0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons x1 l2 =>
      cases l2 with
      | nil => exact ⟨x0, x1, rfl⟩
      | cons _ _ => simp at h

private theorem nat_op_eq_add {op : nbe.NatOp}
    (h : nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq op nbe.NatOp.Add = ok true) :
    op = .Add := by
  cases op <;> simp [nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq, nbe.NatOp.read_discriminant] at h; rfl

private theorem biguint_is_one_true {b : num_bigint.biguint.BigUint}
    (h : num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.is_one b = ok true) :
    b.val = 1 := by
  unfold num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.is_one at h
  simpa using Result.ok_injective h

private theorem biguint_is_zero_iff {b : num_bigint.biguint.BigUint} {res : Bool}
    (h : num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero b = ok res) :
    res = true ↔ b.val = 0 := by
  simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero_spec,
    Result.ok.injEq] at h
  subst h; simp

private theorem biguint_eq_iff {a b : num_bigint.biguint.BigUint} {res : Bool}
    (h : num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq a b = ok res) :
    res = true ↔ a.val = b.val := by
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec,
    Result.ok.injEq] at h
  subst h; simp

private theorem biguint_ge_iff {a b : num_bigint.biguint.BigUint} {res : Bool}
    (h : core.cmp.PartialOrd.ge.trait_default
      num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint a b = ok res) :
    res = true ↔ b.val ≤ a.val := by
  unfold core.cmp.PartialOrd.ge.trait_default core.cmp.PartialOrd.ge.default
    core.cmp.PartialOrd.ge_body num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint at h
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp_spec] at h
  cases hcmp : compare a.val b.val <;> rw [hcmp] at h <;> simp at h
  · have hlt : a.val < b.val := Nat.compare_eq_lt.mp hcmp
    subst h; constructor <;> intro h1 <;> [cases h1; omega]
  · have heq : a.val = b.val := Nat.compare_eq_eq.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]
  · have hgt : b.val < a.val := Nat.compare_eq_gt.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]

private theorem biguint_le_iff {a b : num_bigint.biguint.BigUint} {res : Bool}
    (h : core.cmp.PartialOrd.le.trait_default
      num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint a b = ok res) :
    res = true ↔ a.val ≤ b.val := by
  unfold core.cmp.PartialOrd.le.trait_default core.cmp.PartialOrd.le.default
    core.cmp.PartialOrd.le_body num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint at h
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp_spec] at h
  cases hcmp : compare a.val b.val <;> rw [hcmp] at h <;> simp at h
  · have hlt : a.val < b.val := Nat.compare_eq_lt.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]
  · have heq : a.val = b.val := Nat.compare_eq_eq.mp hcmp
    subst h; constructor <;> intro _ <;> [omega; rfl]
  · have hgt : b.val < a.val := Nat.compare_eq_gt.mp hcmp
    subst h; constructor <;> intro h1 <;> [cases h1; omega]

private theorem v_eq_true {x y : nbe.V}
    (h : nbe.V.Insts.CoreCmpPartialEqV.eq x y = ok true) : x = y := by
  unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
  simpa [core.cmp.impls.PartialEqU32.eq] using Result.ok_injective h

private theorem neutral_slot_of_val {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    (h : (EngineRd en).slotVal v = some (.Neutral hd sp)) :
    ∃ sl, en.s.vals.val[v.val]? = some sl ∧ sl.val = .Neutral hd sp := by
  unfold Rd.slotVal at h
  cases hg : en.s.vals.val[v.val]? with
  | none => simp [hg] at h
  | some sl => simp [hg] at h; exact ⟨sl, rfl, h⟩

private theorem pendingChain_origRoot_reads {W G en add one vOne origRoot aOrig curRoot aCur revP}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hCur : ReadsVal (EngineRd en) curRoot aCur) :
    ReadsVal (EngineRd en) origRoot aOrig := by
  induction h with
  | nil => exact hCur
  | cons _ hOpR _ _ _ _ _ _ _ _ ih => exact ih hOpR

private theorem pendingChain_origRoot_usable {W G Δ en add one vOne origRoot aOrig curRoot aCur revP}
    (hinv : Inv W G Δ en)
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP) :
    UsableBy (G.handles.val origRoot) (G.handles.val curRoot) := by
  induction h with
  | nil => exact fun _ h => h
  | @cons curR _ op _ app ls sp _ _ _ _ hAppNeu _ hsp _ huOpApp _ _ _ ih =>
    obtain ⟨slApp, hgetApp, hslApp⟩ := hAppNeu
    have hsvApp : (EngineRd en).slotVal app = some (.Neutral (.Const add ls .Definition) sp) := by
      simp [Rd.slotVal, hgetApp, hslApp]
    have huAppCur : UsableBy (G.handles.val app) (G.handles.val curR) :=
      (hinv.neuOrigin app (.Const add ls .Definition) sp [curR, one] hsvApp hsp).2 curR (by simp)
    exact (huAppCur.trans huOpApp).trans ih

private theorem pendingChain_below {W G en add one vOne origRoot aOrig curRoot aCur revP k}
    (h : PendingChain W G en add one vOne origRoot aOrig curRoot aCur revP)
    (hOrig : aOrig.Below k) : aCur.Below k := by
  induction h with
  | nil => exact hOrig
  | cons _ _ _ _ _ _ _ hsc _ _ ih =>
    exact (CVal.Below.neutral_inv (hsc k ih)).2 _ (by simp)

/-! ### 1. `definition` -/

theorem definition_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    DefinitionSpec W (Proof.Core.definition (Proof.Core.body fs)) := by
  rw [Proof.Core.definition.eq_body]
  intro G Δ en en' n lvls us r hinv hlvls hcall
  core_opaque dsimp only [Proof.Core.definition.body] at hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have hmem := hashmap_get_mem_u32_list ho
    obtain ⟨us0, d, val, hints, a, σ₀, hl0, hd, hkind, hsafe, hlen, ha, hcl, hGv, hroot, hev⟩ :=
      hinv.cache.unfolded n lvls v hmem
    have husEq : us0 = us := lvlsReads_functional hl0 hlvls
    subst husEq
    exact ⟨G, EnginePost.refl hinv, d, val, hints, σ₀, a, hd, hkind, hsafe, hlen, hroot, ha, hcl, hGv, hev⟩
  | none =>
    obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rd, hrd, hcall⟩ := bind_eq_ok hcall
    cases rd with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | Ok val =>
      dsimp only at hcall
      obtain ⟨di, hdi, hdiP, _, hdiK, hdiU, hdiPa⟩ := hinv.world.decl vw n val hvw hrd
      cases hvk : val.kind with
      | Definition value hints =>
        rw [hvk] at hcall
        have hkind : di.kind = .Definition value hints := hdiK.trans hvk
        cases hu : val.unsafe_ with
        | true =>
          rw [hu] at hcall; simp only [↓reduceIte] at hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G, EnginePost.refl hinv, trivial⟩
        | false =>
          rw [hu] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hpa : val.«partial» with
          | true =>
            rw [hpa] at hcall; simp only [↓reduceIte] at hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | false =>
            rw [hpa] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
            obtain ⟨sl, hsl, hcall⟩ := bind_eq_ok hcall
            by_cases hne : (alloc.vec.Vec.len val.params != Slice.len sl) = true
            · simp only [hne, ↓reduceIte] at hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
              have hlenVal : val.params.val.length = sl.val.length := by
                simpa [bne_iff_ne] using hne
              have ⟨sl0, hsl0, hfor0⟩ := hlvls
              have hslEq : sl = sl0 := by
                obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
                unfold nbe.View.levels at hsl
                simp only [lift, bind_ok] at hsl
                have hg := vec_index_usize_eq hsl
                rw [hs, cast_u32_usize_val, hsl0] at hg
                exact (Option.some.inj hg).symm
              subst hslEq
              have hlen : di.params.length = us.length := by
                rw [hdiP, hlenVal, hfor0.length_eq]
              have hsafe : di.Safe := ⟨hdiU.trans hu, hdiPa.trans hpa⟩
              obtain ⟨⟨r1, self1⟩, hsr, hcall⟩ := bind_eq_ok hcall
              obtain ⟨G1, hp1, hsrOut⟩ := Inv.of_subst_root hinv hdi hlvls hlen hsr
              cases r1 with
              | Err e =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp1, trivial⟩
              | Ok val1 =>
                obtain ⟨σ, hrep1, hroot1, hOrig1⟩ := hsrOut
                have hσBelAll : ∀ k, σ.Below k := by
                  intro k
                  cases σ with
                  | mk f cells =>
                    have hnil : cells = [] := hroot1.1
                    subst hnil; exact CEnv.Below.root
                obtain ⟨⟨r2, self2⟩, heval, hcall⟩ := bind_eq_ok hcall
                obtain ⟨G2, hp2, hevOut⟩ := hc.eval hp1.inv hrep1 (hσBelAll _)
                  (by rw [hOrig1]; trivial) heval
                have hp02 := hp1.trans hp2
                cases r2 with
                | Err e =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G2, hp02, trivial⟩
                | Ok val2 =>
                  obtain ⟨a, haR, haSc, haU, haEv⟩ := hevOut
                  have hNoFree : ¬ HasFree W value := (hinv.world.declNoFree n di hdi).2.1 value hints hkind
                  have hevOrig : evalOrigin W Δ G2.handles val1 value = .independent := by
                    rw [evalOrigin_no_free hNoFree, hp2.ghost.envOrigin hrep1, hOrig1]
                  rw [hevOrig] at haU haEv
                  have haCl : Closed a := fun k => haSc k (hσBelAll k)
                  have haO : G2.handles.val val2 = .independent := usableBy_indep_eq haU
                  obtain ⟨⟨_, hm⟩, hhm, hcall⟩ := bind_eq_ok hcall
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  have hp3 := Inv.setUnfolded hp2.inv (hashmap_insert_mem_u32_list hhm)
                    (hp02.ext.lvls hlvls) hdi hkind hsafe hlen haR haCl haO hroot1 haEv
                  exact ⟨G2, hp02.trans hp3, di, value, hints, σ, a, hdi, hkind, hsafe, hlen,
                    hroot1, haR.mono hp3.ext, haCl, haO, haEv⟩
      | _ =>
        rw [hvk] at hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.refl hinv, trivial⟩

/-! ### 2. `delta_step.closure` and `unfold_body` -/

private def UnfoldBodyPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (n : U32) (us : List Lvl) (args : List CVal) (vs : List nbe.V)
    (r : core.result.Result (Option nbe.V) nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok none => True
    | .Ok (some out) =>
      ∃ b, ReadsVal (EngineRd en') out b ∧
        ScopedBy (CVal.neutral (.const n us .Definition) args).Below b ∧
        UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
        Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
          (.step (.neutral (.const n us .Definition) args) b)

private theorem unfold_body_common {W G Δ} {fs : Proof.Core.Functions}
    {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure}
    (hc : CoreContract W fs)
    (hinv : Inv W G Δ en)
    (hlvls : (EngineRd en).LvlsReads lvls us)
    (hspR : Reads (EngineRd en) .spine sp args)
    (hspH : SpineHandles (EngineRd en) sp vs)
    (hargsBel : ∀ a ∈ args, a.Below en.d.val)
    (hvsAllow : ∀ u ∈ vs, (G.handles.val u).Allows Δ)
    (hcall : (do
      let (r0, self1) ← Proof.Core.definition fs en n lvls
      match r0 with
      | core.result.Result.Ok val =>
        match val with
        | none => ok (r0, self1)
        | some h =>
          let (r1, self2) ← Proof.Core.apply_spine fs self1 h sp
          let r2 ← core.result.Result.map
            (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) r1 ()
          ok (r2, self2)
      | core.result.Result.Err _ => ok (r0, self1)) = ok (r, en')) :
    UnfoldBodyPost W G Δ en en' n us args vs r := by
  obtain ⟨⟨r0, self1⟩, hdef, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hdefPost⟩ := hc.definition hinv hlvls hdef
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, trivial⟩
  | Ok opt =>
    cases opt with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
    | some h =>
      obtain ⟨d, value, hints, σ₀, hval, hd, hkind, hsafe, hlen, hroot, hhR, hhCl, hhO, hhEv⟩ := hdefPost
      obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
      have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
      subst vs0
      have hmapEq : vs.map G1.handles.val = vs.map G.handles.val :=
        List.map_congr_left (fun u hu => forall₂_valOrigin_eq hp1.ghost hfor u hu)
      obtain ⟨⟨r1, self2⟩, happ, hcall⟩ := bind_eq_ok hcall
      obtain ⟨r2, hr2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨G2, hp2, happPost⟩ := hc.apply_spine hp1.inv hhR
        (hspR.mono hp1.ext) (hspH.mono hp1.ext) (hhCl _)
        (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
        (by rw [hhO]; trivial)
        (fun u hu => by rw [forall₂_valOrigin_eq hp1.ghost hfor u hu]; exact hvsAllow u hu) happ
      have hp02 := hp1.trans hp2
      cases r1 with
      | Err e =>
        unfold core.result.Result.map at hr2
        cases Result.ok_injective hr2
        exact ⟨G2, hp02, trivial⟩
      | Ok out =>
        unfold core.result.Result.map
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr2
        simp only [bind_ok] at hr2
        cases Result.ok_injective hr2
        obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := happPost
        rw [hhO, LocalOrigin.join_independent_left, hmapEq] at hbU hbEv
        refine ⟨G2, hp02, b, hbR,
          fun k hk => hbSc k ⟨hhCl k, (CVal.Below.neutral_inv hk).2⟩, hbU, ?_⟩
        intro Δ' hL hO
        exact .stepDelta hd hkind hsafe hlen hroot
          (Evidence.mono_locals hp2.ghost.locals hhEv Δ' hL trivial)
          (hbEv Δ' hL hO)

theorem delta_step_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    DeltaStepClosureSpec W
      (Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once.eq_body]
  intro G Δ en en' n lvls sp us args vs r hinv hlvls hspR hspH hargsBel hvsAllow hcall
  core_opaque dsimp only
    [Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once.body] at hcall
  exact unfold_body_common hc hinv hlvls hspR hspH hargsBel hvsAllow hcall

theorem unfold_body_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnfoldBodySpec W (Proof.Core.unfold_body (Proof.Core.body fs)) := by
  rw [Proof.Core.unfold_body.eq_body]
  intro G Δ en en' n lvls sp us args vs r hinv hlvls hspR hspH hargsBel hvsAllow hcall
  core_opaque dsimp only [Proof.Core.unfold_body.body] at hcall
  exact unfold_body_common hc hinv hlvls hspR hspH hargsBel hvsAllow hcall

/-! ### 3. `delta_step` -/

theorem delta_step_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    DeltaStepSpec W (Proof.Core.delta_step (Proof.Core.body fs)) := by
  rw [Proof.Core.delta_step.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow hcall
  core_opaque dsimp only [Proof.Core.delta_step.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v2, hv2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨slot, hget, hslVal, hsv⟩ := view_val_spec hvw hv2
  cases v2 with
  | Neutral h sp =>
    cases h with
    | Const n levels c =>
      cases c with
      | Definition =>
        simp only [lift, bind_ok] at hcall
        obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
        split at hcall
        · split at hcall
          · exact hc.step hinv hread hbel hallow hcall
          · obtain ⟨v3, hv3, hcall⟩ := bind_eq_ok hcall
            obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
            split at hcall
            · obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
              obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
              split at hcall
              · obtain ⟨argsSl, hargsSl, hcall⟩ := bind_eq_ok hcall
                obtain ⟨a0, ha0, hcall⟩ := bind_eq_ok hcall
                obtain ⟨a1, ha1, hcall⟩ := bind_eq_ok hcall
                obtain ⟨⟨b1, self1⟩, hcl1, hcall⟩ := bind_eq_ok hcall
                obtain ⟨hp1, _⟩ := Inv.of_closed hinv hcl1
                obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
                have hs2Case :
                    (∃ self2, s2 = .inl self2 ∧ EnginePost W G Δ en self2 G) ∨
                    (∃ p, s2 = .inr p ∧ StepResult W G Δ en p.2 v a p.1) := by
                  cases b1 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                    cases Result.ok_injective hs2
                    exact .inl ⟨self1, rfl, hp1⟩
                  | true =>
                    simp only [↓reduceIte] at hs2
                    obtain ⟨⟨b2, self2⟩, hcl2, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨hp2, _⟩ := Inv.of_closed hp1.inv hcl2
                    have hp02 := hp1.trans hp2
                    cases b2 with
                    | false =>
                      cases Result.ok_injective hs2
                      exact .inl ⟨self2, rfl, hp02⟩
                    | true =>
                      obtain ⟨⟨r0, self3⟩, hst, hs2⟩ := bind_eq_ok hs2
                      cases Result.ok_injective hs2
                      obtain ⟨G3, hp3, hstPost⟩ := hc.step hp2.inv (hread.mono hp02.ext)
                        (hp02.sameD.symm ▸ hbel) hallow hst
                      refine .inr ⟨(r0, self3), rfl, G3, hp02.trans hp3, ?_⟩
                      cases r0 with
                      | Err _ => trivial
                      | Ok opt => exact hstPost
                rcases hs2Case with ⟨self2, rfl, hp02⟩ | ⟨p, rfl, hstepRes⟩
                · obtain ⟨⟨r0, self3⟩, hcp, hcall⟩ := bind_eq_ok hcall
                  have hp23 : EnginePost W G Δ self2 self3 G := Inv.of_charge_probe hp02.inv hcp
                  have hp03 := hp02.trans hp23
                  cases r0 with
                  | Err e =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                    exact ⟨G, hp03, trivial⟩
                  | Ok _ =>
                    rcases guarded_spec hp23.inv hcall with ⟨_, rfl, hpG⟩ | ⟨d1, d2, en2, hclCall, rfl, hinv1⟩
                    · exact ⟨G, hp03.trans hpG, trivial⟩
                    · cases hread with
                      | neutral hv hh hspR =>
                        rw [hsv] at hv; cases hv
                        cases hh with
                        | const hlvls =>
                          obtain ⟨vs, hspH, _⟩ := SpineHandles.of_reads hspR
                          have ⟨_, hargUs⟩ := hinv.neuOrigin v (.Const n levels .Definition) sp vs hsv hspH
                          have hargsBel := (CVal.Below.neutral_inv hbel).2
                          have hvsAllow : ∀ u ∈ vs, (G.handles.val u).Allows Δ :=
                            fun u hu => hargUs u hu Δ hallow
                          have hpA : EnginePost W G Δ self3 { self3 with depth := d1 } G :=
                            hp23.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp23.inv.trialEvals
                          have hp0A := hp03.trans hpA
                          obtain ⟨G2, hpB, hres⟩ := hc.delta_step_c hinv1
                            (hp0A.ext.lvls hlvls) (hspR.mono hp0A.ext) (hspH.mono hp0A.ext)
                            (fun x hx => hp0A.sameD.symm ▸ hargsBel x hx) hvsAllow hclCall
                          have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
                            hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
                          have hpAll := (hp0A.trans hpB).trans hpC
                          refine ⟨G2, hpAll, ?_⟩
                          cases r with
                          | Err _ => trivial
                          | Ok opt =>
                            cases opt with
                            | none => trivial
                            | some out =>
                              obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hres
                              have hjoinRef : (LocalOrigin.joinList (vs.map G.handles.val)).Refines (G.handles.val v) :=
                                origin_joinList_refines_of_parts (fun o ho => by
                                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
                                  exact hargUs u hu)
                              refine ⟨b, hbR.mono hpC.ext, hbSc, hbU.trans hjoinRef, fun Δ' hL hO => ?_⟩
                              exact hbEv Δ' hL (hjoinRef Δ' hO)
                      | lam hv _ => rw [hsv] at hv; cases hv
                      | pi hv _ => rw [hsv] at hv; cases hv
                      | lamType hv _ _ => rw [hsv] at hv; cases hv
                      | sort hv _ => rw [hsv] at hv; cases hv
                      | nat hv => rw [hsv] at hv; cases hv
                      | str hv => rw [hsv] at hv; cases hv
                      | unused hv => rw [hsv] at hv; cases hv
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact hstepRes
              · exact hc.step hinv hread hbel hallow hcall
            · exact hc.step hinv hread hbel hallow hcall
        · exact hc.step hinv hread hbel hallow hcall
      | _ => exact hc.step hinv hread hbel hallow hcall
    | _ => exact hc.step hinv hread hbel hallow hcall
  | _ => exact hc.step hinv hread hbel hallow hcall

/-! ### 4. `increment_operand_loop` and `increment_operand` -/

theorem increment_operand_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IncrementOperandLoopSpec W (Proof.Core.increment_operand_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.increment_operand_loop.eq_body]
  intro G Δ en en' root add one cur pending stamp_root i e1 c1 origRoot aOrig aRoot aCur vOne r
    hinv hClsAdd hOpAdd hAuthAdd hOneR hOneBel hOneAllow hOneNat
    hOrigR hOrigBel hOrigAllow hRootNeu hRootR hRootBel hRootAllow
    hCurR hCurBel hCurAllow hScRC hURC hWhnfRC hChain hcall
  core_opaque dsimp only [Proof.Core.increment_operand_loop.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨slCur, hgetCur, hslCurVal, hsvCur⟩ := view_val_spec hvw hv1
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  -- Classify `s : Sum (Engine × V) (Sum LoopArgs (Result × Engine))`
  have hsCase :
      (∃ self1 cur1 G1 aCur1, s = .inl (self1, cur1) ∧
        EnginePost W G Δ en self1 G1 ∧
        ReadsVal (EngineRd self1) cur1 aCur1 ∧
        ScopedBy aRoot.Below aCur1 ∧
        UsableBy (G.handles.val root) (G1.handles.val cur1) ∧
        Evidence W G1.locals (G.handles.val root) (.whnf aRoot aCur1)) ∨
      (∃ t, s = .inr (.inl t) ∧
        ∃ G1 aRoot1 aCur1,
          let (en1, root1, add1, one1, cur1, pending1, _sr, _i, _e, _c) := t
          add1 = add ∧ one1 = one ∧
          EnginePost W G Δ en en1 G1 ∧
          (∃ sl hd sp, en1.s.vals.val[root1.val]? = some sl ∧ sl.val = .Neutral hd sp) ∧
          ReadsVal (EngineRd en1) root1 aRoot1 ∧ aRoot1.Below en1.d.val ∧ (G1.handles.val root1).Allows Δ ∧
          ReadsVal (EngineRd en1) cur1 aCur1 ∧ aCur1.Below en1.d.val ∧ (G1.handles.val cur1).Allows Δ ∧
          ScopedBy aRoot1.Below aCur1 ∧ UsableBy (G1.handles.val root1) (G1.handles.val cur1) ∧
          Evidence W G1.locals (G1.handles.val root1) (.whnf aRoot1 aCur1) ∧
          PendingChain W G1 en1 add one vOne origRoot aOrig root1 aRoot1 pending1.val.reverse) ∨
      (∃ err self1 G1, s = .inr (.inr (.Err err, self1)) ∧
        EnginePost W G Δ en self1 G1) := by
    cases v1 with
    | Neutral head sp =>
      simp only [lift, bind_ok] at hs
      obtain ⟨slot, hslot, hs⟩ := bind_eq_ok hs
      have hslotEq : slot = slCur := by
        have hg := vec_index_usize_eq hslot
        rw [cast_u32_usize_val, hgetCur] at hg
        exact (Option.some.inj hg).symm
      subst hslotEq
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      by_cases hwh : (slot.whnf_or_domain != nbe.NONE) = true
      · simp only [hwh, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        have hne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hwh
        have hmemoEq : slot.whnfMemo = slot.whnf_or_domain := by
          simp [nbe.Slot.whnfMemo, hslCurVal]
        obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ :=
          hinv.cache.whnf cur slot hgetCur (hmemoEq.symm ▸ hne)
        rw [hmemoEq] at hb0 hu0
        have haEq : a0 = aCur := Reads.functional ha0 hCurR
        subst haEq
        have hevCom : Evidence W G.locals (G.handles.val root) (.whnf aRoot b0) :=
          hWhnfRC.whnf_trans (fun Δ' hL hO => hev0 Δ' hL (hURC Δ' hO))
        exact .inl ⟨en, slot.whnf_or_domain, G, b0, rfl, EnginePost.refl hinv, hb0,
          fun k hk => hsc0 k (hScRC k hk), hu0.trans hURC, hevCom⟩
      · simp only [hwh, Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        have hs2Case : s2 = .inl () ∨
            (∃ t, s2 = .inr t ∧
              ∃ aRoot1 aCur1,
                let (en1, root1, add1, one1, cur1, pending1, _sr, _i, _e, _c) := t
                en1 = en ∧ add1 = add ∧ one1 = one ∧
                (∃ sl hd sp, en.s.vals.val[root1.val]? = some sl ∧ sl.val = .Neutral hd sp) ∧
                ReadsVal (EngineRd en) root1 aRoot1 ∧ aRoot1.Below en.d.val ∧ (G.handles.val root1).Allows Δ ∧
                ReadsVal (EngineRd en) cur1 aCur1 ∧ aCur1.Below en.d.val ∧ (G.handles.val cur1).Allows Δ ∧
                ScopedBy aRoot1.Below aCur1 ∧ UsableBy (G.handles.val root1) (G.handles.val cur1) ∧
                Evidence W G.locals (G.handles.val root1) (.whnf aRoot1 aCur1) ∧
                PendingChain W G en add one vOne origRoot aOrig root1 aRoot1 pending1.val.reverse) := by
          by_cases hred : slot.red = nbe.NONE
          · simp only [hred, ↓reduceIte] at hs2
            obtain ⟨b, hb, hs2⟩ := bind_eq_ok hs2
            obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
            have hs3Case : s3 = .inl () ∨
                (∃ t, s3 = .inr t ∧
                  ∃ aRoot1 aCur1,
                    let (en1, root1, add1, one1, cur1, pending1, _sr, _i, _e, _c) := t
                    en1 = en ∧ add1 = add ∧ one1 = one ∧
                    (∃ sl hd sp, en.s.vals.val[root1.val]? = some sl ∧ sl.val = .Neutral hd sp) ∧
                    ReadsVal (EngineRd en) root1 aRoot1 ∧ aRoot1.Below en.d.val ∧ (G.handles.val root1).Allows Δ ∧
                    ReadsVal (EngineRd en) cur1 aCur1 ∧ aCur1.Below en.d.val ∧ (G.handles.val cur1).Allows Δ ∧
                    ScopedBy aRoot1.Below aCur1 ∧ UsableBy (G.handles.val root1) (G.handles.val cur1) ∧
                    Evidence W G.locals (G.handles.val root1) (.whnf aRoot1 aCur1) ∧
                    PendingChain W G en add one vOne origRoot aOrig root1 aRoot1 pending1.val.reverse) := by
              cases b with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                cases Result.ok_injective hs3; exact .inl rfl
              | true =>
                simp only [↓reduceIte] at hs3
                have hHeadAdd : ∃ ls, head = .Const add ls .Definition := by
                  cases head with
                  | Const n ls c0 =>
                    cases c0 with
                    | Definition =>
                      dsimp only at hb
                      split at hb
                      · rename_i heqn; subst heqn; exact ⟨ls, rfl⟩
                      · cases Result.ok_injective hb
                    | _ => cases Result.ok_injective hb
                  | _ => cases Result.ok_injective hb
                obtain ⟨ls, rfl⟩ := hHeadAdd
                obtain ⟨vw2, hvw2, hs3⟩ := bind_eq_ok hs3
                obtain ⟨i2, hi2, hs3⟩ := bind_eq_ok hs3
                obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
                have hs4Case : s4 = .inl () ∨
                    (∃ t, s4 = .inr t ∧
                      ∃ aRoot1 aCur1,
                        let (en1, root1, add1, one1, cur1, pending1, _sr, _i, _e, _c) := t
                        en1 = en ∧ add1 = add ∧ one1 = one ∧
                        (∃ sl hd sp, en.s.vals.val[root1.val]? = some sl ∧ sl.val = .Neutral hd sp) ∧
                        ReadsVal (EngineRd en) root1 aRoot1 ∧ aRoot1.Below en.d.val ∧ (G.handles.val root1).Allows Δ ∧
                        ReadsVal (EngineRd en) cur1 aCur1 ∧ aCur1.Below en.d.val ∧ (G.handles.val cur1).Allows Δ ∧
                        ScopedBy aRoot1.Below aCur1 ∧ UsableBy (G.handles.val root1) (G.handles.val cur1) ∧
                        Evidence W G.locals (G.handles.val root1) (.whnf aRoot1 aCur1) ∧
                        PendingChain W G en add one vOne origRoot aOrig root1 aRoot1 pending1.val.reverse) := by
                  by_cases hlen2 : i2 = 2#u32
                  · simp only [hlen2, ↓reduceIte] at hs4
                    obtain ⟨argsSl, hargsSl, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨a0, ha0, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨a1, ha1, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨b1, hb1, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
                    have hs5Case : s5 = .inl () ∨
                        (∃ t, s5 = .inr t ∧
                          ∃ aRoot1 aCur1,
                            let (en1, root1, add1, one1, cur1, pending1, _sr, _i, _e, _c) := t
                            en1 = en ∧ add1 = add ∧ one1 = one ∧
                            (∃ sl hd sp, en.s.vals.val[root1.val]? = some sl ∧ sl.val = .Neutral hd sp) ∧
                            ReadsVal (EngineRd en) root1 aRoot1 ∧ aRoot1.Below en.d.val ∧ (G.handles.val root1).Allows Δ ∧
                            ReadsVal (EngineRd en) cur1 aCur1 ∧ aCur1.Below en.d.val ∧ (G.handles.val cur1).Allows Δ ∧
                            ScopedBy aRoot1.Below aCur1 ∧ UsableBy (G.handles.val root1) (G.handles.val cur1) ∧
                            Evidence W G.locals (G.handles.val root1) (.whnf aRoot1 aCur1) ∧
                            PendingChain W G en add one vOne origRoot aOrig root1 aRoot1 pending1.val.reverse) := by
                      cases b1 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hs5
                        cases Result.ok_injective hs5; exact .inl rfl
                      | true =>
                        simp only [↓reduceIte] at hs5
                        have ha1Eq : a1 = one := v_eq_true hb1
                        subst a1
                        obtain ⟨v3, hv3, hs5⟩ := bind_eq_ok hs5
                        obtain ⟨b2, hb2, hs5⟩ := bind_eq_ok hs5
                        cases b2 with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hs5
                          cases Result.ok_injective hs5; exact .inl rfl
                        | true =>
                          simp only [↓reduceIte] at hs5
                          obtain ⟨pending1, hpush, hs5⟩ := bind_eq_ok hs5
                          obtain ⟨s6, hs6, hs5⟩ := bind_eq_ok hs5
                          cases Result.ok_injective hs5
                          -- Extract neutral structure of `a0` and spine `[a0, one]` of `cur`
                          obtain ⟨slA0, hgetA0, hslA0Val, _⟩ := view_val_spec hvw2 hv3
                          have hA0Neu : ∃ hd0 sp0, slA0.val = .Neutral hd0 sp0 := by
                            cases hv3c : v3 with
                            | Neutral hd0 sp0 => exact ⟨hd0, sp0, hslA0Val.trans hv3c⟩
                            | _ => rw [hv3c] at hb2; cases Result.ok_injective hb2
                          obtain ⟨hd0, sp0, hslA0Neu⟩ := hA0Neu
                          cases hCurR with
                          | neutral hv hh hspR =>
                            rw [hsvCur] at hv; cases hv
                            cases hh with
                            | const hlsR =>
                              obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
                              have hvsLen : vs.length = 2 := by
                                have := view_spine_len_spec hvw2 hspH hi2
                                rw [hlen2] at this; exact this.symm
                              obtain ⟨x0, x1, hvsEq⟩ := list_len_two_elim hvsLen
                              subst hvsEq
                              have hslArgsEq : argsSl.val = [x0, x1] := view_args_spec hvw2 hspH hargsSl
                              have hx0 : a0 = x0 := slice_index_0_2 hslArgsEq ha0
                              have hx1 : x1 = one := (slice_index_1_2 hslArgsEq ha1).symm
                              subst hx0; subst x1
                              cases hfor with
                              | cons hA0R hfor1 =>
                                cases hfor1 with
                                | cons hOneR' hfor2 =>
                                  cases hfor2 with
                                  | nil =>
                                    rename_i va0 vOne'
                                    have hvOneEq : vOne' = vOne := Reads.functional hOneR' hOneR
                                    subst vOne'
                                    have hA0Bel : va0.Below en.d.val :=
                                      (CVal.Below.neutral_inv hCurBel).2 va0 (by simp)
                                    have hA0Allow : (G.handles.val a0).Allows Δ :=
                                      (hinv.neuOrigin cur (.Const add ls .Definition) sp [a0, one]
                                        hsvCur hspH).2 a0 (by simp) Δ hCurAllow
                                    have hRevEq : pending1.val.reverse = (root, cur) :: pending.val.reverse := by
                                      rw [vec_push_eq hpush, List.reverse_append]; rfl
                                    have hCurR' : ReadsVal (EngineRd en) cur
                                        (.neutral (.const add _ .Definition) [va0, vOne]) :=
                                      .neutral hsvCur (.const hlsR) hspR
                                    have hChain' : PendingChain W G en add one vOne origRoot aOrig a0 va0
                                        pending1.val.reverse := by
                                      rw [hRevEq]
                                      exact .cons hRootNeu hRootR ⟨slot, hgetCur, hslCurVal⟩
                                        hlsR hspH hCurR' hURC hScRC hWhnfRC hChain
                                    exact .inr ⟨_, rfl, va0, va0, rfl, rfl, rfl,
                                      ⟨slA0, hd0, sp0, hgetA0, hslA0Neu⟩, hA0R, hA0Bel, hA0Allow,
                                      hA0R, hA0Bel, hA0Allow, fun _ hk => hk, fun _ h => h,
                                      fun _ _ _ => .whnfRefl, hChain'⟩
                          | lam hv _ => rw [hsvCur] at hv; cases hv
                          | pi hv _ => rw [hsvCur] at hv; cases hv
                          | lamType hv _ _ => rw [hsvCur] at hv; cases hv
                          | sort hv _ => rw [hsvCur] at hv; cases hv
                          | nat hv => rw [hsvCur] at hv; cases hv
                          | str hv => rw [hsvCur] at hv; cases hv
                          | unused hv => rw [hsvCur] at hv; cases hv
                    rcases hs5Case with rfl | ⟨t, rfl, ht⟩
                    · cases Result.ok_injective hs4; exact .inl rfl
                    · cases Result.ok_injective hs4; exact .inr ⟨t, rfl, ht⟩
                  · simp only [hlen2, ↓reduceIte] at hs4
                    cases Result.ok_injective hs4; exact .inl rfl
                rcases hs4Case with rfl | ⟨t, rfl, ht⟩
                · cases Result.ok_injective hs3; exact .inl rfl
                · cases Result.ok_injective hs3; exact .inr ⟨t, rfl, ht⟩
            rcases hs3Case with rfl | ⟨t, rfl, ht⟩
            · cases Result.ok_injective hs2; exact .inl rfl
            · cases Result.ok_injective hs2; exact .inr ⟨t, rfl, ht⟩
          · simp only [hred, ↓reduceIte] at hs2
            cases Result.ok_injective hs2; exact .inl rfl
        rcases hs2Case with rfl | ⟨t, rfl, aRoot1, aCur1, ht⟩
        · obtain ⟨⟨r0, self1⟩, hstep, hs1⟩ := bind_eq_ok hs1
          obtain ⟨G1, hp1, hstepPost⟩ := hc.step hinv hCurR hCurBel hCurAllow hstep
          cases r0 with
          | Err err =>
            cases Result.ok_injective hs1
            cases Result.ok_injective hs
            exact .inr (.inr ⟨err, self1, G1, rfl, hp1⟩)
          | Ok opt =>
            cases opt with
            | none =>
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              exact .inl ⟨self1, cur, G1, aCur, rfl, hp1, hCurR.mono hp1.ext, hScRC,
                by rw [hp1.ghost.valOrigin hCurR]; exact hURC,
                Evidence.mono_locals hp1.ghost.locals hWhnfRC⟩
            | some next =>
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              obtain ⟨aNext, hNextR, hNextSc, hNextU, hNextEv⟩ := hstepPost
              have hRootO1 : G1.handles.val root = G.handles.val root := hp1.ghost.valOrigin hRootR
              have hWhnfRN : Evidence W G1.locals (G1.handles.val root) (.whnf aRoot aNext) := by
                rw [hRootO1]
                exact (Evidence.mono_locals hp1.ghost.locals hWhnfRC).whnf_trans
                  (fun Δ' hL hO => .whnfStep (hNextEv Δ' hL (hURC Δ' hO)) .whnfRefl)
              have hNextAllow : (G1.handles.val next).Allows Δ := hNextU Δ hCurAllow
              exact .inr (.inl ⟨_, rfl, G1, aRoot, aNext, rfl, rfl, hp1,
                by
                  obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hRootNeu
                  obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val (hp1.ext.vals root (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
                  exact ⟨sl1, hd0, sp0, hg1, hv1'⟩,
                hRootR.mono hp1.ext, hp1.sameD.symm ▸ hRootBel, hRootO1 ▸ hRootAllow,
                hNextR, hNextSc _ (hp1.sameD.symm ▸ hCurBel), hNextAllow,
                fun k hk => hNextSc k (hScRC k hk),
                hRootO1 ▸ (hNextU.trans hURC), hWhnfRN, hChain.mono hp1.ext hp1.ghost⟩)
        · cases Result.ok_injective hs1
          cases Result.ok_injective hs
          rcases t with ⟨en1, root1, add1, one1, cur1, pending1, sr1, i1', e1', c1'⟩
          obtain ⟨rfl, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ht
          exact .inr (.inl ⟨_, rfl, G, aRoot1, aCur1, rfl, rfl, EnginePost.refl hinv,
            h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩)
    | _ =>
      cases Result.ok_injective hs
      exact .inl ⟨en, cur, G, aCur, rfl, EnginePost.refl hinv, hCurR, hScRC, hURC, hWhnfRC⟩
  -- Now process `s1` and the final match / recursive call
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  rcases hsCase with ⟨self1, cur1, G1, aCur1, rfl, hp01, hCur1R, hScRC1, hURC1, hWhnfRC1⟩ |
      ⟨t, rfl, G1, aRoot1, aCur1, ht⟩ | ⟨err, self1, G1, rfl, hp01⟩
  · -- `s = .inl (self1, cur1)`: optional `stamp_root`, then `nat_from_whnf`
    obtain ⟨⟨s2, cur2⟩, hs2, hs1'⟩ := bind_eq_ok hs1
    have hStamp : cur2 = cur1 ∧ EnginePost W G1 Δ self1 { self1 with s := s2 } G1 := by
      cases stamp_root with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
        exact ⟨rfl, EnginePost.refl hp01.inv⟩
      | true =>
        simp only [↓reduceIte] at hs2
        simp only [lift, bind_ok] at hs2
        obtain ⟨⟨s3, back⟩, hidx, hs2⟩ := bind_eq_ok hs2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
        obtain ⟨hgetR1, rfl⟩ := vec_index_mut_u32_ok hidx
        obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hRootNeu
        have hsvR1 := hp01.ext.vals root (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0])
        have hsl3Val : s3.val = .Neutral hd0 sp0 := by
          simp only [Rd.slotVal, hgetR1, Option.map_some, Option.some.injEq] at hsvR1
          exact hsvR1
        have hRootO1 : G1.handles.val root = G.handles.val root := hp01.ghost.valOrigin hRootR
        refine ⟨rfl, Inv.setWhnf hp01.inv hgetR1 hsl3Val (hRootR.mono hp01.ext) hCur1R hScRC1
          (hRootO1 ▸ hURC1) (hRootO1 ▸ hWhnfRC1)⟩
    obtain ⟨hcur2Eq, hp12⟩ := hStamp
    rw [hcur2Eq] at hs1'
    have hp02 := hp01.trans hp12
    have hNatRes : NatReservedOK W := hinv.world.authorizedNatReserved add hAuthAdd
    obtain ⟨⟨r0, self2⟩, hnat, hs1''⟩ := bind_eq_ok hs1'
    obtain ⟨G2, hp23, hnatPost⟩ := hc.nat_from_whnf hp12.inv hNatRes (hCur1R.mono hp12.ext)
      (hScRC1 _ (hp02.sameD.symm ▸ hRootBel)) (hURC1 Δ hRootAllow) hnat
    have hp03 := hp02.trans hp23
    obtain ⟨s3, hs3, hs1'''⟩ := bind_eq_ok hs1''
    cases r0 with
    | Err err =>
      cases Result.ok_injective hs3
      cases Result.ok_injective hs1'''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp03, trivial⟩
    | Ok opt =>
      cases opt with
      | some number =>
        obtain ⟨⟨bu, self3, _⟩, hfin, hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs3
        cases Result.ok_injective hs1'''
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        have hRootO3 : G2.handles.val root = G.handles.val root := hp03.ghost.valOrigin hRootR
        have hRootNat : Evidence W G2.locals (G2.handles.val root) (.asNat aRoot number.val) := by
          rw [hRootO3]
          exact (Evidence.mono_locals (hp12.trans hp23).ghost.locals hWhnfRC1).asNat_of_whnf
            (fun Δ' hL hO => hnatPost Δ' hL (hURC1 Δ' hO))
        have hOneO3 : G2.handles.val one = G.handles.val one := hp03.ghost.valOrigin hOneR
        have hOrigO3 : G2.handles.val origRoot = G.handles.val origRoot :=
          hp03.ghost.valOrigin (pendingChain_origRoot_reads hChain hRootR)
        obtain ⟨G3, hp34, hFinEv⟩ := finish_increment_pending_spec hClsAdd hOpAdd hAuthAdd
          hp23.inv (hOneR.mono hp03.ext)
          (hOneO3 ▸ Evidence.mono_locals hp03.ghost.locals hOneNat)
          (hRootR.mono hp03.ext) hRootNat (hChain.mono hp03.ext hp03.ghost) hfin
        refine ⟨G3, hp03.trans hp34, fun Δ' hL hO => hFinEv Δ' hL ?_⟩
        rw [hOrigO3]
        exact origin_join_refines_left _ _ Δ' hO
      | none =>
        obtain ⟨⟨oPop, pending1⟩, hpop, hs3⟩ := bind_eq_ok hs3
        unfold alloc.vec.Vec.pop at hpop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
        cases hrev : pending.val.reverse with
        | nil =>
          have hnil : pending.val = [] := List.reverse_eq_nil_iff.mp hrev
          simp only [hnil, List.getLast?_nil] at hs3
          cases Result.ok_injective hs3
          cases Result.ok_injective hs1'''
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp03, trivial⟩
        | cons pPop rest =>
          have hpVal : pending.val = rest.reverse ++ [pPop] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons] using this
          have hlast : pending.val.getLast? = some pPop := by rw [hpVal, List.getLast?_concat]
          have hp1Rev : (alloc.vec.Vec.from (pending.val.take (pending.val.length - 1))
              (by have := pending.property; simp; omega)).val.reverse = rest := by
            simp [hpVal]
          rw [hlast] at hs3
          rcases pPop with ⟨operand, application⟩
          have hChain3 := hChain.mono hp03.ext hp03.ghost
          rw [hrev] at hChain3
          cases hChain3 with
          | @cons _ _ _ aOp _ ls sp us _ hOpNeu hOpR hAppNeu hls hsp hAppR huOpApp hscOpApp hevOpApp hRest =>
            obtain ⟨vw2, hvw2, hs3⟩ := bind_eq_ok hs3
            obtain ⟨v3, hv3, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, _, _, hsv3⟩ := view_val_spec hvw2 hv3
            obtain ⟨slApp, hgetApp, hslApp⟩ := hAppNeu
            have hv3Eq : v3 = .Neutral (.Const add ls .Definition) sp := by
              have h1 : (EngineRd self2).slotVal application = some (.Neutral (.Const add ls .Definition) sp) := by
                simp [Rd.slotVal, hgetApp, hslApp]
              rw [hsv3] at h1; exact Option.some.inj h1
            subst hv3Eq
            -- Derive `aOp.Below`, `(G2.handles.val operand).Allows Δ`, and spine `Reads` for `application`
            have hOrigUsOp : UsableBy (G2.handles.val origRoot) (G2.handles.val operand) :=
              pendingChain_origRoot_usable hp23.inv hRest
            have hOrigO3 : G2.handles.val origRoot = G.handles.val origRoot :=
              hp03.ghost.valOrigin (pendingChain_origRoot_reads hChain hRootR)
            have hOpAllow : (G2.handles.val operand).Allows Δ := hOrigUsOp Δ (hOrigO3 ▸ hOrigAllow)
            have hAppAllow : (G2.handles.val application).Allows Δ := huOpApp Δ hOpAllow
            -- Extract spine `Reads` for `sp` from `hAppR`
            have hSpR : Reads (EngineRd self2) .spine sp [aRoot, vOne] := by
              cases hAppR with
              | neutral hv0 _ hsp0 =>
                have h1 : (EngineRd self2).slotVal application = some (.Neutral (.Const add ls .Definition) sp) := by
                  simp [Rd.slotVal, hgetApp, hslApp]
                rw [hv0] at h1; cases h1; exact hsp0
            have hSpAllow : ∀ u ∈ [root, one], (G2.handles.val u).Allows Δ := fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hp03.ghost.valOrigin hRootR ▸ hRootAllow
              · exact hp03.ghost.valOrigin hOneR ▸ hOneAllow
            have hSpBel : ∀ a ∈ [aRoot, vOne], a.Below self2.d.val := fun a ha => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact hp03.sameD.symm ▸ hRootBel
              · exact hp03.sameD.symm ▸ hOneBel
            obtain ⟨⟨r1, self3⟩, hunf, hs3⟩ := bind_eq_ok hs3
            obtain ⟨G3, hp34, hunfPost⟩ := hc.unfold_body hp23.inv hls hSpR hsp hSpBel hSpAllow hunf
            have hp04 := hp03.trans hp34
            cases r1 with
            | Err err =>
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1'''
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G3, hp04, trivial⟩
            | Ok val1 =>
              obtain ⟨i1, hi1, hs3⟩ := bind_eq_ok hs3
              simp only [lift, bind_ok] at hs3
              obtain ⟨⟨s4, back4⟩, hidx4, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1'''
              obtain ⟨hgetApp4, rfl⟩ := vec_index_mut_u32_ok hidx4
              have hOpBel : aOp.Below self3.d.val :=
                hp04.sameD.symm ▸ pendingChain_below hRest (hp03.sameD.symm ▸ hOrigBel)
              have hOpO4 : G3.handles.val operand = G2.handles.val operand := hp34.ghost.valOrigin hOpR
              have hAppO4 : G3.handles.val application = G2.handles.val application := hp34.ghost.valOrigin hAppR
              have hOneO4 : G3.handles.val one = G.handles.val one := hp04.ghost.valOrigin hOneR
              have hOrigO4 : G3.handles.val origRoot = G.handles.val origRoot :=
                hp04.ghost.valOrigin (pendingChain_origRoot_reads hChain hRootR)
              have hOpNeu4 : ∃ sl hd sp', self3.s.vals.val[operand.val]? = some sl ∧ sl.val = .Neutral hd sp' := by
                obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hOpNeu
                obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val (hp34.ext.vals operand (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
                exact ⟨sl1, hd0, sp0, hg1, hv1'⟩
              -- Set `vals[application].red := i1` via `Inv.setRed` and step into recursive `increment_operand_loop`
              let enNext : nbe.Engine := { self3 with s := { self3.s with
                vals := self3.s.vals.set (UScalar.cast .Usize application) { s4 with red := i1 } } }
              have hStepCase : EnginePost W G3 Δ self3 enNext G3 ∧
                  ∃ aCur3, ReadsVal (EngineRd enNext) (core.option.Option.unwrap_or val1 application) aCur3 ∧
                    aCur3.Below enNext.d.val ∧
                    (G3.handles.val (core.option.Option.unwrap_or val1 application)).Allows Δ ∧
                    ScopedBy aOp.Below aCur3 ∧
                    UsableBy (G3.handles.val operand)
                      (G3.handles.val (core.option.Option.unwrap_or val1 application)) ∧
                    Evidence W G3.locals (G3.handles.val operand) (.whnf aOp aCur3) := by
                cases val1 with
                | none =>
                  have hi1Eq : i1 = STUCK_VAL := by rw [nbe_stuck_eq] at hi1; exact (Result.ok_injective hi1).symm
                  subst i1
                  have hp45 : EnginePost W G3 Δ self3 enNext G3 :=
                    Inv.setRed hp34.inv hgetApp4 (fun _ hneSt => absurd rfl hneSt)
                  refine ⟨hp45, .neutral (.const add us .Definition) [aRoot, vOne],
                    (hAppR.mono hp34.ext).mono hp45.ext, hscOpApp _ hOpBel,
                    hAppO4 ▸ hAppAllow, hscOpApp, hOpO4 ▸ hAppO4 ▸ huOpApp,
                    hOpO4 ▸ Evidence.mono_locals hp34.ghost.locals hevOpApp⟩
                | some v4 =>
                  have hi1Eq : i1 = v4 := (Result.ok_injective hi1).symm
                  subst i1
                  obtain ⟨b4, hb4R, hb4Sc, hb4U, hb4Ev⟩ := hunfPost
                  have hsvApp2 : (EngineRd self2).slotVal application =
                      some (.Neutral (.Const add ls .Definition) sp) := by
                    simp [Rd.slotVal, hgetApp, hslApp]
                  have hAppUsParts : ∀ u ∈ [root, one],
                      UsableBy (G2.handles.val application) (G2.handles.val u) :=
                    (hp23.inv.neuOrigin application (.Const add ls .Definition) sp [root, one]
                      hsvApp2 hsp).2
                  have hJoinRefApp : (LocalOrigin.joinList ([root, one].map G2.handles.val)).Refines
                      (G2.handles.val application) :=
                    origin_joinList_refines_of_parts (fun o ho => by
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
                      exact hAppUsParts u hu)
                  have hb4UApp : UsableBy (G3.handles.val application) (G3.handles.val v4) :=
                    hAppO4 ▸ hb4U.trans hJoinRefApp
                  have hb4EvApp : Evidence W G3.locals (G3.handles.val application)
                      (.step (.neutral (.const add us .Definition) [aRoot, vOne]) b4) := by
                    rw [hAppO4]
                    exact fun Δ' hL hO => hb4Ev Δ' hL (hJoinRefApp Δ' hO)
                  have hp45 : EnginePost W G3 Δ self3 enNext G3 :=
                    Inv.setRed hp34.inv hgetApp4 (fun _ _ =>
                      ⟨.neutral (.const add us .Definition) [aRoot, vOne], b4,
                        hAppR.mono hp34.ext, hb4R, hb4Sc, hb4UApp, hb4EvApp⟩)
                  have hb4UOp : UsableBy (G3.handles.val operand) (G3.handles.val v4) :=
                    hb4UApp.trans (hOpO4 ▸ hAppO4 ▸ huOpApp)
                  have hWhnfOpB4 : Evidence W G3.locals (G3.handles.val operand) (.whnf aOp b4) := by
                    have h1 : Evidence W G3.locals (G3.handles.val operand)
                        (.whnf aOp (.neutral (.const add us .Definition) [aRoot, vOne])) :=
                      hOpO4 ▸ Evidence.mono_locals hp34.ghost.locals hevOpApp
                    exact h1.whnf_trans (fun Δ' hL hO =>
                      .whnfStep (hb4EvApp Δ' hL ((hOpO4 ▸ hAppO4 ▸ huOpApp) Δ' hO)) .whnfRefl)
                  refine ⟨hp45, b4, hb4R.mono hp45.ext, hb4Sc _ (hscOpApp _ hOpBel),
                    hb4UOp Δ (hOpO4 ▸ hOpAllow), fun k hk => hb4Sc k (hscOpApp k hk),
                    hb4UOp, hWhnfOpB4⟩
              obtain ⟨hp45, aCur3, hCur3R, hCur3Bel, hCur3Allow, hScOp3, hUOp3, hWhnfOp3⟩ := hStepCase
              have hp05 := hp04.trans hp45
              have hOpNeu5 : ∃ sl hd sp', enNext.s.vals.val[operand.val]? = some sl ∧ sl.val = .Neutral hd sp' := by
                obtain ⟨sl0, hd0, sp0, hg0, hv0⟩ := hOpNeu4
                obtain ⟨sl1, hg1, hv1'⟩ := neutral_slot_of_val (hp45.ext.vals operand (.Neutral hd0 sp0) (by simp [Rd.slotVal, hg0, hv0]))
                exact ⟨sl1, hd0, sp0, hg1, hv1'⟩
              have hRest5 : PendingChain W G3 enNext add one vOne origRoot aOrig operand aOp
                  (alloc.vec.Vec.from (pending.val.take (pending.val.length - 1))
                    (by have := pending.property; simp; omega)).val.reverse :=
                hp1Rev ▸ hRest.mono (hp34.trans hp45).ext (hp34.trans hp45).ghost
              obtain ⟨G4, hp56, hRec⟩ := hc.increment_operand_loop hp45.inv hClsAdd hOpAdd hAuthAdd
                (hOneR.mono hp05.ext) (hp05.sameD.symm ▸ hOneBel) (hOneO4 ▸ hOneAllow)
                (hOneO4 ▸ Evidence.mono_locals hp05.ghost.locals hOneNat)
                (hOrigR.mono hp05.ext) (hp05.sameD.symm ▸ hOrigBel) (hOrigO4 ▸ hOrigAllow)
                hOpNeu5 ((hOpR.mono hp34.ext).mono hp45.ext) hOpBel (hOpO4 ▸ hOpAllow)
                hCur3R hCur3Bel hCur3Allow hScOp3 hUOp3 hWhnfOp3 hRest5 hcall
              refine ⟨G4, hp05.trans hp56, ?_⟩
              cases r with
              | Err _ => trivial
              | Ok opt =>
                cases opt with
                | none => trivial
                | some bu => rw [hOrigO4, hOneO4] at hRec; exact hRec
  · -- `s = .inr (.inl t)`: recursive call to `increment_operand_loop`
    cases Result.ok_injective hs1
    rcases t with ⟨en1, root1, add1, one1, cur1, pending1, sr1, i1', e1', c1'⟩
    obtain ⟨haddEq, honeEq, hp01, hRootNeu1, hRoot1R, hRoot1Bel, hRoot1Allow,
      hCur1R, hCur1Bel, hCur1Allow, hSc1, hU1, hWhnf1, hChain1⟩ := ht
    subst add1; subst one1
    have hOneO1 : G1.handles.val one = G.handles.val one := hp01.ghost.valOrigin hOneR
    have hOrigO1 : G1.handles.val origRoot = G.handles.val origRoot := hp01.ghost.valOrigin hOrigR
    obtain ⟨G2, hp12, hRec⟩ := hc.increment_operand_loop hp01.inv hClsAdd hOpAdd hAuthAdd
      (hOneR.mono hp01.ext) (hp01.sameD.symm ▸ hOneBel) (hOneO1 ▸ hOneAllow)
      (hOneO1 ▸ Evidence.mono_locals hp01.ghost.locals hOneNat)
      (hOrigR.mono hp01.ext) (hp01.sameD.symm ▸ hOrigBel) (hOrigO1 ▸ hOrigAllow)
      hRootNeu1 hRoot1R hRoot1Bel hRoot1Allow hCur1R hCur1Bel hCur1Allow hSc1 hU1 hWhnf1 hChain1 hcall
    refine ⟨G2, hp01.trans hp12, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu => rw [hOrigO1, hOneO1] at hRec; exact hRec
  · -- `s = .inr (.inr (.Err err, self1))`
    cases Result.ok_injective hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp01, trivial⟩

theorem increment_operand_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IncrementOperandSpec W (Proof.Core.increment_operand (Proof.Core.body fs)) := by
  rw [Proof.Core.increment_operand.eq_body]
  intro G Δ en en' root add one aRoot vOne r hinv hClsAdd hOpAdd hAuthAdd
    hOneR hOneBel hOneAllow hOneNat hRootNeu hRootR hRootBel hRootAllow hcall
  core_opaque dsimp only [Proof.Core.increment_operand.body] at hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hPendNil : (alloc.vec.Vec.new (nbe.V × nbe.V)).val.reverse = [] := rfl
  exact hc.increment_operand_loop hinv hClsAdd hOpAdd hAuthAdd
    hOneR hOneBel hOneAllow hOneNat
    hRootR hRootBel hRootAllow hRootNeu hRootR hRootBel hRootAllow
    hRootR hRootBel hRootAllow (fun _ hk => hk) (fun _ h => h)
    (fun _ _ _ => .whnfRefl) (hPendNil ▸ .nil) hcall

/-! ### 5. `native_arithmetic` and `unfold` -/

private def NativeArithPost (W : World) (G0 : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (n : U32) (us : List Lvl) (a0 a1 : CVal) (v0 v1 : nbe.V)
    (r : core.result.Result (Option nbe.V) nbe.Failure) : Prop :=
  ∃ G', EnginePost W G0 Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok none => True
    | .Ok (some out) =>
      ∃ b, ReadsVal (EngineRd en') out b ∧ Closed b ∧
        G'.handles.val out = .independent ∧
        Evidence W G'.locals (LocalOrigin.joinList ([v0, v1].map G0.handles.val))
          (.step (.neutral (.const n us .Definition) [a0, a1]) b)

private theorem native_finish_nat {W G0 G2 Δ} {en en2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {v0 v1 : nbe.V}
    {op : nbe.NatOp} {x y : Nat} {res : num_bigint.biguint.BigUint}
    {r : core.result.Result (Option nbe.V) nbe.Failure}
    (hp02 : EnginePost W G0 Δ en en2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a0 x))
    (hEv1 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a1 y))
    (hNatRes : NativeResult W op x y (.nat res.val))
    (hcall : (do
      let (v2, self3) ← nbe.Engine.nat en2 res
      ok (core.result.Result.Ok (some v2), self3)) = ok (r, en')) :
    NativeArithPost W G0 Δ en en' n us a0 a1 v0 v1 r := by
  obtain ⟨⟨v2, self3⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  obtain ⟨G3, hp23, hv2R, hv2O⟩ := Inv.of_nat hp02.inv hnat
  refine ⟨G3, hp02.trans hp23, .nat res.val, hv2R, fun _ => .nat, hv2O, ?_⟩
  simp only [List.map_cons, List.map_nil, origin_joinList_pair]
  intro Δ' hL hO
  exact .stepNative hCls hOp hAuth
    (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
    (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO) hNatRes

private theorem native_finish_bool {W G0 G2 Δ} {en en2 en' : nbe.Engine}
    {n : U32} {us : List Lvl} {a0 a1 : CVal} {v0 v1 : nbe.V}
    {op : nbe.NatOp} {x y : Nat} {yes : Bool}
    {r : core.result.Result (Option nbe.V) nbe.Failure}
    (hp02 : EnginePost W G0 Δ en en2 G2)
    (hCls : W.ClassIs n .Definition) (hOp : W.natOp n = some op) (hAuth : W.authorized n)
    (hEv0 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a0 x))
    (hEv1 : Evidence W G2.locals ((G0.handles.val v0).join (G0.handles.val v1)) (.asNat a1 y))
    (hTrue : yes = true → ∀ b c, W.ReservedSafe W.known.bool_true b → W.Named b [] c →
      NativeResult W op x y c)
    (hFalse : yes = false → ∀ b c, W.ReservedSafe W.known.bool_false b → W.Named b [] c →
      NativeResult W op x y c)
    (hcall : (if yes then do
      let v2 ← nbe.Engine.view en2
      let r1 ← nbe.View.impl.known v2 en2.known.bool_true (toStr "Bool.true")
      match r1 with
      | core.result.Result.Ok val1 =>
        let s3 ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let (v3, self3) ← nbe.Engine.named en2 val1 s3
        ok (core.result.Result.Ok (some v3), self3)
      | core.result.Result.Err e => ok (core.result.Result.Err e, en2)
    else do
      let v2 ← nbe.Engine.view en2
      let r1 ← nbe.View.impl.known v2 en2.known.bool_false (toStr "Bool.false")
      match r1 with
      | core.result.Result.Ok val1 =>
        let s3 ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let (v3, self3) ← nbe.Engine.named en2 val1 s3
        ok (core.result.Result.Ok (some v3), self3)
      | core.result.Result.Err e => ok (core.result.Result.Err e, en2)) = ok (r, en')) :
    NativeArithPost W G0 Δ en en' n us a0 a1 v0 v1 r := by
  cases yes with
  | true =>
    simp only [↓reduceIte] at hcall
    obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
    obtain ⟨r1, hr1, hcall⟩ := bind_eq_ok hcall
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02, trivial⟩
    | Ok val1 =>
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨v3, self3⟩, hnm, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hRes := hp02.inv.world.knownReserved vw en2.known.bool_true (toStr "Bool.true") val1 hvw
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr1
      rw [hp02.inv.world.known] at hRes
      obtain ⟨G3, cB, hp23, hFitsB, hv3R, hv3O⟩ :=
        Inv.of_named_empty hp02.inv array_empty_to_slice_val_da hnm
      refine ⟨G3, hp02.trans hp23, .neutral (.const val1 [] cB) [], hv3R,
        fun _ => .neutral .const (fun _ h => by cases h), hv3O, ?_⟩
      simp only [List.map_cons, List.map_nil, origin_joinList_pair]
      intro Δ' hL hO
      exact .stepNative hCls hOp hAuth
        (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
        (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO)
        (hTrue rfl val1 _ hRes ⟨cB, hFitsB, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
    obtain ⟨r1, hr1, hcall⟩ := bind_eq_ok hcall
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02, trivial⟩
    | Ok val1 =>
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨v3, self3⟩, hnm, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hRes := hp02.inv.world.knownReserved vw en2.known.bool_false (toStr "Bool.false") val1 hvw
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hr1
      rw [hp02.inv.world.known] at hRes
      obtain ⟨G3, cB, hp23, hFitsB, hv3R, hv3O⟩ :=
        Inv.of_named_empty hp02.inv array_empty_to_slice_val_da hnm
      refine ⟨G3, hp02.trans hp23, .neutral (.const val1 [] cB) [], hv3R,
        fun _ => .neutral .const (fun _ h => by cases h), hv3O, ?_⟩
      simp only [List.map_cons, List.map_nil, origin_joinList_pair]
      intro Δ' hL hO
      exact .stepNative hCls hOp hAuth
        (Evidence.mono_locals hp23.ghost.locals hEv0 Δ' hL hO)
        (Evidence.mono_locals hp23.ghost.locals hEv1 Δ' hL hO)
        (hFalse rfl val1 _ hRes ⟨cB, hFitsB, rfl⟩)

theorem native_arithmetic_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NativeArithmeticSpec W (Proof.Core.native_arithmetic (Proof.Core.body fs)) := by
  rw [Proof.Core.native_arithmetic.eq_body]
  intro G Δ en en' n sp whnfFlag us args vs r hinv hspR hspH hargsBel hCls hvsAllow hcall
  core_opaque dsimp only [Proof.Core.native_arithmetic.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iLen, hiLen, hcall⟩ := bind_eq_ok hcall
  by_cases hne2 : (iLen != 2#u32) = true
  · simp only [hne2, ↓reduceIte] at hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  · simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hcall
    have hiLen2 : iLen = 2#u32 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne2)
    have hvsLen : vs.length = 2 := by
      have := view_spine_len_spec hvw hspH hiLen
      rw [hiLen2] at this; exact this.symm
    obtain ⟨sName, hsName, hcall⟩ := bind_eq_ok hcall
    obtain ⟨oOp, hoOp, hcall⟩ := bind_eq_ok hcall
    cases oOp with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | some op =>
      have hOp : W.natOp n = some op := hinv.world.natOpMatch vw n sName op hvw hsName hoOp
      obtain ⟨oAuth, hoAuth, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨hm, authorized⟩, hhmAuth, hcall⟩ := bind_eq_ok hcall
      have hAuthPost : EnginePost W G Δ en { en with s := { en.s with native := hm } } G ∧
          (authorized = true → W.authorized n) := by
        cases oAuth with
        | some yes =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhmAuth)
          exact ⟨EnginePost.refl hinv, hinv.extra.native n yes (hashmap_get_mem_u32 hoAuth)⟩
        | none =>
          obtain ⟨yes, hyes, hhmAuth⟩ := bind_eq_ok hhmAuth
          obtain ⟨⟨_, hm1⟩, hins, hhmAuth⟩ := bind_eq_ok hhmAuth
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhmAuth)
          have hauthYes : yes = true → W.authorized n := fun hy =>
            hinv.world.nativeAuthorized n op hOp (hy ▸ hyes)
          exact ⟨Inv.setNative hinv (hashmap_insert_mem_u32 hins) hauthYes, hauthYes⟩
      obtain ⟨hpAuth, hAuthOfTrue⟩ := hAuthPost
      cases authorized with
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hpAuth, trivial⟩
      | true =>
        have hAuth : W.authorized n := hAuthOfTrue rfl
        have hNatRes : NatReservedOK W := hinv.world.authorizedNatReserved n hAuth
        obtain ⟨vw1, hvw1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨argsSl, hargsSl, hcall⟩ := bind_eq_ok hcall
        obtain ⟨arg0, harg0, hcall⟩ := bind_eq_ok hcall
        obtain ⟨arg1, harg1, hcall⟩ := bind_eq_ok hcall
        -- Unpack `vs = [arg0, arg1]` and `args = [a0, a1]`
        obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
        have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
        subst hvsEq
        obtain ⟨x0, x1, hvsPair⟩ := list_len_two_elim hvsLen
        subst hvsPair
        have hslArgsEq : argsSl.val = [x0, x1] := view_args_spec hvw1 (hspH.mono hpAuth.ext) hargsSl
        have hx0 : arg0 = x0 := slice_index_0_2 hslArgsEq harg0
        have hx1 : arg1 = x1 := slice_index_1_2 hslArgsEq harg1
        subst hx0; subst hx1
        cases hfor with
        | cons hArg0R hfor1 =>
          cases hfor1 with
          | cons hArg1R hfor2 =>
            cases hfor2 with
            | nil =>
              rename_i a0 a1
              have hA0Bel : a0.Below en.d.val := hargsBel a0 (by simp)
              have hA1Bel : a1.Below en.d.val := hargsBel a1 (by simp)
              have hA0Allow : (G.handles.val arg0).Allows Δ := hvsAllow arg0 (by simp)
              have hA1Allow : (G.handles.val arg1).Allows Δ := hvsAllow arg1 (by simp)
              obtain ⟨⟨r1, self1⟩, has1, hcall⟩ := bind_eq_ok hcall
              obtain ⟨G1, hp1, has1Post⟩ := hc.as_nat hpAuth.inv hNatRes
                (hArg1R.mono hpAuth.ext) (hpAuth.sameD.symm ▸ hA1Bel) hA1Allow has1
              have hp01 := hpAuth.trans hp1
              cases r1 with
              | Err e =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp01, trivial⟩
              | Ok opt1 =>
                cases opt1 with
                | none =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G1, hp01, trivial⟩
                | some b =>
                  obtain ⟨b1, hb1, hcall⟩ := bind_eq_ok hcall
                  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
                  have hA0O1 : G1.handles.val arg0 = G.handles.val arg0 := hp01.ghost.valOrigin hArg0R
                  have hA1O1 : G1.handles.val arg1 = G.handles.val arg1 := hp01.ghost.valOrigin hArg1R
                  have hs1Case :
                      (s1 = .inl self1) ∨
                      (∃ err self2 G2, s1 = .inr (.inl (.Err err, self2)) ∧
                        EnginePost W G1 Δ self1 self2 G2) ∨
                      (∃ self2 valLeft G2, s1 = .inr (.inr (self2, valLeft)) ∧
                        EnginePost W G1 Δ self1 self2 G2 ∧
                        ∀ a, valLeft = some a →
                          Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1))
                            (.asNat a0 a.val)) := by
                    cases b1 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                      cases Result.ok_injective hs1; exact .inl rfl
                    | true =>
                      simp only [↓reduceIte] at hs1
                      have hOpIsAdd : op = .Add := nat_op_eq_add hb1
                      obtain ⟨b2, hb2, hs1⟩ := bind_eq_ok hs1
                      cases b2 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                        cases Result.ok_injective hs1; exact .inl rfl
                      | true =>
                        simp only [↓reduceIte] at hs1
                        have hbVal1 : b.val = 1 := biguint_is_one_true hb2
                        cases whnfFlag with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                          cases Result.ok_injective hs1; exact .inl rfl
                        | true =>
                          simp only [↓reduceIte] at hs1
                          by_cases hpr : (core.option.Option.is_none self1.probe) = true
                          · simp only [hpr, ↓reduceIte] at hs1
                            obtain ⟨vw2, hvw2, hs1⟩ := bind_eq_ok hs1
                            obtain ⟨v3, hv3, hs1⟩ := bind_eq_ok hs1
                            obtain ⟨b4, hb4, hs1⟩ := bind_eq_ok hs1
                            cases b4 with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                              cases Result.ok_injective hs1; exact .inl rfl
                            | true =>
                              simp only [↓reduceIte] at hs1
                              obtain ⟨slA0, hgetA0, hslA0Val, _⟩ := view_val_spec hvw2 hv3
                              have hA0Neu : ∃ hd0 sp0, slA0.val = .Neutral hd0 sp0 := by
                                cases hv3c : v3 with
                                | Neutral hd0 sp0 => exact ⟨hd0, sp0, hslA0Val.trans hv3c⟩
                                | _ => rw [hv3c] at hb4; cases Result.ok_injective hb4
                              obtain ⟨hd0, sp0, hslA0Neu⟩ := hA0Neu
                              obtain ⟨⟨rInc, self2⟩, hinc, hs1⟩ := bind_eq_ok hs1
                              obtain ⟨G2, hp12, hincPost⟩ := hc.increment_operand hp1.inv
                                hCls (hOpIsAdd ▸ hOp) hAuth
                                (hArg1R.mono hp01.ext) (hp01.sameD.symm ▸ hA1Bel) (hA1O1 ▸ hA1Allow)
                                (hA1O1 ▸ hbVal1 ▸ has1Post)
                                ⟨slA0, hd0, sp0, hgetA0, hslA0Neu⟩
                                (hArg0R.mono hp01.ext) (hp01.sameD.symm ▸ hA0Bel) (hA0O1 ▸ hA0Allow) hinc
                              cases rInc with
                              | Err err =>
                                cases Result.ok_injective hs1
                                exact .inr (.inl ⟨err, self2, G2, rfl, hp12⟩)
                              | Ok valLeft =>
                                cases Result.ok_injective hs1
                                refine .inr (.inr ⟨self2, valLeft, G2, rfl, hp12, fun a ha => ?_⟩)
                                subst ha
                                rw [hA0O1, hA1O1] at hincPost
                                exact hincPost
                          · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hs1
                            cases Result.ok_injective hs1; exact .inl rfl
                  obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
                  have hs2Case :
                      (∃ err self2 G2, s2 = .inr (.Err err, self2) ∧
                        EnginePost W G Δ en self2 G2) ∨
                      (∃ self2 left G2, s2 = .inl (self2, left) ∧
                        EnginePost W G Δ en self2 G2 ∧
                        Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1)) (.asNat a1 b.val) ∧
                        ∀ a, left = some a →
                          Evidence W G2.locals ((G.handles.val arg0).join (G.handles.val arg1))
                            (.asNat a0 a.val)) := by
                    rcases hs1Case with rfl | ⟨err, self2, G2, rfl, hp12⟩ | ⟨self2, valLeft, G2, rfl, hp12, hLeftEv⟩
                    · obtain ⟨⟨rLeft, self2⟩, has0, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨G2, hp12, has0Post⟩ := hc.as_nat hp1.inv hNatRes
                        (hArg0R.mono hp01.ext) (hp01.sameD.symm ▸ hA0Bel) (hA0O1 ▸ hA0Allow) has0
                      have hp02 := hp01.trans hp12
                      cases rLeft with
                      | Err err =>
                        cases Result.ok_injective hs2
                        exact .inl ⟨err, self2, G2, rfl, hp02⟩
                      | Ok left =>
                        cases Result.ok_injective hs2
                        refine .inr ⟨self2, left, G2, rfl, hp02,
                          fun Δ' hL hO => Evidence.mono_locals hp12.ghost.locals has1Post Δ' hL
                            (origin_join_refines_right_of_allows hA0Allow hA1Allow Δ' hO),
                          fun a ha => ?_⟩
                        subst ha
                        rw [hA0O1] at has0Post
                        exact fun Δ' hL hO => has0Post Δ' hL (origin_join_refines_left _ _ Δ' hO)
                    · cases Result.ok_injective hs2
                      exact .inl ⟨err, self2, G2, rfl, hp01.trans hp12⟩
                    · cases Result.ok_injective hs2
                      exact .inr ⟨self2, valLeft, G2, rfl, hp01.trans hp12,
                        fun Δ' hL hO => Evidence.mono_locals hp12.ghost.locals has1Post Δ' hL
                          (origin_join_refines_right_of_allows hA0Allow hA1Allow Δ' hO),
                        hLeftEv⟩
                  rcases hs2Case with ⟨err, self2, G2, rfl, hp02⟩ | ⟨self2, left, G2, rfl, hp02, hEv1, hEv0Opt⟩
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                    exact ⟨G2, hp02, trivial⟩
                  · cases left with
                    | none =>
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                      exact ⟨G2, hp02, trivial⟩
                    | some a =>
                      have hEv0 := hEv0Opt a rfl
                      cases op with
                      | Add =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec,
                          Result.ok.injEq] at hres
                        subst hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Sub =>
                        obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
                        have hge := biguint_ge_iff hb2
                        cases b2 with
                        | true =>
                          simp only [↓reduceIte] at hcall
                          obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                          have hle : b.val ≤ a.val := hge.mp rfl
                          simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec,
                            hle, ↓reduceIte, Result.ok.injEq] at hres
                          subst hres
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                          obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                          simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
                            Result.ok.injEq] at hres
                          subst hres
                          have hlt : ¬ (b.val ≤ a.val) := fun h => by cases hge.mpr h
                          have hsub0 : a.val - b.val = 0 := by omega
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 (by simp [NativeResult, hsub0]) hcall
                      | Mul =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul_spec,
                          Result.ok.injEq] at hres
                        subst hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Pow =>
                        obtain ⟨rPow, hrPow, hcall⟩ := bind_eq_ok hcall
                        cases rPow with
                        | Err e =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                          exact ⟨G2, hp02, trivial⟩
                        | Ok val1 =>
                          have hval1Eq : val1.val = b.val := native_count_spec hrPow
                          obtain ⟨bu, _, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨b2, _, hcall⟩ := bind_eq_ok hcall
                          have hPowFinish : ∀ (hc' : (do
                              let result ← num_bigint.biguint.BigUint.pow a val1
                              let (v2, self3) ← nbe.Engine.nat self2 result
                              ok (core.result.Result.Ok (some v2), self3)) = ok (r, en')),
                              NativeArithPost W G Δ en en' n us a0 a1 arg0 arg1 r := by
                            intro hc'
                            obtain ⟨res, hres, hc'⟩ := bind_eq_ok hc'
                            simp only [num_bigint.biguint.BigUint.pow_spec, Result.ok.injEq] at hres
                            subst hres
                            exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1
                              (by simp [NativeResult, hval1Eq]) hc'
                          cases b2 with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                            exact hPowFinish hcall
                          | true =>
                            simp only [↓reduceIte] at hcall
                            split at hcall
                            · obtain ⟨i1, _, hcall⟩ := bind_eq_ok hcall
                              simp only [lift, bind_ok] at hcall
                              obtain ⟨i3, _, hcall⟩ := bind_eq_ok hcall
                              obtain ⟨i4, _, hcall⟩ := bind_eq_ok hcall
                              split at hcall
                              · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                                obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                                exact ⟨G2, hp02, trivial⟩
                              · exact hPowFinish hcall
                            · exact hPowFinish hcall
                      | Div =>
                        obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
                        have hz := biguint_is_zero_iff hb2
                        cases b2 with
                        | true =>
                          simp only [↓reduceIte] at hcall
                          obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                          simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero_spec,
                            Result.ok.injEq] at hres
                          subst hres
                          have hb0 : b.val = 0 := hz.mp rfl
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1
                            (by simp [NativeResult, hb0]) hcall
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                          obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                          have hne0 : b.val ≠ 0 := fun h => by cases hz.mpr h
                          simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div_spec,
                            hne0, ↓reduceIte, Result.ok.injEq] at hres
                          subst hres
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Mod =>
                        obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
                        have hz := biguint_is_zero_iff hb2
                        cases b2 with
                        | true =>
                          simp only [↓reduceIte] at hcall
                          have hb0 : b.val = 0 := hz.mp rfl
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1
                            (by simp [NativeResult, hb0]) hcall
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                          obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                          have hne0 : b.val ≠ 0 := fun h => by cases hz.mpr h
                          simp only [num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem_spec,
                            hne0, ↓reduceIte, Result.ok.injEq] at hres
                          subst hres
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Gcd =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        simp only [num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd_spec,
                          Result.ok.injEq] at hres
                        subst hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Beq =>
                        obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
                        have hb2T : b2 = true := by
                          simp [nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq, nbe.NatOp.read_discriminant] at hb2
                          exact hb2
                        subst hb2T
                        simp only [↓reduceIte] at hcall
                        obtain ⟨yes, hyes, hcall⟩ := bind_eq_ok hcall
                        have heqIff := biguint_eq_iff hyes
                        exact native_finish_bool hp02 hCls hOp hAuth hEv0 hEv1
                          (fun ht b0 c0 hRes hNm => by
                            have hEq : a.val = b.val := heqIff.mp ht
                            simp only [NativeResult, beq_iff_eq, hEq, ↓reduceIte]
                            exact ⟨b0, hRes, hNm⟩)
                          (fun hf b0 c0 hRes hNm => by
                            have hNe : a.val ≠ b.val := fun h => by cases heqIff.mpr h; cases hf
                            simp only [NativeResult, beq_iff_eq, hNe, ↓reduceIte]
                            exact ⟨b0, hRes, hNm⟩) hcall
                      | Ble =>
                        obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
                        have hb2F : b2 = false := by
                          simp [nbe.NatOp.Insts.CoreCmpPartialEqNatOp.eq, nbe.NatOp.read_discriminant] at hb2
                          exact hb2
                        subst hb2F
                        simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                        obtain ⟨yes, hyes, hcall⟩ := bind_eq_ok hcall
                        have hleIff := biguint_le_iff hyes
                        exact native_finish_bool hp02 hCls hOp hAuth hEv0 hEv1
                          (fun ht b0 c0 hRes hNm => by
                            have hLe : a.val ≤ b.val := hleIff.mp ht
                            simp only [NativeResult, hLe, ↓reduceIte]
                            exact ⟨b0, hRes, hNm⟩)
                          (fun hf b0 c0 hRes hNm => by
                            have hNle : ¬ (a.val ≤ b.val) := fun h => by cases hleIff.mpr h; cases hf
                            simp only [NativeResult, hNle, ↓reduceIte]
                            exact ⟨b0, hRes, hNm⟩) hcall
                      | Land =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand_spec,
                          Result.ok.injEq] at hres
                        subst hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Lor =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor_spec,
                          Result.ok.injEq] at hres
                        subst hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | Xor =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor_spec,
                          Result.ok.injEq] at hres
                        subst hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1 rfl hcall
                      | ShiftLeft =>
                        obtain ⟨b2, hb2, hcall⟩ := bind_eq_ok hcall
                        have hz := biguint_is_zero_iff hb2
                        cases b2 with
                        | true =>
                          simp only [↓reduceIte] at hcall
                          have ha0 : a.val = 0 := hz.mp rfl
                          exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1
                            (by simp [NativeResult, ha0]) hcall
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                          obtain ⟨rShl, hrShl, hcall⟩ := bind_eq_ok hcall
                          cases rShl with
                          | Err e =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                            exact ⟨G2, hp02, trivial⟩
                          | Ok val1 =>
                            have hval1Eq : val1.val = b.val := native_count_spec hrShl
                            obtain ⟨i1, _, hcall⟩ := bind_eq_ok hcall
                            simp only [lift, bind_ok] at hcall
                            obtain ⟨i3, _, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨i4, _, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨i5, _, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨i6, _, hcall⟩ := bind_eq_ok hcall
                            split at hcall
                            · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                              exact ⟨G2, hp02, trivial⟩
                            · obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                              simp only [num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl_spec,
                                Result.ok.injEq] at hres
                              subst hres
                              exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1
                                (by simp [NativeResult, Nat.shiftLeft_eq, hval1Eq]) hcall
                      | ShiftRight =>
                        obtain ⟨res, hres, hcall⟩ := bind_eq_ok hcall
                        have hsr := verified_shift_right_spec hres
                        exact native_finish_nat hp02 hCls hOp hAuth hEv0 hEv1
                          (by simp [NativeResult, hsr]) hcall

theorem unfold_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnfoldSpec W (Proof.Core.unfold (Proof.Core.body fs)) := by
  rw [Proof.Core.unfold.eq_body]
  intro G Δ en en' n lvls sp whnfFlag us args vs r hinv hlvls hspR hspH hargsBel hCls hvsAllow hcall
  core_opaque dsimp only [Proof.Core.unfold.body] at hcall
  obtain ⟨⟨r0, self1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hnatPost⟩ := hc.native_arithmetic hinv hspR hspH hargsBel hCls hvsAllow hnat
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, trivial⟩
  | Ok opt =>
    cases opt with
    | some out =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨b, hbR, hbCl, hbO, hbEv⟩ := hnatPost
      exact ⟨G1, hp1, b, hbR, fun k _ => hbCl k, by rw [hbO]; exact fun _ _ => trivial, hbEv⟩
    | none =>
      obtain ⟨vs0, hspH0, hfor⟩ := SpineHandles.of_reads hspR
      have hvsEq : vs0 = vs := SpineHandles.functional hspH0 hspH
      subst vs0
      have hmapEq : vs.map G1.handles.val = vs.map G.handles.val :=
        List.map_congr_left (fun u hu => forall₂_valOrigin_eq hp1.ghost hfor u hu)
      obtain ⟨G2, hp2, hubPost⟩ := hc.unfold_body hp1.inv (hp1.ext.lvls hlvls)
        (hspR.mono hp1.ext) (hspH.mono hp1.ext)
        (fun a ha => hp1.sameD.symm ▸ hargsBel a ha)
        (fun u hu => by rw [forall₂_valOrigin_eq hp1.ghost hfor u hu]; exact hvsAllow u hu) hcall
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok opt2 =>
        cases opt2 with
        | none => trivial
        | some out =>
          obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hubPost
          rw [hmapEq] at hbU hbEv
          exact ⟨b, hbR, hbSc, hbU, hbEv⟩

end Layered.Nbe.Physical
