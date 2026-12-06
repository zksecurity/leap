import Layered.Nbe.Physical.EvalCore
import Layered.Nbe.Physical.ApplySpine

/-!
# Batch A1 Application Spine Evaluation (`eval_lam_args`, `eval_app*`, `eval_term`)

Proves all 46 `Proof.Core` step theorems in the `eval_app` family plus standalone `eval_term_spec`:
- `eval_lam_args_loop_step`, `eval_lam_args_step`,
- Generic neutral inner-loop theorems (`eval_app_inner0_generic`, `eval_app_inner1_generic`,
  `eval_app_inner2_generic`) instantiated across `eval_app_loop{3,5,6}` and all 30 inner loops
  `eval_app_loop{0,1,2,7..13}_loop{0,1,2}`,
- `eval_app_loop4_step` (post-`Nat.succ` application loop),
- Generic `eval_app_loop_generic` instantiated across all 10 identical outer loops
  `eval_app_loop{0,1,2,7..13}`,
- `eval_app_step` (using `view_peel_apps_spec` and `Derives.eval_of_peelApps`, with the
  `Node.Const` fast path and `const_subst_lists` cache),
- Standalone `eval_term_spec` (`nbe.Engine.eval_term`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Local List, Slice, Array, SmallVec, and PeelApps Helpers -/

private theorem slice_index_usize_eq_a {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  have hlt : i.val < s.val.length := by
    unfold Slice.index_usize at h
    cases hg : s.val[i.val]? with
    | none => simp [hg] at h
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := Slice.index_usize_spec s i hlt
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

private theorem usize_sub_one_val {i i' : Usize} (h : i - 1#usize = ok i') :
    i'.val + 1 = i.val := by
  have hsub : UScalar.sub i 1#usize = ok i' := h
  unfold UScalar.sub at hsub
  split at hsub
  · simp at hsub
  · rename_i hge
    cases Result.ok_injective hsub
    have hlt : i.val < 2 ^ System.Platform.numBits := i.hBounds
    have hge1 : 1 ≤ i.val := by
      have : ¬ (i.val < 1) := hge
      omega
    change (i.val - 1) % 2 ^ System.Platform.numBits + 1 = i.val
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem usize_add_one_val_a {i i' : Usize} (h : i + 1#usize = ok i') :
    i'.val = i.val + 1 := by
  have hadd : UScalar.add i 1#usize = ok i' := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
  split at hadd
  · cases Result.ok_injective hadd; rfl
  · simp at hadd

private theorem take_succ_reverse {α : Type} {xs : List α} {k : Nat} {x : α}
    (hget : xs[k]? = some x) :
    (xs.take (k + 1)).reverse = x :: (xs.take k).reverse := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hx : xs[k] = x := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  rw [List.take_succ_eq_append_getElem hlt, hx, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

private theorem take_drop_succ_reverse {α : Type} {xs : List α} {next k : Nat} {x : α}
    (hle : next ≤ k) (hget : xs[k]? = some x) :
    ((xs.take (k + 1)).drop next).reverse = x :: ((xs.take k).drop next).reverse := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hx : xs[k] = x := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  have hlen : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hlt)
  rw [List.take_succ_eq_append_getElem hlt, hx, List.drop_append_of_le_length (by omega),
    List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem take_reverse_split {α : Type} (xs : List α) (next i : Nat) (hle : next ≤ i) :
    (xs.take i).reverse = ((xs.take i).drop next).reverse ++ (xs.take next).reverse := by
  have h1 : xs.take i = (xs.take i).take next ++ (xs.take i).drop next :=
    (List.take_append_drop next (xs.take i)).symm
  rw [List.take_take, Nat.min_eq_left hle] at h1
  conv_lhs => rw [h1, List.reverse_append]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private theorem evalOrigin_eq_of_envOrigin {W Δ H1 H2 env1 a}
    (heq : H1.env env1 = H2.env env1) :
    evalOrigin W Δ H1 env1 a = evalOrigin W Δ H2 env1 a := by
  unfold evalOrigin; rw [heq]

private theorem do_bind_ok {α β : Type} {a : α} {x : Result α} {f : α → Result β}
    (hx : x = ok a) : Std.bind x f = f a := by
  rw [hx, bind_ok]

private theorem do_bind_pair_ok {α β γ : Type} {a : α} {b : β} {x : Result (α × β)}
    {f : α → β → Result γ} (hx : x = ok (a, b)) :
    (do let (u, v) ← x; f u v) = f a b := by
  rw [hx, bind_ok]
  rfl

private theorem bind_eq_of_eq_ok {α β : Type} {x : Result α} {a : α} {f : α → Result β}
    (hx : x = ok a) : (do let u ← x; f u) = f a := by
  rw [hx, bind_ok]

private theorem smallvec_with_capacity_val {A α : Type} {inst : smallvec.Array A α}
    {n : Usize} {sv : smallvec.SmallVec A α}
    (h : smallvec.SmallVec.with_capacity inst n = ok sv) : sv.data.val = [] := by
  unfold smallvec.SmallVec.with_capacity at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

private theorem smallvec_push_val_a {A α : Type} {inst : smallvec.Array A α}
    {v v' : smallvec.SmallVec A α} {x : α}
    (h : smallvec.SmallVec.push inst v x = ok v') :
    v'.data.val = v.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨data, hpush, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_eq hpush

private theorem array_update_take_a {α : Type} {m : Usize} {buf buf1 : Array α m}
    {n : Usize} {a : α} (hlt : n.val < m.val)
    (h : Array.update buf n a = ok buf1) :
    buf1.val.take (n.val + 1) = buf.val.take n.val ++ [a] := by
  unfold Array.update at h
  have hlen : buf.val.length = m.val := buf.property
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp only [Array.from_val]
    apply List.ext_getElem
    · simp [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt hlt),
        Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    · intro i hi1 hi2
      rw [List.getElem_take, List.getElem_set]
      have hlenTake : (buf.val.take n.val).length = n.val :=
        List.length_take_of_le (Nat.le_of_lt (hlt.trans_eq hlen.symm))
      by_cases hni : n.val = i
      · subst hni
        simp only [↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp [hlenTake]
      · simp only [hni, ↓reduceIte]
        have hiLt : i < n.val := by
          simp only [List.length_take, List.length_set, hlen] at hi1; omega
        rw [List.getElem_append_left (by omega), List.getElem_take]

private theorem array_index_range_to_val {α : Type} {m : Usize} {buf : Array α m}
    {k : Usize} {s : Slice α}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) buf { «end» := k } = ok s) :
    s.val = buf.val.take k.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    simp [Array.to_slice, List.slice]
  · simp at h

private theorem view_nat_value_none_a {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok none) :
    ∀ k, a ≠ .nat k := by
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat _ =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨_, _, hnat⟩ := bind_eq_ok hnat
    cases Result.ok_injective hnat
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    intro k hEq; subst hEq
    cases hread with
    | nat hv _ => rw [hsv] at hv; cases hv

private theorem option_u32_eq_iff_a {x y : Option U32} {b : Bool}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y = ok b) :
    b = true ↔ x = y := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases x <;> cases y <;> simp at h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · cases h; simp

private theorem pack_inj_u32_a {a b c d : U32}
    (h : a.val * 2 ^ 32 + b.val = c.val * 2 ^ 32 + d.val) : a = c ∧ b = d := by
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem forall₂_unique_a {α β : Type} {P : α → β → Prop}
    (hf : ∀ x y₁ y₂, P x y₁ → P x y₂ → y₁ = y₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ P xs ys₁ → List.Forall₂ P xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hf _ _ _ h1 h2, forall₂_unique_a hf t1 t2]

private theorem substReads_functional_a {R : Rd} {s : U32} {f₁ f₂ : Assign → Assign}
    (h₁ : R.SubstReads s f₁) (h₂ : R.SubstReads s f₂) : f₁ = f₂ := by
  rcases h₁ with ⟨hn1, hf1⟩ | ⟨hne1, sb1, us1, hg1, hl1, hf1⟩
  · rcases h₂ with ⟨_, hf2⟩ | ⟨hne2, _⟩
    · exact hf1.trans hf2.symm
    · exact absurd hn1 hne2
  · rcases h₂ with ⟨hn2, _⟩ | ⟨_, sb2, us2, hg2, hl2, hf2⟩
    · exact absurd hn2 hne1
    · rw [hg1] at hg2; cases hg2
      have hus : us1 = us2 := by
        obtain ⟨l1, h1, hf1'⟩ := hl1
        obtain ⟨l2, h2, hf2'⟩ := hl2
        rw [h1] at h2; cases h2
        exact forall₂_unique_a (P := R.LvlReads) (fun _ _ _ ha hb => LvlEval.functional ha hb) hf1' hf2'
      subst hus
      exact hf1.trans hf2.symm

private theorem peelApps_hasFree_head {W : World} {e head : U32} {args : List U32}
    (h : PeelApps W e head args) (hf : HasFree W head) : HasFree W e := by
  induction h with
  | refl _ => exact hf
  | step hnd _ ih => exact .appL hnd (ih hf)

private theorem peelApps_hasFree_arg {W : World} {e head : U32} {args : List U32}
    (h : PeelApps W e head args) : ∀ a ∈ args, HasFree W a → HasFree W e := by
  induction h with
  | refl _ => intro _ hm; cases hm
  | step hnd _ ih =>
    intro a hm hf
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact .appR hnd hf
    · exact .appL hnd (ih a hm' hf)

private theorem evalOrigin_refines_o_of_hasFree {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {a : U32} {o : LocalOrigin}
    (huEnv : UsableBy o (H.env env1))
    (hfree : HasFree W a → o = .dependent Δ.context) :
    (evalOrigin W Δ H env1 a).Refines o := by
  unfold evalOrigin
  by_cases hf : HasFree W a
  · simp only [hf, ↓reduceIte, hfree hf]; exact LocalOrigin.Refines.refl _
  · simp only [hf, ↓reduceIte]; exact huEnv

private theorem evalOrigin_dep_of_hasFree {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e a : U32}
    (himp : HasFree W a → HasFree W e) :
    HasFree W a → evalOrigin W Δ H env1 e = .dependent Δ.context :=
  fun hf => evalOrigin_has_free (himp hf)

/-! ### 2. `eval_lam_args_loop` and `eval_lam_args` -/

theorem eval_lam_args_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLamArgsLoopSpec W (Proof.Core.eval_lam_args_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_lam_args_loop.eq_body]
  intro G Δ en en' args env1 lenv i body σ_arg σ_lam o r hinv hrepA hrepL hbelA hbelL hi hoAllow huA huL hfreeArgs h
  core_opaque dsimp only [Proof.Core.eval_lam_args_loop.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    have hndW : W.node body = some nd := hinv.world.node vw body nd hvw hnd
    cases nd with
    | Lam d b =>
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1
      have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq_a hi2
      have hi2Mem : i2 ∈ args.val.take i.val := by
        rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
        exact List.mem_cons_self ..
      obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hrepA hbelA (huA Δ hoAllow) hev
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
        have hlenvOrig1 : G1.handles.env lenv = G.handles.env lenv := hp1.ghost.envOrigin hrepL
        have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrepA
        have hevOrigI2 : evalOrigin W Δ G1.handles env1 i2 = evalOrigin W Δ G.handles env1 i2 :=
          evalOrigin_eq_of_envOrigin henv1Orig1
        rw [hevOrigI2] at huVal hevVal
        have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines o :=
          evalOrigin_refines_o_of_hasFree huA (hfreeArgs i2 hi2Mem)
        have huValO : UsableBy o (G1.handles.val val) := huVal.trans hrefI2
        obtain ⟨⟨lenv1, self2⟩, hext, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hrepL1, huLenv1⟩ :=
          Inv.of_extend hp1.inv (hrepL.mono hp1.ext) hvalR
            (hlenvOrig1.symm ▸ huL Δ hoAllow) (huValO Δ hoAllow) hext
        have hp12 := hp1.trans hp2
        have huLenv1O : UsableBy o (G2.handles.env lenv1) :=
          huLenv1.trans (origin_join_refines (hlenvOrig1.symm ▸ huL) huValO)
        have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a → o = .dependent Δ.context := by
          intro a ha hfa
          apply hfreeArgs a _ hfa
          rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
          exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
        have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrepA
        obtain ⟨G3, hp3, hrecOut⟩ := hc.eval_lam_args_loop hp2.inv (hrepA.mono hp12.ext) hrepL1
          (hp12.sameD.symm ▸ hbelA) (hp12.sameD.symm ▸ CEnv.Below.push hbelL (hscVal _ hbelA))
          (by omega) hoAllow (henv1Orig2.symm ▸ huA) huLenv1O hfreeArgs1 h
        refine ⟨G3, hp12.trans hp3, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok res =>
          obtain ⟨lenv', body', next⟩ := res
          obtain ⟨hnextLe, σ_lam', restVals, hrep', hu', hbel', hconsB, hfree', hforRest, hder'⟩ := hrecOut
          refine ⟨by omega, σ_lam', aVal :: restVals, hrep', hu', ?_, ?_, ?_, ?_, ?_⟩
          · intro k hσL hσA
            exact hbel' k (CEnv.Below.push hσL (hscVal k hσA)) hσA
          · intro k hσA v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hscVal k hσA
            · exact hconsB k hσA v hv'
          · intro hf; exact .lamB hndW (hfree' hf)
          · rw [← hi1Val, take_drop_succ_reverse hnextLe hgetArg]
            refine .cons ?_ hforRest
            have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
            exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
          · intro Δ' r0 hev'
            obtain ⟨v1, hev1, hsp1⟩ := hder' Δ' r0 hev'
            exact ⟨.lam d σ_lam b, .lam hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _),
              .applySpineCons (.beta hev1) hsp1⟩
    | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ | Proj _ _ _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G, EnginePost.refl hinv, Nat.le_refl _, σ_lam, [], hrepL, huL,
        (fun _ hσL _ => hσL), (fun _ _ _ hm => nomatch hm), (fun hf => hf), ?_, ?_⟩
      · have hnil : (args.val.take i.val).drop i.val = [] :=
          List.drop_eq_nil_of_le (by simp [List.length_take])
        rw [hnil]; exact .nil
      · intro Δ' r0 hev; exact ⟨r0, hev, .applySpineNil⟩
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨G, EnginePost.refl hinv, Nat.le_refl _, σ_lam, [], hrepL, huL,
      (fun _ hσL _ => hσL), (fun _ _ _ hm => nomatch hm), (fun hf => hf), ?_, ?_⟩
    · have hnil : (args.val.take i.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp [List.length_take])
      rw [hnil]; exact .nil
    · intro Δ' r0 hev; exact ⟨r0, hev, .applySpineNil⟩

theorem eval_lam_args_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLamArgsSpec W (Proof.Core.eval_lam_args (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_lam_args.eq_body]
  intro G Δ en en' env1 lenv args i body σ_arg σ_lam o r hinv hrepA hrepL hbelA hbelL hi hoAllow huA huL hfreeArgs h
  core_opaque dsimp only [Proof.Core.eval_lam_args.body] at h
  exact hc.eval_lam_args_loop hinv hrepA hrepL hbelA hbelL hi hoAllow huA huL hfreeArgs h

/-! ### 3. Generic Neutral-Collection Inner Loops (`inner0`, `inner1`, `inner2`) -/

private theorem eval_app_neutral_finish {W G Δ} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i : Usize}
    {hd : nbe.Head} {sp : U32} {s : Slice nbe.V} {v : nbe.V}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    (hi0 : ¬ (i > 0#usize))
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs s.val preVals)
    (hnas : nbe.Engine.neutral_apply_slice en hd sp s = ok (v, en')) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals (.Ok v) := by
  obtain ⟨hinv, hrep, _hbel, hallow, _, _, hh, hspR, hbvs, hcls, hscBase, huHead, huBvs,
    hpreFor, huPre, hscPre, hnaPre⟩ := hpre
  have hiEq : i.val = 0 := by
    have : ¬ (0 < i.val) := hi0
    omega
  let o := evalOrigin W Δ G.handles env1 e
  have hoAllow : o.Allows Δ := evalOrigin_allows_of_env hallow
  have hjoinRef : (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
      (LocalOrigin.joinList (s.val.map G.handles.val))).Refines o := by
    apply origin_join_refines
    · apply origin_join_refines huHead
      exact origin_joinList_refines (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact huBvs u hu)
    · exact origin_joinList_refines (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact huPre u hu)
  have hcompat : ∀ u ∈ bvs ++ s.val,
      UsableBy (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (s.val.map G.handles.val))) (G.handles.val u) := by
    have hheadA : (headOrigin G (EngineRd en) hd).Allows Δ := huHead Δ hoAllow
    have hbvsA : ∀ y ∈ bvs.map G.handles.val, y.Allows Δ := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact huBvs w hw Δ hoAllow
    have hpreA : ∀ y ∈ s.val.map G.handles.val, y.Allows Δ := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact huPre w hw Δ hoAllow
    have hjbA : (LocalOrigin.joinList (bvs.map G.handles.val)).Allows Δ :=
      origin_joinList_allows hbvsA
    have hjpA : (LocalOrigin.joinList (s.val.map G.handles.val)).Allows Δ :=
      origin_joinList_allows hpreA
    have hL := LocalOrigin.join_allows_refines hheadA hjbA
    have hAll := LocalOrigin.join_allows_refines hL.1 hjpA
    intro u hu
    rcases List.mem_append.mp hu with hub | hus
    · exact ((origin_mem_joinList_refines (List.mem_map_of_mem hub) hbvsA).trans hL.2.2).trans hAll.2.1
    · exact (origin_mem_joinList_refines (List.mem_map_of_mem hus) hpreA).trans hAll.2.2
  obtain ⟨G', hp, hreadV, hGv⟩ := Inv.of_neutral_apply_slice hinv hh hspR hbvs hpreFor hcls hcompat hnas
  have hevOrig' : evalOrigin W Δ G'.handles env1 e = evalOrigin W Δ G.handles env1 e := by
    unfold evalOrigin; rw [hp.ghost.envOrigin hrep]
  refine ⟨G', hp, [], by simpa using hreadV, ?_, by rw [hGv]; exact hjoinRef, ?_, ?_⟩
  · intro k hσB
    cases hscBase k hσB with
    | neutral hhB hbaseB =>
      refine .neutral hhB (fun x hx => ?_)
      simp only [List.append_nil] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hbaseB x hx
      · exact hscPre x hx k hσB
  · rw [hiEq]; exact .nil
  · intro Δ' _ _
    simp only [List.append_nil]
    apply Derives.applySpine_neutral_append
    intro a0 rest hEq
    subst hEq
    exact hnaPre

private theorem evalAppNeutralPre_push {W G G1 Δ} {en self1 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i i2 : Usize} {i3 : U32}
    {hd : nbe.Head} {sp : U32} {val : nbe.V} {aVal : CVal}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs preVs : List nbe.V} {preVals : List CVal}
    (hi2Val : i2.val + 1 = i.val)
    (hgetArg : args.val[i2.val]? = some i3)
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs preVs preVals)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal)
    (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G.handles env1 i3) (G1.handles.val val)) :
    EvalAppNeutralPre W G1 Δ self1 env1 e args i2 hd sp σ ch base bvs
      (preVs ++ [val]) (preVals ++ [aVal]) := by
  obtain ⟨hinv, hrep, hbel, hallow, hiLe, hfreeArgs, hh, hspR, hbvs, hcls, hscBase, huHead, huBvs,
    hpreFor, huPre, hscPre, hnaPre⟩ := hpre
  have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  have hevOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
    unfold evalOrigin; rw [henv1Orig]
  have hi3Mem : i3 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]
    exact List.mem_cons_self ..
  have hrefI3 : (evalOrigin W Δ G.handles env1 i3).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i3 hi3Mem)
  have huValE : UsableBy (evalOrigin W Δ G1.handles env1 e) (G1.handles.val val) := by
    rw [hevOrigEq]; exact huVal.trans hrefI3
  refine ⟨hp1.inv, hrep.mono hp1.ext, hp1.sameD.symm ▸ hbel, henv1Orig.symm ▸ hallow, by omega, ?_,
    hh.mono hp1.ext, hspR.mono hp1.ext, hbvs.mono hp1.ext, hcls, hscBase, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  · rw [hevOrigEq, headOrigin_mono hp1.ext hp1.ghost hinv.localHead.head_isSome hh]
    exact huHead
  · intro u hu
    obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
    have hEq := hbvs'.functional hbvs; subst hEq
    rw [hevOrigEq, forall₂_valOrigin_eq hp1.ghost hforB u hu]
    exact huBvs u hu
  · exact forall₂_append (List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hpreFor)
      (.cons hvalR .nil)
  · intro u hu
    rcases List.mem_append.mp hu with hu' | hu'
    · rw [hevOrigEq, forall₂_valOrigin_eq hp1.ghost hpreFor u hu']
      exact huPre u hu'
    · simp at hu'; subst hu'; exact huValE
  · intro v hv
    rcases List.mem_append.mp hv with hv' | hv'
    · exact hscPre v hv'
    · simp at hv'; subst hv'; exact hscVal
  · cases preVals with
    | nil => exact hnaPre (by omega) aVal
    | cons x0 rest => exact hnaPre

private theorem evalAppNeutralPost_step {W G G1 Δ} {en self1 en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i i2 : Usize} {i3 : U32}
    {σ : CEnv} {ch : CHead} {base preVals : List CVal} {aVal : CVal}
    {r : core.result.Result nbe.V nbe.Failure}
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hi2Val : i2.val + 1 = i.val)
    (hgetArg : args.val[i2.val]? = some i3)
    (hfreeI3 : HasFree W i3 → HasFree W e)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hevI3 : Evidence W G1.locals (evalOrigin W Δ G.handles env1 i3) (.eval σ i3 aVal))
    (hpost : EvalAppNeutralPost W G1 Δ self1 en' env1 e args i2 σ ch base (preVals ++ [aVal]) r) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r := by
  obtain ⟨G2, hp2, hres2⟩ := hpost
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok out =>
    obtain ⟨remVals, hread, hsc, hu, hforRem, hspEv⟩ := hres2
    have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
    have hevOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [henv1Orig]
    rw [hevOrigEq] at hu hforRem hspEv
    have hrefI3 : (evalOrigin W Δ G.handles env1 i3).Refines (evalOrigin W Δ G.handles env1 e) :=
      evalOrigin_refines_of_hasFree hallow hfreeI3
    have happEq : base ++ (preVals ++ [aVal]) ++ remVals = base ++ preVals ++ (aVal :: remVals) := by
      simp [List.append_assoc]
    have hspEq : (preVals ++ [aVal]) ++ remVals = preVals ++ (aVal :: remVals) := by
      simp [List.append_assoc]
    refine ⟨aVal :: remVals, happEq ▸ hread, happEq ▸ hsc, hu, ?_, ?_⟩
    · rw [← hi2Val, take_succ_reverse hgetArg]
      refine .cons ?_ hforRem
      have hevI3' := Evidence.mono_locals hp2.ghost.locals hevI3
      exact fun Δ' hcur hΔ' => hevI3' Δ' hcur (hrefI3 Δ' hΔ')
    · rw [← happEq, ← hspEq]; exact hspEv

private theorem eval_app_inner0_generic {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i : Usize}
    {hd : nbe.Head} {vals : smallvec.SmallVec (Array nbe.V 16#usize) nbe.V}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure}
    {rec : nbe.Engine → Usize → smallvec.SmallVec (Array nbe.V 16#usize) nbe.V →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)}
    (hrec : ∀ {G1 en1 i1 vals1 preVals1},
      EvalAppNeutralPre W G1 Δ en1 env1 e args i1 hd 0#u32 σ ch base bvs vals1.data.val preVals1 →
      rec en1 i1 vals1 = ok (r, en') →
      EvalAppNeutralPost W G1 Δ en1 en' env1 e args i1 σ ch base preVals1 r)
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i hd 0#u32 σ ch base bvs vals.data.val preVals)
    (h : (do
      let s4 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
          (nbe.Engine × Usize × smallvec.SmallVec (Array nbe.V 16#usize) nbe.V) ←
        if i > 0#usize
        then
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize args i2
          let (r0, self1) ← Proof.Core.eval fs en env1 i3
          match r0 with
          | core.result.Result.Ok val =>
            let vals1 ← smallvec.SmallVec.push (ArrayT16.Insts.SmallvecArray nbe.V) vals val
            ok (Sum.inr (self1, i2, vals1))
          | core.result.Result.Err _ => ok (Sum.inl (r0, self1))
        else
          do
          let s5 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
            (ArrayT16.Insts.SmallvecArray nbe.V) vals
          let (v, self1) ← nbe.Engine.neutral_apply_slice en hd 0#u32 s5
          ok (Sum.inl (core.result.Result.Ok v, self1))
      match s4 with
      | Sum.inl p => ok p
      | Sum.inr (self1, i2, vals1) => rec self1 i2 vals1) = ok (r, en')) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r := by
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs4
    obtain ⟨i2, hi2, hs4⟩ := bind_eq_ok hs4
    obtain ⟨i3, hi3, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨r0, self1⟩, hev, hs4⟩ := bind_eq_ok hs4
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq_a hi3
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨vals1, hpush, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      have hvals1 : vals1.data.val = vals.data.val ++ [val] := smallvec_push_val_a hpush
      have hpre1 := hvals1 ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      have hi3Mem : i3 ∈ args.val.take i.val := by
        rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hrec hpre1 h)
  · simp only [hgt, ↓reduceIte] at hs4
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨v, self1⟩, hnas, hs4⟩ := bind_eq_ok hs4
    cases Result.ok_injective hs4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs5Val : s5.val = vals.data.val := by
      unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hs5
      cases Result.ok_injective hs5; rfl
    exact eval_app_neutral_finish hgt (hs5Val.symm ▸ hpre) hnas

private theorem eval_app_inner1_generic {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i : Usize}
    {h1 : nbe.Head} {sp1 : U32} {vals : Array nbe.V 16#usize} {k : Usize}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure}
    {rec : nbe.Engine → Usize → Array nbe.V 16#usize → Usize →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)}
    (hrec : ∀ {G1 en1 i1 vals1 k1 preVals1},
      k1.val + i1.val ≤ 16 →
      EvalAppNeutralPre W G1 Δ en1 env1 e args i1 h1 sp1 σ ch base bvs (vals1.val.take k1.val) preVals1 →
      rec en1 i1 vals1 k1 = ok (r, en') →
      EvalAppNeutralPost W G1 Δ en1 en' env1 e args i1 σ ch base preVals1 r)
    (hki : k.val + i.val ≤ 16)
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i h1 sp1 σ ch base bvs (vals.val.take k.val) preVals)
    (h : (do
      let s2 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
          (nbe.Engine × Usize × Array nbe.V 16#usize × Usize) ←
        if i > 0#usize
        then
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize args i2
          let (r0, self1) ← Proof.Core.eval fs en env1 i3
          match r0 with
          | core.result.Result.Ok val =>
            let a ← Array.update vals k val
            let k1 ← k + 1#usize
            ok (Sum.inr (self1, i2, a, k1))
          | core.result.Result.Err _ => ok (Sum.inl (r0, self1))
        else
          do
          let s3 ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)) vals { «end» := k }
          let (v1, self1) ← nbe.Engine.neutral_apply_slice en h1 sp1 s3
          ok (Sum.inl (core.result.Result.Ok v1, self1))
      match s2 with
      | Sum.inl p => ok p
      | Sum.inr (self1, i2, a, k1) => rec self1 i2 a k1) = ok (r, en')) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r := by
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs2
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, self1⟩, hev, hs2⟩ := bind_eq_ok hs2
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq_a hi3
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨a, ha, hs2⟩ := bind_eq_ok hs2
      obtain ⟨k1, hk1, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      have hk1Val : k1.val = k.val + 1 := usize_add_one_val_a hk1
      have hkLt16 : k.val < 16 := by omega
      have htake : a.val.take k1.val = vals.val.take k.val ++ [val] := by
        rw [hk1Val]; exact array_update_take_a hkLt16 ha
      have hpre1 := htake ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      have hi3Mem : i3 ∈ args.val.take i.val := by
        rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hrec (by omega) hpre1 h)
  · simp only [hgt, ↓reduceIte] at hs2
    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨v1, self1⟩, hnas, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : s3.val = vals.val.take k.val := array_index_range_to_val hs3
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) hnas

private theorem eval_app_inner2_generic {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i : Usize}
    {h1 : nbe.Head} {sp1 : U32} {vals : alloc.vec.Vec nbe.V}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure}
    {rec : nbe.Engine → Usize → alloc.vec.Vec nbe.V →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)}
    (hrec : ∀ {G1 en1 i1 vals1 preVals1},
      EvalAppNeutralPre W G1 Δ en1 env1 e args i1 h1 sp1 σ ch base bvs vals1.val preVals1 →
      rec en1 i1 vals1 = ok (r, en') →
      EvalAppNeutralPost W G1 Δ en1 en' env1 e args i1 σ ch base preVals1 r)
    (hpre : EvalAppNeutralPre W G Δ en env1 e args i h1 sp1 σ ch base bvs vals.val preVals)
    (h : (do
      let s2 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
          (nbe.Engine × Usize × alloc.vec.Vec nbe.V) ←
        if i > 0#usize
        then
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize args i2
          let (r0, self1) ← Proof.Core.eval fs en env1 i3
          match r0 with
          | core.result.Result.Ok val =>
            let vals1 ← alloc.vec.Vec.push vals val
            ok (Sum.inr (self1, i2, vals1))
          | core.result.Result.Err _ => ok (Sum.inl (r0, self1))
        else
          do
          let s3 := alloc.vec.Vec.deref vals
          let (v, self1) ← nbe.Engine.neutral_apply_slice en h1 sp1 s3
          ok (Sum.inl (core.result.Result.Ok v, self1))
      match s2 with
      | Sum.inl p => ok p
      | Sum.inr (self1, i2, vals1) => rec self1 i2 vals1) = ok (r, en')) :
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r := by
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs2
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, self1⟩, hev, hs2⟩ := bind_eq_ok hs2
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq_a hi3
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hev
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨vals1, hpush, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hpre.2.1)] at huVal hevVal
      have hvals1 : vals1.val = vals.val ++ [val] := vec_push_eq hpush
      have hpre1 := hvals1 ▸ evalAppNeutralPre_push hi2Val hgetArg hpre hp1 hvalR hscVal huVal
      have hi3Mem : i3 ∈ args.val.take i.val := by
        rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
      exact evalAppNeutralPost_step hpre.2.1 hpre.2.2.2.1 hi2Val hgetArg
        (hpre.2.2.2.2.2.1 i3 hi3Mem) hp1 hevVal (hrec hpre1 h)
  · simp only [hgt, ↓reduceIte] at hs2
    obtain ⟨⟨v, self1⟩, hnas, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hs3Val : (alloc.vec.Vec.deref vals).val = vals.val := by simp [alloc.vec.Vec.deref]
    exact eval_app_neutral_finish hgt (hs3Val.symm ▸ hpre) hnas

/-! ### 4. `eval_app_loop3`, `eval_app_loop4`, `eval_app_loop5`, `eval_app_loop6` -/

theorem eval_app_loop3_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop3Spec W (Proof.Core.eval_app_loop3 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop3.eq_body]
  intro G Δ en en' env1 e head args n lvls cls n1 lvls1 cls1 i a0 vals c0 i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3
    σ ch base bvs preVals r hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop3.body] at h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  refine eval_app_inner0_generic hc
    (rec := fun en1 i1' vals1 => Proof.Core.eval_app_loop3 fs en1 env1 e head args n lvls cls n1 lvls1 cls1 i1' a0 vals1 c0 i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3)
    (fun hpre1 hr => hc.eval_app_loop3 hpre1 hr) hpre ?_
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs4 ⊢
    obtain ⟨i2, hi2, hs4⟩ := bind_eq_ok hs4
    obtain ⟨i3, hi3, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨r0, self1⟩, hev, hs4⟩ := bind_eq_ok hs4
    rw [do_bind_ok hi2, do_bind_ok hi3, do_bind_pair_ok hev]
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs4; rw [bind_ok]; exact h
    | Ok val =>
      obtain ⟨vals1, hpush, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      rw [bind_eq_of_eq_ok (a := Sum.inr (self1, i2, vals1))
        (do_bind_ok (f := fun vals1 => ok (Sum.inr (self1, i2, vals1))) hpush)]; exact h
  · simp only [hgt, ↓reduceIte] at hs4 ⊢
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨v, self1⟩, hnas, hs4⟩ := bind_eq_ok hs4
    cases Result.ok_injective hs4
    rw [do_bind_ok hs5, do_bind_pair_ok hnas, bind_ok]; exact h

theorem eval_app_loop4_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop4Spec W (Proof.Core.eval_app_loop4 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop4.eq_body]
  intro G Δ en en' env1 e head args n lvls cls n1 lvls1 cls1 i a0 f c0 i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3
    σ vf r hinv hrep hbel hallow hi hreadF hscF huF hfreeArgs h
  core_opaque dsimp only [Proof.Core.eval_app_loop4.body] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi2Val : i2.val + 1 = i.val := usize_sub_one_val hi2
    have hgetArg : args.val[i2.val]? = some i3 := slice_index_usize_eq_a hi3
    have hi3Mem : i3 ∈ args.val.take i.val := by
      rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
    obtain ⟨⟨r0, self1⟩, hev, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hrep hbel hallow hev
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
      rw [evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin hrep)] at huVal hevVal
      have hrefI3 : (evalOrigin W Δ G.handles env1 i3).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow (hfreeArgs i3 hi3Mem)
      have huValE : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) :=
        huVal.trans hrefI3
      have hfOrig1 : G1.handles.val f = G.handles.val f := hp1.ghost.valOrigin hreadF
      have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
      obtain ⟨⟨r1, self2⟩, happ, hs4⟩ := bind_eq_ok hs4
      obtain ⟨G2, hp2, happOut⟩ := hc.apply hp1.inv (hreadF.mono hp1.ext) hvalR
        (hp1.sameD.symm ▸ hscF _ hbel) (hp1.sameD.symm ▸ hscVal _ hbel)
        (hfOrig1.symm ▸ huF Δ hoAllow) (huValE Δ hoAllow) happ
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e0 =>
        cases Result.ok_injective hs4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, trivial⟩
      | Ok val1 =>
        cases Result.ok_injective hs4
        obtain ⟨vf1, hval1R, hsc1, hu1, happEv⟩ := happOut
        have hjoinRef : ((G1.handles.val f).join (G1.handles.val val)).Refines
            (evalOrigin W Δ G.handles env1 e) :=
          origin_join_refines (hfOrig1.symm ▸ huF) huValE
        have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
        have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [henv1Orig2]
        have hfreeArgs2 : ∀ a ∈ args.val.take i2.val, HasFree W a → HasFree W e := by
          intro a ha hfa
          apply hfreeArgs a _ hfa
          rw [← List.mem_reverse, ← hi2Val, take_succ_reverse hgetArg]
          exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
        obtain ⟨G3, hp3, hrecOut⟩ := hc.eval_app_loop4 hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD.symm ▸ hbel)
          (henv1Orig2.symm ▸ hallow) (by omega) hval1R
          (fun k hσB => hsc1 k ⟨hscF k hσB, hscVal k hσB⟩)
          (hevOrig2.symm ▸ hu1.trans hjoinRef) hfreeArgs2 h
        refine ⟨G3, hp12.trans hp3, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok out =>
          obtain ⟨remVals, vr, hvr, hscR, huR, hforRem, hspRem⟩ := hrecOut
          rw [hevOrig2] at huR hforRem hspRem
          refine ⟨aVal :: remVals, vr, hvr, hscR, huR, ?_, ?_⟩
          · rw [← hi2Val, take_succ_reverse hgetArg]
            refine .cons ?_ hforRem
            have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
            exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI3 Δ' hΔ')
          · intro Δ' hcur hΔ'
            have happ3 := Evidence.mono_locals hp3.ghost.locals happEv
            exact .applySpineCons (happ3 Δ' hcur (hjoinRef Δ' hΔ')) (hspRem Δ' hcur hΔ')
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hi0 : i.val = 0 := by have : ¬ (0 < i.val) := hgt; omega
    refine ⟨G, EnginePost.refl hinv, [], vf, hreadF, hscF, huF, by rw [hi0]; exact .nil,
      fun _ _ _ => .applySpineNil⟩

theorem eval_app_loop5_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop5Spec W (Proof.Core.eval_app_loop5 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop5.eq_body]
  intro G Δ en en' env1 e head args n lvls cls n1 lvls1 cls1 i vals k c0 i1 v0 e1 c1 s0 s1 e2 c2
    σ ch base bvs preVals r hki hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop5.body] at h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  refine eval_app_inner1_generic hc
    (rec := fun en1 i1' vals1 k1 => Proof.Core.eval_app_loop5 fs en1 env1 e head args n lvls cls n1 lvls1 cls1 i1' vals1 k1 c0 i1 v0 e1 c1 s0 s1 e2 c2)
    (fun hki1 hpre1 hr => hc.eval_app_loop5 hki1 hpre1 hr) hki hpre ?_
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, self1⟩, hev, hs2⟩ := bind_eq_ok hs2
    rw [do_bind_ok hi2, do_bind_ok hi3, do_bind_pair_ok hev]
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs2; rw [bind_ok]; exact h
    | Ok val =>
      obtain ⟨a, ha, hs2⟩ := bind_eq_ok hs2
      obtain ⟨k1, hk1, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      rw [bind_eq_of_eq_ok (a := Sum.inr (self1, i2, a, k1))
        ((do_bind_ok ha).trans (do_bind_ok hk1))]; exact h
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨v1, self1⟩, hnas, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    rw [do_bind_ok hs3, do_bind_pair_ok hnas, bind_ok]; exact h

theorem eval_app_loop6_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalAppLoop6Spec W (Proof.Core.eval_app_loop6 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop6.eq_body]
  intro G Δ en en' env1 e head args n lvls cls n1 lvls1 cls1 i vals c0 i1 e1 c1 s0 s1 e2 c2
    σ ch base bvs preVals r hpre h
  core_opaque dsimp only [Proof.Core.eval_app_loop6.body] at h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  refine eval_app_inner2_generic hc
    (rec := fun en1 i1' vals1 => Proof.Core.eval_app_loop6 fs en1 env1 e head args n lvls cls n1 lvls1 cls1 i1' vals1 c0 i1 e1 c1 s0 s1 e2 c2)
    (fun hpre1 hr => hc.eval_app_loop6 hpre1 hr) hpre ?_
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, self1⟩, hev, hs2⟩ := bind_eq_ok hs2
    rw [do_bind_ok hi2, do_bind_ok hi3, do_bind_pair_ok hev]
    cases r0 with
    | Err e0 =>
      cases Result.ok_injective hs2; rw [bind_ok]; exact h
    | Ok val =>
      obtain ⟨vals1, hpush, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      rw [bind_eq_of_eq_ok (a := Sum.inr (self1, i2, vals1))
        (do_bind_ok (f := fun vals1 => ok (Sum.inr (self1, i2, vals1))) hpush)]; exact h
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨⟨v, self1⟩, hnas, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    rw [do_bind_pair_ok hnas, bind_ok]; exact h

/-! ### 5. Generic Outer Loop + 40 Instantiations (`eval_app_loop{0,1,2,7..13}` + inner loops) -/

private def EvalAppOutOk (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (args : Slice U32) (i : Usize) (σ : CEnv) (vf : CVal) :
    _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine) → Prop
  | .inl (r, en') => ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf r
  | .inr (fOut, en') => ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf (.Ok fOut)

private theorem eval_app_loop_inner1_finish {W G Δ} {en e2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {f : nbe.V} {i : Usize}
    {hd : nbe.Head} {sp : U32} {σ : CEnv} {ch : CHead} {base : List CVal}
    {r0 : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hscF : ScopedBy σ.Below (.neutral ch base))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hleSp : i <= nbe.SPINE)
    (hnaAll : ∀ x, NeutralApplication W ch base x)
    (hrun : ∀ {bvs}, (0#usize).val + i.val ≤ 16 →
      EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
        ((Array.repeat 16#usize nbe.UNUSED).val.take (0#usize).val) [] →
      EvalAppNeutralPost W G Δ en e2 env1 e args i σ ch base [] r0) :
    ∃ G', EvalAppResOk W G G' Δ en e2 env1 e args i σ (.neutral ch base) r0 := by
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  have ⟨_, hargUs⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hheadUs : UsableBy (evalOrigin W Δ G.handles env1 e) (headOrigin G (EngineRd en) hd) :=
    (hinv.neuOrigin.head_usable hsv hbvs).trans huF
  have hbvsUs : ∀ u ∈ bvs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u) :=
    fun u hu => (hargUs u hu).trans huF
  have hle16 : i.val ≤ 16 := by unfold nbe.SPINE at hleSp; exact hleSp
  have hki16 : (0#usize).val + i.val ≤ 16 := by change 0 + i.val ≤ 16; omega
  have hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
      ((Array.repeat 16#usize nbe.UNUSED).val.take (0#usize).val) [] := by
    have hnil : (Array.repeat 16#usize nbe.UNUSED).val.take (0#usize).val = [] := by simp
    rw [hnil]
    exact ⟨hinv, hrep, hbel, hallow, hi, hfreeArgs, hh, hspR, hbvs,
      (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh'),
      hscF, hheadUs, hbvsUs, .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
      (fun _ => hnaAll)⟩
  obtain ⟨G', hp, hres⟩ := hrun hki16 hpre
  refine ⟨G', hp, ?_⟩
  cases r0 with
  | Err _ => trivial
  | Ok outV =>
    obtain ⟨remVals, hread, hsc, hu, hforRem, hspEv⟩ := hres
    simp only [List.nil_append, List.append_nil] at hread hsc hspEv
    exact ⟨remVals, _, hread, hsc, hu, hforRem, hspEv⟩

private theorem eval_app_loop_inner2_finish {W G Δ} {en e2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {f : nbe.V} {i : Usize}
    {hd : nbe.Head} {sp : U32} {σ : CEnv} {ch : CHead} {base : List CVal}
    {r0 : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch) (hspR : Reads (EngineRd en) .spine sp base)
    (hscF : ScopedBy σ.Below (.neutral ch base))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hnaAll : ∀ x, NeutralApplication W ch base x)
    (hrun : ∀ {bvs},
      EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
        (alloc.vec.Vec.with_capacity nbe.V i).val [] →
      EvalAppNeutralPost W G Δ en e2 env1 e args i σ ch base [] r0) :
    ∃ G', EvalAppResOk W G G' Δ en e2 env1 e args i σ (.neutral ch base) r0 := by
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  have ⟨_, hargUs⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hheadUs : UsableBy (evalOrigin W Δ G.handles env1 e) (headOrigin G (EngineRd en) hd) :=
    (hinv.neuOrigin.head_usable hsv hbvs).trans huF
  have hbvsUs : ∀ u ∈ bvs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u) :=
    fun u hu => (hargUs u hu).trans huF
  have hpre : EvalAppNeutralPre W G Δ en env1 e args i hd sp σ ch base bvs
      (alloc.vec.Vec.with_capacity nbe.V i).val [] := by
    have hnil : (alloc.vec.Vec.with_capacity nbe.V i).val = [] := rfl
    rw [hnil]
    exact ⟨hinv, hrep, hbel, hallow, hi, hfreeArgs, hh, hspR, hbvs,
      (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh'),
      hscF, hheadUs, hbvsUs, .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
      (fun _ => hnaAll)⟩
  obtain ⟨G', hp, hres⟩ := hrun hpre
  refine ⟨G', hp, ?_⟩
  cases r0 with
  | Err _ => trivial
  | Ok outV =>
    obtain ⟨remVals, hread, hsc, hu, hforRem, hspEv⟩ := hres
    simp only [List.nil_append, List.append_nil] at hread hsc hspEv
    exact ⟨remVals, _, hread, hsc, hu, hforRem, hspEv⟩

private theorem eval_app_loop_succ_none_finish {W G G1 Δ} {en self1 e2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {f : nbe.V} {i i1 : Usize} {i2 : U32}
    {n : U32} {lvls : nbe.List} {us : List Lvl} {σ : CEnv} {val : nbe.V} {aVal : CVal}
    {v2 : nbe.View} {i3 : Usize} {vals0 vals1 : smallvec.SmallVec (Array nbe.V 16#usize) nbe.V}
    {r1 : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Neutral (.Const n lvls .Constructor) 0#u32))
    (hh : Reads (EngineRd en) .head (.Const n lvls .Constructor) (.const n us .Constructor))
    (hspR : Reads (EngineRd en) .spine 0#u32 [])
    (hscF : ScopedBy σ.Below (.neutral (.const n us .Constructor) []))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (hv2 : nbe.Engine.view self1 = ok v2) (hopt : nbe.View.nat_value v2 val = ok none)
    (hwc : smallvec.SmallVec.with_capacity (ArrayT16.Insts.SmallvecArray nbe.V) i3 = ok vals0)
    (hpush : smallvec.SmallVec.push (ArrayT16.Insts.SmallvecArray nbe.V) vals0 val = ok vals1)
    (hrun : ∀ {bvs},
      EvalAppNeutralPre W G1 Δ self1 env1 e args i1 (.Const n lvls .Constructor) 0#u32 σ
        (.const n us .Constructor) [] bvs vals1.data.val [aVal] →
      EvalAppNeutralPost W G1 Δ self1 e2 env1 e args i1 σ (.const n us .Constructor) [] [aVal] r1) :
    ∃ G2, EvalAppResOk W G G2 Δ en e2 env1 e args i σ (.neutral (.const n us .Constructor) []) r1 := by
  obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
  have ⟨_, hargUs⟩ := hinv.neuOrigin f _ 0#u32 bvs hsv hbvs
  have hbvsUs : ∀ u ∈ bvs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u) :=
    fun u hu => (hargUs u hu).trans huF
  have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig] at huVal hevVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hnotNat : ∀ k, aVal ≠ .nat k := view_nat_value_none_a hv2 hvalR hopt
  have hvals1 : vals1.data.val = [val] := by
    rw [smallvec_push_val_a hpush, smallvec_with_capacity_val hwc]; rfl
  have hnaVal : NeutralApplication W (.const n us .Constructor) [] aVal :=
    ⟨fun ⟨_, _, k, _, _, _, heq⟩ => hnotNat k heq,
     fun _ _ k _ _ heq => absurd heq (hnotNat k)⟩
  have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have hfree1 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hpre1 : EvalAppNeutralPre W G1 Δ self1 env1 e args i1
      (.Const n lvls .Constructor) 0#u32 σ (.const n us .Constructor) [] bvs
      vals1.data.val [aVal] := by
    refine ⟨hp1.inv, hrep.mono hp1.ext, hp1.sameD.symm ▸ hbel, henv1Orig.symm ▸ hallow, by omega, hfree1,
      hh.mono hp1.ext, hspR.mono hp1.ext, hbvs.mono hp1.ext,
      (fun n' ls' c' hh' => hinv.valsClass f _ 0#u32 n' ls' c' hsv hh'),
      hscF, (by rw [hevOrig1]; exact LocalOrigin.Refines.independent _),
      (fun u hu => by
        obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
        have := hbvs'.functional hbvs; subst this
        rw [hevOrig1, forall₂_valOrigin_eq hp1.ghost hforB u hu]
        exact hbvsUs u hu),
      (by rw [hvals1]; exact .cons hvalR .nil),
      (fun u hu => by rw [hvals1] at hu; simp at hu; subst hu; rw [hevOrig1]; exact huVal.trans hrefI2),
      (fun v hv => by simp at hv; subst hv; exact hscVal),
      hnaVal⟩
  obtain ⟨G2, hp2, hres2⟩ := evalAppNeutralPost_step (preVals := []) hrep hallow hi1Val hgetArg
    (hfreeArgs i2 hi2Mem) hp1 hevVal (hrun hpre1)
  refine ⟨G2, hp2, ?_⟩
  cases r1 with
  | Err _ => trivial
  | Ok outV =>
    obtain ⟨remVals, hread, hsc, hu, hforRem, hspEv⟩ := hres2
    simp only [List.nil_append] at hread hsc hspEv
    exact ⟨remVals, _, hread, hsc, hu, hforRem, hspEv⟩

private theorem eval_app_loop_succ_some_finish {W G G1 Δ} {en self1 self2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32} {i i1 : Usize} {i2 : U32}
    {n : U32} (us : List Lvl) {σ : CEnv} {val f1 : nbe.V} {aVal : CVal}
    {v2 : nbe.View} {num bu n1 : num_bigint.biguint.BigUint}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hns : W.known.nat_succ = some n)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal)
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (hv2 : nbe.Engine.view self1 = ok v2) (hopt : nbe.View.nat_value v2 val = ok (some num))
    (hbu : num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one = ok bu)
    (hn1 : Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add num bu = ok n1)
    (hnat : nbe.Engine.nat self1 n1 = ok (f1, self2))
    (hrun : ∀ {G2}, Inv W G2 Δ self2 → EnvRep (EngineRd self2) env1 σ → σ.Below self2.d.val →
      (G2.handles.env env1).Allows Δ → i1.val ≤ args.val.length →
      ReadsVal (EngineRd self2) f1 (.nat (num.val + 1)) →
      ScopedBy σ.Below (.nat (num.val + 1)) →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val f1) →
      (∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e) →
      EvalAppOutOk W G2 Δ self2 env1 e args i1 σ (.nat (num.val + 1)) out) :
    EvalAppOutOk W G Δ en env1 e args i σ (.neutral (.const n us .Constructor) []) out := by
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at hevVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have haEq : aVal = .nat num.val := view_nat_value_spec hv2 hvalR hopt
  have hbuEq : bu = ⟨1⟩ := by
    rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu
    exact (Result.ok_injective hbu).symm
  subst hbuEq
  have hn1Eq : n1 = ⟨num.val + 1⟩ := by
    rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
    exact (Result.ok_injective hn1).symm
  subst hn1Eq
  obtain ⟨G2, hp2, hf1R, hGf1⟩ := Inv.of_nat hp1.inv hnat
  have hp12 := hp1.trans hp2
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig2
  have hfree2 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hrec := hrun hp2.inv (hrep.mono hp12.ext) (hp12.sameD.symm ▸ hbel) (henv1Orig2.symm ▸ hallow)
    (by omega) hf1R (fun _ _ => .nat)
    (by rw [hGf1]; exact LocalOrigin.Refines.independent _) hfree2
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have hcombine : ∀ r' en', (∃ G3, EvalAppResOk W G2 G3 Δ self2 en' env1 e args i1 σ (.nat (num.val + 1)) r') →
      ∃ G3, EvalAppResOk W G G3 Δ en en' env1 e args i σ (.neutral (.const n us .Constructor) []) r' := by
    intro r' en' ⟨G3, hp3, hres3⟩
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r' with
    | Err _ => trivial
    | Ok outV =>
      obtain ⟨remVals, vr, hvr, hscR, huR, hforRem, hspRem⟩ := hres3
      rw [hevOrig2] at huR hforRem hspRem
      refine ⟨aVal :: remVals, vr, hvr, hscR, huR, ?_, ?_⟩
      · rw [← hi1Val, take_succ_reverse hgetArg]
        refine .cons ?_ hforRem
        have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
        exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
      · intro Δ' hcur hΔ'
        rw [haEq]
        exact .applySpineCons (.succLit hns) (hspRem Δ' hcur hΔ')
  cases out with
  | inl p => exact hcombine p.1 p.2 hrec
  | inr p => exact hcombine (.Ok p.1) p.2 hrec

private theorem eval_app_loop_lam_err1 {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G G1 Δ} {en self1 self2 self3 : nbe.Engine}
    {env1 lenv lenv1 : nbe.EnvId} {e d body : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 : Usize} {i2 : U32} {σ σL : CEnv} {aVal : CVal}
    {eErr : nbe.Failure}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Lam d lenv body))
    (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hext : nbe.Engine.extend self1 lenv val = ok (lenv1, self2))
    (hlamA : Proof.Core.eval_lam_args fs self2 env1 args i1 lenv1 body = ok (.Err eErr, self3)) :
    ∃ G', EvalAppResOk W G G' Δ en self3 env1 e args i σ (.lam d σL body) (.Err eErr) := by
  obtain ⟨hlamUs, _, _⟩ := hinv.closureOrigin.1 f d lenv body (.inl hsv)
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  let o := evalOrigin W Δ G.handles env1 e
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines o :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValO : UsableBy o (G1.handles.val val) := huVal.trans hrefI2
  have hlenvOrig1 : G1.handles.env lenv = G.handles.env lenv := hp1.ghost.envOrigin hσL
  have huLenvO : UsableBy o (G1.handles.env lenv) := hlenvOrig1.symm ▸ hlamUs.trans huF
  obtain ⟨G2, hp2, hrepL1, huLenv1⟩ :=
    Inv.of_extend hp1.inv (hσL.mono hp1.ext) hvalR (huLenvO Δ hoAllow) (huValO Δ hoAllow) hext
  have hp12 := hp1.trans hp2
  have huLenv1O : UsableBy o (G2.handles.env lenv1) :=
    huLenv1.trans (origin_join_refines huLenvO huValO)
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have huEnv1O : UsableBy o (G2.handles.env env1) := henv1Orig2.symm ▸ evalOrigin_env_refines hallow
  have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a → o = .dependent Δ.context := by
    intro a ha hfa
    apply evalOrigin_has_free
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hbelL1 : (σL.push aVal).Below self2.d.val :=
    hp12.sameD.symm ▸ CEnv.Below.push (CVal.Below.lam_inv (hscF _ hbel)) (hscVal _ hbel)
  obtain ⟨G3, hp3, _⟩ := hc.eval_lam_args hp2.inv (hrep.mono hp12.ext) hrepL1
    (hp12.sameD.symm ▸ hbel) hbelL1
    (by omega) hoAllow huEnv1O huLenv1O hfreeArgs1 hlamA
  exact ⟨G3, hp12.trans hp3, trivial⟩

private theorem eval_app_loop_lam_err2 {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G G1 Δ} {en self1 self2 self3 self4 : nbe.Engine}
    {env1 lenv lenv1 lenv2 : nbe.EnvId} {e d body body1 : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 next : Usize} {i2 : U32} {σ σL : CEnv} {aVal : CVal}
    {eErr : nbe.Failure}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Lam d lenv body))
    (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hext : nbe.Engine.extend self1 lenv val = ok (lenv1, self2))
    (hlamA : Proof.Core.eval_lam_args fs self2 env1 args i1 lenv1 body = ok (.Ok (lenv2, body1, next), self3))
    (hevB : Proof.Core.eval fs self3 lenv2 body1 = ok (.Err eErr, self4)) :
    ∃ G', EvalAppResOk W G G' Δ en self4 env1 e args i σ (.lam d σL body) (.Err eErr) := by
  obtain ⟨hlamUs, _, _⟩ := hinv.closureOrigin.1 f d lenv body (.inl hsv)
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  let o := evalOrigin W Δ G.handles env1 e
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines o :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValO : UsableBy o (G1.handles.val val) := huVal.trans hrefI2
  have hlenvOrig1 : G1.handles.env lenv = G.handles.env lenv := hp1.ghost.envOrigin hσL
  have huLenvO : UsableBy o (G1.handles.env lenv) := hlenvOrig1.symm ▸ hlamUs.trans huF
  obtain ⟨G2, hp2, hrepL1, huLenv1⟩ :=
    Inv.of_extend hp1.inv (hσL.mono hp1.ext) hvalR (huLenvO Δ hoAllow) (huValO Δ hoAllow) hext
  have hp12 := hp1.trans hp2
  have huLenv1O : UsableBy o (G2.handles.env lenv1) :=
    huLenv1.trans (origin_join_refines huLenvO huValO)
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have huEnv1O : UsableBy o (G2.handles.env env1) := henv1Orig2.symm ▸ evalOrigin_env_refines hallow
  have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a → o = .dependent Δ.context := by
    intro a ha hfa
    apply evalOrigin_has_free
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hbelL1 : (σL.push aVal).Below self2.d.val :=
    hp12.sameD.symm ▸ CEnv.Below.push (CVal.Below.lam_inv (hscF _ hbel)) (hscVal _ hbel)
  obtain ⟨G3, hp3, hlamOut⟩ := hc.eval_lam_args hp2.inv (hrep.mono hp12.ext) hrepL1
    (hp12.sameD.symm ▸ hbel) hbelL1
    (by omega) hoAllow huEnv1O huLenv1O hfreeArgs1 hlamA
  obtain ⟨_, _, _, hrep2, hu2, hbel2, _, _, _, _⟩ := hlamOut
  have hbelL2 : _ := hp3.sameD.symm ▸ hbel2 _ hbelL1 (hp12.sameD.symm ▸ hbel)
  obtain ⟨G4, hp4, _⟩ := hc.eval hp3.inv hrep2 hbelL2 (hu2 Δ hoAllow) hevB
  exact ⟨G4, (hp12.trans hp3).trans hp4, trivial⟩

private theorem eval_app_loop_lam_ok {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G G1 Δ} {en self1 self2 self3 self4 : nbe.Engine}
    {env1 lenv lenv1 lenv2 : nbe.EnvId} {e d body body1 : U32} {args : Slice U32}
    {f val val2 : nbe.V} {i i1 next : Usize} {i2 : U32} {σ σL : CEnv} {aVal : CVal}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hsv : (EngineRd en).slotVal f = some (.Lam d lenv body))
    (hσL : EnvRep (EngineRd en) lenv σL)
    (hscF : ScopedBy σ.Below (.lam d σL body))
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (hext : nbe.Engine.extend self1 lenv val = ok (lenv1, self2))
    (hlamA : Proof.Core.eval_lam_args fs self2 env1 args i1 lenv1 body = ok (.Ok (lenv2, body1, next), self3))
    (hevB : Proof.Core.eval fs self3 lenv2 body1 = ok (.Ok val2, self4))
    (hrun : ∀ {G4 vVal2}, Inv W G4 Δ self4 → EnvRep (EngineRd self4) env1 σ → σ.Below self4.d.val →
      (G4.handles.env env1).Allows Δ → next.val ≤ args.val.length →
      ReadsVal (EngineRd self4) val2 vVal2 → ScopedBy σ.Below vVal2 →
      UsableBy (evalOrigin W Δ G4.handles env1 e) (G4.handles.val val2) →
      (∀ a ∈ args.val.take next.val, HasFree W a → HasFree W e) →
      EvalAppOutOk W G4 Δ self4 env1 e args next σ vVal2 out) :
    EvalAppOutOk W G Δ en env1 e args i σ (.lam d σL body) out := by
  obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d lenv body (.inl hsv)
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  let o := evalOrigin W Δ G.handles env1 e
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines o :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValO : UsableBy o (G1.handles.val val) := huVal.trans hrefI2
  have hlenvOrig1 : G1.handles.env lenv = G.handles.env lenv := hp1.ghost.envOrigin hσL
  have huLenvO : UsableBy o (G1.handles.env lenv) := hlenvOrig1.symm ▸ hlamUs.trans huF
  obtain ⟨G2, hp2, hrepL1, huLenv1⟩ :=
    Inv.of_extend hp1.inv (hσL.mono hp1.ext) hvalR (huLenvO Δ hoAllow) (huValO Δ hoAllow) hext
  have hp12 := hp1.trans hp2
  have huLenv1O : UsableBy o (G2.handles.env lenv1) :=
    huLenv1.trans (origin_join_refines huLenvO huValO)
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have huEnv1O : UsableBy o (G2.handles.env env1) := henv1Orig2.symm ▸ evalOrigin_env_refines hallow
  have hfreeArgs1 : ∀ a ∈ args.val.take i1.val, HasFree W a → o = .dependent Δ.context := by
    intro a ha hfa
    apply evalOrigin_has_free
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hbelL1 : (σL.push aVal).Below self2.d.val :=
    hp12.sameD.symm ▸ CEnv.Below.push (CVal.Below.lam_inv (hscF _ hbel)) (hscVal _ hbel)
  obtain ⟨G3, hp3, hlamOut⟩ := hc.eval_lam_args hp2.inv (hrep.mono hp12.ext) hrepL1
    (hp12.sameD.symm ▸ hbel) hbelL1
    (by omega) hoAllow huEnv1O huLenv1O hfreeArgs1 hlamA
  have hp13 := hp12.trans hp3
  obtain ⟨hnextLe, σ_lam', restVals, hrep2, hu2, hbel2, _, hfree2, hforRest, hder2⟩ := hlamOut
  have hevRefB : (evalOrigin W Δ G3.handles lenv2 body1).Refines o := by
    unfold evalOrigin
    by_cases hfb : HasFree W body1
    · simp only [hfb, ↓reduceIte]
      obtain ⟨c0, hfc0⟩ := hlamFree (hfree2 hfb)
      intro Δ' hΔ'
      have hF' : (G.handles.val f).Allows Δ' := huF Δ' hΔ'
      have hcΔ : Δ.context = c0 := by have h1 := huF Δ hoAllow; rw [hfc0] at h1; exact h1
      have hcΔ' : Δ'.context = c0 := by rw [hfc0] at hF'; exact hF'
      change Δ'.context = Δ.context; omega
    · simp only [hfb, ↓reduceIte]; exact hu2
  have hbelL2 : σ_lam'.Below self3.d.val :=
    hp3.sameD.symm ▸ hbel2 _ hbelL1 (hp12.sameD.symm ▸ hbel)
  obtain ⟨G4, hp4, hevBOut⟩ := hc.eval hp3.inv hrep2 hbelL2 (hu2 Δ hoAllow) hevB
  have hp14 := hp13.trans hp4
  obtain ⟨vVal2, hval2R, hsc2, huVal2, hevBVal⟩ := hevBOut
  rw [evalOrigin_eq_of_envOrigin (hp4.ghost.envOrigin hrep2)] at huVal2 hevBVal
  have henv1Orig4 : G4.handles.env env1 = G.handles.env env1 := hp14.ghost.envOrigin hrep
  have hevOrig4 : evalOrigin W Δ G4.handles env1 e = o := by
    unfold o evalOrigin; rw [henv1Orig4]
  have hfreeNext : ∀ a ∈ args.val.take next.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, take_reverse_split args.val next.val i.val (by omega)]
    exact List.mem_append_right _ (List.mem_reverse.mpr ha)
  have hscVal2 : ScopedBy σ.Below vVal2 := by
    intro k hσB
    cases hscF k hσB with
    | lam hσLB => exact hsc2 k (hbel2 k (CEnv.Below.push hσLB (hscVal k hσB)) hσB)
  have hrec := hrun hp4.inv (hrep.mono hp14.ext) (hp14.sameD.symm ▸ hbel) (henv1Orig4.symm ▸ hallow)
    (by omega) hval2R hscVal2 (hevOrig4.symm ▸ huVal2.trans hevRefB) hfreeNext
  have hcombine : ∀ r' en', (∃ G5, EvalAppResOk W G4 G5 Δ self4 en' env1 e args next σ vVal2 r') →
      ∃ G5, EvalAppResOk W G G5 Δ en en' env1 e args i σ (.lam d σL body) r' := by
    intro r' en' ⟨G5, hp5, hres5⟩
    refine ⟨G5, hp14.trans hp5, ?_⟩
    cases r' with
    | Err _ => trivial
    | Ok outV =>
      obtain ⟨tailVals, vr, hvr, hscR, huR, hforTail, hspTail⟩ := hres5
      rw [hevOrig4] at huR hforTail hspTail
      refine ⟨(aVal :: restVals) ++ tailVals, vr, hvr, hscR, huR, ?_, ?_⟩
      · rw [take_reverse_split args.val next.val i.val (by omega),
          ← hi1Val, take_drop_succ_reverse hnextLe hgetArg]
        refine forall₂_append (.cons ?_ ?_) hforTail
        · have hevVal5 := Evidence.mono_locals ((hp2.trans hp3).trans (hp4.trans hp5)).ghost.locals hevVal
          exact fun Δ' hcur hΔ' => hevVal5 Δ' hcur (hrefI2 Δ' hΔ')
        · exact List.Forall₂.imp (fun _ _ hev => Evidence.mono_locals (hp4.trans hp5).ghost.locals hev) hforRest
      · intro Δ' hcur hΔ'
        have hevB5 := Evidence.mono_locals hp5.ghost.locals hevBVal
        obtain ⟨v0, hev0', hsp0'⟩ := hder2 Δ' vVal2 (hevB5 Δ' hcur (hevRefB Δ' hΔ'))
        exact Derives.applySpine_append (.applySpineCons (.beta hev0') hsp0')
          (hspTail Δ' hcur hΔ')
  cases out with
  | inl p => exact hcombine p.1 p.2 hrec
  | inr p => exact hcombine (.Ok p.1) p.2 hrec

private theorem eval_app_loop_other_err {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G G1 Δ} {en self1 self2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32}
    {f val : nbe.V} {i i1 : Usize} {i2 : U32} {σ : CEnv} {vf aVal : CVal}
    {eErr : nbe.Failure}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (hreadF : ReadsVal (EngineRd en) f vf) (hscF : ScopedBy σ.Below vf)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (happ : Proof.Core.apply fs self1 f val = ok (.Err eErr, self2)) :
    ∃ G', EvalAppResOk W G G' Δ en self2 env1 e args i σ vf (.Err eErr) := by
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValE : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) := huVal.trans hrefI2
  have hfOrig1 : G1.handles.val f = G.handles.val f := hp1.ghost.valOrigin hreadF
  obtain ⟨G2, hp2, _⟩ := hc.apply hp1.inv (hreadF.mono hp1.ext) hvalR
    (hp1.sameD.symm ▸ hscF _ hbel) (hp1.sameD.symm ▸ hscVal _ hbel)
    (hfOrig1.symm ▸ huF Δ hoAllow) (huValE Δ hoAllow) happ
  exact ⟨G2, hp1.trans hp2, trivial⟩

private theorem eval_app_loop_other_ok {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G G1 Δ} {en self1 self2 : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {args : Slice U32}
    {f val val1 : nbe.V} {i i1 : Usize} {i2 : U32} {σ : CEnv} {vf aVal : CVal}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine)}
    (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ) (hi : i.val ≤ args.val.length)
    (hreadF : ReadsVal (EngineRd en) f vf) (hscF : ScopedBy σ.Below vf)
    (huF : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f))
    (hfreeArgs : ∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e)
    (hi1Val : i1.val + 1 = i.val) (hgetArg : args.val[i1.val]? = some i2)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hvalR : ReadsVal (EngineRd self1) val aVal) (hscVal : ScopedBy σ.Below aVal)
    (huVal : UsableBy (evalOrigin W Δ G1.handles env1 i2) (G1.handles.val val))
    (hevVal : Evidence W G1.locals (evalOrigin W Δ G1.handles env1 i2) (.eval σ i2 aVal))
    (happ : Proof.Core.apply fs self1 f val = ok (.Ok val1, self2))
    (hrun : ∀ {G2 vf1}, Inv W G2 Δ self2 → EnvRep (EngineRd self2) env1 σ → σ.Below self2.d.val →
      (G2.handles.env env1).Allows Δ → i1.val ≤ args.val.length →
      ReadsVal (EngineRd self2) val1 vf1 → ScopedBy σ.Below vf1 →
      UsableBy (evalOrigin W Δ G2.handles env1 e) (G2.handles.val val1) →
      (∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e) →
      EvalAppOutOk W G2 Δ self2 env1 e args i1 σ vf1 out) :
    EvalAppOutOk W G Δ en env1 e args i σ vf out := by
  have hoAllow : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hallow
  have henv1Orig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
  rw [evalOrigin_eq_of_envOrigin henv1Orig1] at huVal hevVal
  have hi2Mem : i2 ∈ args.val.take i.val := by
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]; exact List.mem_cons_self ..
  have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
    evalOrigin_refines_of_hasFree hallow (hfreeArgs i2 hi2Mem)
  have huValE : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) := huVal.trans hrefI2
  have hfOrig1 : G1.handles.val f = G.handles.val f := hp1.ghost.valOrigin hreadF
  obtain ⟨G2, hp2, happOut⟩ := hc.apply hp1.inv (hreadF.mono hp1.ext) hvalR
    (hp1.sameD.symm ▸ hscF _ hbel) (hp1.sameD.symm ▸ hscVal _ hbel)
    (hfOrig1.symm ▸ huF Δ hoAllow) (huValE Δ hoAllow) happ
  have hp12 := hp1.trans hp2
  obtain ⟨vf1, hval1R, hsc1, hu1, happEv⟩ := happOut
  have hjoinRef : ((G1.handles.val f).join (G1.handles.val val)).Refines
      (evalOrigin W Δ G.handles env1 e) :=
    origin_join_refines (hfOrig1.symm ▸ huF) huValE
  have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
  have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
    evalOrigin_eq_of_envOrigin henv1Orig2
  have hfree2 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
    intro a ha hfa
    apply hfreeArgs a _ hfa
    rw [← List.mem_reverse, ← hi1Val, take_succ_reverse hgetArg]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ha)
  have hrec := hrun hp2.inv (hrep.mono hp12.ext) (hp12.sameD.symm ▸ hbel) (henv1Orig2.symm ▸ hallow)
    (by omega) hval1R (fun k hσB => hsc1 k ⟨hscF k hσB, hscVal k hσB⟩)
    (hevOrig2.symm ▸ hu1.trans hjoinRef) hfree2
  have hcombine : ∀ r' en', (∃ G3, EvalAppResOk W G2 G3 Δ self2 en' env1 e args i1 σ vf1 r') →
      ∃ G3, EvalAppResOk W G G3 Δ en en' env1 e args i σ vf r' := by
    intro r' en' ⟨G3, hp3, hres3⟩
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r' with
    | Err _ => trivial
    | Ok outV =>
      obtain ⟨remVals, vr, hvr, hscR, huR, hforRem, hspRem⟩ := hres3
      rw [hevOrig2] at huR hforRem hspRem
      refine ⟨aVal :: remVals, vr, hvr, hscR, huR, ?_, ?_⟩
      · rw [← hi1Val, take_succ_reverse hgetArg]
        refine .cons ?_ hforRem
        have hevVal3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevVal
        exact fun Δ' hcur hΔ' => hevVal3 Δ' hcur (hrefI2 Δ' hΔ')
      · intro Δ' hcur hΔ'
        have happ3 := Evidence.mono_locals hp3.ghost.locals happEv
        exact .applySpineCons (happ3 Δ' hcur (hjoinRef Δ' hΔ')) (hspRem Δ' hcur hΔ')
  cases out with
  | inl p => exact hcombine p.1 p.2 hrec
  | inr p => exact hcombine (.Ok p.1) p.2 hrec

local macro "prove_eval_app_loop" wId:ident bodyDef:ident hcTerm:ident hself:term:max h0:term:max h1:term:max h2:term:max : tactic => `(tactic| (
  intro G Δ en env1 e head args f i e1 c σ vf out hinv hrep hbel hallow hi hreadF hscF huF hfreeArgs h
  change EvalAppOutOk $wId G Δ en env1 e args i σ vf out
  core_opaque dsimp only [$bodyDef:ident] at h
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨s1', hs1', h⟩ := bind_eq_ok h
    cases v1 with
    | Neutral hd sp =>
      cases hreadF with
      | @neutral _ _ _ ch base hv hh hspR =>
        rw [hsv] at hv; cases hv
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        have hneutDispatch : ∀ (k : nbe.Known) (h1 : nbe.Head),
            s1 = .inl (k, h1) → k = en.known → hd = h1 →
            (∀ x, NeutralApplication $wId ch base x) →
            ∃ r0 e2, out = .inl (r0, e2) ∧
              ∃ G', EvalAppResOk $wId G G' Δ en e2 env1 e args i σ (.neutral ch base) r0 := by
          intro k h1 hs1Eq hkEq hhdEq hnaAll
          rw [hs1Eq, hkEq, ← hhdEq] at hs2
          have henEq : ({ en with known := en.known } : nbe.Engine) = en := by cases en; rfl
          by_cases hleSp : i <= nbe.SPINE
          · simp only [hleSp, ↓reduceIte] at hs2
            obtain ⟨⟨r0, e2⟩, hcall, hs2⟩ := bind_eq_ok hs2
            rw [henEq] at hcall
            cases Result.ok_injective hs2; cases Result.ok_injective hs
            cases Result.ok_injective hs1'; cases Result.ok_injective h
            exact ⟨r0, e2, rfl, eval_app_loop_inner1_finish hinv hrep hbel hallow hi hsv hh hspR hscF huF hfreeArgs hleSp hnaAll
              (fun hki hpre => ($h1) hki hpre hcall)⟩
          · simp only [hleSp, ↓reduceIte] at hs2
            obtain ⟨⟨r0, e2⟩, hcall, hs2⟩ := bind_eq_ok hs2
            rw [henEq] at hcall
            cases Result.ok_injective hs2; cases Result.ok_injective hs
            cases Result.ok_injective hs1'; cases Result.ok_injective h
            exact ⟨r0, e2, rfl, eval_app_loop_inner2_finish hinv hrep hbel hallow hi hsv hh hspR hscF huF hfreeArgs hnaAll
              (fun hpre => ($h2) hpre hcall)⟩
        by_cases hsp0 : sp = 0#u32
        · subst hsp0
          simp only [↓reduceIte] at hs1
          have hbaseNil : base = [] := by
            have h0z := Reads.spine_zero hinv.cache.spines0
            exact Reads.functional hspR h0z
          subst hbaseNil
          obtain ⟨s2a, hs2a, hs1⟩ := bind_eq_ok hs1
          have hs1Eq : s1 = s2a := by cases s2a <;> exact (Result.ok_injective hs1).symm
          subst hs1Eq
          cases hd with
          | Const n lvls c1 =>
            cases hh with
            | @const _ _ _ us hlvlsR =>
              obtain ⟨s3, hs3, hs2a⟩ := bind_eq_ok hs2a
              cases c1 with
              | Constructor =>
                obtain ⟨b, hb, hs3⟩ := bind_eq_ok hs3
                have hbIff := option_u32_eq_iff_a hb
                cases b with
                | true =>
                  simp only [↓reduceIte] at hs3
                  have hns : ($wId).known.nat_succ = some n := by
                    rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
                  obtain ⟨i1, hi1, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨i2, hi2, hs3⟩ := bind_eq_ok hs3
                  have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1
                  have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq_a hi2
                  obtain ⟨⟨r0, self1⟩, hev, hs3⟩ := bind_eq_ok hs3
                  obtain ⟨G1, hp1, hevOut⟩ := ($hcTerm).eval hinv hrep hbel hallow hev
                  obtain ⟨s4, hs4, hs3Match⟩ := bind_eq_ok hs3
                  cases r0 with
                  | Err e0 =>
                    cases Result.ok_injective hs4; cases Result.ok_injective hs3Match
                    cases Result.ok_injective hs2a; cases Result.ok_injective hs2
                    cases Result.ok_injective hs; cases Result.ok_injective hs1'
                    cases Result.ok_injective h
                    exact ⟨G1, hp1, trivial⟩
                  | Ok val =>
                    obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hevOut
                    obtain ⟨v2, hv2, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨opt, hopt, hs4⟩ := bind_eq_ok hs4
                    cases opt with
                    | none =>
                      obtain ⟨i3, _, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨vals0, hwc, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨vals1, hpush, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨⟨r1, e2⟩, hcall, hs4⟩ := bind_eq_ok hs4
                      cases Result.ok_injective hs4; cases Result.ok_injective hs3Match
                      cases Result.ok_injective hs2a; cases Result.ok_injective hs2
                      cases Result.ok_injective hs; cases Result.ok_injective hs1'
                      cases Result.ok_injective h
                      exact eval_app_loop_succ_none_finish hinv hrep hbel hallow hi hsv (.const hlvlsR) hspR
                        hscF huF hfreeArgs hi1Val hgetArg hp1 hvalR hscVal huVal hevVal hv2 hopt hwc hpush
                        (fun hpre => ($h0) hpre hcall)
                    | some num =>
                      obtain ⟨bu, hbu, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨n1, hn1, hs4⟩ := bind_eq_ok hs4
                      obtain ⟨⟨f1, self2⟩, hnat, hs4⟩ := bind_eq_ok hs4
                      cases Result.ok_injective hs4; cases Result.ok_injective hs3Match
                      cases Result.ok_injective hs2a; cases Result.ok_injective hs2
                      cases Result.ok_injective hs; cases Result.ok_injective hs1'
                      exact eval_app_loop_succ_some_finish us hrep hbel hallow hi hfreeArgs hns hi1Val hgetArg
                        hp1 hvalR hevVal hv2 hopt hbu hn1 hnat
                        (fun h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
                          have hr := ($hself) h1' h2' h3' h4' h5' h6' h7' h8' h9' h
                          cases out <;> exact hr)
                | false =>
                  cases Result.ok_injective hs3; cases Result.ok_injective hs2a
                  have hnsNe : ($wId).known.nat_succ ≠ some n := by
                    intro heq; exact Bool.false_ne_true (hbIff.mpr (by rw [hinv.world.known]; exact heq.symm))
                  have hcis : ($wId).ClassIs n .Constructor := by
                    rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                      heq | hne
                    · exact ⟨heq.symm, fun h' => by cases h'⟩
                    · cases hne
                  obtain ⟨r0, e2, houtEq, hres⟩ := hneutDispatch en.known (.Const n lvls .Constructor) rfl rfl rfl (fun _ =>
                    ⟨(fun ⟨_, _, _, hns', hhd, _, _⟩ => by cases hhd; exact hnsNe hns'),
                     (fun _ _ _ hhd _ _ => by cases hhd; exact hcis)⟩)
                  rw [houtEq]; exact hres
              | Definition | Recursor | QuotLift | QuotInd | QuotMk | Inductive | Opaque =>
                cases Result.ok_injective hs3; cases Result.ok_injective hs2a
                obtain ⟨r0, e2, houtEq, hres⟩ := hneutDispatch en.known _ rfl rfl rfl (fun _ =>
                  ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hhd),
                   (fun _ _ _ hhd _ _ => by cases hhd)⟩)
                rw [houtEq]; exact hres
          | Var _ _ | Local _ | Proj _ _ _ =>
            cases Result.ok_injective hs2a
            obtain ⟨r0, e2, houtEq, hres⟩ := hneutDispatch en.known _ rfl rfl rfl (fun _ =>
              ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hh; cases hhd),
               (fun _ _ _ hhd _ _ => by cases hh; cases hhd)⟩)
            rw [houtEq]; exact hres
        · simp only [hsp0, ↓reduceIte] at hs1
          cases Result.ok_injective hs1
          have hbaseNe : base ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hsp0
          obtain ⟨r0, e2, houtEq, hres⟩ := hneutDispatch en.known hd rfl rfl rfl (fun _ => NeutralApplication.of_nonempty hbaseNe)
          rw [houtEq]; exact hres
      | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | Lam d lenv body =>
      cases hreadF with
      | @lam _ _ _ _ σL hv hσL =>
        rw [hsv] at hv; cases hv
        obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
        obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
        have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1
        have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq_a hi2
        obtain ⟨⟨r0, self1⟩, hev0, hs⟩ := bind_eq_ok hs
        obtain ⟨G1, hp1, hev0Out⟩ := ($hcTerm).eval hinv hrep hbel hallow hev0
        obtain ⟨s1, hs1, hsMatch⟩ := bind_eq_ok hs
        cases r0 with
        | Err e0 =>
          cases Result.ok_injective hs1; cases Result.ok_injective hsMatch
          cases Result.ok_injective hs1'; cases Result.ok_injective h
          exact ⟨G1, hp1, trivial⟩
        | Ok val =>
          obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
          obtain ⟨⟨lenv1, self2⟩, hext, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨r1, self3⟩, hlamA, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          have hs1Eq2 : s1 = s2 := by cases s2 <;> exact (Result.ok_injective hs1).symm
          rw [hs1Eq2] at hsMatch
          cases r1 with
          | Err eErr =>
            cases Result.ok_injective hs2; cases Result.ok_injective hsMatch
            cases Result.ok_injective hs1'; cases Result.ok_injective h
            exact eval_app_loop_lam_err1 $hcTerm hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs
              hi1Val hgetArg hp1 hvalR hscVal huVal hext hlamA
          | Ok val1 =>
            obtain ⟨lenv2, body1, next⟩ := val1
            obtain ⟨⟨r2, self4⟩, hevB, hs2⟩ := bind_eq_ok hs2
            cases r2 with
            | Err eErr =>
              cases Result.ok_injective hs2; cases Result.ok_injective hsMatch
              cases Result.ok_injective hs1'; cases Result.ok_injective h
              exact eval_app_loop_lam_err2 $hcTerm hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs
                hi1Val hgetArg hp1 hvalR hscVal huVal hext hlamA hevB
            | Ok val2 =>
              cases Result.ok_injective hs2; cases Result.ok_injective hsMatch
              cases Result.ok_injective hs1'
              exact eval_app_loop_lam_ok $hcTerm hinv hrep hbel hallow hi hsv hσL hscF huF hfreeArgs
                hi1Val hgetArg hp1 hvalR hscVal huVal hevVal hext hlamA hevB
                (fun h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
                  have hr := ($hself) h1' h2' h3' h4' h5' h6' h7' h8' h9' h
                  cases out <;> exact hr)
      | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
      have hi1Val : i1.val + 1 = i.val := usize_sub_one_val hi1
      have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq_a hi2
      obtain ⟨⟨r0, self1⟩, hev0, hs⟩ := bind_eq_ok hs
      obtain ⟨G1, hp1, hev0Out⟩ := ($hcTerm).eval hinv hrep hbel hallow hev0
      obtain ⟨s1, hs1, hsMatch⟩ := bind_eq_ok hs
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs1; cases Result.ok_injective hsMatch
        cases Result.ok_injective hs1'; cases Result.ok_injective h
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
        obtain ⟨⟨r1, self2⟩, happ, hs1⟩ := bind_eq_ok hs1
        cases r1 with
        | Err eErr =>
          cases Result.ok_injective hs1; cases Result.ok_injective hsMatch
          cases Result.ok_injective hs1'; cases Result.ok_injective h
          exact eval_app_loop_other_err $hcTerm hrep hbel hallow hreadF hscF huF hfreeArgs
            hi1Val hgetArg hp1 hvalR hscVal huVal happ
        | Ok val1 =>
          cases Result.ok_injective hs1; cases Result.ok_injective hsMatch
          cases Result.ok_injective hs1'
          exact eval_app_loop_other_ok $hcTerm hrep hbel hallow hi hreadF hscF huF hfreeArgs
            hi1Val hgetArg hp1 hvalR hscVal huVal hevVal happ
            (fun h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
              have hr := ($hself) h1' h2' h3' h4' h5' h6' h7' h8' h9' h
              cases out <;> exact hr)
  · simp only [hgt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hi0 : i.val = 0 := by have : ¬ (0 < i.val) := hgt; omega
    exact ⟨G, EnginePost.refl hinv, [], vf, hreadF, hscF, huF, by rw [hi0]; exact .nil,
      fun _ _ _ => .applySpineNil⟩))

/-! #### Instantiations for all 10 identical copies `loop{0,1,2,7,8,9,10,11,12,13}` + 30 inner loops -/

private theorem inner0_adapter {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {selfFn} (hself : EvalAppInner0Spec W selfFn) :
    EvalAppInner0Spec W (fun self env1 e head args f i h sp n l sp1 n1 a vals i1 e1 c s s1 e2 c1 s2 s3 e3 c2 => do
      let s4 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × _) _ ←
        if i > 0#usize
        then
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize args i2
          let (r, self1) ← Proof.Core.eval fs self env1 i3
          match r with
          | core.result.Result.Ok val =>
            let vals1 ← smallvec.SmallVec.push (ArrayT16.Insts.SmallvecArray nbe.V) vals val
            ok (Sum.inr (self1, env1, e, head, args, f, i2, h, sp, n, l, sp1, n1,
              a, vals1, i1, e1, c, s, s1, e2, c1, s2, s3, e3, c2))
          | core.result.Result.Err _ => ok (Sum.inl (r, self1))
        else
          do
          let s5 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
            (ArrayT16.Insts.SmallvecArray nbe.V) vals
          let (v, self1) ← nbe.Engine.neutral_apply_slice self (nbe.Head.Const n l nbe.Class.Constructor) 0#u32 s5
          ok (Sum.inl (core.result.Result.Ok v, self1))
      match s4 with
      | Sum.inl p => ok p
      | Sum.inr t =>
        let (e4, ei, i2, i3, s5, v, i4, h1, i5, i6, l1, i7, i8, v1, sv, i9, e5, c3, s6, s7, e6, c4, s8, s9, e7, c5) := t
        selfFn e4 ei i2 i3 s5 v i4 h1 i5 i6 l1 i7 i8 v1 sv i9 e5 c3 s6 s7 e6 c4 s8 s9 e7 c5) := by
  intro G Δ en en' env1 e head args f i h0 sp0 n l sp1 n1 a0 vals i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3
    σ ch base bvs preVals r hpre h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  refine eval_app_inner0_generic hc
    (rec := fun en1 i1' vals1 => selfFn en1 env1 e head args f i1' h0 sp0 n l sp1 n1 a0 vals1 i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3)
    (fun hpre1 hr => hself hpre1 hr) hpre ?_
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs4 ⊢
    obtain ⟨i2, hi2, hs4⟩ := bind_eq_ok hs4
    obtain ⟨i3, hi3, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨r0, self1⟩, hev, hs4⟩ := bind_eq_ok hs4
    rw [do_bind_ok hi2, do_bind_ok hi3, do_bind_pair_ok hev]
    cases r0 with
    | Err e0 => cases Result.ok_injective hs4; rw [bind_ok]; exact h
    | Ok val =>
      obtain ⟨vals1, hpush, hs4⟩ := bind_eq_ok hs4
      cases Result.ok_injective hs4
      rw [bind_eq_of_eq_ok (a := Sum.inr (self1, i2, vals1))
        (do_bind_ok (f := fun vals1 => ok (Sum.inr (self1, i2, vals1))) hpush)]; exact h
  · simp only [hgt, ↓reduceIte] at hs4 ⊢
    obtain ⟨s5, hs5, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨v, self1⟩, hnas, hs4⟩ := bind_eq_ok hs4
    cases Result.ok_injective hs4
    rw [do_bind_ok hs5, do_bind_pair_ok hnas, bind_ok]; exact h

private theorem inner1_adapter {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {selfFn} (hself : EvalAppInner1Spec W selfFn) :
    EvalAppInner1Spec W (fun self env1 e head args f i h sp h1 sp1 vals k i1 v e1 c s s1 e2 c1 => do
      let s2 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × _) _ ←
        if i > 0#usize
        then
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize args i2
          let (r, self1) ← Proof.Core.eval fs self env1 i3
          match r with
          | core.result.Result.Ok val =>
            let a ← Array.update vals k val
            let k1 ← k + 1#usize
            ok (Sum.inr (self1, env1, e, head, args, f, i2, h, sp, h1, sp1, a, k1,
              i1, v, e1, c, s, s1, e2, c1))
          | core.result.Result.Err _ => ok (Sum.inl (r, self1))
        else
          do
          let s3 ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)) vals { «end» := k }
          let (v1, self1) ← nbe.Engine.neutral_apply_slice self h1 sp1 s3
          ok (Sum.inl (core.result.Result.Ok v1, self1))
      match s2 with
      | Sum.inl p => ok p
      | Sum.inr t =>
        let (e3, ei, i2, i3, s3, v1, i4, h2, i5, h3, i6, a, i7, i8, v2, e4, c2, s4, s5, e5, c3) := t
        selfFn e3 ei i2 i3 s3 v1 i4 h2 i5 h3 i6 a i7 i8 v2 e4 c2 s4 s5 e5 c3) := by
  intro G Δ en en' env1 e head args f i h0 sp0 h1 sp1 vals k i1 v0 e1 c1 s0 s1 e2 c2
    σ ch base bvs preVals r hki hpre h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  refine eval_app_inner1_generic hc
    (rec := fun en1 i1' vals1 k1 => selfFn en1 env1 e head args f i1' h0 sp0 h1 sp1 vals1 k1 i1 v0 e1 c1 s0 s1 e2 c2)
    (fun hki1 hpre1 hr => hself hki1 hpre1 hr) hki hpre ?_
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, self1⟩, hev, hs2⟩ := bind_eq_ok hs2
    rw [do_bind_ok hi2, do_bind_ok hi3, do_bind_pair_ok hev]
    cases r0 with
    | Err e0 => cases Result.ok_injective hs2; rw [bind_ok]; exact h
    | Ok val =>
      obtain ⟨a, ha, hs2⟩ := bind_eq_ok hs2
      obtain ⟨k1, hk1, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      rw [bind_eq_of_eq_ok (a := Sum.inr (self1, i2, a, k1))
        ((do_bind_ok ha).trans (do_bind_ok hk1))]; exact h
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨v1, self1⟩, hnas, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    rw [do_bind_ok hs3, do_bind_pair_ok hnas, bind_ok]; exact h

private theorem inner2_adapter {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {selfFn} (hself : EvalAppInner2Spec W selfFn) :
    EvalAppInner2Spec W (fun self env1 e head args f i h sp h1 sp1 vals i1 e1 c s s1 e2 c1 => do
      let s2 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × _) _ ←
        if i > 0#usize
        then
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize args i2
          let (r, self1) ← Proof.Core.eval fs self env1 i3
          match r with
          | core.result.Result.Ok val =>
            let vals1 ← alloc.vec.Vec.push vals val
            ok (Sum.inr (self1, env1, e, head, args, f, i2, h, sp, h1, sp1, vals1,
              i1, e1, c, s, s1, e2, c1))
          | core.result.Result.Err _ => ok (Sum.inl (r, self1))
        else
          do
          let s3 := alloc.vec.Vec.deref vals
          let (v, self1) ← nbe.Engine.neutral_apply_slice self h1 sp1 s3
          ok (Sum.inl (core.result.Result.Ok v, self1))
      match s2 with
      | Sum.inl p => ok p
      | Sum.inr t =>
        let (e3, ei, i2, i3, s3, v, i4, h2, i5, h3, i6, v1, i7, e4, c2, s4, s5, e5, c3) := t
        selfFn e3 ei i2 i3 s3 v i4 h2 i5 h3 i6 v1 i7 e4 c2 s4 s5 e5 c3) := by
  intro G Δ en en' env1 e head args f i h0 sp0 h1 sp1 vals i1 e1 c1 s0 s1 e2 c2
    σ ch base bvs preVals r hpre h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  refine eval_app_inner2_generic hc
    (rec := fun en1 i1' vals1 => selfFn en1 env1 e head args f i1' h0 sp0 h1 sp1 vals1 i1 e1 c1 s0 s1 e2 c2)
    (fun hpre1 hr => hself hpre1 hr) hpre ?_
  by_cases hgt : i > 0#usize
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, self1⟩, hev, hs2⟩ := bind_eq_ok hs2
    rw [do_bind_ok hi2, do_bind_ok hi3, do_bind_pair_ok hev]
    cases r0 with
    | Err e0 => cases Result.ok_injective hs2; rw [bind_ok]; exact h
    | Ok val =>
      obtain ⟨vals1, hpush, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      rw [bind_eq_of_eq_ok (a := Sum.inr (self1, i2, vals1))
        (do_bind_ok (f := fun vals1 => ok (Sum.inr (self1, i2, vals1))) hpush)]; exact h
  · simp only [hgt, ↓reduceIte] at hs2 ⊢
    obtain ⟨⟨v, self1⟩, hnas, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2
    rw [do_bind_pair_ok hnas, bind_ok]; exact h

theorem eval_app_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop0.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop0.body hc hc.eval_app_loop0 hc.eval_app_loop0_0 hc.eval_app_loop0_1 hc.eval_app_loop0_2
theorem eval_app_loop0_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop0_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop0_loop0.eq_body]; unfold Proof.Core.eval_app_loop0_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop0_0
theorem eval_app_loop0_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop0_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop0_loop1.eq_body]; unfold Proof.Core.eval_app_loop0_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop0_1
theorem eval_app_loop0_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop0_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop0_loop2.eq_body]; unfold Proof.Core.eval_app_loop0_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop0_2

theorem eval_app_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop1.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop1.body hc hc.eval_app_loop1 hc.eval_app_loop1_0 hc.eval_app_loop1_1 hc.eval_app_loop1_2
theorem eval_app_loop1_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop1_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop1_loop0.eq_body]; unfold Proof.Core.eval_app_loop1_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop1_0
theorem eval_app_loop1_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop1_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop1_loop1.eq_body]; unfold Proof.Core.eval_app_loop1_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop1_1
theorem eval_app_loop1_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop1_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop1_loop2.eq_body]; unfold Proof.Core.eval_app_loop1_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop1_2

theorem eval_app_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop2.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop2.body hc hc.eval_app_loop2 hc.eval_app_loop2_0 hc.eval_app_loop2_1 hc.eval_app_loop2_2
theorem eval_app_loop2_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop2_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop2_loop0.eq_body]; unfold Proof.Core.eval_app_loop2_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop2_0
theorem eval_app_loop2_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop2_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop2_loop1.eq_body]; unfold Proof.Core.eval_app_loop2_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop2_1
theorem eval_app_loop2_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop2_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop2_loop2.eq_body]; unfold Proof.Core.eval_app_loop2_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop2_2

theorem eval_app_loop7_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop7 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop7.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop7.body hc hc.eval_app_loop7 hc.eval_app_loop7_0 hc.eval_app_loop7_1 hc.eval_app_loop7_2
theorem eval_app_loop7_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop7_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop7_loop0.eq_body]; unfold Proof.Core.eval_app_loop7_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop7_0
theorem eval_app_loop7_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop7_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop7_loop1.eq_body]; unfold Proof.Core.eval_app_loop7_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop7_1
theorem eval_app_loop7_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop7_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop7_loop2.eq_body]; unfold Proof.Core.eval_app_loop7_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop7_2

theorem eval_app_loop8_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop8 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop8.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop8.body hc hc.eval_app_loop8 hc.eval_app_loop8_0 hc.eval_app_loop8_1 hc.eval_app_loop8_2
theorem eval_app_loop8_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop8_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop8_loop0.eq_body]; unfold Proof.Core.eval_app_loop8_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop8_0
theorem eval_app_loop8_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop8_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop8_loop1.eq_body]; unfold Proof.Core.eval_app_loop8_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop8_1
theorem eval_app_loop8_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop8_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop8_loop2.eq_body]; unfold Proof.Core.eval_app_loop8_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop8_2

theorem eval_app_loop9_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop9 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop9.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop9.body hc hc.eval_app_loop9 hc.eval_app_loop9_0 hc.eval_app_loop9_1 hc.eval_app_loop9_2
theorem eval_app_loop9_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop9_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop9_loop0.eq_body]; unfold Proof.Core.eval_app_loop9_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop9_0
theorem eval_app_loop9_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop9_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop9_loop1.eq_body]; unfold Proof.Core.eval_app_loop9_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop9_1
theorem eval_app_loop9_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop9_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop9_loop2.eq_body]; unfold Proof.Core.eval_app_loop9_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop9_2

theorem eval_app_loop10_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop10 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop10.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop10.body hc hc.eval_app_loop10 hc.eval_app_loop10_0 hc.eval_app_loop10_1 hc.eval_app_loop10_2
theorem eval_app_loop10_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop10_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop10_loop0.eq_body]; unfold Proof.Core.eval_app_loop10_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop10_0
theorem eval_app_loop10_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop10_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop10_loop1.eq_body]; unfold Proof.Core.eval_app_loop10_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop10_1
theorem eval_app_loop10_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop10_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop10_loop2.eq_body]; unfold Proof.Core.eval_app_loop10_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop10_2

theorem eval_app_loop11_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop11 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop11.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop11.body hc hc.eval_app_loop11 hc.eval_app_loop11_0 hc.eval_app_loop11_1 hc.eval_app_loop11_2
theorem eval_app_loop11_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop11_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop11_loop0.eq_body]; unfold Proof.Core.eval_app_loop11_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop11_0
theorem eval_app_loop11_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop11_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop11_loop1.eq_body]; unfold Proof.Core.eval_app_loop11_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop11_1
theorem eval_app_loop11_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop11_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop11_loop2.eq_body]; unfold Proof.Core.eval_app_loop11_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop11_2

theorem eval_app_loop12_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop12 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop12.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop12.body hc hc.eval_app_loop12 hc.eval_app_loop12_0 hc.eval_app_loop12_1 hc.eval_app_loop12_2
theorem eval_app_loop12_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop12_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop12_loop0.eq_body]; unfold Proof.Core.eval_app_loop12_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop12_0
theorem eval_app_loop12_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop12_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop12_loop1.eq_body]; unfold Proof.Core.eval_app_loop12_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop12_1
theorem eval_app_loop12_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop12_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop12_loop2.eq_body]; unfold Proof.Core.eval_app_loop12_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop12_2

theorem eval_app_loop13_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppLoopSpec W (Proof.Core.eval_app_loop13 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop13.eq_body]
  prove_eval_app_loop W Proof.Core.eval_app_loop13.body hc hc.eval_app_loop13 hc.eval_app_loop13_0 hc.eval_app_loop13_1 hc.eval_app_loop13_2
theorem eval_app_loop13_loop0_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner0Spec W (Proof.Core.eval_app_loop13_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop13_loop0.eq_body]; unfold Proof.Core.eval_app_loop13_loop0.body
  core_opaque exact inner0_adapter hc hc.eval_app_loop13_0
theorem eval_app_loop13_loop1_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner1Spec W (Proof.Core.eval_app_loop13_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop13_loop1.eq_body]; unfold Proof.Core.eval_app_loop13_loop1.body
  core_opaque exact inner1_adapter hc hc.eval_app_loop13_1
theorem eval_app_loop13_loop2_step {W : World} {fs : Proof.Core.Functions} (hc : CoreContract W fs) :
    EvalAppInner2Spec W (Proof.Core.eval_app_loop13_loop2 (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app_loop13_loop2.eq_body]; unfold Proof.Core.eval_app_loop13_loop2.body
  core_opaque exact inner2_adapter hc hc.eval_app_loop13_2

/-! ### 6. `eval_app` and Standalone `eval_term` -/

private theorem eval_app_general_branch {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {loopFn} (hloop : EvalAppLoopSpec W loopFn)
    {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hallow : (G.handles.env env1).Allows Δ)
    (hpeel : PeelApps W e head args.val)
    (h : (do
      let s ← (do
        let (r0, self1) ← Proof.Core.eval fs en env1 head
        match r0 with
        | core.result.Result.Ok val =>
          let i := Slice.len args
          let s1 ← loopFn self1 env1 e head args val i en.env en.context
          match s1 with
          | Sum.inl p => ok (Sum.inr p)
          | Sum.inr p => ok (Sum.inl p)
        | core.result.Result.Err _ => ok (Sum.inr (r0, self1)))
      match s with
      | Sum.inl p => let (v1, e1) := p; ok (core.result.Result.Ok v1, e1)
      | Sum.inr p => ok p) = ok (r, en')) :
    EvalResult W G Δ en en' env1 e σ r := by
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, self1⟩, hevH, hs⟩ := bind_eq_ok hs
  obtain ⟨G1, hp1, hevHOut⟩ := hc.eval hinv hrep hbel hallow hevH
  cases r0 with
  | Err e0 =>
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨vf, hvalR, hscF, huF, hevF⟩ := hevHOut
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hrefHead : (evalOrigin W Δ G.handles env1 head).Refines (evalOrigin W Δ G.handles env1 e) :=
      evalOrigin_refines_of_hasFree hallow (peelApps_hasFree_head hpeel)
    have henv1Orig : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
    rw [evalOrigin_eq_of_envOrigin henv1Orig] at huF hevF
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [henv1Orig]
    have hfreeArgs : ∀ a ∈ args.val.take (Slice.len args).val, HasFree W a → HasFree W e := by
      intro a ha
      exact peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
    have hrec := hloop hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel) (henv1Orig.symm ▸ hallow) (Nat.le_refl _)
      hvalR hscF (hevOrig1.symm ▸ huF.trans hrefHead) hfreeArgs hs1
    have hfinish : ∀ r', (∃ G2, EvalAppResOk W G1 G2 Δ self1 en' env1 e args (Slice.len args) σ vf r') →
        EvalResult W G Δ en en' env1 e σ r' := by
      intro r' ⟨G2, hp2, hres2⟩
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r' with
      | Err _ => trivial
      | Ok outV =>
        obtain ⟨argVals, vr, hvr, hscR, huR, hforArgs, hspEv⟩ := hres2
        have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
          evalOrigin_eq_of_envOrigin ((hp1.trans hp2).ghost.envOrigin hrep)
        rw [hevOrig1] at huR hforArgs hspEv
        have htakeAll : args.val.take (Slice.len args).val = args.val :=
          List.take_of_length_le (Nat.le_refl _)
        rw [htakeAll] at hforArgs
        refine ⟨vr, hvr, hscR, hevOrig2.symm ▸ huR, ?_⟩
        intro Δ' hcur hΔ'
        rw [hevOrig2] at hΔ'
        have hevF2 := Evidence.mono_locals hp2.ghost.locals hevF
        have hderArgs : List.Forall₂ (fun a v => Derives W Δ' (.eval σ a v)) args.val.reverse argVals :=
          List.Forall₂.imp (fun _ _ hev => hev Δ' hcur hΔ') hforArgs
        exact Derives.eval_of_peelApps hpeel (hevF2 Δ' hcur (hrefHead Δ' hΔ'))
          hderArgs (hspEv Δ' hcur hΔ')
    cases s1 with
    | inl p =>
      cases Result.ok_injective hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hfinish p.1 hrec
    | inr p =>
      cases Result.ok_injective hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hfinish (.Ok p.1) hrec

theorem eval_app_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval_app (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_app.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_app.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨head, args⟩, _⟩, hpeelCall, h⟩ := bind_eq_ok h
  obtain ⟨hpeel, _⟩ := view_peel_apps_spec (fun x nd hnd => hinv.world.node vw x nd hvw hnd) rfl hpeelCall
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hndHead : W.node head = some nd := hinv.world.node vw head nd hvw hnd
  cases nd with
  | Bound _ => exact eval_app_general_branch hc hc.eval_app_loop0 hinv hrep hbel hallow hpeel h
  | Free _ => exact eval_app_general_branch hc hc.eval_app_loop1 hinv hrep hbel hallow hpeel h
  | «Sort» _ => exact eval_app_general_branch hc hc.eval_app_loop2 hinv hrep hbel hallow hpeel h
  | App _ _ => exact eval_app_general_branch hc hc.eval_app_loop7 hinv hrep hbel hallow hpeel h
  | Lam _ _ => exact eval_app_general_branch hc hc.eval_app_loop8 hinv hrep hbel hallow hpeel h
  | Pi _ _ => exact eval_app_general_branch hc hc.eval_app_loop9 hinv hrep hbel hallow hpeel h
  | Let _ _ _ => exact eval_app_general_branch hc hc.eval_app_loop10 hinv hrep hbel hallow hpeel h
  | Proj _ _ _ => exact eval_app_general_branch hc hc.eval_app_loop11 hinv hrep hbel hallow hpeel h
  | Nat _ => exact eval_app_general_branch hc hc.eval_app_loop12 hinv hrep hbel hallow hpeel h
  | Str _ => exact eval_app_general_branch hc hc.eval_app_loop13 hinv hrep hbel hallow hpeel h
  | Const n1 us =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨self1, env2, levels⟩, hlvlsStep, hs⟩ := bind_eq_ok hs
    -- Establish `EnginePost W G Δ en self1 G`, `env2 = env1`, `W.args us = some ls`, `LvlsReads levels (ls.map (·.under σ))`.
    have hlvlsOut : env2 = env1 ∧
        ∃ ls, W.args us = some ls ∧
          EnginePost W G Δ en self1 G ∧
          (EngineRd self1).LvlsReads levels (ls.map (·.under σ)) := by
      cases b with
      | true =>
        simp only [↓reduceIte] at hlvlsStep
        cases Result.ok_injective hlvlsStep
        have hargs : W.args us = some [] := world_args_empty hs1 hb
        have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
          ⟨emptyU32Slice, hinv.cache.lists0, by
            have hem : emptyU32Slice.val = [] := by decide
            rw [hem]; exact .nil⟩
        exact ⟨rfl, [], hargs, EnginePost.refl hinv, hl0⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hlvlsStep
        obtain ⟨envNd, henvNd, hlvlsStep⟩ := bind_eq_ok hlvlsStep
        obtain ⟨⟨self2, levels1⟩, hlvlsInner, hlvlsStep⟩ := bind_eq_ok hlvlsStep
        cases Result.ok_injective hlvlsStep
        have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
          have hg := vec_index_usize_eq henvNd
          rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
        obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined head n1 us hndHead)
        refine ⟨rfl, ls, hls, ?_⟩
        by_cases hnone : envNd.subst = nbe.NONE
        · simp only [hnone, ↓reduceIte] at hlvlsInner
          obtain ⟨⟨levels2, self3⟩, hcl, hlvlsInner⟩ := bind_eq_ok hlvlsInner
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsInner)
          obtain ⟨hp1, hl1⟩ := hinv.of_const_levels hndHead hls hcl
          have hsubId : σ.subst = id := by
            rcases envRep_subst_reads hrep hgetE with ⟨_, hf⟩ | ⟨hne, _⟩
            · exact hf
            · exact absurd hnone hne
          have hmapId : ls.map (·.under σ) = ls := by
            conv_rhs => rw [← List.map_id ls]
            exact List.map_congr_left (fun u _ => by unfold Lvl.under; rw [hsubId]; rfl)
          exact ⟨hp1, hmapId.symm ▸ hl1⟩
        · simp only [hnone, ↓reduceIte] at hlvlsInner
          obtain ⟨key, hkey, hlvlsInner⟩ := bind_eq_ok hlvlsInner
          obtain ⟨o, ho, hlvlsInner⟩ := bind_eq_ok hlvlsInner
          cases o with
          | some l =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsInner)
            obtain ⟨s0, e0, n0, f0, tus0, us0, hkEq, hsr0, hnd0, hargs0, hlvls0⟩ :=
              hinv.cache.constSubstLists key l (table_get_has' ho)
            obtain ⟨hsEq, heEq⟩ := pack_inj_u32_a (hkEq.symm.trans (pack_val hkey))
            subst hsEq; subst heEq
            rw [hndHead] at hnd0; cases hnd0
            rw [hls] at hargs0; cases hargs0
            have hfEq : f0 = σ.subst := substReads_functional_a hsr0 (envRep_subst_reads hrep hgetE)
            subst hfEq
            exact ⟨EnginePost.refl hinv, hlvls0⟩
          | none =>
            obtain ⟨⟨baseL, self3⟩, hcl, hlvlsInner⟩ := bind_eq_ok hlvlsInner
            obtain ⟨⟨l, self4⟩, hsubL, hlvlsInner⟩ := bind_eq_ok hlvlsInner
            obtain ⟨_, _, hlvlsInner⟩ := bind_eq_ok hlvlsInner
            obtain ⟨_, _, hlvlsInner⟩ := bind_eq_ok hlvlsInner
            obtain ⟨s3, hs3, hlvlsInner⟩ := bind_eq_ok hlvlsInner
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsInner)
            obtain ⟨hp1, hl1⟩ := hinv.of_const_levels hndHead hls hcl
            obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hl1 hsubL
            have hp12 := hp1.trans hp2
            split at hs3
            · obtain ⟨t', ht', hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3
              have hsr2 : (EngineRd self4).SubstReads envNd.subst σ.subst :=
                hp12.ext.subst (envRep_subst_reads hrep hgetE)
              have hp3 := hp2.inv.setConstSubstLists ht' (pack_val hkey) hsr2 hndHead hls hl2
              exact ⟨hp12.trans hp3, hp3.ext.lvls hl2⟩
            · cases Result.ok_injective hs3
              exact ⟨hp12, hl2⟩
    obtain ⟨henv2Eq, ls, hls, hp1, hlvls1⟩ := hlvlsOut
    subst env2
    obtain ⟨v1, hv1, hs⟩ := bind_eq_ok hs
    obtain ⟨cls, hcls, hs⟩ := bind_eq_ok hs
    have hfit : W.ClassFits n1 cls := Or.inl (hp1.inv.world.cls v1 n1 cls hv1 hcls)
    obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
    obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
    have hlenArgs : (Slice.len args).val = args.val.length := rfl
    have hfreeArgs : ∀ a ∈ args.val.take (Slice.len args).val, HasFree W a → HasFree W e := by
      intro a ha; exact peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
    have hheadEv : ∀ Δ', Derives W Δ' (.eval σ head (.neutral (.const n1 (ls.map (·.under σ)) cls) [])) :=
      fun _ => .const hndHead hls hfit rfl
    have hconstFinish : ∀ {G2} {r' enFinal} (hp2 : EnginePost W G Δ self1 enFinal G2),
        (match r' with
          | .Err _ => True
          | .Ok outV =>
            ∃ remVals,
              ReadsVal (EngineRd enFinal) outV (.neutral (.const n1 (ls.map (·.under σ)) cls) ([] ++ [] ++ remVals)) ∧
              ScopedBy σ.Below (.neutral (.const n1 (ls.map (·.under σ)) cls) ([] ++ [] ++ remVals)) ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val outV) ∧
              List.Forall₂ (fun a v => Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a v))
                (args.val.take (Slice.len args).val).reverse remVals ∧
              Evidence W G2.locals (evalOrigin W Δ G.handles env1 e)
                (.applySpine (.neutral (.const n1 (ls.map (·.under σ)) cls) []) ([] ++ remVals)
                  (.neutral (.const n1 (ls.map (·.under σ)) cls) ([] ++ [] ++ remVals)))) →
        EvalResult W G Δ en enFinal env1 e σ r' := by
      intro G2 r' enFinal hp2 hres
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r' with
      | Err _ => trivial
      | Ok outV =>
        obtain ⟨remVals, hread, hsc, hu, hforRem, hspEv⟩ := hres
        have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
          evalOrigin_eq_of_envOrigin ((hp1.trans hp2).ghost.envOrigin hrep)
        have htakeAll : args.val.take (Slice.len args).val = args.val :=
          List.take_of_length_le (Nat.le_refl _)
        rw [htakeAll] at hforRem
        simp only [List.nil_append] at hread hsc hspEv
        refine ⟨_, hread, hsc, hevOrig2.symm ▸ hu, ?_⟩
        intro Δ' hcur hΔ'
        rw [hevOrig2] at hΔ'
        exact Derives.eval_of_peelApps hpeel (hheadEv Δ')
          (List.Forall₂.imp (fun _ _ hev => hev Δ' hcur hΔ') hforRem) (hspEv Δ' hcur hΔ')
    have hneutTail : ∀ k, s2 = .inl k → k = self1.known →
        (∀ x, (Slice.len args).val > 0 → NeutralApplication W (.const n1 (ls.map (·.under σ)) cls) [] x) →
        EvalResult W G Δ en en' env1 e σ r := by
      intro k hs2Eq hkEq hnaPos
      subst hs2Eq; subst hkEq
      have hspZero : Reads (EngineRd self1) .spine 0#u32 [] := Reads.spine_zero hp1.inv.cache.spines0
      have hbvsZero : SpineHandles (EngineRd self1) 0#u32 [] := SpineHandles.zero hp1.inv.cache.spines0
      have hpre56 : ∀ (vs : List nbe.V), vs = [] →
          EvalAppNeutralPre W G Δ self1 env1 e args (Slice.len args)
            (.Const n1 levels cls) 0#u32 σ (.const n1 (ls.map (·.under σ)) cls) [] [] vs [] := by
        intro vs hvs; subst hvs
        exact ⟨hp1.inv, hrep.mono hp1.ext, hp1.sameD.symm ▸ hbel, hallow, Nat.le_refl _, hfreeArgs,
          .const hlvls1, hspZero, hbvsZero, (fun _ _ _ hh' => by cases hh'; exact hfit),
          (fun _ _ => .neutral .const (fun _ hm => nomatch hm)),
          LocalOrigin.Refines.independent _, (fun _ hm => nomatch hm),
          .nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun hpos x => hnaPos x hpos)⟩
      by_cases hleSp : Slice.len args <= nbe.SPINE
      · simp only [hleSp, ↓reduceIte] at hs
        obtain ⟨⟨r0, e1⟩, hcall, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hle16 : (Slice.len args).val ≤ 16 := by unfold nbe.SPINE at hleSp; exact hleSp
        have hki16 : (0#usize).val + (Slice.len args).val ≤ 16 := by
          change 0 + (Slice.len args).val ≤ 16; omega
        obtain ⟨G2, hp2, hres2⟩ := hc.eval_app_loop5 hki16 (hpre56 _ (by simp)) hcall
        exact hconstFinish hp2 hres2
      · simp only [hleSp, ↓reduceIte] at hs
        obtain ⟨⟨r0, e1⟩, hcall, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G2, hp2, hres2⟩ := hc.eval_app_loop6 (hpre56 _ rfl) hcall
        exact hconstFinish hp2 hres2
    cases cls with
    | Constructor =>
      have hb1T : b1 = true := by
        unfold nbe.Class.Insts.CoreCmpPartialEqClass.eq nbe.Class.read_discriminant at hb1
        cases Result.ok_injective hb1; simp
      subst hb1T
      simp only [↓reduceIte] at hs2
      obtain ⟨b2, hb2, hs2⟩ := bind_eq_ok hs2
      have hb2Iff := option_u32_eq_iff_a hb2
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        have hnsNe : W.known.nat_succ ≠ some n1 := by
          intro heq
          exact Bool.false_ne_true (hb2Iff.mpr (by rw [hp1.inv.world.known]; exact heq.symm))
        have hcis : W.ClassIs n1 .Constructor := by
          rcases hfit with heq | hne
          · exact ⟨heq.symm, fun h' => by cases h'⟩
          · cases hne
        exact hneutTail self1.known rfl rfl (fun _ _ =>
          ⟨(fun ⟨_, _, _, hns', hhd, _, _⟩ => by cases hhd; exact hnsNe hns'),
           (fun _ _ _ hhd _ _ => by cases hhd; exact hcis)⟩)
      | true =>
        simp only [↓reduceIte] at hs2
        have hns : W.known.nat_succ = some n1 := by
          rw [← hp1.inv.world.known]; exact (hb2Iff.mp rfl).symm
        by_cases hgt : Slice.len args > 0#usize
        · simp only [hgt, ↓reduceIte] at hs2
          obtain ⟨i1, hi1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
          have hi1Val : i1.val + 1 = (Slice.len args).val := usize_sub_one_val hi1
          have hgetArg : args.val[i1.val]? = some i2 := slice_index_usize_eq_a hi2
          have hi2Mem : i2 ∈ args.val := List.mem_of_getElem? hgetArg
          obtain ⟨⟨r0, self2⟩, hev0, hs2⟩ := bind_eq_ok hs2
          obtain ⟨G2, hp2, hev0Out⟩ := hc.eval hp1.inv (hrep.mono hp1.ext) (hp1.sameD.symm ▸ hbel) hallow hev0
          have hp12 := hp1.trans hp2
          cases r0 with
          | Err e0 =>
            cases Result.ok_injective hs2
            cases Result.ok_injective hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
          | Ok val =>
            obtain ⟨aVal, hvalR, hscVal, huVal, hevVal⟩ := hev0Out
            rw [evalOrigin_eq_of_envOrigin (hp12.ghost.envOrigin hrep)] at huVal hevVal
            obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
            obtain ⟨opt, hopt, hs2⟩ := bind_eq_ok hs2
            obtain ⟨next_num, hmap, hs2⟩ := bind_eq_ok hs2
            have hrefI2 : (evalOrigin W Δ G.handles env1 i2).Refines (evalOrigin W Δ G.handles env1 e) :=
              evalOrigin_refines_of_hasFree hallow (peelApps_hasFree_arg hpeel i2 hi2Mem)
            cases opt with
            | none =>
              have hmapN : next_num = none := by
                unfold core.option.Option.map at hmap; exact (Result.ok_injective hmap).symm
              subst hmapN
              have hnotNat : ∀ k, aVal ≠ .nat k := view_nat_value_none_a hv2 hvalR hopt
              obtain ⟨i3, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨vals0, hwc, hs2⟩ := bind_eq_ok hs2
              obtain ⟨vals1, hpush, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨r1, e1⟩, hcall, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
              cases Result.ok_injective hs
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              have hvals1 : vals1.data.val = [val] := by
                rw [smallvec_push_val_a hpush, smallvec_with_capacity_val hwc]; rfl
              have hnaVal : NeutralApplication W (.const n1 (ls.map (·.under σ)) .Constructor) [] aVal :=
                ⟨fun ⟨_, _, k, _, _, _, heq⟩ => hnotNat k heq,
                 fun _ _ k _ _ heq => absurd heq (hnotNat k)⟩
              have henv1Orig2 : G2.handles.env env1 = G.handles.env env1 := hp12.ghost.envOrigin hrep
              have hevOrig2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
                unfold evalOrigin; rw [henv1Orig2]
              have hfree1 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := fun a ha =>
                peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
              have hpre3 : EvalAppNeutralPre W G2 Δ self2 env1 e args i1
                  (.Const n1 levels .Constructor) 0#u32 σ
                  (.const n1 (ls.map (·.under σ)) .Constructor) [] [] vals1.data.val [aVal] := by
                refine ⟨hp2.inv, hrep.mono hp12.ext, hp12.sameD.symm ▸ hbel, henv1Orig2.symm ▸ hallow, by omega, hfree1,
                  .const (hp2.ext.lvls hlvls1), Reads.spine_zero hp2.inv.cache.spines0,
                  SpineHandles.zero hp2.inv.cache.spines0,
                  (fun _ _ _ hh' => by cases hh'; exact hfit),
                  (fun _ _ => .neutral .const (fun _ hm => nomatch hm)),
                  LocalOrigin.Refines.independent _, (fun _ hm => nomatch hm),
                  (by rw [hvals1]; exact .cons hvalR .nil),
                  (fun u hu => by rw [hvals1] at hu; simp at hu; subst hu; rw [hevOrig2]; exact huVal.trans hrefI2),
                  (fun v hv => by simp at hv; subst hv; exact hscVal),
                  hnaVal⟩
              have hpost := evalAppNeutralPost_step (preVals := []) (hrep.mono hp1.ext) hallow hi1Val hgetArg
                (peelApps_hasFree_arg hpeel i2 hi2Mem) hp2 hevVal (hc.eval_app_loop3 hpre3 hcall)
              obtain ⟨G3, hp3, hres3⟩ := hpost
              exact hconstFinish hp3 hres3
            | some num =>
              have haEq : aVal = .nat num.val := view_nat_value_spec hv2 hvalR hopt
              have hmapS : next_num = some ⟨num.val + 1⟩ := by
                unfold core.option.Option.map at hmap
                obtain ⟨n2, hn2, hmap⟩ := bind_eq_ok hmap
                unfold nbe.Engine.eval_app.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BigUintBigUint
                  nbe.Engine.eval_app.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BigUintBigUint.call_once at hn2
                obtain ⟨bu, hbu, hn2⟩ := bind_eq_ok hn2
                rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu
                cases Result.ok_injective hbu
                rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn2
                cases Result.ok_injective hn2
                exact (Result.ok_injective hmap).symm
              subst hmapS
              obtain ⟨⟨f1, self3⟩, hnat, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨r1, e1⟩, hcall, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
              cases Result.ok_injective hs
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨G3, hp3, hf1R, hGf1⟩ := Inv.of_nat hp2.inv hnat
              have hp13 := hp12.trans hp3
              have henv1Orig3 : G3.handles.env env1 = G.handles.env env1 := hp13.ghost.envOrigin hrep
              have hevOrig3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e := by
                unfold evalOrigin; rw [henv1Orig3]
              have hfree1 : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := fun a ha =>
                peelApps_hasFree_arg hpeel a (List.mem_of_mem_take ha)
              obtain ⟨G4, hp4, hres4⟩ := hc.eval_app_loop4 hp3.inv (hrep.mono hp13.ext)
                (hp13.sameD.symm ▸ hbel)
                (henv1Orig3.symm ▸ hallow) (by omega) hf1R (fun _ _ => .nat)
                (by rw [hGf1]; exact LocalOrigin.Refines.independent _) hfree1 hcall
              refine ⟨G4, hp13.trans hp4, ?_⟩
              cases r1 with
              | Err _ => trivial
              | Ok outV =>
                obtain ⟨remVals, vr, hvr, hscR, huR, hforRem, hspRem⟩ := hres4
                have hevOrig4 : evalOrigin W Δ G4.handles env1 e = evalOrigin W Δ G.handles env1 e :=
                  evalOrigin_eq_of_envOrigin ((hp13.trans hp4).ghost.envOrigin hrep)
                rw [hevOrig3] at huR hforRem hspRem
                refine ⟨vr, hvr, hscR, hevOrig4.symm ▸ huR, ?_⟩
                intro Δ' hcur hΔ'
                rw [hevOrig4] at hΔ'
                have hevVal4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hevVal
                have hforAll : List.Forall₂ (fun a v => Derives W Δ' (.eval σ a v))
                    args.val.reverse (aVal :: remVals) := by
                  have htakeAll : args.val.take (Slice.len args).val = args.val :=
                    List.take_of_length_le (Nat.le_refl _)
                  rw [← htakeAll, ← hi1Val, take_succ_reverse hgetArg]
                  exact .cons (hevVal4 Δ' hcur (hrefI2 Δ' hΔ'))
                    (List.Forall₂.imp (fun _ _ hev => hev Δ' hcur hΔ') hforRem)
                have hspAll : Derives W Δ' (.applySpine (.neutral (.const n1 (ls.map (·.under σ)) .Constructor) [])
                    (aVal :: remVals) vr) := by
                  rw [haEq]
                  exact .applySpineCons (.succLit hns) (hspRem Δ' hcur hΔ')
                exact Derives.eval_of_peelApps hpeel (hheadEv Δ') hforAll hspAll
        · simp only [hgt, ↓reduceIte] at hs2
          cases Result.ok_injective hs2
          exact hneutTail self1.known rfl rfl (fun _ hpos => by
            have : ¬ (0 < (Slice.len args).val) := hgt; omega)
    | Definition | Recursor | QuotLift | QuotInd | QuotMk | Inductive | Opaque =>
      have hb1F : b1 = false := by
        unfold nbe.Class.Insts.CoreCmpPartialEqClass.eq nbe.Class.read_discriminant at hb1
        cases Result.ok_injective hb1
        rw [decide_eq_false_iff_not]; intro hEq; have := congrArg IScalar.val hEq; simp at this
      subst hb1F
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      cases Result.ok_injective hs2
      exact hneutTail self1.known rfl rfl (fun _ _ =>
        ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hhd),
         (fun _ _ _ hhd _ _ => by cases hhd)⟩)

/-- Standalone specification for `nbe.Engine.eval_term`: given `EvalFnSpec W nbe.Engine.eval`,
a returning `Ok v` evaluates `e` under `CEnv.empty` to a closed value `a`. -/
theorem eval_term_spec {W G Δ} {en en' : nbe.Engine} {e : U32} {v : nbe.V}
    (heval : EvalFnSpec W nbe.Engine.eval)
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.eval_term en e = ok (.Ok v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v a ∧
      Closed a ∧
      UsableBy (evalOrigin W Δ G'.handles nbe.ROOT e) (G'.handles.val v) ∧
      Evidence W G'.locals (evalOrigin W Δ G'.handles nbe.ROOT e) (.eval CEnv.empty e a) := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r, self1⟩, hev, hver⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hevOut⟩ := heval hinv (envRep_root_id hinv.cache.substRoots)
    CEnv.Below.root
    (by rw [hinv.cache.substRootsOrigin.1]; trivial) hev
  cases r with
  | Ok v0 =>
    unfold nbe.diagnostic.verdict at hver
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective hver)
    cases h1
    obtain ⟨a, hvr, hsc, hu, hevA⟩ := hevOut
    exact ⟨G1, a, hp1, hvr, fun k => hsc k CEnv.Below.root, hu, hevA⟩
  | Err fail0 =>
    unfold nbe.diagnostic.verdict at hver
    obtain ⟨⟨_, _⟩, _, hver⟩ := bind_eq_ok hver
    obtain ⟨⟨o, _⟩, _, hver⟩ := bind_eq_ok hver
    cases o with
    | none =>
      obtain ⟨_, _, hver⟩ := bind_eq_ok hver
      cases (Prod.mk.inj (Result.ok_injective hver)).1
    | some _ =>
      obtain ⟨_, _, hver⟩ := bind_eq_ok hver
      obtain ⟨_, _, hver⟩ := bind_eq_ok hver
      cases (Prod.mk.inj (Result.ok_injective hver)).1

end Layered.Nbe.Physical
