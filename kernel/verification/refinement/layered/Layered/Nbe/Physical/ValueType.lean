import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesB

/-!
# Batch B Group 2: Value, Head, and Constant Typing Step Theorems (`ValueType`)

Proves the `Proof.Core` step theorems for the 4 typing components:
- `const_type_step`
- `head_type_step`
- `value_type_closure_step`
- `value_type_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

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

private theorem reads_spine_handles {R : Rd} {sp : U32} {args : List CVal}
    (h : Reads R .spine sp args) :
    ∃ vs, SpineHandles R sp vs := by
  cases h with
  | spine hsp hvlen _ hargs _ =>
    exact ⟨_, _, hsp, hvlen, hargs⟩

private theorem reads_spine_zero_nil {R : Rd} {args : List CVal}
    (hsp0 : R.s.spines.val[0]? = some { start := 0#u32, len := 0#u32 })
    (h : Reads R .spine 0#u32 args) : args = [] := by
  cases h with
  | spine hsp hvlen hlen _ _ =>
    have h0 : R.s.spines.val[0]? = _ := hsp
    rw [hsp0] at h0; cases h0
    have h0len : ({ start := 0#u32, len := 0#u32 } : nbe.Spine).len.val = 0 := by decide
    exact List.eq_nil_of_length_eq_zero (by omega)

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h1 := h { depth := 0, params := [], scope := 0, context := c + 1, unsafe_ := false, partial_ := false, locals := fun _ => none } trivial
    change c + 1 = c at h1
    omega

/-- Batch B step theorem for `nbe.Engine.const_type` on `Proof.Core`. -/
theorem const_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ConstTypeSpec W (Proof.Core.const_type (Proof.Core.body fs)) := by
  rw [Proof.Core.const_type.eq_body]
  intro G Δ en en' n levels us r hinv hl h
  core_opaque dsimp only [Proof.Core.const_type.body] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hmem := hashmap_get_mem_u32_list ho
    obtain ⟨us0, T, hl0, hT, hcl, hGv, hev⟩ := hinv.cache.constTypes n levels v hmem
    have husEq : us0 = us := lvlsReads_functional hl0 hl
    subst husEq
    exact ⟨G, EnginePost.refl hinv, T, hT, hcl, hGv, hev⟩
  | none =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨rd, hrd, h⟩ := bind_eq_ok h
    cases rd with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | Ok val =>
      obtain ⟨di, hdi, hdiP, hdiTy, _, _, _⟩ := hinv.world.decl vw n val hvw hrd
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      by_cases hne : (alloc.vec.Vec.len val.params != Slice.len sl) = true
      · simp only [hne, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      · simp only [hne] at h
        have hlenVal : val.params.val.length = sl.val.length := by
          simpa [bne_iff_ne] using hne
        have ⟨sl0, hsl0, hfor0⟩ := hl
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
        obtain ⟨⟨r1, self1⟩, hsr, h⟩ := bind_eq_ok h
        obtain ⟨G1, hp1, hsrOut⟩ := Inv.of_subst_root hinv hdi hl hlen hsr
        cases r1 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, trivial⟩
        | Ok val1 =>
          obtain ⟨σ, hrep1, hroot1, hOrig1⟩ := hsrOut
          have hσBelAll : ∀ k, σ.Below k := by
            intro k
            cases σ with
            | mk f cells =>
              have hnil : cells = [] := hroot1.1
              subst hnil; exact CEnv.Below.root
          obtain ⟨⟨r2, self2⟩, heval, h⟩ := bind_eq_ok h
          obtain ⟨G2, hp2, hevOut⟩ := hc.eval hp1.inv hrep1 (hσBelAll self1.d.val)
            (by rw [hOrig1]; trivial) heval
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, trivial⟩
          | Ok val2 =>
            obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨T, hT, hscT, huT, hevT⟩ := hevOut
            have hnfTy : ¬ HasFree W val.ty := hdiTy ▸ (hinv.world.declNoFree n di hdi).1
            have hevOrig : evalOrigin W Δ G2.handles val1 val.ty = .independent := by
              rw [evalOrigin_no_free hnfTy, hp2.ghost.envOrigin hrep1, hOrig1]
            rw [hevOrig] at huT hevT
            have hclT : Closed T := fun k => hscT k (hσBelAll k)
            have hGval2 : G2.handles.val val2 = .independent := usableBy_indep_eq huT
            have hevCT : Evidence W G2.locals .independent (.constType n us T) :=
              fun Δ' hcur _ => .constType hdi hlen hroot1 (hdiTy ▸ hevT Δ' hcur trivial)
            have hp3 := Inv.setConstTypes hp2.inv (hashmap_insert_mem_u32_list hins)
              (hp12.ext.lvls hl) hT hclT hGval2 hevCT
            exact ⟨G2, hp12.trans hp3, T, hT.mono hp3.ext, hclT, hGval2, hevCT⟩

/-- Batch B step theorem for `nbe.Engine.head_type` on `Proof.Core`. -/
theorem head_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    HeadTypeSpec W (Proof.Core.head_type (Proof.Core.body fs)) := by
  rw [Proof.Core.head_type.eq_body]
  intro G Δ en en' hd ch r hinv hh hbel hallow h
  core_opaque dsimp only [Proof.Core.head_type.body] at h
  cases hd with
  | Var lv ty =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | rigid htyR =>
      exact ⟨G, EnginePost.refl hinv, _, htyR,
        fun _ hk => by cases hk with | neutral h1 _ => cases h1 with | rigid _ h2 => exact h2,
        LocalOrigin.Refines.refl _, fun _ _ _ => .headRigid⟩
  | Local lid =>
    simp only [lift, bind_ok] at h
    obtain ⟨li, hli, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | loc hinfo htyR =>
      have hget := vec_index_usize_eq hli
      rw [cast_u32_usize_val, hinfo] at hget
      cases hget
      obtain ⟨c, ty0, hty0, hcl0, huTy, _, hheadOrig, _⟩ := hinv.localHead lid li hinfo
      have htyEq : ty0 = _ := Reads.functional hty0 htyR
      subst htyEq
      have hho : headOrigin G (EngineRd en) (.Local lid) = .dependent c := by
        simp [headOrigin, hinfo, hheadOrig]
      rw [hho]
      exact ⟨G, EnginePost.refl hinv, _, htyR, hcl0.scopedBy, huTy, fun _ _ _ => .headLoc⟩
  | Proj n i s =>
    cases hh with
    | proj hsR =>
      rename_i vs
      have hsBel : vs.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | proj h2 => exact h2
      obtain ⟨⟨r0, self1⟩, hvt, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hsR hsBel hallow hvt
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hvtOut
        have hallowS1 : (G1.handles.val s).Allows Δ := by
          rw [hp1.ghost.valOrigin hsR]; exact hallow
        obtain ⟨G2, hp2, hptOut⟩ := hc.projection_type hp1.inv (hsR.mono hp1.ext) hstR
          (hp1.sameD ▸ hsBel) (hp1.sameD ▸ hscSt en.d.val hsBel)
          hallowS1 (huSt Δ hallow) h
        have hp12 := hp1.trans hp2
        refine ⟨G2, hp12, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hptOut
          simp only [Bool.false_eq_true, ↓reduceIte] at hevτ
          have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hsR
          have hjoinRef : ((G1.handles.val s).join (G1.handles.val val)).Refines (G.handles.val s) := by
            intro Δ' hΔ'
            rw [hsOrig1]
            exact (LocalOrigin.join_allows_refines hΔ' (huSt Δ' hΔ')).1
          have hevSt2 := Evidence.mono_locals hp2.ghost.locals hevSt
          refine ⟨τ, htR, ?_, huτ.trans hjoinRef, fun Δ' hcur hΔ' =>
            .headProj (hevSt2 Δ' hcur hΔ') (hevτ Δ' hcur (hjoinRef Δ' hΔ'))⟩
          intro k hk
          have hsk : vs.Below k := by
            cases hk with | neutral h1 _ => cases h1 with | proj h2 => exact h2
          exact hscτ k ⟨hsk, hscSt k hsk⟩
  | Const n levels c =>
    cases hh with
    | const hl =>
      obtain ⟨G1, hp1, hctOut⟩ := hc.const_type hinv hl h
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨T, htR, hclT, hGt, hevCT⟩ := hctOut
        exact ⟨T, htR, hclT.scopedBy, by rw [hGt]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur _ => Derives.headConst_io (hevCT Δ' hcur trivial)⟩

/-- Batch B step theorem for `nbe.Engine.value_type.closure` on `Proof.Core`. -/
theorem value_type_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ValueTypeClosureSpec W
      (Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' hd sp ch args vs o r hinv hh hcls hsp hbvs hbel hallow hheadUs hargUs h
  core_opaque dsimp only [Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.body] at h
  obtain ⟨G1, hp1, hspOut⟩ := hc.spine_type hinv hh hcls hsp hbvs hbel hallow hheadUs hargUs h
  refine ⟨G1, hp1, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok t =>
    obtain ⟨τ, htR, hsc, hu, hev⟩ := hspOut
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    exact ⟨τ, htR, hsc, hu, hev⟩

private theorem value_type_neutral_cached {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {v : nbe.V} {hd : nbe.Head} {sp : U32} {ch : CHead} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hsp : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp vs)
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (h : (do
      let o ← std.collections.hash.map.HashMap.get nbe.V.Insts.CoreCmpEq nbe.V.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket nbe.V) nbe.V.Insts.CoreHashHash nbe.V.Insts.CoreCmpEq
        en.s.types v
      match o with
      | none =>
        let (r0, self1) ← nbe.Engine.guarded
          ({ call_once := Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs } :
            core.ops.function.FnOnce nbe.Engine.value_type.closure nbe.Engine
              ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))
          en (hd, sp)
        match r0 with
        | core.result.Result.Ok val =>
          let (_, hm) ← std.collections.hash.map.HashMap.insert nbe.V.Insts.CoreCmpEq
            nbe.V.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            self1.s.types v val
          ok (r0, { self1 with s := { self1.s with types := hm } })
        | core.result.Result.Err _ => ok (r0, self1)
      | some t => ok (core.result.Result.Ok t, en)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io (.neutral ch args) τ) := by
  have hread : ReadsVal (EngineRd en) v (.neutral ch args) := .neutral hsv hh hsp
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some t =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨a0, τ, ha0, htR, hsc, hu, hev⟩ := hinv.cache.types v t (hashmap_get_mem_v ho)
    have haEq : a0 = .neutral ch args := Reads.functional ha0 hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, τ, htR, hsc, hu, hev⟩
  | none =>
    obtain ⟨⟨r0, self1⟩, hguard, h⟩ := bind_eq_ok h
    have hheadUs : UsableBy (G.handles.val v) (headOrigin G (EngineRd en) hd) :=
      hinv.neuOrigin.head_usable hsv hbvs
    have hargUs : ∀ u ∈ vs, UsableBy (G.handles.val v) (G.handles.val u) :=
      (hinv.neuOrigin v hd sp vs hsv hbvs).2
    have hres : ∃ G1, EnginePost W G Δ en self1 G1 ∧
        match r0 with
        | .Err _ => True
        | .Ok val =>
          ∃ τ, ReadsVal (EngineRd self1) val τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy (G.handles.val v) (G1.handles.val val) ∧
            Evidence W G1.locals (G.handles.val v) (.vtype .io (.neutral ch args) τ) := by
      rcases guarded_spec hinv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
      · exact ⟨G, hp, trivial⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hcallOut⟩ := hc.value_type_c hinv1 hh
          (fun n ls c heq => hinv.valsClass v hd sp n ls c hsv heq) hsp hbvs hbel hallow hheadUs hargUs hcall
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r0 with
        | Err _ => trivial
        | Ok val => exact hcallOut
    obtain ⟨G1, hp1, hok1⟩ := hres
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨τ, hvalR, hsc, hu, hev⟩ := hok1
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := Inv.setTypes hp1.inv (hashmap_insert_mem_v hins)
        (hread.mono hp1.ext) hvalR hsc (hvOrig1.symm ▸ hu) (hvOrig1.symm ▸ hev)
      exact ⟨G1, hp1.trans hp2, τ, hvalR.mono hp2.ext, hsc, hu, hev⟩

/-- Batch B step theorem for `nbe.Engine.value_type` on `Proof.Core`. -/
theorem value_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ValueTypeSpec W (Proof.Core.value_type (Proof.Core.body fs)) := by
  rw [Proof.Core.value_type.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.value_type.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv2
  cases v2 with
  | Neutral hd sp =>
    cases hread with
    | neutral hsv' hh hsp =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨vs, hbvs⟩ := reads_spine_handles hsp
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      by_cases hsp0 : sp = 0#u32
      · subst hsp0
        have hargsNil : _ = [] := reads_spine_zero_nil hinv.cache.spines0 hsp
        subst hargsNil
        change (do
          let b ← match hd with | nbe.Head.Proj _ _ _ => ok true | _ => ok false
          if b then ok (Sum.inl hd)
          else let (r, self1) ← Proof.Core.head_type fs en hd; ok (Sum.inr (r, self1))) = ok s at hs
        obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases hd with
        | Proj n i rec =>
          cases Result.ok_injective hb
          simp only [↓reduceIte] at hs
          cases Result.ok_injective hs
          exact value_type_neutral_cached hc hinv hsv hh hsp hbvs hbel hallow h
        | Var lv ty =>
          cases Result.ok_injective hb
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨⟨r0, self1⟩, hht, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
          obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv hh hbel (hheadUs Δ hallow) hht
          refine ⟨G1, hp1, ?_⟩
          cases r0 with
          | Err _ => trivial
          | Ok t =>
            obtain ⟨T, htR, hsc, hu, hev⟩ := hhtOut
            exact ⟨T, htR, hsc, hu.trans hheadUs,
              fun Δ' hcur hΔ' => .vNeutral (hev Δ' hcur (hheadUs Δ' hΔ')) .spineNil⟩
        | Local lid =>
          cases Result.ok_injective hb
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨⟨r0, self1⟩, hht, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
          obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv hh hbel (hheadUs Δ hallow) hht
          refine ⟨G1, hp1, ?_⟩
          cases r0 with
          | Err _ => trivial
          | Ok t =>
            obtain ⟨T, htR, hsc, hu, hev⟩ := hhtOut
            exact ⟨T, htR, hsc, hu.trans hheadUs,
              fun Δ' hcur hΔ' => .vNeutral (hev Δ' hcur (hheadUs Δ' hΔ')) .spineNil⟩
        | Const n ls cls =>
          cases Result.ok_injective hb
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨⟨r0, self1⟩, hht, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
          obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv hh hbel (hheadUs Δ hallow) hht
          refine ⟨G1, hp1, ?_⟩
          cases r0 with
          | Err _ => trivial
          | Ok t =>
            obtain ⟨T, htR, hsc, hu, hev⟩ := hhtOut
            exact ⟨T, htR, hsc, hu.trans hheadUs,
              fun Δ' hcur hΔ' => .vNeutral (hev Δ' hcur (hheadUs Δ' hΔ')) .spineNil⟩
      · have hsInl : s = .inl hd := by
          split at hs
          · exact absurd rfl hsp0
          · exact (Result.ok_injective hs).symm
        subst hsInl
        exact value_type_neutral_cached hc hinv hsv hh hsp hbvs hbel hallow h
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | Lam d env1 body =>
    cases hread with
    | lam hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, _, hFreeB⟩ := hinv.closureOrigin.1 v d env1 body (.inl hsv)
      obtain ⟨⟨r0, self1⟩, hdom, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv (.lam hsv henvR)
        (.inl ⟨d, _, body, rfl⟩) hbel hallow hdom
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨⟨v3, self2⟩, hpush, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
        have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
        obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_push_lamType hp1.inv hD (henvR.mono hp1.ext) hpush
          huD (hEnvOrig1.symm ▸ hEnvUs) hFreeB (hinv.closureOrigin.2.2.1 v d env1 body (.inl hsv)).2
        refine ⟨G2, hp1.trans hp2, .lamType D _ body, hv3R,
          fun k hk => .lamType (hscD k hk) (CVal.Below.lam_inv hk),
          by rw [hGv3]; exact LocalOrigin.Refines.refl _,
          fun Δ' hcur hΔ' => .vLamIO (Evidence.mono_locals hp2.ghost.locals hevD Δ' hcur hΔ')⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | «Sort» l =>
    cases hread with
    | sort hsv' hl =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨⟨l1, u1⟩, hsucc, h⟩ := bind_eq_ok h
      obtain ⟨⟨v3, self1⟩, hsort, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp1, hl1⟩ := Inv.of_univ_succ hinv hl hsucc
      obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_sort hp1.inv hl1 hsort
      exact ⟨G2, hp1.trans hp2, _, hv3R, fun _ _ => .sort,
        by rw [hGv3]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .vSortIO⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | Nat _ =>
    cases hread with
    | nat hsv' _ =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.refl hinv, trivial⟩
      | Ok val =>
        simp only [lift, bind_ok] at h
        obtain ⟨⟨v3, self1⟩, hnamed, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hres : W.ReservedSafe W.known.nat val := by
          rw [← hinv.world.known]
          exact hinv.world.knownReserved vw en.known.nat (toStr "Nat") val hvw (.inl ⟨rfl, rfl⟩) hr0
        have hempty : (Array.to_slice (Std.Array.empty U32)).val = [] := by
          simp [Array.to_slice, Std.Array.empty]
        obtain ⟨G1, c, hp1, hfit, hv3R, hGv3⟩ := Inv.of_named_empty hinv hempty hnamed
        exact ⟨G1, hp1, _, hv3R, fun _ _ => .neutral .const (fun _ hx => nomatch hx),
          by rw [hGv3]; exact LocalOrigin.Refines.independent _,
          fun _ _ _ => .vNat hres ⟨c, hfit, rfl⟩⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | Str _ =>
    cases hread with
    | str hsv' =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨G1, hp1, hstrOut⟩ := hc.string_type hinv (.str hsv) h
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨τ, htR, hclτ, hGt, hevStr⟩ := hstrOut
        simp only [Bool.false_eq_true, ↓reduceIte] at hevStr
        exact ⟨τ, htR, hclτ.scopedBy, by rw [hGt]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur _ => .vStr (hevStr Δ' hcur trivial)⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | Unused =>
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, trivial⟩
  | Pi d env1 body =>
    cases hread with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨⟨r0, self1⟩, htl, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, htlOut⟩ := hc.type_level hinv (.pi hsv henvR) hbel hallow htl
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨⟨v3, self2⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨u, hl, hevLv⟩ := htlOut
        obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_sort hp1.inv hl hsort
        exact ⟨G2, hp1.trans hp2, .sort u, hv3R, fun _ _ => .sort,
          by rw [hGv3]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur hΔ' => .vPiIO trivial (Evidence.mono_locals hp2.ghost.locals hevLv Δ' hcur hΔ')⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *
  | LamType d env1 body =>
    cases hread with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨⟨r0, self1⟩, htl, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, htlOut⟩ := hc.type_level hinv (.lamType hsv hD henvR) hbel hallow htl
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, trivial⟩
      | Ok val =>
        obtain ⟨⟨v3, self2⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨u, hl, hevLv⟩ := htlOut
        obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_sort hp1.inv hl hsort
        exact ⟨G2, hp1.trans hp2, .sort u, hv3R, fun _ _ => .sort,
          by rw [hGv3]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur hΔ' => .vPiIO trivial (Evidence.mono_locals hp2.ghost.locals hevLv Δ' hcur hΔ')⟩
    | _ => simp only [hsv, Option.some.injEq, reduceCtorEq] at *

end Layered.Nbe.Physical
