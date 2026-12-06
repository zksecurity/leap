import Layered.Nbe.Physical.CoreBodies
import Layered.Nbe.Physical.Checkpoint
import Layered.Nbe.Physical.InvBatchB
import Layered.Nbe.Physical.InvBatchC2
import Layered.Nbe.Physical.InvBatchD

/-!
# Route L Physical-Half Contracts on the 178-Component `Proof.Core` Block

Defines:
- `FastKeyEnvSpec W`: explicit contract for `nbe.Engine.fast_key_env` (outside `Proof.Core`),
- Small non-mutual helper specs (`guarded`, `charge_probe`, `projection_error`, `View.*`, etc.),
- Uniform component contracts on `Proof.Core.Functions` (`EnginePost` holds on BOTH `Ok` and `Err`),
- `CoreContract W fs` and its admissibility theorem `CoreContract_admissible` for `Proof.Core.induct`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Non-Mutual Helper Specifications -/

theorem guarded_spec {T T2 : Type}
    {inst : core.ops.function.FnOnce T2 nbe.Engine ((core.result.Result T nbe.Failure) × nbe.Engine)}
    {W G Δ} {en en' : nbe.Engine} {f : T2} {r : core.result.Result T nbe.Failure}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.guarded inst en f = ok (r, en')) :
    (∃ e, r = .Err e ∧ EnginePost W G Δ en en' G) ∨
    (∃ d1 d2 en2,
      inst.call_once f { en with depth := d1 } = ok (r, en2) ∧
      en' = { en2 with depth := d2 } ∧
      Inv W G Δ { en with depth := d1 }) := by
  unfold nbe.Engine.guarded at h
  obtain ⟨d1, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    left
    refine ⟨_, rfl, hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals⟩
  · obtain ⟨⟨r1, en2⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨d2, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    right
    exact ⟨d1, d2, en2, hcall, rfl,
      (hinv.of_control (en' := { en with depth := d1 }) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals).inv⟩

theorem charge_probe_spec {W G Δ} {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Failure}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.charge_probe en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, self1⟩, hhb, h⟩ := bind_eq_ok h
  have hp1 : EnginePost W G Δ en self1 G := by
    unfold nbe.Engine.heartbeat at hhb
    obtain ⟨⟨r0, b0⟩, _, hhb⟩ := bind_eq_ok hhb
    obtain ⟨_, _, hhb⟩ := bind_eq_ok hhb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hhb)
    exact hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hp1
  | Ok u =>
    change (match self1.probe with | none => _ | some left => _) = ok (r, en') at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hp1
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hp1.trans (hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals)
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hp1.trans (hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals)

theorem projection_error_spec {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {msg : Str}
    {f : nbe.Failure} (h : nbe.Engine.projection_error en s n i msg = ok (f, en')) :
    en' = en := by
  unfold nbe.Engine.projection_error at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

theorem vec_index_usize_eq {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  have hlt : i.val < v.val.length := by
    unfold alloc.vec.Vec.index_usize at h
    cases hg : v.val[i.val]? with
    | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

theorem view_val_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {xv : nbe.Val}
    (hvw : nbe.Engine.view en = ok vw) (hval : nbe.View.val vw v = ok xv) :
    ∃ slot, en.s.vals.val[v.val]? = some slot ∧ slot.val = xv ∧
      (EngineRd en).slotVal v = some xv := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.val at hval
  simp only [lift, bind_ok] at hval
  obtain ⟨sl, hsl, hval⟩ := bind_eq_ok hval
  cases Result.ok_injective hval
  have hget := vec_index_usize_eq hsl
  rw [hs, cast_u32_usize_val] at hget
  exact ⟨sl, hget, rfl, by simp [Rd.slotVal, hget]⟩

theorem view_spine_len_spec {en : nbe.Engine} {vw : nbe.View} {sp len : U32}
    {vs : List nbe.V}
    (hvw : nbe.Engine.view en = ok vw)
    (hsp : SpineHandles (EngineRd en) sp vs)
    (hlen : nbe.View.spine_len vw sp = ok len) :
    len.val = vs.length := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.spine_len at hlen
  simp only [lift, bind_ok] at hlen
  obtain ⟨nd, hnd, hlen⟩ := bind_eq_ok hlen
  cases Result.ok_injective hlen
  have hget := vec_index_usize_eq hnd
  rw [hs, cast_u32_usize_val] at hget
  obtain ⟨nd0, hnd0, hl0, _⟩ := hsp
  rw [hnd0] at hget; cases hget
  exact hl0.symm

theorem view_args_spec {en : nbe.Engine} {vw : nbe.View} {sp : U32}
    {vs : List nbe.V} {sl : Slice nbe.V}
    (hvw : nbe.Engine.view en = ok vw)
    (hsp : SpineHandles (EngineRd en) sp vs)
    (hargs : nbe.View.args vw sp = ok sl) :
    sl.val = vs := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.args at hargs
  simp only [lift, bind_ok] at hargs
  obtain ⟨nd, hnd, hargs⟩ := bind_eq_ok hargs
  obtain ⟨i2, hi2, hargs⟩ := bind_eq_ok hargs
  have hget := vec_index_usize_eq hnd
  rw [hs, cast_u32_usize_val] at hget
  obtain ⟨nd0, hnd0, hl0, ha0⟩ := hsp
  rw [hnd0] at hget; cases hget
  obtain ⟨_, _, hslVal⟩ := vec_index_range_spec hargs
  have hstart : (UScalar.cast .Usize nd.start).val = nd.start.val := cast_u32_usize_val nd.start
  have hend : (UScalar.cast .Usize i2).val = nd.start.val + nd.len.val := by
    rw [cast_u32_usize_val]
    have hadd : UScalar.add nd.start nd.len = ok i2 := hi2
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
    split at hadd
    · rename_i hlt
      cases Result.ok_injective hadd
      rfl
    · exact absurd hadd (by simp)
  rw [hslVal, hs, hstart, hend, Nat.add_sub_cancel_left]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < vs.length
  · have hk' : k < nd.len.val := by omega
    rw [List.getElem?_take_of_lt hk', List.getElem?_drop, ha0 k hk, List.getElem?_eq_getElem hk]
  · have hlenSl : ((en.s.spine_args.val.drop nd.start.val).take nd.len.val).length ≤ k := by
      simp only [List.length_take, List.length_drop]; omega
    rw [List.getElem?_eq_none hlenSl, List.getElem?_eq_none (by omega)]

theorem view_nat_value_spec {en : nbe.Engine} {vw : nbe.View} {v : nbe.V}
    {a : CVal} {bu : num_bigint.biguint.BigUint}
    (hvw : nbe.Engine.view en = ok vw)
    (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok (some bu)) :
    a = .nat bu.val := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat idx =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨arc, harc, hnat⟩ := bind_eq_ok hnat
    cases Option.some.inj (Result.ok_injective hnat)
    have hget := vec_index_usize_eq harc
    rw [hs, cast_u32_usize_val] at hget
    cases hread with
    | nat hv hnatAt =>
      rw [hsv] at hv; cases hv
      obtain ⟨b, hb, hbv⟩ := hnatAt
      rw [hget] at hb; cases hb
      subst hbv; rfl
    | sort hv | str hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    simp at hnat

theorem envRep_substOpt_reads {R : Rd} {env1 : nbe.EnvId} {node : Rd.EnvCore} {σ : CEnv}
    (hrep : EnvRep R env1 σ) (hget : R.envAt env1 = some node) :
    R.SubstOptReads node.subst σ.substOpt := by
  cases hrep with
  | root he _ _ hs => rw [hget] at he; cases he; exact hs
  | cons he _ _ hs _ _ => rw [hget] at he; cases he; exact hs
  | dense he _ _ _ hs => rw [hget] at he; cases he; exact hs
  | frame he _ _ _ _ hs => rw [hget] at he; cases he; exact hs
  | chain he _ _ _ _ hs _ => rw [hget] at he; cases he; exact hs

theorem envRep_subst_reads {R : Rd} {env1 : nbe.EnvId} {node : Rd.EnvCore} {σ : CEnv}
    (hrep : EnvRep R env1 σ) (hget : R.envAt env1 = some node) :
    R.SubstReads node.subst σ.subst :=
  (envRep_substOpt_reads hrep hget).toSubstReads

theorem envRep_root_id {R : Rd} (h : SubstRootsOK R) : EnvRep R nbe.ROOT CEnv.empty := by
  obtain ⟨⟨rn, hrn, hfs, hlen, hsub⟩, _⟩ := h
  exact .root hrn hfs hlen (.inl ⟨hsub, rfl⟩)

theorem nbe_none_val : nbe.NONE = 4294967295#u32 := by
  unfold nbe.NONE; decide

theorem view_root_of_spec {W G Δ} {en : nbe.Engine} {vw : nbe.View}
    {env1 root : nbe.EnvId} {σ : CEnv}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hroot : nbe.View.root_of vw env1 = ok root) :
    EnvRep (EngineRd en) root (.mk σ.substOpt []) ∧ G.handles.env root = .independent := by
  obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
  unfold nbe.View.root_of at hroot
  simp only [lift, bind_ok] at hroot
  obtain ⟨nd, hnd, hroot⟩ := bind_eq_ok hroot
  have hget : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode nd) := by
    have hg := vec_index_usize_eq hnd
    rw [hs, cast_u32_usize_val] at hg
    simp [Rd.envAt, hg]
  have hsub := envRep_substOpt_reads hrep hget
  simp only [Rd.EnvCore.ofNode] at hsub
  rcases hsub with ⟨hnone, hfid⟩ | ⟨hne, sb, us, hgetS, hlvls, hoptEq⟩
  · have hnone' : nd.subst = 4294967295#u32 := hnone.trans nbe_none_val
    rw [hnone'] at hroot
    cases Result.ok_injective hroot
    rw [hfid]
    exact ⟨envRep_root_id hinv.cache.substRoots, hinv.cache.substRootsOrigin.1⟩
  · have hneVal : nd.subst ≠ 4294967295#u32 := nbe_none_val ▸ hne
    split at hroot
    · rename_i heq; exact absurd heq hneVal
    · obtain ⟨sb', hsb', hroot⟩ := bind_eq_ok hroot
      cases Result.ok_injective hroot
      have hgetS' := vec_index_usize_eq hsb'
      rw [hs, cast_u32_usize_val] at hgetS'
      change en.s.substs.val[nd.subst.val]? = some sb at hgetS
      rw [hgetS] at hgetS'; cases hgetS'
      obtain ⟨rn, hrn, hfs, hlen, hsubEq⟩ := hinv.cache.substRoots.2 nd.subst.val sb hgetS
      have hsubEq' : rn.subst = nd.subst := UScalar.eq_of_val_eq hsubEq
      have hsr : (EngineRd en).SubstOptReads rn.subst (CEnv.mk σ.substOpt []).substOpt :=
        .inr ⟨hsubEq'.symm ▸ hne, sb, us, hsubEq'.symm ▸ hgetS, hlvls, hoptEq⟩
      exact ⟨.root hrn hfs hlen hsr, hinv.cache.substRootsOrigin.2 nd.subst.val sb hgetS⟩

theorem world_level_zero {W : World} {en : nbe.Engine} (hw : WorldMatches W en) :
    W.level 0#u32 = some Lvl.zero := hw.levelZero

theorem world_args_empty {W : World} {us : expr_ast.universe_args.UniverseArgs}
    {s : Slice U32}
    (hderef : expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us = ok s)
    (hemp : core.slice.Slice.is_empty s = ok true) :
    W.args us = some [] := by
  have hs : s.val = [] := by
    unfold core.slice.Slice.is_empty at hemp
    have hlen : s.val.length = 0 := by
      have := Result.ok_injective hemp
      simpa using this
    exact List.eq_nil_of_length_eq_zero hlen
  have htoList : Leap.EndStatement.UniverseArgs.toList us = [] := by
    unfold expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref
      expr_ast.universe_args.UniverseArgs.as_slice at hderef
    cases us with
    | none => rfl
    | some v =>
      simp only [alloc.vec.Vec.as_slice, lift, bind_ok] at hderef
      cases Result.ok_injective hderef
      cases v with
      | mk sl =>
        simp only [alloc.sync.Arc.deref] at hs
        exact hs
  simp [World.args, htoList]

/-! ### 2. `FastKeyEnvSpec` Hypothesis (Outside `Proof.Core`) -/

/-- Specification for `nbe.Engine.fast_key_env_with_meta` (sparse-environment pruning outside `Proof.Core`). -/
def FastKeyEnvSpec (W : World) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {vw : nbe.View} {env1 : nbe.EnvId} {e : U32}
    {m : scope_backend.Meta} {σ : CEnv}
    {r : core.result.Result nbe.EnvId nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → ¬ HasFree W e →
    (G.handles.env env1).Allows Δ →
    nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
    nbe.Engine.fast_key_env_with_meta en env1 e m = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok keyEnv =>
        ∃ σ', EnvRep (EngineRd en') keyEnv σ' ∧
          Agree W e σ' σ ∧ σ'.Restricts σ ∧
          (∀ k, σ.Below k → σ'.Below k) ∧
          UsableBy (G.handles.env env1) (G'.handles.env keyEnv)

/-! ### 3. Component Contracts on `Proof.Core.Functions` (Uniform `Ok`/`Err` `EnginePost`) -/

def EvalResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (σ : CEnv)
    (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok v =>
      ∃ a, ReadsVal (EngineRd en') v a ∧ ScopedBy σ.Below a ∧
        UsableBy (evalOrigin W Δ G'.handles env1 e) (G'.handles.val v) ∧
        Evidence W G'.locals (evalOrigin W Δ G'.handles env1 e) (.eval σ e a)

def EvalFnSpec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    fn en env1 e = ok (r, en') →
    EvalResult W G Δ en en' env1 e σ r

def EvalClosureSpec (W : World)
    (fn : (nbe.EnvId × U32) → nbe.Engine → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c : nbe.EnvId × U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) c.1 σ → σ.Below en.d.val →
    (G.handles.env c.1).Allows Δ →
    fn c en = ok (r, en') →
    EvalResult W G Δ en en' c.1 c.2 σ r

def LocalSpec (W : World)
    (fn : nbe.Engine → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {i : U32} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en →
    fn en i = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok v =>
        ∃ lid l, G'.locals Δ.context lid = some l ∧ l.index = i.val ∧
          ReadsVal (EngineRd en') v (l.code lid) ∧ Closed (l.code lid) ∧
          G'.handles.val v = .dependent Δ.context

def ApplySpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {f a : nbe.V} {vf va : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) f vf → ReadsVal (EngineRd en) a va →
    vf.Below en.d.val → va.Below en.d.val →
    (G.handles.val f).Allows Δ → (G.handles.val a).Allows Δ →
    fn en f a = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ va.Below k) vr ∧
          UsableBy ((G.handles.val f).join (G.handles.val a)) (G'.handles.val out) ∧
          Evidence W G'.locals ((G.handles.val f).join (G.handles.val a)) (.apply vf va vr)

def ApplySpineSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {f : nbe.V} {sp : U32} {vf : CVal}
    {args : List CVal} {vs : List nbe.V} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) f vf →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    vf.Below en.d.val → (∀ a ∈ args, a.Below en.d.val) →
    (G.handles.val f).Allows Δ → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en f sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ args, a.Below k) vr ∧
          UsableBy ((G.handles.val f).join (LocalOrigin.joinList (vs.map G.handles.val))) (G'.handles.val out) ∧
          Evidence W G'.locals ((G.handles.val f).join (LocalOrigin.joinList (vs.map G.handles.val)))
            (.applySpine vf args vr)

def ProjectSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {vs : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s vs → vs.Below en.d.val → (G.handles.val s).Allows Δ →
    fn en s n i = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
          UsableBy (G.handles.val s) (G'.handles.val out) ∧
          Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr)

def StringCtorSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s : nbe.V} {e : U32}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s (.str e) →
    fn en s = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some c) =>
        ∃ vc, ReadsVal (EngineRd en') c vc ∧ Closed vc ∧ G'.handles.val c = .independent ∧
          Evidence W G'.locals .independent (.strCtor (.str e) vc)

def CheckedTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ)

def ProjTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → U32 → U32 → Bool →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s st : nbe.V} {n i : U32} {check : Bool}
    {a A : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s a → ReadsVal (EngineRd en) st A →
    a.Below en.d.val → A.Below en.d.val →
    (G.handles.val s).Allows Δ → (G.handles.val st).Allows Δ →
    fn en s st n i check = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧
          ScopedBy (fun k => a.Below k ∧ A.Below k) τ ∧
          UsableBy ((G.handles.val s).join (G.handles.val st)) (G'.handles.val t) ∧
          (if check then
            ScopedEvidence W G' ((G.handles.val s).join (G.handles.val st)) Δ.scope
              (.projType .full a A n i.val τ)
           else
            Evidence W G'.locals ((G.handles.val s).join (G.handles.val st))
              (.projType .io a A n i.val τ))

def StepResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (v : nbe.V) (a : CVal) (r : core.result.Result (Option nbe.V) nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok none => True
    | .Ok (some out) =>
      ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy a.Below b ∧
        UsableBy (G.handles.val v) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val v) (.step a b)

def StepSpec (W : World)
    (fn : nbe.Engine → nbe.V → Bool → Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {whnfFlag : Bool} {a : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v whnfFlag = ok (r, en') →
    StepResult W G Δ en en' v a r

def StepClosureSpec (W : World)
    (fn : (nbe.Head × U32 × nbe.V × Bool) → nbe.Engine →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {hd : nbe.Head} {sp : U32} {v : nbe.V} {whnfFlag : Bool}
    {a : CVal} {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).slotVal v = some (.Neutral hd sp) →
    ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn (hd, sp, v, whnfFlag) en = ok (r, en') →
    StepResult W G Δ en en' v a r

def UnfoldSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 → Bool →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32} {whnfFlag : Bool}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∀ a ∈ args, a.Below en.d.val) →
    W.ClassIs n .Definition → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp whnfFlag = ok (r, en') →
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

def IotaSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∀ a ∈ args, a.Below en.d.val) →
    W.ClassIs n .Recursor → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ b, ReadsVal (EngineRd en') out b ∧
          ScopedBy (CVal.neutral (.const n us .Recursor) args).Below b ∧
          UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
          Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.step (.neutral (.const n us .Recursor) args) b)

def QuotSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {c : nbe.Class} {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∀ a ∈ args, a.Below en.d.val) →
    (c = .QuotLift ∨ c = .QuotInd) → W.ClassIs n c →
    (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ b, ReadsVal (EngineRd en') out b ∧
          ScopedBy (CVal.neutral (.const n us c) args).Below b ∧
          UsableBy (LocalOrigin.joinList (vs.map G.handles.val)) (G'.handles.val out) ∧
          Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.step (.neutral (.const n us c) args) b)

def WhnfResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (v : nbe.V) (a : CVal) (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok out =>
      ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy a.Below b ∧
        UsableBy (G.handles.val v) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val v) (.whnf a b)

def WhnfSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    WhnfResult W G Δ en en' v a r

def NeutralWhnfSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {slot : nbe.Slot} {hd : nbe.Head} {sp : U32}
    {a : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → en.s.vals.val[v.val]? = some slot → slot.val = .Neutral hd sp →
    ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    WhnfResult W G Δ en en' v a r

def ObserveWhnfSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → Usize →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {nm : U32} {start : Usize}
    {slot : nbe.Slot} {hd : nbe.Head} {sp : U32}
    {a : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → en.s.vals.val[v.val]? = some slot → slot.val = .Neutral hd sp →
    ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v nm start = ok (r, en') →
    WhnfResult W G Δ en en' v a r

def TrailOK (W : World) (G : Ghost) (en : nbe.Engine) (cur : nbe.V) (aCur : CVal)
    (trail : List nbe.V) : Prop :=
  ∀ node ∈ trail,
    ∃ sl h0 sp0 a0, en.s.vals.val[node.val]? = some sl ∧ sl.val = .Neutral h0 sp0 ∧
      ReadsVal (EngineRd en) node a0 ∧ ScopedBy a0.Below aCur ∧
      UsableBy (G.handles.val node) (G.handles.val cur) ∧
      Evidence W G.locals (G.handles.val node) (.whnf a0 aCur)

def WhnfWalkLoop0Spec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.Engine × nbe.V × smallvec.SmallVec (Array nbe.V 8#usize) nbe.V × U32)
        ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {en : nbe.Engine} {v0 cur : nbe.V}
    {trail : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {slot : nbe.Slot} {hd : nbe.Head} {sp : U32} {aCur : CVal}
    {out : _root_.Sum (nbe.Engine × nbe.V × smallvec.SmallVec (Array nbe.V 8#usize) nbe.V × U32)
      ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en → en.s.vals.val[cur.val]? = some slot → slot.val = .Neutral hd sp →
    ReadsVal (EngineRd en) cur aCur → aCur.Below en.d.val → (G.handles.val cur).Allows Δ →
    TrailOK W G en cur aCur trail.data.val →
    fn en v0 cur trail e1 c1 = ok out →
    (∀ res en', out = _root_.Sum.inr (res, en') →
      ∃ G' err, res = core.result.Result.Err err ∧ EnginePost W G Δ en en' G') ∧
    (∀ en' res trail' u, out = _root_.Sum.inl (en', res, trail', u) →
      ∃ G' b, EnginePost W G Δ en en' G' ∧
        ReadsVal (EngineRd en') res b ∧ ScopedBy aCur.Below b ∧
        UsableBy (G.handles.val cur) (G'.handles.val res) ∧
        Evidence W G'.locals (G.handles.val cur) (.whnf aCur b) ∧
        TrailOK W G' en' res b trail'.data.val)

/-! ### 4. Batch A1 Component Contracts (`eval_let`, `apply_many`, `eval_lam_args`, `eval_app*`) -/

def EvalLetLoopSpec (W : World)
    (fn : U32 → nbe.Engine → nbe.EnvId → U32 →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e t val body : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    W.node e = some (.Let t val body) →
    fn val en env1 body = ok (r, en') →
    EvalResult W G Δ en en' env1 e σ r

def EvalLetSpec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e t val body : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    W.node e = some (.Let t val body) →
    fn en env1 val body = ok (r, en') →
    EvalResult W G Δ en en' env1 e σ r

def ApplyManyLoopSpec (W : World)
    (fn : Slice nbe.V → nbe.Engine → nbe.V → Usize → env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {args : Slice nbe.V} {f : nbe.V} {i : Usize}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {vf : CVal} {argCodes : List CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) f vf →
    List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes →
    i.val ≤ args.val.length →
    vf.Below en.d.val → (∀ a ∈ argCodes.drop i.val, a.Below en.d.val) →
    (G.handles.val f).Allows Δ →
    (∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ) →
    fn args en f i e1 c1 = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ argCodes.drop i.val, a.Below k) vr ∧
          UsableBy ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
            (G'.handles.val out) ∧
          Evidence W G'.locals
            ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
            (.applySpine vf (argCodes.drop i.val) vr)

def ApplyManySpec (W : World)
    (fn : nbe.Engine → nbe.V → Slice nbe.V →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {f : nbe.V} {args : Slice nbe.V}
    {vf : CVal} {argCodes : List CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) f vf →
    List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes →
    vf.Below en.d.val → (∀ a ∈ argCodes, a.Below en.d.val) →
    (G.handles.val f).Allows Δ →
    (∀ u ∈ args.val, (G.handles.val u).Allows Δ) →
    fn en f args = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ vr, ReadsVal (EngineRd en') out vr ∧
          ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ argCodes, a.Below k) vr ∧
          UsableBy ((G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)))
            (G'.handles.val out) ∧
          Evidence W G'.locals
            ((G.handles.val f).join (LocalOrigin.joinList (args.val.map G.handles.val)))
            (.applySpine vf argCodes vr)

def EvalLamArgsResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (args : Slice U32) (i : Usize) (σ_arg σ_lam : CEnv) (body : U32) (o : LocalOrigin)
    (r : core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok (lenv', body', next) =>
      next.val ≤ i.val ∧
      ∃ (σ_lam' : CEnv) (consumedVals : List CVal),
        EnvRep (EngineRd en') lenv' σ_lam' ∧
        UsableBy o (G'.handles.env lenv') ∧
        (∀ k, σ_lam.Below k → σ_arg.Below k → σ_lam'.Below k) ∧
        (∀ k, σ_arg.Below k → ∀ v ∈ consumedVals, v.Below k) ∧
        (HasFree W body' → HasFree W body) ∧
        List.Forall₂ (fun a v => Evidence W G'.locals o (.eval σ_arg a v))
          ((args.val.take i.val).drop next.val).reverse consumedVals ∧
        (∀ Δ' r0, Derives W Δ' (.eval σ_lam' body' r0) →
          ∃ v0, Derives W Δ' (.eval σ_lam body v0) ∧
            Derives W Δ' (.applySpine v0 consumedVals r0))

def EvalLamArgsLoopSpec (W : World)
    (fn : Slice U32 → nbe.Engine → nbe.EnvId → Usize → nbe.EnvId → U32 →
      Result ((core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {args : Slice U32} {env1 lenv : nbe.EnvId} {i : Usize}
    {body : U32} {σ_arg σ_lam : CEnv} {o : LocalOrigin}
    {r : core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ_arg → EnvRep (EngineRd en) lenv σ_lam →
    σ_arg.Below en.d.val → σ_lam.Below en.d.val →
    i.val ≤ args.val.length →
    o.Allows Δ →
    UsableBy o (G.handles.env env1) →
    UsableBy o (G.handles.env lenv) →
    (∀ a ∈ args.val.take i.val, HasFree W a → o = .dependent Δ.context) →
    fn args en env1 i lenv body = ok (r, en') →
    EvalLamArgsResult W G Δ en en' args i σ_arg σ_lam body o r

def EvalLamArgsSpec (W : World)
    (fn : nbe.Engine → nbe.EnvId → Slice U32 → Usize → nbe.EnvId → U32 →
      Result ((core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 lenv : nbe.EnvId} {args : Slice U32} {i : Usize}
    {body : U32} {σ_arg σ_lam : CEnv} {o : LocalOrigin}
    {r : core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ_arg → EnvRep (EngineRd en) lenv σ_lam →
    σ_arg.Below en.d.val → σ_lam.Below en.d.val →
    i.val ≤ args.val.length →
    o.Allows Δ →
    UsableBy o (G.handles.env env1) →
    UsableBy o (G.handles.env lenv) →
    (∀ a ∈ args.val.take i.val, HasFree W a → o = .dependent Δ.context) →
    fn en env1 args i lenv body = ok (r, en') →
    EvalLamArgsResult W G Δ en en' args i σ_arg σ_lam body o r

/-- Shared postcondition for `eval_app_loop*` and neutral-collection inner loops. -/
def EvalAppResOk (W : World) (G G' : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (args : Slice U32) (i : Usize)
    (σ : CEnv) (vf : CVal) (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok out =>
      ∃ argVals vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy σ.Below vr ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val out) ∧
        List.Forall₂ (fun a v => Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a v))
          (args.val.take i.val).reverse argVals ∧
        Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.applySpine vf argVals vr)

def EvalAppNeutralPre (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (args : Slice U32) (i : Usize)
    (hd : nbe.Head) (sp : U32) (σ : CEnv) (ch : CHead) (base : List CVal) (bvs : List nbe.V)
    (preVs : List nbe.V) (preVals : List CVal) : Prop :=
  Inv W G Δ en ∧
  EnvRep (EngineRd en) env1 σ ∧
  σ.Below en.d.val ∧
  (G.handles.env env1).Allows Δ ∧
  i.val ≤ args.val.length ∧
  (∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e) ∧
  Reads (EngineRd en) .head hd ch ∧
  Reads (EngineRd en) .spine sp base ∧
  SpineHandles (EngineRd en) sp bvs ∧
  (∀ n ls c, hd = .Const n ls c → W.ClassFits n c) ∧
  ScopedBy σ.Below (.neutral ch base) ∧
  UsableBy (evalOrigin W Δ G.handles env1 e) (headOrigin G (EngineRd en) hd) ∧
  (∀ u ∈ bvs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u)) ∧
  List.Forall₂ (ReadsVal (EngineRd en)) preVs preVals ∧
  (∀ u ∈ preVs, UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val u)) ∧
  (∀ v ∈ preVals, ScopedBy σ.Below v) ∧
  match preVals with
  | [] => i.val > 0 → ∀ x, NeutralApplication W ch base x
  | x₀ :: _ => NeutralApplication W ch base x₀

def EvalAppNeutralPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (env1 : nbe.EnvId) (e : U32) (args : Slice U32) (i : Usize)
    (σ : CEnv) (ch : CHead) (base preVals : List CVal)
    (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok out =>
      ∃ remVals,
        ReadsVal (EngineRd en') out (.neutral ch (base ++ preVals ++ remVals)) ∧
        ScopedBy σ.Below (.neutral ch (base ++ preVals ++ remVals)) ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val out) ∧
        List.Forall₂ (fun a v => Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.eval σ a v))
          (args.val.take i.val).reverse remVals ∧
        Evidence W G'.locals (evalOrigin W Δ G.handles env1 e)
          (.applySpine (.neutral ch base) (preVals ++ remVals) (.neutral ch (base ++ preVals ++ remVals)))

def EvalAppLoopSpec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → nbe.V → Usize →
      env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine))) : Prop :=
  ∀ {G Δ} {en : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {f : nbe.V} {i : Usize} {e1 : env.Environment} {c1 : synthetic.Context}
    {σ : CEnv} {vf : CVal}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine)},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    i.val ≤ args.val.length →
    ReadsVal (EngineRd en) f vf → ScopedBy σ.Below vf →
    UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f) →
    (∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e) →
    fn en env1 e head args f i e1 c1 = ok out →
    match out with
    | .inl (r, en') => ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf r
    | .inr (fOut, en') => ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf (.Ok fOut)

def EvalAppInner0Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → nbe.V → Usize →
      nbe.Head → U32 → U32 → nbe.List → U32 → U32 → nbe.V →
      smallvec.SmallVec (Array nbe.V 16#usize) nbe.V → U32 →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {f : nbe.V} {i : Usize} {h0 : nbe.Head} {sp0 n l sp1 n1 : U32} {a0 : nbe.V}
    {vals : smallvec.SmallVec (Array nbe.V 16#usize) nbe.V} {i1 : U32}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta}
    {e3 : env.Environment} {c3 : synthetic.Context}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    EvalAppNeutralPre W G Δ en env1 e args i (.Const n l .Constructor) 0#u32 σ ch base bvs
      vals.data.val preVals →
    fn en env1 e head args f i h0 sp0 n l sp1 n1 a0 vals i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3 = ok (r, en') →
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r

def EvalAppInner1Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → nbe.V → Usize →
      nbe.Head → U32 → nbe.Head → U32 → Array nbe.V 16#usize → Usize → Usize → nbe.V →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {f : nbe.V} {i : Usize} {h0 : nbe.Head} {sp0 : U32} {h1 : nbe.Head} {sp1 : U32}
    {vals : Array nbe.V 16#usize} {k i1 : Usize} {v0 : nbe.V}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    k.val + i.val ≤ 16 →
    EvalAppNeutralPre W G Δ en env1 e args i h1 sp1 σ ch base bvs
      (vals.val.take k.val) preVals →
    fn en env1 e head args f i h0 sp0 h1 sp1 vals k i1 v0 e1 c1 s0 s1 e2 c2 = ok (r, en') →
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r

def EvalAppInner2Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → nbe.V → Usize →
      nbe.Head → U32 → nbe.Head → U32 → alloc.vec.Vec nbe.V → Usize →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {f : nbe.V} {i : Usize} {h0 : nbe.Head} {sp0 : U32} {h1 : nbe.Head} {sp1 : U32}
    {vals : alloc.vec.Vec nbe.V} {i1 : Usize}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    EvalAppNeutralPre W G Δ en env1 e args i h1 sp1 σ ch base bvs
      vals.val preVals →
    fn en env1 e head args f i h0 sp0 h1 sp1 vals i1 e1 c1 s0 s1 e2 c2 = ok (r, en') →
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r

def EvalAppLoop3Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → U32 → nbe.List → nbe.Class →
      U32 → nbe.List → nbe.Class → Usize → nbe.V →
      smallvec.SmallVec (Array nbe.V 16#usize) nbe.V → nbe.Class → U32 →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {n : U32} {lvls : nbe.List} {cls : nbe.Class} {n1 : U32} {lvls1 : nbe.List} {cls1 : nbe.Class}
    {i : Usize} {a0 : nbe.V} {vals : smallvec.SmallVec (Array nbe.V 16#usize) nbe.V}
    {c0 : nbe.Class} {i1 : U32}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta}
    {e3 : env.Environment} {c3 : synthetic.Context}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    EvalAppNeutralPre W G Δ en env1 e args i (.Const n1 lvls1 cls1) 0#u32 σ ch base bvs
      vals.data.val preVals →
    fn en env1 e head args n lvls cls n1 lvls1 cls1 i a0 vals c0 i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3 = ok (r, en') →
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r

def EvalAppLoop4Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → U32 → nbe.List → nbe.Class →
      U32 → nbe.List → nbe.Class → Usize → nbe.V → nbe.V → nbe.Class → U32 →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {n : U32} {lvls : nbe.List} {cls : nbe.Class} {n1 : U32} {lvls1 : nbe.List} {cls1 : nbe.Class}
    {i : Usize} {a0 f : nbe.V} {c0 : nbe.Class} {i1 : U32}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta}
    {e3 : env.Environment} {c3 : synthetic.Context}
    {σ : CEnv} {vf : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    i.val ≤ args.val.length →
    ReadsVal (EngineRd en) f vf → ScopedBy σ.Below vf →
    UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.val f) →
    (∀ a ∈ args.val.take i.val, HasFree W a → HasFree W e) →
    fn en env1 e head args n lvls cls n1 lvls1 cls1 i a0 f c0 i1 e1 c1 s0 s1 e2 c2 s2 s3 e3 c3 = ok (r, en') →
    ∃ G', EvalAppResOk W G G' Δ en en' env1 e args i σ vf r

def EvalAppLoop5Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → U32 → nbe.List → nbe.Class →
      U32 → nbe.List → nbe.Class → Usize → Array nbe.V 16#usize → Usize → nbe.Class → Usize → nbe.V →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {n : U32} {lvls : nbe.List} {cls : nbe.Class} {n1 : U32} {lvls1 : nbe.List} {cls1 : nbe.Class}
    {i : Usize} {vals : Array nbe.V 16#usize} {k : Usize} {c0 : nbe.Class} {i1 : Usize} {v0 : nbe.V}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    k.val + i.val ≤ 16 →
    EvalAppNeutralPre W G Δ en env1 e args i (.Const n1 lvls1 cls1) 0#u32 σ ch base bvs
      (vals.val.take k.val) preVals →
    fn en env1 e head args n lvls cls n1 lvls1 cls1 i vals k c0 i1 v0 e1 c1 s0 s1 e2 c2 = ok (r, en') →
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r

def EvalAppLoop6Spec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → U32 → nbe.List → nbe.Class →
      U32 → nbe.List → nbe.Class → Usize → alloc.vec.Vec nbe.V → nbe.Class → Usize →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {n : U32} {lvls : nbe.List} {cls : nbe.Class} {n1 : U32} {lvls1 : nbe.List} {cls1 : nbe.Class}
    {i : Usize} {vals : alloc.vec.Vec nbe.V} {c0 : nbe.Class} {i1 : Usize}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s0 : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {σ : CEnv} {ch : CHead} {base : List CVal} {bvs : List nbe.V} {preVals : List CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    EvalAppNeutralPre W G Δ en env1 e args i (.Const n1 lvls1 cls1) 0#u32 σ ch base bvs
      vals.val preVals →
    fn en env1 e head args n lvls cls n1 lvls1 cls1 i vals c0 i1 e1 c1 s0 s1 e2 c2 = ok (r, en') →
    EvalAppNeutralPost W G Δ en en' env1 e args i σ ch base preVals r

/-! ### 4b. Batch B Component Contracts (`Domains`, `ValueType`, `SortProp`, and Forward Callees) -/

/-- Semantic code represented by an `nbe.Ty` (either an evaluated value or a delayed term). -/
inductive TyCode where
  | val (a : CVal)
  | term (σ : CEnv) (e : U32)

def TyCode.Below (k : Nat) : TyCode → Prop
  | .val a => a.Below k
  | .term σ _ => σ.Below k

inductive TyRep (R : Rd) : nbe.Ty → TyCode → Prop where
  | val {v a} : ReadsVal R v a → TyRep R (.Value v) (.val a)
  | term {env1 e σ} : EnvRep R env1 σ → TyRep R (.Term env1 e) (.term σ e)

noncomputable def tyOrigin (W : World) (Δ : Ctx) (H : Handles) : nbe.Ty → LocalOrigin
  | .Value v => H.val v
  | .Term env1 e => evalOrigin W Δ H env1 e

def tyAllows (H : Handles) (Δ : Ctx) : nbe.Ty → Prop
  | .Value v => (H.val v).Allows Δ
  | .Term env1 _ => (H.env env1).Allows Δ

def TyEvalEv (W : World) (L : LocalTable) (o : LocalOrigin) : TyCode → CVal → Prop
  | .val a, b => b = a
  | .term σ e, b => Evidence W L o (.eval σ e b)

theorem TyEvalEv.mono_locals {W L L' o tc b} (hg : LocalTable.Grows L L')
    (h : TyEvalEv W L o tc b) : TyEvalEv W L' o tc b := by
  cases tc with
  | val _ => exact h
  | term _ _ => exact Evidence.mono_locals hg h

theorem TyEvalEv.mono_origin {W L o₁ o₂ tc b} (href : o₂.Refines o₁)
    (h : TyEvalEv W L o₂ tc b) : TyEvalEv W L o₁ tc b := by
  cases tc with
  | val _ => exact h
  | term _ _ => exact fun Δ hcur hΔ => h Δ hcur (href Δ hΔ)

/-- Representation of an `nbe.Pi` handle as a `CVal` satisfying `IsPi P` at origin `o`. -/
def PiRep (W : World) (G : Ghost) (R : Rd) (pi : nbe.Pi) (P : CVal) (o : LocalOrigin) : Prop :=
  match pi with
  | .Term env1 d b =>
    ∃ σ, EnvRep R env1 σ ∧ P = .pi d σ b ∧
      UsableBy o (G.handles.env env1) ∧
      (HasFree W d → ∃ c, o = .dependent c) ∧
      (HasFree W b → ∃ c, o = .dependent c)
  | .Closure p env1 b =>
    ∃ d σ, R.slotVal p = some (.Pi d env1 b) ∧ ReadsVal R p P ∧
      P = .pi d σ b ∧ EnvRep R env1 σ ∧ UsableBy o (G.handles.val p)
  | .Value p =>
    ∃ d D env1 σ b, R.slotVal p = some (.LamType d env1 b) ∧ ReadsVal R p P ∧
      P = .lamType D σ b ∧ EnvRep R env1 σ ∧ UsableBy o (G.handles.val p)

theorem PiRep.isPi {W G R pi P o} (h : PiRep W G R pi P o) : IsPi P := by
  cases pi with
  | Term env1 d b => obtain ⟨_, _, rfl, _⟩ := h; trivial
  | Closure p env1 b => obtain ⟨_, _, _, _, rfl, _⟩ := h; trivial
  | Value p => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := h; trivial

def LamDomainSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a →
    ((∃ d σ b, a = .lam d σ b) ∨ IsPi a) →
    a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok d =>
        ∃ D, ReadsVal (EngineRd en') d D ∧ ScopedBy a.Below D ∧
          UsableBy (G.handles.val v) (G'.handles.val d) ∧
          Evidence W G'.locals (G.handles.val v) (.dom a D)

def TyValueSpec (W : World)
    (fn : nbe.Engine → nbe.Ty → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {t : nbe.Ty} {tc : TyCode}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → TyRep (EngineRd en) t tc → tc.Below en.d.val → tyAllows G.handles Δ t →
    fn en t = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok v =>
        ∃ b, ReadsVal (EngineRd en') v b ∧ ScopedBy (fun k => tc.Below k) b ∧
          UsableBy (tyOrigin W Δ G.handles t) (G'.handles.val v) ∧
          TyEvalEv W G'.locals (tyOrigin W Δ G.handles t) tc b

def TyPiSpec (W : World)
    (fn : nbe.Engine → nbe.Ty → Result ((core.result.Result nbe.Pi nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {t : nbe.Ty} {tc : TyCode}
    {r : core.result.Result nbe.Pi nbe.Failure},
    Inv W G Δ en → TyRep (EngineRd en) t tc → tc.Below en.d.val → tyAllows G.handles Δ t →
    fn en t = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok pi =>
        ∃ T0 P, PiRep W G' (EngineRd en') pi P (tyOrigin W Δ G.handles t) ∧
          ScopedBy (fun k => tc.Below k) P ∧
          TyEvalEv W G'.locals (tyOrigin W Δ G.handles t) tc T0 ∧
          Evidence W G'.locals (tyOrigin W Δ G.handles t) (.whnf T0 P)

def PiDomainSpec (W : World)
    (fn : nbe.Engine → nbe.Pi → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {pi : nbe.Pi} {P : CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → PiRep W G (EngineRd en) pi P o → P.Below en.d.val → o.Allows Δ →
    fn en pi = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok d =>
        ∃ D, ReadsVal (EngineRd en') d D ∧ ScopedBy P.Below D ∧
          UsableBy o (G'.handles.val d) ∧
          Evidence W G'.locals o (.dom P D)

def PiApplySpec (W : World)
    (fn : nbe.Engine → nbe.Pi → nbe.V → Result ((core.result.Result nbe.Ty nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {pi : nbe.Pi} {a : nbe.V} {P va : CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.Ty nbe.Failure},
    Inv W G Δ en → PiRep W G (EngineRd en) pi P o → ReadsVal (EngineRd en) a va →
    P.Below en.d.val → va.Below en.d.val → o.Allows Δ → (G.handles.val a).Allows Δ →
    fn en pi a = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok ty =>
        ∃ tc, TyRep (EngineRd en') ty tc ∧
          (∀ k, P.Below k → va.Below k → tc.Below k) ∧
          UsableBy (o.join (G.handles.val a)) (tyOrigin W Δ G'.handles ty) ∧
          tyAllows G'.handles Δ ty ∧
          (∀ L' T, LocalTable.Grows G'.locals L' →
            TyEvalEv W L' (o.join (G.handles.val a)) tc T →
            Evidence W L' (o.join (G.handles.val a)) (.inst P va T))

def InstantiateSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {p a : nbe.V} {vp va : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) p vp → IsPi vp → ReadsVal (EngineRd en) a va →
    vp.Below en.d.val → va.Below en.d.val →
    (G.handles.val p).Allows Δ → (G.handles.val a).Allows Δ →
    fn en p a = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ τ, ReadsVal (EngineRd en') out τ ∧
          ScopedBy (fun k => vp.Below k ∧ va.Below k) τ ∧
          UsableBy ((G.handles.val p).join (G.handles.val a)) (G'.handles.val out) ∧
          Evidence W G'.locals ((G.handles.val p).join (G.handles.val a)) (.inst vp va τ)

def ConstTypeSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {levels : nbe.List} {us : List Lvl}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads levels us →
    fn en n levels = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok v =>
        ∃ T, ReadsVal (EngineRd en') v T ∧ Closed T ∧ G'.handles.val v = .independent ∧
          Evidence W G'.locals .independent (.constType n us T)

def HeadTypeSpec (W : World)
    (fn : nbe.Engine → nbe.Head → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {h : nbe.Head} {ch : CHead}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → Reads (EngineRd en) .head h ch →
    (CVal.neutral ch []).Below en.d.val →
    (headOrigin G (EngineRd en) h).Allows Δ →
    fn en h = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ T, ReadsVal (EngineRd en') t T ∧ ScopedBy (CVal.neutral ch []).Below T ∧
          UsableBy (headOrigin G (EngineRd en) h) (G'.handles.val t) ∧
          Evidence W G'.locals (headOrigin G (EngineRd en) h) (.headTy .io ch T)

def ValueTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io a τ)

def SpineTypeSpec (W : World)
    (fn : nbe.Engine → nbe.Head → U32 → Bool → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {h : nbe.Head} {sp : U32} {check : Bool}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {o : LocalOrigin}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → Reads (EngineRd en) .head h ch →
    (∀ n ls c, h = .Const n ls c → W.ClassFits n c) →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (CVal.neutral ch args).Below en.d.val →
    o.Allows Δ → UsableBy o (headOrigin G (EngineRd en) h) →
    (∀ u ∈ vs, UsableBy o (G.handles.val u)) →
    fn en h sp check = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy o (G'.handles.val t) ∧
          (if check then ScopedEvidence W G' o Δ.scope (.vtype .full (.neutral ch args) τ)
           else Evidence W G'.locals o (.vtype .io (.neutral ch args) τ))

def ValueTypeClosureSpec (W : World)
    (fn : (nbe.Head × U32) → nbe.Engine → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {h : nbe.Head} {sp : U32}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {o : LocalOrigin}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → Reads (EngineRd en) .head h ch →
    (∀ n ls c, h = .Const n ls c → W.ClassFits n c) →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (CVal.neutral ch args).Below en.d.val →
    o.Allows Δ → UsableBy o (headOrigin G (EngineRd en) h) →
    (∀ u ∈ vs, UsableBy o (G.handles.val u)) →
    fn (h, sp) en = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy o (G'.handles.val t) ∧
          Evidence W G'.locals o (.vtype .io (.neutral ch args) τ)

def StringTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → Bool → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s : nbe.V} {check : Bool} {e : U32}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s (.str e) →
    fn en s check = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ Closed τ ∧ G'.handles.val t = .independent ∧
          (if check then ScopedEvidence W G' .independent Δ.scope (.stringType .full (.str e) τ)
           else Evidence W G'.locals .independent (.stringType .io (.str e) τ))

def InferSpec (W : World)
    (fn : nbe.Engine → Bool → nbe.EnvId → U32 → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {check : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    fn en check env1 e = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
          (if check then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
           else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))

def SortLevelResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (t : nbe.V) (a : CVal) (r : core.result.Result U32 nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok l =>
      ∃ u, (EngineRd en').LvlReads l u ∧ Evidence W G'.locals (G.handles.val t) (.whnf a (.sort u))

def SortLevelSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {t : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) t a → a.Below en.d.val → (G.handles.val t).Allows Δ →
    fn en t = ok (r, en') →
    SortLevelResult W G Δ en en' t a r

def ValueSortLevelSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty source : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn en ty source = ok (r, en') →
    SortLevelResult W G Δ en en' ty a r

def SourceSortLevelSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.EnvId → U32 → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {t : nbe.V} {env1 : nbe.EnvId} {source : U32} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) t a → a.Below en.d.val → (G.handles.val t).Allows Δ →
    fn en t env1 source = ok (r, en') →
    SortLevelResult W G Δ en en' t a r

def TypeLevelResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (ty : nbe.V) (a : CVal) (r : core.result.Result U32 nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok l =>
      ∃ u, (EngineRd en').LvlReads l u ∧ Evidence W G'.locals (G.handles.val ty) (.level a u)

def TypeLevelSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn en ty = ok (r, en') →
    TypeLevelResult W G Δ en en' ty a r

def TypeLevelClosureSpec (W : World)
    (fn : nbe.V → nbe.Engine → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn ty en = ok (r, en') →
    TypeLevelResult W G Δ en en' ty a r

def TypeLevelInnerClosureSpec (W : World)
    (fn : nbe.V → (nbe.Engine × nbe.V) → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c x : nbe.V} {P vx : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) c P → IsPi P → ReadsVal (EngineRd en) x vx →
    P.Below en.d.val → vx.Below en.d.val →
    (G.handles.val c).Allows Δ → (G.handles.val x).Allows Δ →
    fn c (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok l =>
        ∃ B u, Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.inst P vx B) ∧
          (EngineRd en').LvlReads l u ∧
          Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.level B u)

def IsPropResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (ty : nbe.V) (a : CVal) (r : core.result.Result Bool nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok b => Evidence W G'.locals (G.handles.val ty) (.isProp a b)

def IsPropTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn en ty = ok (r, en') →
    IsPropResult W G Δ en en' ty a r

def IsPropTypeClosureSpec (W : World)
    (fn : nbe.V → nbe.Engine → Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {a : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) ty a → a.Below en.d.val → (G.handles.val ty).Allows Δ →
    fn ty en = ok (r, en') →
    IsPropResult W G Δ en en' ty a r

def IsPropTypeInnerClosureSpec (W : World)
    (fn : nbe.V → (nbe.Engine × nbe.V) → Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c x : nbe.V} {P vx : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) c P → IsPi P → ReadsVal (EngineRd en) x vx →
    P.Below en.d.val → vx.Below en.d.val →
    (G.handles.val c).Allows Δ → (G.handles.val x).Allows Δ →
    fn c (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        ∃ B, Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.inst P vx B) ∧
          Evidence W G'.locals ((G.handles.val c).join (G.handles.val x)) (.isProp B b)

/-! ### 4c. Batch C1 Component Contracts (`Locals`, `StringsNats`, `DeltaArith`, and `conv_types`) -/

/-- Reserved-safe condition for `Nat.zero` and `Nat.succ` (discharged by
`WorldMatches.authorizedNatReserved` at every `as_nat` / `nat_from_whnf` call site). -/
def NatReservedOK (W : World) : Prop :=
  (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
  (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)

def ConvTypesSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true →
          ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

def StringListLoopSpec (W : World)
    (fn : core.iter.adapters.rev.Rev core.str.iter.Chars → nbe.Engine →
      nbe.V → Bool → U32 → alloc.sync.Arc String → U32 → U32 → U32 → U32 →
      nbe.V → nbe.V → nbe.V → nbe.V → nbe.V → nbe.V → Str → String →
      Array U32 0#usize → Array U32 1#usize → Array U32 1#usize → Array U32 0#usize →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.V × nbe.Engine) ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.iter.adapters.rev.Rev core.str.iter.Chars} {en : nbe.Engine}
    {s : nbe.V} {check1 : Bool} {e : U32} {text : alloc.sync.Arc String}
    {char_ nil cons of_nat : U32} {char_ty nil1 cons1 of_nat1 list cons2 : nbe.V}
    {s1 : Str} {s2 : String}
    {a : Array U32 0#usize} {a1 : Array U32 1#usize} {a2 : Array U32 1#usize} {a3 : Array U32 0#usize}
    {e1 : env.Environment} {c : synthetic.Context} {s3 : Slice expr_ast.Node} {s4 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c1 : synthetic.Context} {s5 : Slice expr_ast.Node} {s6 : Slice scope_backend.Meta}
    {e3 : env.Environment} {c2 : synthetic.Context} {s7 : Slice expr_ast.Node} {s8 : Slice scope_backend.Meta}
    {e4 : env.Environment} {c3 : synthetic.Context} {s9 : Slice expr_ast.Node} {s10 : Slice scope_backend.Meta}
    {e5 : env.Environment} {c4 : synthetic.Context} {s11 : Slice expr_ast.Node} {s12 : Slice scope_backend.Meta}
    {e6 : env.Environment} {c5 : synthetic.Context} {s13 : Slice expr_ast.Node} {s14 : Slice scope_backend.Meta}
    {e7 : env.Environment} {c6 : synthetic.Context}
    {rem suf : List Char} {chC coC cnC c1Val lVal : CVal}
    {out : _root_.Sum (nbe.V × nbe.Engine) ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en → RevCharsRem iter rem →
    W.Known W.known.char_ char_ → W.Known W.known.list_cons cons → W.Known W.known.char_of_nat of_nat →
    W.Named char_ [] chC → W.Named cons [Lvl.zero] coC → W.Named of_nat [] cnC →
    ReadsVal (EngineRd en) of_nat1 cnC → G.handles.val of_nat1 = .independent →
    ReadsVal (EngineRd en) cons2 c1Val → Closed c1Val → G.handles.val cons2 = .independent →
    Evidence W G.locals .independent (.apply coC chC c1Val) →
    ReadsVal (EngineRd en) list lVal → Closed lVal → G.handles.val list = .independent →
    (if check1 then ScopedEvidence W G .independent Δ.scope (.strList true suf lVal)
     else Evidence W G.locals .independent (.strList false suf lVal)) →
    fn iter en s check1 e text char_ nil cons of_nat char_ty nil1 cons1 of_nat1 list cons2 s1 s2
      a a1 a2 a3 e1 c s3 s4 e2 c1 s5 s6 e3 c2 s7 s8 e4 c3 s9 s10 e5 c4 s11 s12 e6 c5 s13 s14 e7 c6 = ok out →
    match out with
    | .inl (vOut, en') =>
      ∃ G' rVal, EnginePost W G Δ en en' G' ∧
        ReadsVal (EngineRd en') vOut rVal ∧ Closed rVal ∧
        G'.handles.val vOut = .independent ∧
        (if check1 then ScopedEvidence W G' .independent Δ.scope (.strList true (rem ++ suf) rVal)
         else Evidence W G'.locals .independent (.strList false (rem ++ suf) rVal))
    | .inr (r, en') =>
      ∃ G' err, r = .Err err ∧ EnginePost W G Δ en en' G'

def StringListSpec (W : World)
    (fn : nbe.Engine → nbe.V → Bool → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {s : nbe.V} {check1 : Bool} {e : U32}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) s (.str e) →
    fn en s check1 = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ text vOut, W.node e = some (.Str text) ∧
          ReadsVal (EngineRd en') out vOut ∧ Closed vOut ∧
          G'.handles.val out = .independent ∧
          (if check1 then ScopedEvidence W G' .independent Δ.scope (.strList true text.toList vOut)
           else Evidence W G'.locals .independent (.strList false text.toList vOut))

def AsNatSpec (W : World)
    (fn : nbe.Engine → nbe.V →
      Result ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure},
    Inv W G Δ en → NatReservedOK W →
    ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some bu) => Evidence W G'.locals (G.handles.val v) (.asNat a bu.val)

def NatFromWhnfLoopSpec (W : World)
    (fn : nbe.Engine → nbe.V → U64 →
      Result ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {succs : U64} {a : CVal}
    {r : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure},
    Inv W G Δ en → NatReservedOK W →
    ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v succs = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some bu) =>
        ∃ k, bu.val = k + succs.val ∧ Evidence W G'.locals (G.handles.val v) (.asNat a k)

def DeltaStepSpec (W : World)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    StepResult W G Δ en en' v a r

def DeltaStepClosureSpec (W : World)
    (fn : (U32 × nbe.List × U32) → nbe.Engine →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∀ a ∈ args, a.Below en.d.val) →
    (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn (n, lvls, sp) en = ok (r, en') →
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

def DefinitionSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {us : List Lvl}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    fn en n lvls = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ d value hints σ₀ h,
          W.decl n = some d ∧ d.kind = .Definition value hints ∧ d.Safe ∧
          d.params.length = us.length ∧ σ₀.IsRoot d.params us ∧
          ReadsVal (EngineRd en') out h ∧ Closed h ∧
          G'.handles.val out = .independent ∧
          Evidence W G'.locals .independent (.eval σ₀ value h)

def UnfoldBodySpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {sp : U32}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads lvls us →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∀ a ∈ args, a.Below en.d.val) →
    (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n lvls sp = ok (r, en') →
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

def NativeArithmeticSpec (W : World)
    (fn : nbe.Engine → U32 → U32 → Bool →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n sp : U32} {whnfFlag : Bool}
    {us : List Lvl} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∀ a ∈ args, a.Below en.d.val) →
    W.ClassIs n .Definition → (∀ u ∈ vs, (G.handles.val u).Allows Δ) →
    fn en n sp whnfFlag = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some out) =>
        ∃ b, ReadsVal (EngineRd en') out b ∧ Closed b ∧
          G'.handles.val out = .independent ∧
          Evidence W G'.locals (LocalOrigin.joinList (vs.map G.handles.val))
            (.step (.neutral (.const n us .Definition) args) b)

def IncrementOperandLoopSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → nbe.V → nbe.V →
      alloc.vec.Vec (nbe.V × nbe.V) → Bool → U32 → env.Environment → synthetic.Context →
      Result ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {root : nbe.V} {add : U32} {one cur : nbe.V}
    {pending : alloc.vec.Vec (nbe.V × nbe.V)} {stamp_root : Bool} {i : U32}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {origRoot : nbe.V} {aOrig aRoot aCur vOne : CVal}
    {r : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure},
    Inv W G Δ en →
    W.ClassIs add .Definition → W.natOp add = some .Add → W.authorized add →
    ReadsVal (EngineRd en) one vOne → vOne.Below en.d.val → (G.handles.val one).Allows Δ →
    Evidence W G.locals (G.handles.val one) (.asNat vOne 1) →
    ReadsVal (EngineRd en) origRoot aOrig → aOrig.Below en.d.val → (G.handles.val origRoot).Allows Δ →
    (∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp) →
    ReadsVal (EngineRd en) root aRoot → aRoot.Below en.d.val → (G.handles.val root).Allows Δ →
    ReadsVal (EngineRd en) cur aCur → aCur.Below en.d.val → (G.handles.val cur).Allows Δ →
    ScopedBy aRoot.Below aCur → UsableBy (G.handles.val root) (G.handles.val cur) →
    Evidence W G.locals (G.handles.val root) (.whnf aRoot aCur) →
    PendingChain W G en add one vOne origRoot aOrig root aRoot pending.val.reverse →
    fn en root add one cur pending stamp_root i e1 c1 = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some bu) =>
        Evidence W G'.locals ((G.handles.val origRoot).join (G.handles.val one)) (.asNat aOrig bu.val)

def IncrementOperandSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 → nbe.V →
      Result ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {root : nbe.V} {add : U32} {one : nbe.V}
    {aRoot vOne : CVal}
    {r : core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure},
    Inv W G Δ en →
    W.ClassIs add .Definition → W.natOp add = some .Add → W.authorized add →
    ReadsVal (EngineRd en) one vOne → vOne.Below en.d.val → (G.handles.val one).Allows Δ →
    Evidence W G.locals (G.handles.val one) (.asNat vOne 1) →
    (∃ sl hd sp, en.s.vals.val[root.val]? = some sl ∧ sl.val = .Neutral hd sp) →
    ReadsVal (EngineRd en) root aRoot → aRoot.Below en.d.val → (G.handles.val root).Allows Δ →
    fn en root add one = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some bu) =>
        Evidence W G'.locals ((G.handles.val root).join (G.handles.val one)) (.asNat aRoot bu.val)

/-! ### 4d. Batch C2 Component Contracts (`IotaHelpers`, `IotaQuot`) -/

def KConstructorSpec (W : World)
    (fn : nbe.Engine → U32 → Usize → nbe.V →
      Result ((core.result.Result (Option nbe.V) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {induct : U32} {params : Usize} {major : nbe.V}
    {m : CVal} {r : core.result.Result (Option nbe.V) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) major m → m.Below en.d.val →
    (G.handles.val major).Allows Δ →
    fn en induct params major = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok none => True
      | .Ok (some c) =>
        ∃ vc, ReadsVal (EngineRd en') c vc ∧ ScopedBy m.Below vc ∧
          UsableBy (G.handles.val major) (G'.handles.val c) ∧
          Evidence W G'.locals (G.handles.val major) (.kCtor induct params.val m vc)

def StructureEtaLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → nbe.V →
      smallvec.SmallVec (Array nbe.V 16#usize) nbe.V →
      Result (_root_.Sum (nbe.Engine × (smallvec.SmallVec (Array nbe.V 16#usize) nbe.V))
        ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine}
    {induct : U32} {major : nbe.V}
    {ctor_args : smallvec.SmallVec (Array nbe.V 16#usize) nbe.V}
    {m : CVal}
    {out : _root_.Sum (nbe.Engine × (smallvec.SmallVec (Array nbe.V 16#usize) nbe.V))
      ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en → ReadsVal (EngineRd en) major m → m.Below en.d.val →
    (G.handles.val major).Allows Δ →
    iter.start.val ≤ iter.«end».val → iter.«end».val ≤ 2 ^ 32 →
    fn iter en induct major ctor_args = ok out →
    (∀ res en', out = _root_.Sum.inr (res, en') →
      ∃ G' err, res = core.result.Result.Err err ∧ EnginePost W G Δ en en' G') ∧
    (∀ en' ctor_args', out = _root_.Sum.inl (en', ctor_args') →
      ∃ G' projVs projVals, EnginePost W G Δ en en' G' ∧
        ctor_args'.data.val = ctor_args.data.val ++ projVs ∧
        List.Forall₂ (ReadsVal (EngineRd en')) projVs projVals ∧
        projVals.length = iter.«end».val - iter.start.val ∧
        (∀ v ∈ projVs, UsableBy (G.handles.val major) (G'.handles.val v)) ∧
        (∀ a ∈ projVals, ScopedBy m.Below a) ∧
        (∀ (j : Nat) (hj : j < projVals.length),
          Evidence W G'.locals (G.handles.val major)
            (.project m induct (iter.start.val + j) (projVals[j]'hj))))

def StructureEtaSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.V → Bool →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {induct : U32} {major : nbe.V} {singleRule : Bool}
    {m : CVal} {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) major m → m.Below en.d.val →
    (G.handles.val major).Allows Δ →
    fn en induct major singleRule = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok out =>
        ∃ b, ReadsVal (EngineRd en') out b ∧ ScopedBy m.Below b ∧
          UsableBy (G.handles.val major) (G'.handles.val out) ∧
          (b = m ∨ Evidence W G'.locals (G.handles.val major) (.structEta induct m b))

def ProofOnlyLoopPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (o : LocalOrigin) (T : CVal) (rem : List CVal)
    (r : core.result.Result Bool nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok false => True
    | .Ok true =>
      ∃ Tf, Evidence W G'.locals o (.instMany T rem Tf) ∧
        Evidence W G'.locals o (.fieldsProofs Tf)

def ProofOnlyLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → nbe.List → U32 → Usize →
      alloc.vec.Vec U32 → U32 → alloc.vec.Vec U32 → U32 → Usize → Usize → Bool → Bool →
      Usize → alloc.vec.Vec U32 → U32 → U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) →
      nbe.V → Usize → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result Bool nbe.Failure) × nbe.Engine)
        ((core.result.Result Bool nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine}
    {induct : U32} {ls : nbe.List} {sp : U32} {params : Usize}
    {ctors : alloc.vec.Vec U32} {i : U32} {v : alloc.vec.Vec U32} {i1 : U32}
    {params1 i2 : Usize} {b b1 : Bool} {i3 : Usize} {v1 : alloc.vec.Vec U32}
    {i4 i5 : U32} {b2 b3 : Bool} {oId : Option (alloc.sync.Arc env.Identity)}
    {ty : nbe.V} {start : Usize}
    {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e : env.Environment} {c : synthetic.Context}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {bvs : List nbe.V} {targs : List CVal} {T : CVal} {o : LocalOrigin}
    {out : _root_.Sum ((core.result.Result Bool nbe.Failure) × nbe.Engine)
      ((core.result.Result Bool nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    iter.start.val ≤ iter.«end».val →
    iter.«end».val ≤ bvs.length →
    (∀ j < iter.«end».val, en.s.spine_args.val[start.val + j]? = bvs[j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) bvs targs →
    (∀ a ∈ targs, a.Below en.d.val) →
    ReadsVal (EngineRd en) ty T → T.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.val ty) →
    (∀ u ∈ bvs, UsableBy o (G.handles.val u)) →
    fn iter en induct ls sp params ctors i v i1 params1 i2 b b1 i3 v1 i4 i5 b2 b3 oId ty start
      s s1 e c e1 c1 s2 s3 e2 c2 = ok out →
    (∀ res en', out = _root_.Sum.inl (res, en') →
      ProofOnlyLoopPost W G Δ en en' o T ((targs.take iter.«end».val).drop iter.start.val) res) ∧
    (∀ res en', out = _root_.Sum.inr (res, en') →
      ProofOnlyLoopPost W G Δ en en' o T ((targs.take iter.«end».val).drop iter.start.val) res)

def ProofOnlySpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {induct : U32} {ls : nbe.List} {sp : U32}
    {us : List Lvl} {bvs : List nbe.V} {targs : List CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads ls us →
    Reads (EngineRd en) .spine sp targs → SpineHandles (EngineRd en) sp bvs →
    (∀ a ∈ targs, a.Below en.d.val) →
    (∀ d params ni ctors rec refl nst all res idx, W.decl induct = some d →
      d.kind = .Inductive params ni ctors rec refl nst all res idx → params.val ≤ targs.length) →
    o.Allows Δ → (∀ u ∈ bvs, UsableBy o (G.handles.val u)) →
    fn en induct ls sp = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok false => True
      | .Ok true => Evidence W G'.locals o (.proofOnly induct us targs)

def FieldsAreProofsSpec (W : World)
    (fn : nbe.Engine → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {ty : nbe.V} {T : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) ty T → T.Below en.d.val →
    (G.handles.val ty).Allows Δ →
    fn en ty = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok false => True
      | .Ok true => Evidence W G'.locals (G.handles.val ty) (.fieldsProofs T)

def FieldsAreProofsClosureSpec (W : World)
    (fn : nbe.Engine.fields_are_proofs.closure → (nbe.Engine × nbe.V) →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {p x : nbe.V} {P a : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) p P → IsPi P → P.Below en.d.val →
    ReadsVal (EngineRd en) x a → a.Below en.d.val →
    (G.handles.val p).Allows Δ → (G.handles.val x).Allows Δ →
    fn p (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok false => True
      | .Ok true =>
        ∃ B, Evidence W G'.locals ((G.handles.val p).join (G.handles.val x)) (.inst P a B) ∧
          Evidence W G'.locals ((G.handles.val p).join (G.handles.val x)) (.fieldsProofs B)

def MajorPremiseLoopPost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (o : LocalOrigin) (T : CVal) (rem : List CVal)
    (r : core.result.Result nbe.V nbe.Failure) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err _ => True
    | .Ok dom =>
      ∃ Tf P D, ReadsVal (EngineRd en') dom D ∧
        ScopedBy (fun k => T.Below k ∧ ∀ a ∈ rem, a.Below k) D ∧
        UsableBy o (G'.handles.val dom) ∧
        Evidence W G'.locals o (.instMany T rem Tf) ∧
        Evidence W G'.locals o (.whnf Tf P) ∧ IsPi P ∧
        Evidence W G'.locals o (.dom P D)

def MajorPremiseLoopSpec (W : World)
    (fn : Slice nbe.V → core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter nbe.V) →
      nbe.Engine → U32 → nbe.List → nbe.V →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
        ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {«prefix» : Slice nbe.V}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter nbe.V)}
    {en : nbe.Engine} {n : U32} {levels : nbe.List} {ty : nbe.V}
    {us : List Lvl} {preVals : List CVal} {T : CVal} {o : LocalOrigin}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
      ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en → (EngineRd en).LvlsReads levels us →
    iter.iter.slice.val = «prefix».val → iter.count.val = iter.iter.i →
    iter.iter.i ≤ «prefix».val.length →
    List.Forall₂ (ReadsVal (EngineRd en)) «prefix».val preVals →
    (∀ a ∈ preVals, a.Below en.d.val) →
    ReadsVal (EngineRd en) ty T → T.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.val ty) →
    (∀ u ∈ «prefix».val, UsableBy o (G.handles.val u)) →
    fn «prefix» iter en n levels ty = ok out →
    (∀ res en', out = _root_.Sum.inl (res, en') →
      MajorPremiseLoopPost W G Δ en en' o T (preVals.drop iter.iter.i) res) ∧
    (∀ res en', out = _root_.Sum.inr (res, en') →
      MajorPremiseLoopPost W G Δ en en' o T (preVals.drop iter.iter.i) res)

def MajorPremiseSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → Slice nbe.V →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32} {levels : nbe.List} {«prefix» : Slice nbe.V}
    {us : List Lvl} {preVals : List CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads levels us →
    List.Forall₂ (ReadsVal (EngineRd en)) «prefix».val preVals →
    (∀ a ∈ preVals, a.Below en.d.val) →
    o.Allows Δ → (∀ u ∈ «prefix».val, UsableBy o (G.handles.val u)) →
    fn en n levels «prefix» = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok dom =>
        ∃ D, ReadsVal (EngineRd en') dom D ∧
          ScopedBy (fun k => ∀ a ∈ preVals, a.Below k) D ∧
          UsableBy o (G'.handles.val dom) ∧
          Evidence W G'.locals o (.majorPremise n us preVals D)

def ConstructorOfFamilyLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → nbe.List → U32 → Usize →
      nbe.V → nbe.V → U32 → nbe.List → U32 → Usize → Usize →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Result (_root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine}
    {induct : U32} {levels : nbe.List} {sp : U32} {params : Usize}
    {expected expected1 : nbe.V} {en_ : U32} {el : nbe.List} {esp : U32} {cs es : Usize}
    {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e : env.Environment} {c : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {cVs eVs : List nbe.V} {cArgs eArgs : List CVal} {o : LocalOrigin}
    {out : _root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    iter.start.val ≤ iter.«end».val →
    iter.«end».val ≤ cVs.length → iter.«end».val ≤ eVs.length →
    (∀ j < iter.«end».val, en.s.spine_args.val[cs.val + j]? = cVs[j]?) →
    (∀ j < iter.«end».val, en.s.spine_args.val[es.val + j]? = eVs[j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) cVs cArgs →
    List.Forall₂ (ReadsVal (EngineRd en)) eVs eArgs →
    (∀ a ∈ cArgs, a.Below en.d.val) → (∀ a ∈ eArgs, a.Below en.d.val) →
    o.Allows Δ →
    (∀ u ∈ cVs, UsableBy o (G.handles.val u)) → (∀ u ∈ eVs, UsableBy o (G.handles.val u)) →
    fn iter en induct levels sp params expected expected1 en_ el esp cs es
      s s1 e c s2 s3 e1 c1 = ok out →
    (∀ en', out = _root_.Sum.inl en' →
      ∃ G', EnginePost W G Δ en en' G' ∧
        Evidence W G'.locals o
          (.convArgs ((cArgs.take iter.«end».val).drop iter.start.val)
            ((eArgs.take iter.«end».val).drop iter.start.val))) ∧
    (∀ res en', out = _root_.Sum.inr (res, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ (∀ b, res = .Ok b → b = false))

def ConstructorOfFamilySpec (W : World)
    (fn : nbe.Engine → U32 → nbe.List → U32 → Usize → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {induct : U32} {levels : nbe.List} {sp : U32}
    {params : Usize} {expected : nbe.V}
    {us : List Lvl} {cVs : List nbe.V} {cArgs : List CVal} {E : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → (EngineRd en).LvlsReads levels us →
    Reads (EngineRd en) .spine sp cArgs → SpineHandles (EngineRd en) sp cVs →
    params.val ≤ cArgs.length → (∀ a ∈ cArgs, a.Below en.d.val) →
    ReadsVal (EngineRd en) expected E → E.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.val expected) →
    (∀ u ∈ cVs, UsableBy o (G.handles.val u)) →
    fn en induct levels sp params expected = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok false => True
      | .Ok true =>
        ∃ cls iargs,
          Evidence W G'.locals o (.whnf E (.neutral (.const induct us cls) iargs)) ∧
          params.val ≤ iargs.length ∧
          Evidence W G'.locals o (.convArgs (cArgs.take params.val) (iargs.take params.val))

def SameFamilyLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.V → nbe.V → nbe.V → nbe.V →
      U32 → nbe.List → U32 → U32 → nbe.List → U32 → Usize → Usize → Usize →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Result (_root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine}
    {actual expected actual1 expected1 : nbe.V}
    {an : U32} {al : nbe.List} {asp en_ : U32} {el : nbe.List} {esp : U32}
    {as_ es len : Usize}
    {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e : env.Environment} {c : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {s4 : Slice expr_ast.Node} {s5 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {aVs eVs : List nbe.V} {aArgs eArgs : List CVal} {o : LocalOrigin}
    {out : _root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    iter.start.val ≤ iter.«end».val →
    iter.«end».val ≤ aVs.length → iter.«end».val ≤ eVs.length →
    (∀ j < iter.«end».val, en.s.spine_args.val[as_.val + j]? = aVs[j]?) →
    (∀ j < iter.«end».val, en.s.spine_args.val[es.val + j]? = eVs[j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) aVs aArgs →
    List.Forall₂ (ReadsVal (EngineRd en)) eVs eArgs →
    (∀ a ∈ aArgs, a.Below en.d.val) → (∀ a ∈ eArgs, a.Below en.d.val) →
    o.Allows Δ →
    (∀ u ∈ aVs, UsableBy o (G.handles.val u)) → (∀ u ∈ eVs, UsableBy o (G.handles.val u)) →
    fn iter en actual expected actual1 expected1 an al asp en_ el esp as_ es len
      s s1 e c s2 s3 e1 c1 s4 s5 e2 c2 = ok out →
    (∀ en', out = _root_.Sum.inl en' →
      ∃ G', EnginePost W G Δ en en' G' ∧
        Evidence W G'.locals o
          (.convArgs ((aArgs.take iter.«end».val).drop iter.start.val)
            ((eArgs.take iter.«end».val).drop iter.start.val))) ∧
    (∀ res en', out = _root_.Sum.inr (res, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ (∀ b, res = .Ok b → b = false))

def SameFamilySpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {actual expected : nbe.V}
    {A E : CVal} {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en →
    ReadsVal (EngineRd en) actual A → A.Below en.d.val → (G.handles.val actual).Allows Δ →
    ReadsVal (EngineRd en) expected E → E.Below en.d.val → (G.handles.val expected).Allows Δ →
    fn en actual expected = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok false => True
      | .Ok true =>
        Evidence W G'.locals ((G.handles.val actual).join (G.handles.val expected)) (.sameFamily A E)

/-! ### 4d. Batch D Component Contracts (`spine_type`, `checked_type`, `projection_type`, `infer`, `check_argument`) -/

def SpineTypeLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.Head → U32 → Bool → nbe.V →
      U32 → U32 → Usize → Usize → nbe.Ty →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
        ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {h : nbe.Head} {sp : U32}
    {check1 : Bool} {t : nbe.V} {start len : U32} {start1 len1 : Usize} {ty : nbe.Ty}
    {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta} {e : env.Environment}
    {c : synthetic.Context} {e1 : env.Environment} {c1 : synthetic.Context}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {tc : TyCode} {o : LocalOrigin}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
      ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    Reads (EngineRd en) .head h ch →
    (∀ n ls cls, h = .Const n ls cls → W.ClassFits n cls) →
    Reads (EngineRd en) .spine sp args → SpineHandles (EngineRd en) sp vs →
    (∃ nd, en.s.spines.val[sp.val]? = some nd ∧
      start1.val = nd.start.val ∧ iter.end.val = nd.len.val) →
    iter.start.val ≤ iter.end.val →
    TyRep (EngineRd en) ty tc →
    (CVal.neutral ch args).Below en.d.val →
    (∀ k, (CVal.neutral ch args).Below k → tc.Below k) →
    o.Allows Δ →
    UsableBy o (headOrigin G (EngineRd en) h) →
    (∀ u ∈ vs, UsableBy o (G.handles.val u)) →
    UsableBy o (tyOrigin W Δ G.handles ty) →
    tyAllows G.handles Δ ty →
    fn iter en h sp check1 t start len start1 len1 ty s s1 e c e1 c1 = ok out →
    let (r, en') := match out with | .inl p => p | .inr p => p
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok outV =>
        ∃ τ T0, ReadsVal (EngineRd en') outV τ ∧
          ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy o (G'.handles.val outV) ∧
          TyEvalEv W G'.locals o tc T0 ∧
          (if check1 then
            ScopedEvidence W G' o Δ.scope
              (.spine .full (.neutral ch (args.take iter.start.val)) T0 (args.drop iter.start.val) τ)
           else
            Evidence W G'.locals o
              (.spine .io (.neutral ch (args.take iter.start.val)) T0 (args.drop iter.start.val) τ))

def CheckedHeadTypeSpec (W : World)
    (fn : nbe.Engine → nbe.Head → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {h : nbe.Head} {ch : CHead}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → Reads (EngineRd en) .head h ch →
    (CVal.neutral ch []).Below en.d.val →
    (headOrigin G (EngineRd en) h).Allows Δ →
    fn en h = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ T, ReadsVal (EngineRd en') t T ∧ ScopedBy (CVal.neutral ch []).Below T ∧
          UsableBy (headOrigin G (EngineRd en) h) (G'.handles.val t) ∧
          ScopedEvidence W G' (headOrigin G (EngineRd en) h) Δ.scope (.headTy .full ch T)

def CheckedTypeClosureSpec (W : World)
    (fn : nbe.V → nbe.Engine → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v a → a.Below en.d.val → (G.handles.val v).Allows Δ →
    fn v en = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ)

def UnderInferFullClosureSpec (W : World)
    (fn : (nbe.EnvId × U32) → (nbe.Engine × nbe.V) →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {body : U32} {x : nbe.V}
    {σ : CEnv} {vx : CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → ReadsVal (EngineRd en) x vx →
    σ.Below en.d.val → vx.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.env env1) → UsableBy o (G.handles.val x) →
    (HasFree W body → ∃ c, o = .dependent c) →
    fn (env1, body) (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧
          ScopedBy (fun k => σ.Below k ∧ vx.Below k) τ ∧
          UsableBy o (G'.handles.val t) ∧
          ScopedEvidence W G' o Δ.scope (.infer .full (σ.push vx) body τ)

def CheckedTypeClosure1Spec (W : World)
    (fn : (nbe.EnvId × U32) → (nbe.Engine × nbe.V) →
      Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {body : U32} {x : nbe.V}
    {σ : CEnv} {vx : CVal} {o : LocalOrigin}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → ReadsVal (EngineRd en) x vx →
    σ.Below en.d.val → vx.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.env env1) → UsableBy o (G.handles.val x) →
    (HasFree W body → ∃ c, o = .dependent c) →
    fn (env1, body) (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok l =>
        ∃ u bt, (EngineRd en').LvlReads l u ∧
          ScopedEvidence W G' o Δ.scope (.infer .full (σ.push vx) body bt) ∧
          Evidence W G'.locals o (.whnf bt (.sort u))

def CheckedTypeClosure2Spec (W : World)
    (fn : nbe.V → (nbe.Engine × nbe.V) →
      Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {p x : nbe.V} {vp vx : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) p vp → IsPi vp → ReadsVal (EngineRd en) x vx →
    vp.Below en.d.val → vx.Below en.d.val →
    (G.handles.val p).Allows Δ → (G.handles.val x).Allows Δ →
    fn p (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok l =>
        ∃ u B bt, (EngineRd en').LvlReads l u ∧
          Evidence W G'.locals ((G.handles.val p).join (G.handles.val x)) (.inst vp vx B) ∧
          ScopedEvidence W G' ((G.handles.val p).join (G.handles.val x)) Δ.scope (.vtype .full B bt) ∧
          Evidence W G'.locals ((G.handles.val p).join (G.handles.val x)) (.whnf bt (.sort u))

def ProjTypeLoop0Spec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.V → nbe.V → U32 → U32 → Bool →
      nbe.V → U32 → nbe.List → U32 → U32 → alloc.vec.Vec U32 → U32 →
      Usize → Usize → alloc.vec.Vec U32 → Bool → Bool → Usize → alloc.vec.Vec U32 →
      U32 → U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) →
      Usize → Usize → U32 → Bool → nbe.Ty → Usize →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {s st : nbe.V} {n i : U32}
    {check1 : Bool} {st1 : nbe.V} {sn : U32} {ls : nbe.List} {sp : U32}
    {i1 : U32} {v : alloc.vec.Vec U32} {i2 : U32}
    {params indices : Usize} {ctors : alloc.vec.Vec U32} {b b1 : Bool}
    {i3 : Usize} {v1 : alloc.vec.Vec U32} {result i4 : U32} {b2 b3 : Bool}
    {opt : Option (alloc.sync.Arc env.Identity)} {params1 indices1 : Usize} {result1 : U32}
    {prop : Bool} {ty : nbe.Ty} {start : Usize}
    {s1 : Slice expr_ast.Node} {s2 : Slice scope_backend.Meta} {e : env.Environment} {c : synthetic.Context}
    {s3 : Slice expr_ast.Node} {s4 : Slice scope_backend.Meta} {e1 : env.Environment} {c1 : synthetic.Context}
    {s5 : Slice expr_ast.Node} {s6 : Slice scope_backend.Meta} {e2 : env.Environment} {c2 : synthetic.Context}
    {s7 : Slice expr_ast.Node} {s8 : Slice scope_backend.Meta} {e3 : env.Environment} {c3 : synthetic.Context}
    {a A : CVal} {sargs : List CVal} {vs : List nbe.V} {tc : TyCode} {o : LocalOrigin}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine)},
    Inv W G Δ en →
    ReadsVal (EngineRd en) s a →
    Reads (EngineRd en) .spine sp sargs → SpineHandles (EngineRd en) sp vs →
    (∃ nd, en.s.spines.val[sp.val]? = some nd ∧ start.val = nd.start.val ∧ params.val = nd.len.val) →
    iter.start.val ≤ params.val → iter.end = params →
    TyRep (EngineRd en) ty tc →
    a.Below en.d.val → A.Below en.d.val →
    (∀ x ∈ sargs, ScopedBy A.Below x) →
    (∀ k, a.Below k → A.Below k → tc.Below k) →
    o.Allows Δ →
    UsableBy o (G.handles.val s) →
    (∀ u ∈ vs, UsableBy o (G.handles.val u)) →
    UsableBy o (tyOrigin W Δ G.handles ty) →
    tyAllows G.handles Δ ty →
    fn iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1 i3 v1 result i4
      b2 b3 opt params1 indices1 result1 prop ty start
      s1 s2 e c s3 s4 e1 c1 s5 s6 e2 c2 s7 s8 e3 c3 = ok out →
    (∀ r en', out = .inl (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ ∃ err, r = .Err err) ∧
    (∀ val en', out = .inr (val, en') →
      ∃ G' τ T0 T1 T2 P, EnginePost W G Δ en en' G' ∧
        ReadsVal (EngineRd en') val τ ∧
        ScopedBy (fun k => a.Below k ∧ A.Below k) τ ∧
        UsableBy o (G'.handles.val val) ∧
        TyEvalEv W G'.locals o tc T0 ∧
        Evidence W G'.locals o (.instMany T0 (sargs.drop iter.start.val) T1) ∧
        Evidence W G'.locals o (.projFields a n prop 0 i.val T1 T2) ∧
        Evidence W G'.locals o (.whnf T2 P) ∧ IsPi P ∧
        Evidence W G'.locals o (.dom P τ) ∧
        Evidence W G'.locals o (.propGuard prop τ))

def ProjTypeLoop0Loop0Spec (W : World)
    (fn : core.ops.range.Range U32 → nbe.Engine → nbe.V → nbe.V → U32 → U32 → Bool →
      nbe.V → U32 → nbe.List → U32 → U32 → alloc.vec.Vec U32 → U32 →
      Usize → Usize → alloc.vec.Vec U32 → Bool → Bool → Usize → alloc.vec.Vec U32 →
      U32 → U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) →
      Usize → Usize → U32 → Bool → nbe.Ty → Usize →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range U32} {en : nbe.Engine} {s st : nbe.V} {n i : U32}
    {check1 : Bool} {st1 : nbe.V} {sn : U32} {ls : nbe.List} {sp : U32}
    {i1 : U32} {v : alloc.vec.Vec U32} {i2 : U32}
    {params indices : Usize} {ctors : alloc.vec.Vec U32} {b b1 : Bool}
    {i3 : Usize} {v1 : alloc.vec.Vec U32} {result i4 : U32} {b2 b3 : Bool}
    {opt : Option (alloc.sync.Arc env.Identity)} {params1 indices1 : Usize} {result1 : U32}
    {prop : Bool} {ty : nbe.Ty} {start : Usize}
    {s1 : Slice expr_ast.Node} {s2 : Slice scope_backend.Meta} {e : env.Environment} {c : synthetic.Context}
    {s3 : Slice expr_ast.Node} {s4 : Slice scope_backend.Meta} {e1 : env.Environment} {c1 : synthetic.Context}
    {s5 : Slice expr_ast.Node} {s6 : Slice scope_backend.Meta} {e2 : env.Environment} {c2 : synthetic.Context}
    {s7 : Slice expr_ast.Node} {s8 : Slice scope_backend.Meta} {e3 : env.Environment} {c3 : synthetic.Context}
    {s9 : Slice expr_ast.Node} {s10 : Slice scope_backend.Meta} {e4 : env.Environment} {c4 : synthetic.Context}
    {a A : CVal} {tc : TyCode} {o : LocalOrigin}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine)},
    Inv W G Δ en →
    ReadsVal (EngineRd en) s a →
    iter.start.val ≤ i.val → iter.end = i →
    TyRep (EngineRd en) ty tc →
    a.Below en.d.val → A.Below en.d.val →
    (∀ k, a.Below k → A.Below k → tc.Below k) →
    o.Allows Δ →
    UsableBy o (G.handles.val s) →
    UsableBy o (tyOrigin W Δ G.handles ty) →
    tyAllows G.handles Δ ty →
    fn iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1 i3 v1 result i4
      b2 b3 opt params1 indices1 result1 prop ty start
      s1 s2 e c s3 s4 e1 c1 s5 s6 e2 c2 s7 s8 e3 c3 s9 s10 e4 c4 = ok out →
    (∀ r en', out = .inl (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ ∃ err, r = .Err err) ∧
    (∀ val en', out = .inr (val, en') →
      ∃ G' τ T0 T2 P, EnginePost W G Δ en en' G' ∧
        ReadsVal (EngineRd en') val τ ∧
        ScopedBy (fun k => a.Below k ∧ A.Below k) τ ∧
        UsableBy o (G'.handles.val val) ∧
        TyEvalEv W G'.locals o tc T0 ∧
        Evidence W G'.locals o (.projFields a n prop iter.start.val i.val T0 T2) ∧
        Evidence W G'.locals o (.whnf T2 P) ∧ IsPi P ∧
        Evidence W G'.locals o (.dom P τ) ∧
        Evidence W G'.locals o (.propGuard prop τ))

def InferClosureSpec (W : World)
    (fn : (nbe.EnvId × U32) → nbe.Engine → Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {c : nbe.EnvId × U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) c.1 σ → σ.Below en.d.val →
    (G.handles.env c.1).Allows Δ →
    fn c en = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles c.1 c.2) (G'.handles.val t) ∧
          ScopedEvidence W G' (evalOrigin W Δ G.handles c.1 c.2) Δ.scope (.infer .full σ c.2 τ)

def InferCompoundClosureFnSpec (W : World)
    (fn : (Bool × nbe.EnvId × U32) → nbe.Engine →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    fn (check1, env1, e) en = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
          (if check1 then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
           else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))

def InferCompoundClosure4Spec (W : World)
    (fn : (nbe.EnvId × Bool × U32) → (nbe.Engine × nbe.V) →
      Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {check1 : Bool} {body : U32} {x : nbe.V}
    {σ : CEnv} {vx : CVal} {o : LocalOrigin}
    {r : core.result.Result U32 nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → ReadsVal (EngineRd en) x vx →
    σ.Below en.d.val → vx.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.env env1) → UsableBy o (G.handles.val x) →
    (HasFree W body → ∃ c, o = .dependent c) →
    fn (env1, check1, body) (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok l =>
        ∃ u bt, (EngineRd en').LvlReads l u ∧
          (if check1 then ScopedEvidence W G' o Δ.scope (.infer .full (σ.push vx) body bt)
           else Evidence W G'.locals o (.infer .io (σ.push vx) body bt)) ∧
          Evidence W G'.locals o (.whnf bt (.sort u))

def CheckArgumentSpec (W : World)
    (fn : nbe.Engine → U32 → nbe.EnvId → U32 → nbe.V → nbe.Ty → Usize →
      Result ((core.result.Result Unit nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {e : U32} {env1 : nbe.EnvId} {a : U32} {dom : nbe.V}
    {fn_type : nbe.Ty} {rem : Usize} {σ : CEnv} {D : CVal} {o : LocalOrigin}
    {r : core.result.Result Unit nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → ReadsVal (EngineRd en) dom D →
    σ.Below en.d.val → D.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.env env1) → UsableBy o (G.handles.val dom) →
    (HasFree W a → ∃ c, o = .dependent c) →
    fn en e env1 a dom fn_type rem = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok () =>
        ∃ ta, ScopedEvidence W G' o Δ.scope (.infer .full σ a ta) ∧
          ConversionEvidence W G'.locals o D ta

def InferCompoundLoop0Spec (W : World)
    (fn : nbe.Engine → Bool → nbe.EnvId → U32 → U32 → Slice U32 → nbe.EnvId → Usize →
      U32 → env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
        (nbe.Engine × U32 × Slice U32 × nbe.EnvId × Usize))) : Prop :=
  ∀ {G Δ} {en : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e head : U32}
    {args : Slice U32} {head_env : nbe.EnvId} {args_len : Usize} {i0 : U32}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {σ σ_h : CEnv} {eHead : U32}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
      (nbe.Engine × U32 × Slice U32 × nbe.EnvId × Usize)},
    Inv W G Δ en →
    EnvRep (EngineRd en) env1 σ → EnvRep (EngineRd en) head_env σ_h →
    σ.Below en.d.val → (∀ k, σ.Below k → σ_h.Below k) →
    (G.handles.env env1).Allows Δ →
    UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env head_env) →
    args_len.val ≤ args.val.length →
    AppChain W eHead (args.val.take args_len.val).reverse e →
    (HasFree W head → HasFree W e) →
    (∀ a ∈ args.val.take args_len.val, HasFree W a → HasFree W e) →
    (∀ Δ' τ, LocalsExtends (G.locals Δ'.context) Δ'.locals → (evalOrigin W Δ G.handles env1 e).Allows Δ' →
      Derives W Δ' (.infer .io σ_h head τ) → Derives W Δ' (.infer .io σ eHead τ)) →
    fn en check1 env1 e head args head_env args_len i0 e1 c1 = ok out →
    (∀ r en', out = .inl (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        match r with
        | .Err _ => True
        | .Ok v =>
          ∃ τ, ReadsVal (EngineRd en') v τ ∧ ScopedBy σ.Below τ ∧
            UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val v) ∧
            Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ)) ∧
    (∀ en' head' args1 head_env' args_len', out = .inr (en', head', args1, head_env', args_len') →
      ∃ G' σ_h' eHead', EnginePost W G Δ en en' G' ∧
        EnvRep (EngineRd en') head_env' σ_h' ∧
        (∀ k, σ.Below k → σ_h'.Below k) ∧
        UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.env head_env') ∧
        AppChain W eHead' args1.val.reverse e ∧
        (HasFree W head' → HasFree W e) ∧
        (∀ a ∈ args1.val, HasFree W a → HasFree W e) ∧
        (∀ Δ' τ, LocalsExtends (G'.locals Δ'.context) Δ'.locals → (evalOrigin W Δ G.handles env1 e).Allows Δ' →
          Derives W Δ' (.infer .io σ_h' head' τ) → Derives W Δ' (.infer .io σ eHead' τ)))

def InferCompoundLoop1Spec (W : World)
    (fn : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) →
      nbe.Engine → Bool → nbe.EnvId → U32 → U32 → Slice U32 → nbe.EnvId → Usize → nbe.Ty →
      U32 → env.Environment → synthetic.Context → Slice U32 →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → synthetic.Context →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
        ((core.result.Result nbe.V nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))}
    {en : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId} {e head : U32} {args : Slice U32}
    {head_env : nbe.EnvId} {args_len : Usize} {t : nbe.Ty} {i0 : U32}
    {e1 : env.Environment} {c1 : synthetic.Context} {args1 : Slice U32}
    {s : Slice expr_ast.Node} {s1 : Slice scope_backend.Meta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {σ : CEnv} {tc : TyCode} {eCur : U32}
    {out : _root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
      ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    (G.handles.env env1).Allows Δ →
    iter.iter.iter.i = 0 →
    AppChain W eCur iter.iter.iter.slice.val.reverse e →
    (∀ a ∈ iter.iter.iter.slice.val, HasFree W a → HasFree W e) →
    TyRep (EngineRd en) t tc →
    (∀ k, σ.Below k → tc.Below k) →
    UsableBy (evalOrigin W Δ G.handles env1 e) (tyOrigin W Δ G.handles t) →
    tyAllows G.handles Δ t →
    fn iter en check1 env1 e head args head_env args_len t i0 e1 c1 args1 s s1 e2 c2 = ok out →
    let (r, en') := match out with | .inl p => p | .inr p => p
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok outV =>
        ∃ τ T0, ReadsVal (EngineRd en') outV τ ∧
          ScopedBy σ.Below τ ∧
          UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val outV) ∧
          TyEvalEv W G'.locals (evalOrigin W Δ G.handles env1 e) tc T0 ∧
          (if check1 then
            ∃ info, G'.scopes Δ.scope = some info ∧
              ∀ Δ', FrameCurrent Δ' G'.locals →
                Δ'.params = info.params → Δ'.scope = Δ.scope →
                Δ'.unsafe_ = info.unsafe_ → Δ'.partial_ = info.partial_ →
                (evalOrigin W Δ G.handles env1 e).Allows Δ' →
                Derives W Δ' (.infer .full σ eCur T0) →
                Derives W Δ' (.infer .full σ e τ)
           else
            ∀ Δ', FrameCurrent Δ' G'.locals →
              (evalOrigin W Δ G.handles env1 e).Allows Δ' →
              Derives W Δ' (.infer .io σ eCur T0) →
              Derives W Δ' (.infer .io σ e τ))

/-! ### 4f. Batch E Component Contracts (Congruence, Signatures/Spines, Binders/Eta/Unit, Main Conversion) -/

/-- Symmetric congruence evidence (mirrors `ConversionEvidence` for `.cong`). -/
def CongruenceEvidence (W : World) (T : LocalTable) (o : LocalOrigin) (a b : CVal) : Prop :=
  ∀ Δ', FrameCurrent Δ' T → o.Allows Δ' → Derives W Δ' (.cong a b) ∨ Derives W Δ' (.cong b a)

/-- Symmetric body-congruence evidence (mirrors `ConversionEvidence` for `.congBody`). -/
def CongruenceBodyEvidence (W : World) (T : LocalTable) (o : LocalOrigin) (a b : CVal) : Prop :=
  ∀ Δ', FrameCurrent Δ' T → o.Allows Δ' → Derives W Δ' (.congBody a b) ∨ Derives W Δ' (.congBody b a)

theorem CongruenceEvidence.mono_locals {W T T' o a b} (hgrow : LocalTable.Grows T T')
    (h : CongruenceEvidence W T o a b) : CongruenceEvidence W T' o a b := by
  intro Δ' hcur hΔ
  have hExt : LocalsExtends (T Δ'.context) Δ'.locals := fun i l hl => by
    rw [hcur i]; exact hgrow Δ'.context i l hl
  rcases h { Δ' with locals := T Δ'.context } (fun _ => rfl) (by cases o <;> exact hΔ) with h1 | h2
  · exact .inl (h1.mono_locals hExt)
  · exact .inr (h2.mono_locals hExt)

theorem CongruenceBodyEvidence.mono_locals {W T T' o a b} (hgrow : LocalTable.Grows T T')
    (h : CongruenceBodyEvidence W T o a b) : CongruenceBodyEvidence W T' o a b := by
  intro Δ' hcur hΔ
  have hExt : LocalsExtends (T Δ'.context) Δ'.locals := fun i l hl => by
    rw [hcur i]; exact hgrow Δ'.context i l hl
  rcases h { Δ' with locals := T Δ'.context } (fun _ => rfl) (by cases o <;> exact hΔ) with h1 | h2
  · exact .inl (h1.mono_locals hExt)
  · exact .inr (h2.mono_locals hExt)

def CongruentSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → U32 →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine × U32)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y budget = ok (r, en', budget') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → CongruenceEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

def CongruentBodySpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → U32 →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine × U32)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y budget = ok (r, en', budget') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → CongruenceBodyEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

def CongruentStepLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.V → nbe.V → U32 →
      nbe.Head → U32 → nbe.Head → U32 → nbe.Head → U32 → nbe.Head → U32 →
      Usize → Usize → Usize →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result Bool nbe.Failure) × nbe.Engine × U32))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {x y : nbe.V} {budget : U32}
    {hx : nbe.Head} {sx : U32} {hy : nbe.Head} {sy : U32}
    {hx1 : nbe.Head} {sx1 : U32} {hy1 : nbe.Head} {sy1 : U32}
    {ax ay len : Usize}
    {e : env.Environment} {c : synthetic.Context} {s : Slice expr_ast.Node}
    {s1 : Slice scope_backend.Meta} {e1 : env.Environment} {c1 : synthetic.Context}
    {xVs yVs : List nbe.V} {xs ys : List CVal} {o : LocalOrigin}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result Bool nbe.Failure) × nbe.Engine × U32)},
    Inv W G Δ en →
    iter.start.val ≤ iter.«end».val →
    iter.«end».val = xs.length → iter.«end».val = ys.length →
    (∀ j < iter.«end».val, en.s.spine_args.val[ax.val + j]? = xVs[j]?) →
    (∀ j < iter.«end».val, en.s.spine_args.val[ay.val + j]? = yVs[j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) xVs xs →
    List.Forall₂ (ReadsVal (EngineRd en)) yVs ys →
    (∀ a ∈ xs, a.Below en.d.val) → (∀ b ∈ ys, b.Below en.d.val) →
    o.Allows Δ →
    (∀ u ∈ xVs, UsableBy o (G.handles.val u)) →
    (∀ u ∈ yVs, UsableBy o (G.handles.val u)) →
    fn iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len e c s s1 e1 c1 = ok out →
    (∀ en' budget', out = .inl (en', budget') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        Evidence W G'.locals o (.congArgs (xs.drop iter.start.val) (ys.drop iter.start.val))) ∧
    (∀ r en' budget', out = .inr (r, en', budget') →
      ∃ G', EnginePost W G Δ en en' G' ∧ (∀ val, r = .Ok val → val = false))

def CongruentStepClosureSpec (W : World)
    (fn : nbe.Engine.congruent_step.closure → (nbe.Engine × nbe.V) →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ {G Δ} {isLam : Bool} {x y xv : nbe.V} {budget : U32} {en en' : nbe.Engine}
    {c' : nbe.Engine.congruent_step.closure} {ax ay vx : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en →
    ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay → ReadsVal (EngineRd en) xv vx →
    (isLam = false → IsPi ax ∧ IsPi ay) →
    ax.Below en.d.val → ay.Below en.d.val → vx.Below en.d.val →
    o.Allows Δ →
    UsableBy o (G.handles.val x) → UsableBy o (G.handles.val y) → UsableBy o (G.handles.val xv) →
    fn (isLam, x, y, budget) (en, xv) = ok (r, en', c') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true →
          if isLam then
            ∃ bx by', Evidence W G'.locals o (.apply ax vx bx) ∧
              Evidence W G'.locals o (.apply ay vx by') ∧
              CongruenceBodyEvidence W G'.locals o bx by'
          else
            ∃ bx by', Evidence W G'.locals o (.inst ax vx bx) ∧
              Evidence W G'.locals o (.inst ay vx by') ∧
              CongruenceEvidence W G'.locals o bx by'

def UnderCongruentStepSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.Engine.congruent_step.closure →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {dom x y : nbe.V} {isLam : Bool} {budget : U32}
    {c' : nbe.Engine.congruent_step.closure} {D ax ay : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en →
    ReadsVal (EngineRd en) dom D → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    (isLam = false → IsPi ax ∧ IsPi ay) →
    D.Below en.d.val → ax.Below en.d.val → ay.Below en.d.val →
    o.Allows Δ →
    UsableBy o (G.handles.val dom) → UsableBy o (G.handles.val x) → UsableBy o (G.handles.val y) →
    fn en dom (isLam, x, y, budget) = ok (r, en', c') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true →
          if isLam then
            ∃ bx by', Evidence W G'.locals o (.apply ax (.rigidVar en.d.val D) bx) ∧
              Evidence W G'.locals o (.apply ay (.rigidVar en.d.val D) by') ∧
              CongruenceBodyEvidence W G'.locals o bx by'
          else
            ∃ bx by', Evidence W G'.locals o (.inst ax (.rigidVar en.d.val D) bx) ∧
              Evidence W G'.locals o (.inst ay (.rigidVar en.d.val D) by') ∧
              CongruenceEvidence W G'.locals o bx by'

def TelescopeSignatureSpec (W : World)
    (fn : nbe.Engine → nbe.V → U32 →
      Result ((core.result.Result nbe.Signature nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {t : nbe.V} {k : U32} {T : CVal}
    {r : core.result.Result nbe.Signature nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) t T → T.Below en.d.val →
    (G.handles.val t).Allows Δ →
    fn en t k = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok sig =>
        ∀ j, j < 64 → sig.argument_props.val.testBit j = true →
          k.val ≤ j ∧ Evidence W G'.locals (G.handles.val t) (.teleArg T k.val j)

def TelescopeSignatureClosureSpec (W : World)
    (fn : nbe.Engine.telescope_signature.closure → (nbe.Engine × nbe.V) →
      Result ((core.result.Result nbe.Signature nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {p x : nbe.V} {k : U32} {en en' : nbe.Engine} {P vx : CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.Signature nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) p P → IsPi P → ReadsVal (EngineRd en) x vx →
    P.Below en.d.val → vx.Below en.d.val →
    o.Allows Δ → UsableBy o (G.handles.val p) → UsableBy o (G.handles.val x) →
    k.val < 64 →
    fn (p, k) (en, x) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok sig =>
        ∃ B, Evidence W G'.locals o (.inst P vx B) ∧
          ∀ j, j < 64 → sig.argument_props.val.testBit j = true →
            k.val + 1 ≤ j ∧ Evidence W G'.locals o (.teleArg B (k.val + 1) j)

def DeclaredSignatureSpec (W : World)
    (fn : nbe.Engine → U32 →
      Result ((core.result.Result nbe.Signature nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32}
    {r : core.result.Result nbe.Signature nbe.Failure},
    Inv W G Δ en →
    fn en n = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok sig =>
        ∀ j, j < 64 → sig.argument_props.val.testBit j = true →
          Evidence W G'.locals .independent (.sigArg n j)

def SignatureSpec (W : World)
    (fn : nbe.Engine → U32 →
      Result ((core.result.Result nbe.Signature nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {n : U32}
    {r : core.result.Result nbe.Signature nbe.Failure},
    Inv W G Δ en →
    fn en n = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok sig =>
        (∀ j, j < 64 → sig.argument_props.val.testBit j = true →
          Evidence W G'.locals .independent (.sigArg n j)) ∧
        (∀ j, j < 64 → sig.absent.val.testBit j = true → AbsentArg W n j)

def StaticProofSpec (W : World)
    (fn : nbe.Engine → nbe.V →
      Result ((core.result.Result (Option Bool) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result (Option Bool) nbe.Failure},
    Inv W G Δ en → fn en v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G'

def ProofIrrelevantSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result (Option Bool) nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result (Option Bool) nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok opt =>
        opt = some true →
          ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

def ConvSpinesLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.V → nbe.V → U32 → U32 →
      Usize → Usize → Usize → Usize → U64 →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {x y : nbe.V}
    {sx sy : U32} {ax lenx ay leny : Usize} {ignorable : U64}
    {e1 : env.Environment} {c : synthetic.Context} {s : Slice expr_ast.Node}
    {s1 : Slice scope_backend.Meta} {e2 : env.Environment} {c1 : synthetic.Context}
    {hx : CHead} {xVs yVs : List nbe.V} {xs ys : List CVal} {o : LocalOrigin}
    {out : _root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    iter.start.val ≤ iter.«end».val →
    iter.«end».val = xs.length → iter.«end».val = ys.length →
    (∀ j < iter.«end».val, en.s.spine_args.val[ax.val + j]? = xVs[j]?) →
    (∀ j < iter.«end».val, en.s.spine_args.val[ay.val + j]? = yVs[j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) xVs xs →
    List.Forall₂ (ReadsVal (EngineRd en)) yVs ys →
    (∀ a ∈ xs, a.Below en.d.val) → (∀ b ∈ ys, b.Below en.d.val) →
    o.Allows Δ →
    (∀ u ∈ xVs, UsableBy o (G.handles.val u)) →
    (∀ u ∈ yVs, UsableBy o (G.handles.val u)) →
    (∀ j, j < 64 → ignorable.val.testBit j = true →
      ∃ n us cls, hx = .const n us cls ∧
        (Evidence W G.locals .independent (.sigArg n j) ∨ AbsentArg W n j)) →
    fn iter en x y sx sy ax lenx ay leny ignorable e1 c s s1 e2 c1 = ok out →
    (∀ en', out = .inl en' →
      ∃ G', EnginePost W G Δ en en' G' ∧
        ∀ Δ', LocalsExtends (G'.locals Δ'.context) Δ'.locals → o.Allows Δ' →
          Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
          Derives W Δ' (.spines hx xs ys)) ∧
    (∀ r en', out = .inr (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ (∀ val, r = .Ok val → val = false))

def ConvSpinesSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {hx hy : CHead} {xs ys : List CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en →
    ReadsVal (EngineRd en) x (.neutral hx xs) → ReadsVal (EngineRd en) y (.neutral hy ys) →
    (CVal.neutral hx xs).Below en.d.val → (CVal.neutral hy ys).Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → Evidence W G'.locals ((G.handles.val x).join (G.handles.val y)) (.spines hx xs ys)

abbrev ProbeSpinesErrRet :=
  (core.result.Result Bool nbe.Failure) × term.Terms × (Slice expr_ast.Node) ×
  (Slice scope_backend.Meta) × env.Environment × synthetic.Context × nbe.Store ×
  (alloc.vec.Vec U32) × (alloc.vec.Vec (U32 × (Option U32))) ×
  (alloc.vec.Vec (U32 × U32)) × (table.Table nbe.V) × (table.Table nbe.V) ×
  (alloc.vec.Vec (Option nbe.V)) × U32 × Bool × nbe.Known × (Option Bool) × Bool ×
  U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission × Bool × U32 ×
  (alloc.vec.Vec nbe.reduction.Evaluation) × Bool

def probeSpinesErrEngine (t : ProbeSpinesErrRet) : nbe.Engine :=
  let (_, t1, s4, s5, e, c, s6, v3, v4, v5, t2, t3, v6, i2, b1, k, o, b2, i3, i4, i5, b3, a, b4, i6, v7, b5) := t
  { t := t1, nodes := s4, «meta» := s5, env := e, context := c, s := s6,
    params := v3, locals := v4, local_binders := v5, local_infer := t2, local_eval := t3,
    local_values := v6, scope := i2, unsafe_ := b1, known := k,
    string_expansion_supported := o, eager := b2, d := i3, depth := i4, depth_limit := i5,
    budget := b3, admission := a, in_whnf := b4, first_trial_env := i6, trial_evals := v7,
    probe := none, aborted := b5 }

def ProbeSpinesLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.V → nbe.V → U32 → U32 →
      Usize → Usize → Usize → Usize → U64 → Bool →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum (Bool × nbe.Engine) ProbeSpinesErrRet)) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {x y : nbe.V}
    {sx sy : U32} {ax lenx ay leny : Usize} {ignorable : U64} {decided : Bool}
    {e1 : env.Environment} {c : synthetic.Context} {s : Slice expr_ast.Node}
    {s1 : Slice scope_backend.Meta} {e2 : env.Environment} {c1 : synthetic.Context}
    {hx : CHead} {xVs yVs : List nbe.V} {xs ys : List CVal} {o : LocalOrigin}
    {out : _root_.Sum (Bool × nbe.Engine) ProbeSpinesErrRet},
    Inv W G Δ en →
    iter.start.val ≤ iter.«end».val →
    iter.«end».val = xs.length → iter.«end».val = ys.length →
    (∀ j < iter.«end».val, en.s.spine_args.val[ax.val + j]? = xVs[j]?) →
    (∀ j < iter.«end».val, en.s.spine_args.val[ay.val + j]? = yVs[j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) xVs xs →
    List.Forall₂ (ReadsVal (EngineRd en)) yVs ys →
    (∀ a ∈ xs, a.Below en.d.val) → (∀ b ∈ ys, b.Below en.d.val) →
    o.Allows Δ →
    (∀ u ∈ xVs, UsableBy o (G.handles.val u)) →
    (∀ u ∈ yVs, UsableBy o (G.handles.val u)) →
    (∀ j, j < 64 → ignorable.val.testBit j = true →
      ∃ n us cls, hx = .const n us cls ∧
        (Evidence W G.locals .independent (.sigArg n j) ∨ AbsentArg W n j)) →
    fn iter en x y sx sy ax lenx ay leny ignorable decided e1 c s s1 e2 c1 = ok out →
    (∀ b en', out = .inl (b, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        (b = true → decided = true ∧
          ∀ Δ', LocalsExtends (G'.locals Δ'.context) Δ'.locals → o.Allows Δ' →
            Derives W Δ' (.spines hx (xs.take iter.start.val) (ys.take iter.start.val)) →
            Derives W Δ' (.spines hx xs ys))) ∧
    (∀ t, out = .inr t →
      ∃ G', EnginePost W G Δ en (probeSpinesErrEngine t) G' ∧ (∀ val, t.1 = .Ok val → val = false))

def ConvPisLoopSpec (W : World)
    (fn : nbe.V → nbe.V → nbe.Engine → U32 →
      Result ((core.result.Result Bool nbe.Failure) × nbe.V × nbe.V × nbe.Engine)) : Prop :=
  ∀ {G Δ} {v v1 v' v1' : nbe.V} {en en' : nbe.Engine} {i : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v ax → ReadsVal (EngineRd en) v1 ay →
    IsPi ax → IsPi ay → ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val v1).Allows Δ →
    fn v v1 en i = ok (r, v', v1', en') →
    ∃ G', EnginePost W G Δ en { en' with d := en.d } G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val v).join (G.handles.val v1)) ax ay

def ConvPisClosureSpec (W : World)
    (fn : nbe.Engine.conv_pis.closure → Unit →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine.conv_pis.closure ×
        (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) ×
        (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) ×
        (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure))) : Prop :=
  ∀ {G Δ} {v v1 : nbe.V} {en : nbe.Engine} {i : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure} {c' : nbe.Engine.conv_pis.closure}
    {b0 b1 b2 : nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure},
    Inv W G Δ en → ReadsVal (EngineRd en) v ax → ReadsVal (EngineRd en) v1 ay →
    IsPi ax → IsPi ay → ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val v1).Allows Δ →
    fn (v, v1, en, i) () = ok (r, c', b0, b1, b2) →
    (∀ c1, (b2 c1).2.2.1 = c1.2.2.1) ∧
    ∃ G', EnginePost W G Δ en { c'.2.2.1 with d := en.d } G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val v).join (G.handles.val v1)) ax ay

def ConvPisSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    IsPi ax → IsPi ay → ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

def BodyTypeSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {lam v : nbe.V} {d b : U32} {σ : CEnv} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) lam (.lam d σ b) → ReadsVal (EngineRd en) v a →
    (CVal.lam d σ b).Below en.d.val → a.Below en.d.val →
    (G.handles.val lam).Allows Δ → (G.handles.val v).Allows Δ →
    fn en lam v = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok ty =>
        ∃ τ, ReadsVal (EngineRd en') ty τ ∧
          ScopedBy (fun k => (CVal.lam d σ b).Below k ∧ a.Below k) τ ∧
          UsableBy ((G.handles.val lam).join (G.handles.val v)) (G'.handles.val ty) ∧
          ScopedEvidence W G' ((G.handles.val lam).join (G.handles.val v)) Δ.scope
            (.infer .full (σ.push a) b τ)

def ConvLambdasLoopSpec (W : World)
    (fn : nbe.V → nbe.V → nbe.Engine → U32 →
      Result ((core.result.Result Bool nbe.Failure) × nbe.V × nbe.V × nbe.Engine)) : Prop :=
  ∀ {G Δ} {v v1 v' v1' : nbe.V} {en en' : nbe.Engine} {i : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) v ax → ReadsVal (EngineRd en) v1 ay →
    IsLam ax → IsLam ay → ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val v1).Allows Δ →
    fn v v1 en i = ok (r, v', v1', en') →
    ∃ G', EnginePost W G Δ en { en' with d := en.d } G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val v).join (G.handles.val v1)) ax ay

def ConvLambdasClosureSpec (W : World)
    (fn : nbe.Engine.conv_lambdas.closure → Unit →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine.conv_lambdas.closure ×
        (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) ×
        (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) ×
        (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure))) : Prop :=
  ∀ {G Δ} {v v1 : nbe.V} {en : nbe.Engine} {i : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure} {c' : nbe.Engine.conv_lambdas.closure}
    {b0 b1 b2 : nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure},
    Inv W G Δ en → ReadsVal (EngineRd en) v ax → ReadsVal (EngineRd en) v1 ay →
    IsLam ax → IsLam ay → ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val v1).Allows Δ →
    fn (v, v1, en, i) () = ok (r, c', b0, b1, b2) →
    (∀ c1, (b2 c1).2.2.1 = c1.2.2.1) ∧
    ∃ G', EnginePost W G Δ en { c'.2.2.1 with d := en.d } G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val v).join (G.handles.val v1)) ax ay

def ConvLambdasSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    IsLam ax → IsLam ay → ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok b =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

def ConvEtaClosureSpec (W : World)
    (fn : nbe.Engine.conv_eta.closure → (nbe.Engine × nbe.V) →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {lam other xv : nbe.V} {en en' : nbe.Engine}
    {d b : U32} {σ : CEnv} {h : CHead} {args : List CVal} {vx : CVal} {o : LocalOrigin}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en →
    ReadsVal (EngineRd en) lam (.lam d σ b) →
    ReadsVal (EngineRd en) other (.neutral h args) →
    ReadsVal (EngineRd en) xv vx →
    (CVal.lam d σ b).Below en.d.val → (CVal.neutral h args).Below en.d.val → vx.Below en.d.val →
    o.Allows Δ →
    UsableBy o (G.handles.val lam) → UsableBy o (G.handles.val other) → UsableBy o (G.handles.val xv) →
    fn (lam, other) (en, xv) = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok bRes =>
        bRes = true →
          ∃ bl bo tl tb,
            Evidence W G'.locals o (.apply (.lam d σ b) vx bl) ∧
            Evidence W G'.locals o (.apply (.neutral h args) vx bo) ∧
            ScopedEvidence W G' o Δ.scope (.infer .full (σ.push vx) b tl) ∧
            ScopedEvidence W G' o Δ.scope (.vtype .full bo tb) ∧
            ConversionEvidence W G'.locals o tl tb ∧
            ConversionEvidence W G'.locals o bl bo

def ConvEtaSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result Bool nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {lam other : nbe.V}
    {d b : U32} {σ : CEnv} {h : CHead} {args : List CVal}
    {r : core.result.Result Bool nbe.Failure},
    Inv W G Δ en →
    ReadsVal (EngineRd en) lam (.lam d σ b) →
    ReadsVal (EngineRd en) other (.neutral h args) →
    (CVal.lam d σ b).Below en.d.val → (CVal.neutral h args).Below en.d.val →
    (G.handles.val lam).Allows Δ → (G.handles.val other).Allows Δ →
    fn en lam other = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok bRes =>
        bRes = true →
          ConversionEvidence W G'.locals ((G.handles.val lam).join (G.handles.val other))
            (.lam d σ b) (.neutral h args)

def ConvStructureEtaLoopSpec (W : World)
    (fn : core.ops.range.Range Usize → nbe.Engine → nbe.V → nbe.V → U32 → U32 → U32 →
      Usize → Usize → nbe.V → nbe.V → Usize →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → synthetic.Context →
      Result (_root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {x y : nbe.V}
    {c sp induct : U32} {params fields : Usize} {tx ty : nbe.V} {start : Usize}
    {e : env.Environment} {c1 : synthetic.Context} {s : Slice expr_ast.Node}
    {s1 : Slice scope_backend.Meta} {e1 : env.Environment} {c2 : synthetic.Context}
    {s2 : Slice expr_ast.Node} {s3 : Slice scope_backend.Meta} {e2 : env.Environment}
    {c3 : synthetic.Context} {s4 : Slice expr_ast.Node} {s5 : Slice scope_backend.Meta}
    {e3 : env.Environment} {c4 : synthetic.Context}
    {ax : CVal} {yVs : List nbe.V} {yargs : List CVal} {o : LocalOrigin}
    {out : _root_.Sum nbe.Engine ((core.result.Result Bool nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    ReadsVal (EngineRd en) x ax → ax.Below en.d.val →
    iter.start.val ≤ fields.val → iter.«end» = fields → fields.val ≤ 2 ^ 32 →
    params.val + fields.val = yargs.length →
    (∀ j < fields.val, en.s.spine_args.val[start.val + params.val + j]? = yVs[params.val + j]?) →
    List.Forall₂ (ReadsVal (EngineRd en)) yVs yargs →
    (∀ a ∈ yargs, a.Below en.d.val) →
    o.Allows Δ →
    UsableBy o (G.handles.val x) →
    (∀ u ∈ yVs, UsableBy o (G.handles.val u)) →
    fn iter en x y c sp induct params fields tx ty start
      e c1 s s1 e1 c2 s2 s3 e2 c3 s4 s5 e3 c4 = ok out →
    (∀ en', out = .inl en' →
      ∃ G', EnginePost W G Δ en en' G' ∧
        Evidence W G'.locals o (.etaConvFields ax induct iter.start.val (yargs.drop (params.val + iter.start.val)))) ∧
    (∀ r en', out = .inr (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ (∀ val, r = .Ok val → val = false))

def ConvStepSpec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V →
      Result ((core.result.Result nbe.Step nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result nbe.Step nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn en x y = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok (.Done b) =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay
      | .Ok (.Next a b) =>
        ∃ va vb, ReadsVal (EngineRd en') a va ∧ ReadsVal (EngineRd en') b vb ∧
          va.Below en'.d.val ∧ vb.Below en'.d.val ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G'.handles.val a) ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G'.handles.val b) ∧
          ∀ Δ', LocalsExtends (G'.locals Δ'.context) Δ'.locals →
            ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
            (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
            (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))

def ConvClosureSpec (W : World)
    (fn : nbe.Engine.conv.closure → nbe.Engine →
      Result ((core.result.Result nbe.Step nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result nbe.Step nbe.Failure},
    Inv W G Δ en → ReadsVal (EngineRd en) x ax → ReadsVal (EngineRd en) y ay →
    ax.Below en.d.val → ay.Below en.d.val →
    (G.handles.val x).Allows Δ → (G.handles.val y).Allows Δ →
    fn (x, y) en = ok (r, en') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err _ => True
      | .Ok (.Done b) =>
        b = true → ConversionEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay
      | .Ok (.Next a b) =>
        ∃ va vb, ReadsVal (EngineRd en') a va ∧ ReadsVal (EngineRd en') b vb ∧
          va.Below en'.d.val ∧ vb.Below en'.d.val ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G'.handles.val a) ∧
          UsableBy ((G.handles.val x).join (G.handles.val y)) (G'.handles.val b) ∧
          ∀ Δ', LocalsExtends (G'.locals Δ'.context) Δ'.locals →
            ((G.handles.val x).join (G.handles.val y)).Allows Δ' →
            (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va)) →
            (Derives W Δ' (.conv ax ay) ∨ Derives W Δ' (.conv ay ax))

def ConvLoop0Spec (W : World)
    (fn : nbe.Engine → nbe.V → nbe.V → nbe.V → nbe.V →
      smallvec.SmallVec (Array U64 4#usize) U64 → Usize →
      env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.Engine × nbe.V × nbe.V ×
        (smallvec.SmallVec (Array U64 4#usize) U64) × Bool)
        ((core.result.Result Bool nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G Δ} {en : nbe.Engine} {x y x1 y1 : nbe.V}
    {visited : smallvec.SmallVec (Array U64 4#usize) U64} {eager : Usize}
    {e : env.Environment} {c : synthetic.Context} {ax1 ay1 : CVal}
    {out : _root_.Sum (nbe.Engine × nbe.V × nbe.V ×
      (smallvec.SmallVec (Array U64 4#usize) U64) × Bool)
      ((core.result.Result Bool nbe.Failure) × nbe.Engine)},
    Inv W G Δ en →
    ReadsVal (EngineRd en) x1 ax1 → ReadsVal (EngineRd en) y1 ay1 →
    ax1.Below en.d.val → ay1.Below en.d.val →
    (G.handles.val x1).Allows Δ → (G.handles.val y1).Allows Δ →
    (∀ key ∈ visited.data.val,
      ∃ (vx vy : nbe.V) (va vb : CVal),
        key.val = vx.val * 2 ^ 32 + vy.val ∧
        ReadsVal (EngineRd en) vx va ∧ ReadsVal (EngineRd en) vy vb ∧
        UsableBy ((G.handles.val vx).join (G.handles.val vy))
          ((G.handles.val x1).join (G.handles.val y1)) ∧
        ∀ Δ', LocalsExtends (G.locals Δ'.context) Δ'.locals →
          ((G.handles.val vx).join (G.handles.val vy)).Allows Δ' →
          (Derives W Δ' (.conv ax1 ay1) ∨ Derives W Δ' (.conv ay1 ax1)) →
          (Derives W Δ' (.conv va vb) ∨ Derives W Δ' (.conv vb va))) →
    fn en x y x1 y1 visited eager e c = ok out →
    (∀ en' xf yf visited' verdict, out = .inl (en', xf, yf, visited', verdict) →
      ∃ G', EnginePost W G Δ en en' G' ∧
        (verdict = true →
          ConversionEvidence W G'.locals ((G.handles.val x1).join (G.handles.val y1)) ax1 ay1 ∧
          ∀ key ∈ visited'.data.val,
            ∃ (vx vy : nbe.V) (va vb : CVal),
              key.val = vx.val * 2 ^ 32 + vy.val ∧
              ReadsVal (EngineRd en') vx va ∧ ReadsVal (EngineRd en') vy vb ∧
              ConversionEvidence W G'.locals ((G'.handles.val vx).join (G'.handles.val vy)) va vb)) ∧
    (∀ r en', out = .inr (r, en') →
      ∃ G', EnginePost W G Δ en en' G' ∧ (∀ val, r = .Ok val → val = false))

/-! ### 5. Simultaneous `CoreContract` and Admissibility on `Proof.Core` -/

/-- Contract for `scoped_eval` (called only from `eval_memo` on free-variable-free expressions). -/
def ScopedEvalSpec (W : World)
    (fn : nbe.Engine → nbe.EnvId → U32 →
      Result ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv W G Δ en → EnvRep (EngineRd en) env1 σ → σ.Below en.d.val →
    ¬ HasFree W e → (G.handles.env env1).Allows Δ →
    fn en env1 e = ok (r, en') →
    EvalResult W G Δ en en' env1 e σ r

/-- Combined contract for the `Proof.Core` components covered across physical gate + Batches A–C
plus their direct in-block callees. Every component satisfies uniform `EnginePost` on both
`Ok` and `Err` exits. -/
structure CoreContract (W : World) (fs : Proof.Core.Functions) : Prop where
  eval : EvalFnSpec W (Proof.Core.eval fs)
  eval_leaf : EvalFnSpec W (Proof.Core.eval_leaf fs)
  eval_memo : EvalFnSpec W (Proof.Core.eval_memo fs)
  eval_memo_c0 : EvalClosureSpec W (Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  eval_memo_c1 : EvalClosureSpec W (Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  eval_memo_c2 : EvalClosureSpec W (Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  eval_compound : EvalFnSpec W (Proof.Core.eval_compound fs)
  scoped_eval : ScopedEvalSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval fs)
  scoped_eval_c : EvalClosureSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs)
  eval_let_loop : EvalLetLoopSpec W (Proof.Core.eval_let_loop fs)
  eval_let : EvalLetSpec W (Proof.Core.eval_let fs)
  eval_lam_args_loop : EvalLamArgsLoopSpec W (Proof.Core.eval_lam_args_loop fs)
  eval_lam_args : EvalLamArgsSpec W (Proof.Core.eval_lam_args fs)
  eval_app : EvalFnSpec W (Proof.Core.eval_app fs)
  eval_app_loop3 : EvalAppLoop3Spec W (Proof.Core.eval_app_loop3 fs)
  eval_app_loop4 : EvalAppLoop4Spec W (Proof.Core.eval_app_loop4 fs)
  eval_app_loop5 : EvalAppLoop5Spec W (Proof.Core.eval_app_loop5 fs)
  eval_app_loop6 : EvalAppLoop6Spec W (Proof.Core.eval_app_loop6 fs)
  eval_app_loop0 : EvalAppLoopSpec W (Proof.Core.eval_app_loop0 fs)
  eval_app_loop0_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop0_loop0 fs)
  eval_app_loop0_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop0_loop1 fs)
  eval_app_loop0_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop0_loop2 fs)
  eval_app_loop1 : EvalAppLoopSpec W (Proof.Core.eval_app_loop1 fs)
  eval_app_loop1_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop1_loop0 fs)
  eval_app_loop1_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop1_loop1 fs)
  eval_app_loop1_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop1_loop2 fs)
  eval_app_loop2 : EvalAppLoopSpec W (Proof.Core.eval_app_loop2 fs)
  eval_app_loop2_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop2_loop0 fs)
  eval_app_loop2_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop2_loop1 fs)
  eval_app_loop2_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop2_loop2 fs)
  eval_app_loop7 : EvalAppLoopSpec W (Proof.Core.eval_app_loop7 fs)
  eval_app_loop7_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop7_loop0 fs)
  eval_app_loop7_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop7_loop1 fs)
  eval_app_loop7_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop7_loop2 fs)
  eval_app_loop8 : EvalAppLoopSpec W (Proof.Core.eval_app_loop8 fs)
  eval_app_loop8_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop8_loop0 fs)
  eval_app_loop8_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop8_loop1 fs)
  eval_app_loop8_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop8_loop2 fs)
  eval_app_loop9 : EvalAppLoopSpec W (Proof.Core.eval_app_loop9 fs)
  eval_app_loop9_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop9_loop0 fs)
  eval_app_loop9_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop9_loop1 fs)
  eval_app_loop9_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop9_loop2 fs)
  eval_app_loop10 : EvalAppLoopSpec W (Proof.Core.eval_app_loop10 fs)
  eval_app_loop10_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop10_loop0 fs)
  eval_app_loop10_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop10_loop1 fs)
  eval_app_loop10_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop10_loop2 fs)
  eval_app_loop11 : EvalAppLoopSpec W (Proof.Core.eval_app_loop11 fs)
  eval_app_loop11_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop11_loop0 fs)
  eval_app_loop11_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop11_loop1 fs)
  eval_app_loop11_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop11_loop2 fs)
  eval_app_loop12 : EvalAppLoopSpec W (Proof.Core.eval_app_loop12 fs)
  eval_app_loop12_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop12_loop0 fs)
  eval_app_loop12_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop12_loop1 fs)
  eval_app_loop12_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop12_loop2 fs)
  eval_app_loop13 : EvalAppLoopSpec W (Proof.Core.eval_app_loop13 fs)
  eval_app_loop13_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop13_loop0 fs)
  eval_app_loop13_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop13_loop1 fs)
  eval_app_loop13_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop13_loop2 fs)
  local_ : LocalSpec W (Proof.Core.local fs)
  apply : ApplySpec W (Proof.Core.apply fs)
  apply_many_loop : ApplyManyLoopSpec W (Proof.Core.apply_many_loop fs)
  apply_many : ApplyManySpec W (Proof.Core.apply_many fs)
  apply_spine : ApplySpineSpec W (Proof.Core.apply_spine fs)
  project : ProjectSpec W (Proof.Core.project fs)
  string_constructor : StringCtorSpec W (Proof.Core.string_constructor fs)
  checked_type : CheckedTypeSpec W (Proof.Core.checked_type fs)
  projection_type : ProjTypeSpec W (Proof.Core.projection_type fs)
  step : StepSpec W (Proof.Core.step fs)
  step_c : StepClosureSpec W (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once fs)
  unfold : UnfoldSpec W (Proof.Core.unfold fs)
  iota : IotaSpec W (Proof.Core.iota fs)
  quot : QuotSpec W (Proof.Core.quot fs)
  whnf : WhnfSpec W (Proof.Core.whnf fs)
  observe_whnf : ObserveWhnfSpec W (Proof.Core.observe_whnf fs)
  whnf_walk : NeutralWhnfSpec W (Proof.Core.whnf_walk fs)
  whnf_walk_loop0 : WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_loop0 fs)
  scoped_whnf : NeutralWhnfSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf fs)
  lam_domain : LamDomainSpec W (Proof.Core.lam_domain fs)
  ty_value : TyValueSpec W (Proof.Core.ty_value fs)
  ty_pi : TyPiSpec W (Proof.Core.ty_pi fs)
  pi_domain : PiDomainSpec W (Proof.Core.pi_domain fs)
  pi_apply : PiApplySpec W (Proof.Core.pi_apply fs)
  instantiate : InstantiateSpec W (Proof.Core.instantiate fs)
  const_type : ConstTypeSpec W (Proof.Core.const_type fs)
  head_type : HeadTypeSpec W (Proof.Core.head_type fs)
  value_type : ValueTypeSpec W (Proof.Core.value_type fs)
  value_type_c : ValueTypeClosureSpec W (Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  spine_type : SpineTypeSpec W (Proof.Core.spine_type fs)
  string_type : StringTypeSpec W (Proof.Core.string_type fs)
  infer : InferSpec W (Proof.Core.infer fs)
  value_sort_level : ValueSortLevelSpec W (Proof.Core.value_sort_level fs)
  source_sort_level : SourceSortLevelSpec W (Proof.Core.source_sort_level fs)
  sort_level : SortLevelSpec W (Proof.Core.sort_level fs)
  type_level : TypeLevelSpec W (Proof.Core.type_level fs)
  type_level_c : TypeLevelClosureSpec W (Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs)
  type_level_cc : TypeLevelInnerClosureSpec W (Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs)
  is_prop_type : IsPropTypeSpec W (Proof.Core.is_prop_type fs)
  is_prop_type_c : IsPropTypeClosureSpec W (Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once fs)
  is_prop_type_cc : IsPropTypeInnerClosureSpec W (Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs)
  make_local : LocalSpec W (Proof.Core.make_local fs)
  string_list_loop : StringListLoopSpec W (Proof.Core.string_list_loop fs)
  string_list : StringListSpec W (Proof.Core.string_list fs)
  as_nat : AsNatSpec W (Proof.Core.as_nat fs)
  nat_from_whnf_loop : NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop fs)
  nat_from_whnf : AsNatSpec W (Proof.Core.nat_from_whnf fs)
  delta_step : DeltaStepSpec W (Proof.Core.delta_step fs)
  delta_step_c : DeltaStepClosureSpec W (Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs)
  definition : DefinitionSpec W (Proof.Core.definition fs)
  unfold_body : UnfoldBodySpec W (Proof.Core.unfold_body fs)
  native_arithmetic : NativeArithmeticSpec W (Proof.Core.native_arithmetic fs)
  increment_operand_loop : IncrementOperandLoopSpec W (Proof.Core.increment_operand_loop fs)
  increment_operand : IncrementOperandSpec W (Proof.Core.increment_operand fs)
  conv_types : ConvTypesSpec W (Proof.Core.conv_types fs)
  k_constructor : KConstructorSpec W (Proof.Core.k_constructor fs)
  structure_eta_loop : StructureEtaLoopSpec W (Proof.Core.structure_eta_loop fs)
  structure_eta : StructureEtaSpec W (Proof.Core.structure_eta fs)
  proof_only_structure_loop : ProofOnlyLoopSpec W (Proof.Core.proof_only_structure_loop fs)
  proof_only_structure : ProofOnlySpec W (Proof.Core.proof_only_structure fs)
  fields_are_proofs : FieldsAreProofsSpec W (Proof.Core.fields_are_proofs fs)
  fields_are_proofs_c : FieldsAreProofsClosureSpec W (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs)
  major_premise_loop : MajorPremiseLoopSpec W (Proof.Core.major_premise_loop fs)
  major_premise : MajorPremiseSpec W (Proof.Core.major_premise fs)
  constructor_of_family_loop : ConstructorOfFamilyLoopSpec W (Proof.Core.constructor_of_family_loop fs)
  constructor_of_family : ConstructorOfFamilySpec W (Proof.Core.constructor_of_family fs)
  same_family_instance_loop : SameFamilyLoopSpec W (Proof.Core.same_family_instance_loop fs)
  same_family_instance : SameFamilySpec W (Proof.Core.same_family_instance fs)
  spine_type_loop : SpineTypeLoopSpec W (Proof.Core.spine_type_loop fs)
  checked_head_type : CheckedHeadTypeSpec W (Proof.Core.checked_head_type fs)
  checked_type_c : CheckedTypeClosureSpec W (Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs)
  checked_type_cc0 : UnderInferFullClosureSpec W (Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs)
  checked_type_cc1 : CheckedTypeClosure1Spec W (Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once fs)
  checked_type_cc2 : CheckedTypeClosure2Spec W (Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs)
  projection_type_loop0 : ProjTypeLoop0Spec W (Proof.Core.projection_type_loop0 fs)
  projection_type_loop0_0 : ProjTypeLoop0Loop0Spec W (Proof.Core.projection_type_loop0_loop0 fs)
  infer_c : InferClosureSpec W (Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  infer_c1 : InferCompoundClosureFnSpec W (Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs)
  infer_c2 : InferCompoundClosureFnSpec W (Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs)
  infer_compound_loop0 : InferCompoundLoop0Spec W (Proof.Core.infer_compound_loop0 fs)
  infer_compound_loop1 : InferCompoundLoop1Spec W (Proof.Core.infer_compound_loop1 fs)
  infer_compound : InferSpec W (Proof.Core.infer_compound fs)
  infer_compound_c : UnderInferFullClosureSpec W (Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs)
  infer_compound_c2 : UnderInferFullClosureSpec W (Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs)
  infer_compound_c4 : InferCompoundClosure4Spec W (Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once fs)
  check_argument : CheckArgumentSpec W (Proof.Core.check_argument fs)
  under_congruent_step : UnderCongruentStepSpec W (Proof.Core.under01Boolcongruent_stepclosure fs)
  congruent : CongruentSpec W (Proof.Core.congruent fs)
  congruent_body : CongruentBodySpec W (Proof.Core.congruent_body fs)
  congruent_step_loop : CongruentStepLoopSpec W (Proof.Core.congruent_step_loop fs)
  congruent_step : CongruentBodySpec W (Proof.Core.congruent_step fs)
  congruent_step_c : CongruentStepClosureSpec W (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once fs)
  telescope_signature_c : TelescopeSignatureClosureSpec W (Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs)
  telescope_signature : TelescopeSignatureSpec W (Proof.Core.telescope_signature fs)
  declared_signature : DeclaredSignatureSpec W (Proof.Core.declared_signature fs)
  signature : SignatureSpec W (Proof.Core.signature fs)
  static_proof : StaticProofSpec W (Proof.Core.static_proof fs)
  proof_irrelevant : ProofIrrelevantSpec W (Proof.Core.proof_irrelevant fs)
  conv_spines_loop : ConvSpinesLoopSpec W (Proof.Core.conv_spines_loop fs)
  conv_spines : ConvSpinesSpec W (Proof.Core.conv_spines fs)
  probe_spines_loop : ProbeSpinesLoopSpec W (Proof.Core.probe_spines_loop fs)
  probe_spines : ConvSpinesSpec W (Proof.Core.probe_spines fs)
  conv_pis_loop : ConvPisLoopSpec W (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop fs)
  conv_pis_c : ConvPisClosureSpec W (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut fs)
  conv_pis : ConvPisSpec W (Proof.Core.conv_pis fs)
  body_type : BodyTypeSpec W (Proof.Core.body_type fs)
  conv_lambdas_loop : ConvLambdasLoopSpec W (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop fs)
  conv_lambdas_c : ConvLambdasClosureSpec W (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut fs)
  conv_lambdas : ConvLambdasSpec W (Proof.Core.conv_lambdas fs)
  conv_eta_c : ConvEtaClosureSpec W (Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs)
  conv_eta : ConvEtaSpec W (Proof.Core.conv_eta fs)
  conv_structure_eta_loop : ConvStructureEtaLoopSpec W (Proof.Core.conv_structure_eta_loop fs)
  conv_structure_eta : ConvTypesSpec W (Proof.Core.conv_structure_eta fs)
  conv_unit : ConvTypesSpec W (Proof.Core.conv_unit fs)
  conv_cold : ConvStepSpec W (Proof.Core.conv_cold fs)
  conv_delta : ConvStepSpec W (Proof.Core.conv_delta fs)
  conv_step : ConvStepSpec W (Proof.Core.conv_step fs)
  conv_c : ConvClosureSpec W (Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs)
  conv_loop0 : ConvLoop0Spec W (Proof.Core.conv_loop0 fs)
  conv : ConvTypesSpec W (Proof.Core.conv fs)

private theorem EvalFnSpec_adm (W : World) : Lean.Order.admissible (EvalFnSpec W) := by
  unfold EvalFnSpec; admissible_call_eq_ok
private theorem EvalClosureSpec_adm (W : World) : Lean.Order.admissible (EvalClosureSpec W) := by
  unfold EvalClosureSpec; admissible_call_eq_ok
private theorem EvalLetLoopSpec_adm (W : World) : Lean.Order.admissible (EvalLetLoopSpec W) := by
  unfold EvalLetLoopSpec; admissible_call_eq_ok
private theorem EvalLetSpec_adm (W : World) : Lean.Order.admissible (EvalLetSpec W) := by
  unfold EvalLetSpec; admissible_call_eq_ok
private theorem EvalLamArgsLoopSpec_adm (W : World) : Lean.Order.admissible (EvalLamArgsLoopSpec W) := by
  unfold EvalLamArgsLoopSpec; admissible_call_eq_ok
private theorem EvalLamArgsSpec_adm (W : World) : Lean.Order.admissible (EvalLamArgsSpec W) := by
  unfold EvalLamArgsSpec; admissible_call_eq_ok
local macro "mk_ccpo" : tactic =>
  `(tactic| repeat (first | refine @Lean.Order.instCCPOPi _ _ (fun _ => ?_) | exact inferInstance))

private theorem ScopedEvalSpec_adm (W : World) : Lean.Order.admissible (ScopedEvalSpec W) := by
  unfold ScopedEvalSpec; admissible_call_eq_ok
private theorem EvalAppLoop3Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppLoop3Spec W) := by
  unfold EvalAppLoop3Spec; admissible_call_eq_ok
private theorem EvalAppLoop4Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppLoop4Spec W) := by
  unfold EvalAppLoop4Spec; admissible_call_eq_ok
private theorem EvalAppLoop5Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppLoop5Spec W) := by
  unfold EvalAppLoop5Spec; admissible_call_eq_ok
private theorem EvalAppLoop6Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppLoop6Spec W) := by
  unfold EvalAppLoop6Spec; admissible_call_eq_ok
private theorem EvalAppLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppLoopSpec W) := by
  unfold EvalAppLoopSpec; admissible_call_eq_ok
private theorem EvalAppInner0Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppInner0Spec W) := by
  unfold EvalAppInner0Spec; admissible_call_eq_ok
private theorem EvalAppInner1Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppInner1Spec W) := by
  unfold EvalAppInner1Spec; admissible_call_eq_ok
private theorem EvalAppInner2Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (EvalAppInner2Spec W) := by
  unfold EvalAppInner2Spec; admissible_call_eq_ok
private theorem LocalSpec_adm (W : World) : Lean.Order.admissible (LocalSpec W) := by
  unfold LocalSpec; admissible_call_eq_ok
private theorem ApplySpec_adm (W : World) : Lean.Order.admissible (ApplySpec W) := by
  unfold ApplySpec; admissible_call_eq_ok
private theorem ApplyManyLoopSpec_adm (W : World) : Lean.Order.admissible (ApplyManyLoopSpec W) := by
  unfold ApplyManyLoopSpec; admissible_call_eq_ok
private theorem ApplyManySpec_adm (W : World) : Lean.Order.admissible (ApplyManySpec W) := by
  unfold ApplyManySpec; admissible_call_eq_ok
private theorem ApplySpineSpec_adm (W : World) : Lean.Order.admissible (ApplySpineSpec W) := by
  unfold ApplySpineSpec; admissible_call_eq_ok
private theorem ProjectSpec_adm (W : World) : Lean.Order.admissible (ProjectSpec W) := by
  unfold ProjectSpec; admissible_call_eq_ok
private theorem StringCtorSpec_adm (W : World) : Lean.Order.admissible (StringCtorSpec W) := by
  unfold StringCtorSpec; admissible_call_eq_ok
private theorem CheckedTypeSpec_adm (W : World) : Lean.Order.admissible (CheckedTypeSpec W) := by
  unfold CheckedTypeSpec; admissible_call_eq_ok
private theorem ProjTypeSpec_adm (W : World) : Lean.Order.admissible (ProjTypeSpec W) := by
  unfold ProjTypeSpec; admissible_call_eq_ok
private theorem StepSpec_adm (W : World) : Lean.Order.admissible (StepSpec W) := by
  unfold StepSpec; admissible_call_eq_ok
private theorem StepClosureSpec_adm (W : World) : Lean.Order.admissible (StepClosureSpec W) := by
  unfold StepClosureSpec; admissible_call_eq_ok
private theorem UnfoldSpec_adm (W : World) : Lean.Order.admissible (UnfoldSpec W) := by
  unfold UnfoldSpec; admissible_call_eq_ok
private theorem IotaSpec_adm (W : World) : Lean.Order.admissible (IotaSpec W) := by
  unfold IotaSpec; admissible_call_eq_ok
private theorem QuotSpec_adm (W : World) : Lean.Order.admissible (QuotSpec W) := by
  unfold QuotSpec; admissible_call_eq_ok
private theorem WhnfSpec_adm (W : World) : Lean.Order.admissible (WhnfSpec W) := by
  unfold WhnfSpec; admissible_call_eq_ok
private theorem ObserveWhnfSpec_adm (W : World) : Lean.Order.admissible (ObserveWhnfSpec W) := by
  unfold ObserveWhnfSpec; admissible_call_eq_ok
private theorem NeutralWhnfSpec_adm (W : World) : Lean.Order.admissible (NeutralWhnfSpec W) := by
  unfold NeutralWhnfSpec; admissible_call_eq_ok
private theorem WhnfWalkLoop0Spec_adm (W : World) : Lean.Order.admissible (WhnfWalkLoop0Spec W) := by
  unfold WhnfWalkLoop0Spec; admissible_call_eq_ok
private theorem LamDomainSpec_adm (W : World) : Lean.Order.admissible (LamDomainSpec W) := by
  unfold LamDomainSpec; admissible_call_eq_ok
private theorem TyValueSpec_adm (W : World) : Lean.Order.admissible (TyValueSpec W) := by
  unfold TyValueSpec; admissible_call_eq_ok
private theorem TyPiSpec_adm (W : World) : Lean.Order.admissible (TyPiSpec W) := by
  unfold TyPiSpec; admissible_call_eq_ok
private theorem PiDomainSpec_adm (W : World) : Lean.Order.admissible (PiDomainSpec W) := by
  unfold PiDomainSpec; admissible_call_eq_ok
private theorem PiApplySpec_adm (W : World) : Lean.Order.admissible (PiApplySpec W) := by
  unfold PiApplySpec; admissible_call_eq_ok
private theorem InstantiateSpec_adm (W : World) : Lean.Order.admissible (InstantiateSpec W) := by
  unfold InstantiateSpec; admissible_call_eq_ok
private theorem ConstTypeSpec_adm (W : World) : Lean.Order.admissible (ConstTypeSpec W) := by
  unfold ConstTypeSpec; admissible_call_eq_ok
private theorem HeadTypeSpec_adm (W : World) : Lean.Order.admissible (HeadTypeSpec W) := by
  unfold HeadTypeSpec; admissible_call_eq_ok
private theorem ValueTypeSpec_adm (W : World) : Lean.Order.admissible (ValueTypeSpec W) := by
  unfold ValueTypeSpec; admissible_call_eq_ok
private theorem ValueTypeClosureSpec_adm (W : World) : Lean.Order.admissible (ValueTypeClosureSpec W) := by
  unfold ValueTypeClosureSpec; admissible_call_eq_ok
private theorem SpineTypeSpec_adm (W : World) : Lean.Order.admissible (SpineTypeSpec W) := by
  unfold SpineTypeSpec; admissible_call_eq_ok
private theorem StringTypeSpec_adm (W : World) : Lean.Order.admissible (StringTypeSpec W) := by
  unfold StringTypeSpec; admissible_call_eq_ok
private theorem InferSpec_adm (W : World) : Lean.Order.admissible (InferSpec W) := by
  unfold InferSpec; admissible_call_eq_ok
private theorem ValueSortLevelSpec_adm (W : World) : Lean.Order.admissible (ValueSortLevelSpec W) := by
  unfold ValueSortLevelSpec; admissible_call_eq_ok
private theorem SourceSortLevelSpec_adm (W : World) : Lean.Order.admissible (SourceSortLevelSpec W) := by
  unfold SourceSortLevelSpec; admissible_call_eq_ok
private theorem SortLevelSpec_adm (W : World) : Lean.Order.admissible (SortLevelSpec W) := by
  unfold SortLevelSpec; admissible_call_eq_ok
private theorem TypeLevelSpec_adm (W : World) : Lean.Order.admissible (TypeLevelSpec W) := by
  unfold TypeLevelSpec; admissible_call_eq_ok
private theorem TypeLevelClosureSpec_adm (W : World) : Lean.Order.admissible (TypeLevelClosureSpec W) := by
  unfold TypeLevelClosureSpec; admissible_call_eq_ok
private theorem TypeLevelInnerClosureSpec_adm (W : World) : Lean.Order.admissible (TypeLevelInnerClosureSpec W) := by
  unfold TypeLevelInnerClosureSpec; admissible_call_eq_ok
private theorem IsPropTypeSpec_adm (W : World) : Lean.Order.admissible (IsPropTypeSpec W) := by
  unfold IsPropTypeSpec; admissible_call_eq_ok
private theorem IsPropTypeClosureSpec_adm (W : World) : Lean.Order.admissible (IsPropTypeClosureSpec W) := by
  unfold IsPropTypeClosureSpec; admissible_call_eq_ok
private theorem IsPropTypeInnerClosureSpec_adm (W : World) : Lean.Order.admissible (IsPropTypeInnerClosureSpec W) := by
  unfold IsPropTypeInnerClosureSpec; admissible_call_eq_ok
private theorem ConvTypesSpec_adm (W : World) : Lean.Order.admissible (ConvTypesSpec W) := by
  unfold ConvTypesSpec; admissible_call_eq_ok
private theorem StringListLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (StringListLoopSpec W) := by
  unfold StringListLoopSpec; admissible_call_eq_ok
private theorem StringListSpec_adm (W : World) : Lean.Order.admissible (StringListSpec W) := by
  unfold StringListSpec; admissible_call_eq_ok
private theorem AsNatSpec_adm (W : World) : Lean.Order.admissible (AsNatSpec W) := by
  unfold AsNatSpec; admissible_call_eq_ok
private theorem NatFromWhnfLoopSpec_adm (W : World) : Lean.Order.admissible (NatFromWhnfLoopSpec W) := by
  unfold NatFromWhnfLoopSpec; admissible_call_eq_ok
private theorem DeltaStepSpec_adm (W : World) : Lean.Order.admissible (DeltaStepSpec W) := by
  unfold DeltaStepSpec; admissible_call_eq_ok
private theorem DeltaStepClosureSpec_adm (W : World) : Lean.Order.admissible (DeltaStepClosureSpec W) := by
  unfold DeltaStepClosureSpec; admissible_call_eq_ok
private theorem DefinitionSpec_adm (W : World) : Lean.Order.admissible (DefinitionSpec W) := by
  unfold DefinitionSpec; admissible_call_eq_ok
private theorem UnfoldBodySpec_adm (W : World) : Lean.Order.admissible (UnfoldBodySpec W) := by
  unfold UnfoldBodySpec; admissible_call_eq_ok
private theorem NativeArithmeticSpec_adm (W : World) : Lean.Order.admissible (NativeArithmeticSpec W) := by
  unfold NativeArithmeticSpec; admissible_call_eq_ok
private theorem IncrementOperandLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (IncrementOperandLoopSpec W) := by
  unfold IncrementOperandLoopSpec; admissible_call_eq_ok
private theorem IncrementOperandSpec_adm (W : World) : Lean.Order.admissible (IncrementOperandSpec W) := by
  unfold IncrementOperandSpec; admissible_call_eq_ok
private theorem KConstructorSpec_adm (W : World) : Lean.Order.admissible (KConstructorSpec W) := by
  unfold KConstructorSpec; admissible_call_eq_ok
private theorem StructureEtaLoopSpec_adm (W : World) : Lean.Order.admissible (StructureEtaLoopSpec W) := by
  unfold StructureEtaLoopSpec; admissible_call_eq_ok
private theorem StructureEtaSpec_adm (W : World) : Lean.Order.admissible (StructureEtaSpec W) := by
  unfold StructureEtaSpec; admissible_call_eq_ok
private theorem ProofOnlyLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ProofOnlyLoopSpec W) := by
  unfold ProofOnlyLoopSpec; admissible_call_eq_ok
private theorem ProofOnlySpec_adm (W : World) : Lean.Order.admissible (ProofOnlySpec W) := by
  unfold ProofOnlySpec; admissible_call_eq_ok
private theorem FieldsAreProofsSpec_adm (W : World) : Lean.Order.admissible (FieldsAreProofsSpec W) := by
  unfold FieldsAreProofsSpec; admissible_call_eq_ok
private theorem FieldsAreProofsClosureSpec_adm (W : World) : Lean.Order.admissible (FieldsAreProofsClosureSpec W) := by
  unfold FieldsAreProofsClosureSpec; admissible_call_eq_ok
private theorem MajorPremiseLoopSpec_adm (W : World) : Lean.Order.admissible (MajorPremiseLoopSpec W) := by
  unfold MajorPremiseLoopSpec; admissible_call_eq_ok
private theorem MajorPremiseSpec_adm (W : World) : Lean.Order.admissible (MajorPremiseSpec W) := by
  unfold MajorPremiseSpec; admissible_call_eq_ok
private theorem ConstructorOfFamilyLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConstructorOfFamilyLoopSpec W) := by
  unfold ConstructorOfFamilyLoopSpec; admissible_call_eq_ok
private theorem ConstructorOfFamilySpec_adm (W : World) : Lean.Order.admissible (ConstructorOfFamilySpec W) := by
  unfold ConstructorOfFamilySpec; admissible_call_eq_ok
private theorem SameFamilyLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (SameFamilyLoopSpec W) := by
  unfold SameFamilyLoopSpec; admissible_call_eq_ok
private theorem SameFamilySpec_adm (W : World) : Lean.Order.admissible (SameFamilySpec W) := by
  unfold SameFamilySpec; admissible_call_eq_ok
private theorem SpineTypeLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (SpineTypeLoopSpec W) := by
  unfold SpineTypeLoopSpec; admissible_call_eq_ok
private theorem CheckedHeadTypeSpec_adm (W : World) : Lean.Order.admissible (CheckedHeadTypeSpec W) := by
  unfold CheckedHeadTypeSpec; admissible_call_eq_ok
private theorem CheckedTypeClosureSpec_adm (W : World) : Lean.Order.admissible (CheckedTypeClosureSpec W) := by
  unfold CheckedTypeClosureSpec; admissible_call_eq_ok
private theorem UnderInferFullClosureSpec_adm (W : World) : Lean.Order.admissible (UnderInferFullClosureSpec W) := by
  unfold UnderInferFullClosureSpec; admissible_call_eq_ok
private theorem CheckedTypeClosure1Spec_adm (W : World) : Lean.Order.admissible (CheckedTypeClosure1Spec W) := by
  unfold CheckedTypeClosure1Spec; admissible_call_eq_ok
private theorem CheckedTypeClosure2Spec_adm (W : World) : Lean.Order.admissible (CheckedTypeClosure2Spec W) := by
  unfold CheckedTypeClosure2Spec; admissible_call_eq_ok
private theorem ProjTypeLoop0Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ProjTypeLoop0Spec W) := by
  unfold ProjTypeLoop0Spec; admissible_call_eq_ok
private theorem ProjTypeLoop0Loop0Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ProjTypeLoop0Loop0Spec W) := by
  unfold ProjTypeLoop0Loop0Spec; admissible_call_eq_ok
private theorem InferClosureSpec_adm (W : World) : Lean.Order.admissible (InferClosureSpec W) := by
  unfold InferClosureSpec; admissible_call_eq_ok
private theorem InferCompoundClosureFnSpec_adm (W : World) : Lean.Order.admissible (InferCompoundClosureFnSpec W) := by
  unfold InferCompoundClosureFnSpec; admissible_call_eq_ok
private theorem InferCompoundClosure4Spec_adm (W : World) : Lean.Order.admissible (InferCompoundClosure4Spec W) := by
  unfold InferCompoundClosure4Spec; admissible_call_eq_ok
private theorem CheckArgumentSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (CheckArgumentSpec W) := by
  unfold CheckArgumentSpec; admissible_call_eq_ok
private theorem InferCompoundLoop0Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (InferCompoundLoop0Spec W) := by
  unfold InferCompoundLoop0Spec; admissible_call_eq_ok
private theorem InferCompoundLoop1Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (InferCompoundLoop1Spec W) := by
  unfold InferCompoundLoop1Spec; admissible_call_eq_ok
private theorem CongruentSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (CongruentSpec W) := by
  unfold CongruentSpec; admissible_call_eq_ok
private theorem CongruentBodySpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (CongruentBodySpec W) := by
  unfold CongruentBodySpec; admissible_call_eq_ok
private theorem CongruentStepLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (CongruentStepLoopSpec W) := by
  unfold CongruentStepLoopSpec; admissible_call_eq_ok
private theorem CongruentStepClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (CongruentStepClosureSpec W) := by
  unfold CongruentStepClosureSpec; admissible_call_eq_ok
private theorem UnderCongruentStepSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (UnderCongruentStepSpec W) := by
  unfold UnderCongruentStepSpec; admissible_call_eq_ok
private theorem TelescopeSignatureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (TelescopeSignatureSpec W) := by
  unfold TelescopeSignatureSpec; admissible_call_eq_ok
private theorem TelescopeSignatureClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (TelescopeSignatureClosureSpec W) := by
  unfold TelescopeSignatureClosureSpec; admissible_call_eq_ok
private theorem DeclaredSignatureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (DeclaredSignatureSpec W) := by
  unfold DeclaredSignatureSpec; admissible_call_eq_ok
private theorem SignatureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (SignatureSpec W) := by
  unfold SignatureSpec; admissible_call_eq_ok
private theorem StaticProofSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (StaticProofSpec W) := by
  unfold StaticProofSpec; admissible_call_eq_ok
private theorem ProofIrrelevantSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ProofIrrelevantSpec W) := by
  unfold ProofIrrelevantSpec; admissible_call_eq_ok
private theorem ConvSpinesLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvSpinesLoopSpec W) := by
  unfold ConvSpinesLoopSpec; admissible_call_eq_ok
private theorem ConvSpinesSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvSpinesSpec W) := by
  unfold ConvSpinesSpec; admissible_call_eq_ok
private theorem ProbeSpinesLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ProbeSpinesLoopSpec W) := by
  unfold ProbeSpinesLoopSpec; admissible_call_eq_ok
private theorem ConvPisLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvPisLoopSpec W) := by
  unfold ConvPisLoopSpec; admissible_call_eq_ok
private theorem ConvPisClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvPisClosureSpec W) := by
  unfold ConvPisClosureSpec; admissible_call_eq_ok
private theorem ConvPisSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvPisSpec W) := by
  unfold ConvPisSpec; admissible_call_eq_ok
private theorem BodyTypeSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (BodyTypeSpec W) := by
  unfold BodyTypeSpec; admissible_call_eq_ok
private theorem ConvLambdasLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvLambdasLoopSpec W) := by
  unfold ConvLambdasLoopSpec; admissible_call_eq_ok
private theorem ConvLambdasClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvLambdasClosureSpec W) := by
  unfold ConvLambdasClosureSpec; admissible_call_eq_ok
private theorem ConvLambdasSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvLambdasSpec W) := by
  unfold ConvLambdasSpec; admissible_call_eq_ok
private theorem ConvEtaClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvEtaClosureSpec W) := by
  unfold ConvEtaClosureSpec; admissible_call_eq_ok
private theorem ConvEtaSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvEtaSpec W) := by
  unfold ConvEtaSpec; admissible_call_eq_ok
private theorem ConvStructureEtaLoopSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvStructureEtaLoopSpec W) := by
  unfold ConvStructureEtaLoopSpec; admissible_call_eq_ok
private theorem ConvStepSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvStepSpec W) := by
  unfold ConvStepSpec; admissible_call_eq_ok
private theorem ConvClosureSpec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvClosureSpec W) := by
  unfold ConvClosureSpec; admissible_call_eq_ok
private theorem ConvLoop0Spec_adm (W : World) :
    @Lean.Order.admissible _ (by mk_ccpo) (ConvLoop0Spec W) := by
  unfold ConvLoop0Spec; admissible_call_eq_ok

private structure CoreContractPart1 (W : World) (fs : Proof.Core.Functions) : Prop where
  eval : EvalFnSpec W (Proof.Core.eval fs)
  eval_leaf : EvalFnSpec W (Proof.Core.eval_leaf fs)
  eval_memo : EvalFnSpec W (Proof.Core.eval_memo fs)
  eval_memo_c0 : EvalClosureSpec W (Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  eval_memo_c1 : EvalClosureSpec W (Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  eval_memo_c2 : EvalClosureSpec W (Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  eval_compound : EvalFnSpec W (Proof.Core.eval_compound fs)
  scoped_eval : ScopedEvalSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval fs)
  scoped_eval_c : EvalClosureSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs)
  eval_let_loop : EvalLetLoopSpec W (Proof.Core.eval_let_loop fs)
  eval_let : EvalLetSpec W (Proof.Core.eval_let fs)
  eval_lam_args_loop : EvalLamArgsLoopSpec W (Proof.Core.eval_lam_args_loop fs)
  eval_lam_args : EvalLamArgsSpec W (Proof.Core.eval_lam_args fs)
  eval_app : EvalFnSpec W (Proof.Core.eval_app fs)
  eval_app_loop3 : EvalAppLoop3Spec W (Proof.Core.eval_app_loop3 fs)
  eval_app_loop4 : EvalAppLoop4Spec W (Proof.Core.eval_app_loop4 fs)
  eval_app_loop5 : EvalAppLoop5Spec W (Proof.Core.eval_app_loop5 fs)
  eval_app_loop6 : EvalAppLoop6Spec W (Proof.Core.eval_app_loop6 fs)

private structure CoreContractPart2 (W : World) (fs : Proof.Core.Functions) : Prop where
  eval_app_loop0 : EvalAppLoopSpec W (Proof.Core.eval_app_loop0 fs)
  eval_app_loop0_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop0_loop0 fs)
  eval_app_loop0_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop0_loop1 fs)
  eval_app_loop0_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop0_loop2 fs)
  eval_app_loop1 : EvalAppLoopSpec W (Proof.Core.eval_app_loop1 fs)
  eval_app_loop1_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop1_loop0 fs)
  eval_app_loop1_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop1_loop1 fs)
  eval_app_loop1_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop1_loop2 fs)
  eval_app_loop2 : EvalAppLoopSpec W (Proof.Core.eval_app_loop2 fs)
  eval_app_loop2_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop2_loop0 fs)
  eval_app_loop2_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop2_loop1 fs)
  eval_app_loop2_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop2_loop2 fs)
  eval_app_loop7 : EvalAppLoopSpec W (Proof.Core.eval_app_loop7 fs)
  eval_app_loop7_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop7_loop0 fs)
  eval_app_loop7_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop7_loop1 fs)
  eval_app_loop7_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop7_loop2 fs)
  eval_app_loop8 : EvalAppLoopSpec W (Proof.Core.eval_app_loop8 fs)
  eval_app_loop8_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop8_loop0 fs)
  eval_app_loop8_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop8_loop1 fs)
  eval_app_loop8_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop8_loop2 fs)

private structure CoreContractPart3 (W : World) (fs : Proof.Core.Functions) : Prop where
  eval_app_loop9 : EvalAppLoopSpec W (Proof.Core.eval_app_loop9 fs)
  eval_app_loop9_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop9_loop0 fs)
  eval_app_loop9_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop9_loop1 fs)
  eval_app_loop9_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop9_loop2 fs)
  eval_app_loop10 : EvalAppLoopSpec W (Proof.Core.eval_app_loop10 fs)
  eval_app_loop10_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop10_loop0 fs)
  eval_app_loop10_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop10_loop1 fs)
  eval_app_loop10_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop10_loop2 fs)
  eval_app_loop11 : EvalAppLoopSpec W (Proof.Core.eval_app_loop11 fs)
  eval_app_loop11_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop11_loop0 fs)
  eval_app_loop11_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop11_loop1 fs)
  eval_app_loop11_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop11_loop2 fs)
  eval_app_loop12 : EvalAppLoopSpec W (Proof.Core.eval_app_loop12 fs)
  eval_app_loop12_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop12_loop0 fs)
  eval_app_loop12_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop12_loop1 fs)
  eval_app_loop12_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop12_loop2 fs)
  eval_app_loop13 : EvalAppLoopSpec W (Proof.Core.eval_app_loop13 fs)
  eval_app_loop13_0 : EvalAppInner0Spec W (Proof.Core.eval_app_loop13_loop0 fs)
  eval_app_loop13_1 : EvalAppInner1Spec W (Proof.Core.eval_app_loop13_loop1 fs)
  eval_app_loop13_2 : EvalAppInner2Spec W (Proof.Core.eval_app_loop13_loop2 fs)

private structure CoreContractPart4 (W : World) (fs : Proof.Core.Functions) : Prop where
  local_ : LocalSpec W (Proof.Core.local fs)
  apply : ApplySpec W (Proof.Core.apply fs)
  apply_many_loop : ApplyManyLoopSpec W (Proof.Core.apply_many_loop fs)
  apply_many : ApplyManySpec W (Proof.Core.apply_many fs)
  apply_spine : ApplySpineSpec W (Proof.Core.apply_spine fs)
  project : ProjectSpec W (Proof.Core.project fs)
  string_constructor : StringCtorSpec W (Proof.Core.string_constructor fs)
  checked_type : CheckedTypeSpec W (Proof.Core.checked_type fs)
  projection_type : ProjTypeSpec W (Proof.Core.projection_type fs)
  step : StepSpec W (Proof.Core.step fs)
  step_c : StepClosureSpec W (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once fs)
  unfold : UnfoldSpec W (Proof.Core.unfold fs)
  iota : IotaSpec W (Proof.Core.iota fs)
  quot : QuotSpec W (Proof.Core.quot fs)
  whnf : WhnfSpec W (Proof.Core.whnf fs)
  observe_whnf : ObserveWhnfSpec W (Proof.Core.observe_whnf fs)
  whnf_walk : NeutralWhnfSpec W (Proof.Core.whnf_walk fs)
  whnf_walk_loop0 : WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_loop0 fs)
  scoped_whnf : NeutralWhnfSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf fs)

private structure CoreContractPart5 (W : World) (fs : Proof.Core.Functions) : Prop where
  lam_domain : LamDomainSpec W (Proof.Core.lam_domain fs)
  ty_value : TyValueSpec W (Proof.Core.ty_value fs)
  ty_pi : TyPiSpec W (Proof.Core.ty_pi fs)
  pi_domain : PiDomainSpec W (Proof.Core.pi_domain fs)
  pi_apply : PiApplySpec W (Proof.Core.pi_apply fs)
  instantiate : InstantiateSpec W (Proof.Core.instantiate fs)
  const_type : ConstTypeSpec W (Proof.Core.const_type fs)
  head_type : HeadTypeSpec W (Proof.Core.head_type fs)
  value_type : ValueTypeSpec W (Proof.Core.value_type fs)
  value_type_c : ValueTypeClosureSpec W (Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  spine_type : SpineTypeSpec W (Proof.Core.spine_type fs)
  string_type : StringTypeSpec W (Proof.Core.string_type fs)
  infer : InferSpec W (Proof.Core.infer fs)
  value_sort_level : ValueSortLevelSpec W (Proof.Core.value_sort_level fs)
  source_sort_level : SourceSortLevelSpec W (Proof.Core.source_sort_level fs)
  sort_level : SortLevelSpec W (Proof.Core.sort_level fs)
  type_level : TypeLevelSpec W (Proof.Core.type_level fs)
  type_level_c : TypeLevelClosureSpec W (Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs)
  type_level_cc : TypeLevelInnerClosureSpec W (Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs)
  is_prop_type : IsPropTypeSpec W (Proof.Core.is_prop_type fs)
  is_prop_type_c : IsPropTypeClosureSpec W (Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once fs)
  is_prop_type_cc : IsPropTypeInnerClosureSpec W (Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs)

private structure CoreContractPart6 (W : World) (fs : Proof.Core.Functions) : Prop where
  make_local : LocalSpec W (Proof.Core.make_local fs)
  string_list_loop : StringListLoopSpec W (Proof.Core.string_list_loop fs)
  string_list : StringListSpec W (Proof.Core.string_list fs)
  as_nat : AsNatSpec W (Proof.Core.as_nat fs)
  nat_from_whnf_loop : NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop fs)
  nat_from_whnf : AsNatSpec W (Proof.Core.nat_from_whnf fs)
  delta_step : DeltaStepSpec W (Proof.Core.delta_step fs)
  delta_step_c : DeltaStepClosureSpec W (Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs)
  definition : DefinitionSpec W (Proof.Core.definition fs)
  unfold_body : UnfoldBodySpec W (Proof.Core.unfold_body fs)
  native_arithmetic : NativeArithmeticSpec W (Proof.Core.native_arithmetic fs)
  increment_operand_loop : IncrementOperandLoopSpec W (Proof.Core.increment_operand_loop fs)
  increment_operand : IncrementOperandSpec W (Proof.Core.increment_operand fs)
  conv_types : ConvTypesSpec W (Proof.Core.conv_types fs)

private structure CoreContractPart7 (W : World) (fs : Proof.Core.Functions) : Prop where
  k_constructor : KConstructorSpec W (Proof.Core.k_constructor fs)
  structure_eta_loop : StructureEtaLoopSpec W (Proof.Core.structure_eta_loop fs)
  structure_eta : StructureEtaSpec W (Proof.Core.structure_eta fs)
  proof_only_structure_loop : ProofOnlyLoopSpec W (Proof.Core.proof_only_structure_loop fs)
  proof_only_structure : ProofOnlySpec W (Proof.Core.proof_only_structure fs)
  fields_are_proofs : FieldsAreProofsSpec W (Proof.Core.fields_are_proofs fs)
  fields_are_proofs_c : FieldsAreProofsClosureSpec W (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs)
  major_premise_loop : MajorPremiseLoopSpec W (Proof.Core.major_premise_loop fs)
  major_premise : MajorPremiseSpec W (Proof.Core.major_premise fs)
  constructor_of_family_loop : ConstructorOfFamilyLoopSpec W (Proof.Core.constructor_of_family_loop fs)
  constructor_of_family : ConstructorOfFamilySpec W (Proof.Core.constructor_of_family fs)
  same_family_instance_loop : SameFamilyLoopSpec W (Proof.Core.same_family_instance_loop fs)
  same_family_instance : SameFamilySpec W (Proof.Core.same_family_instance fs)

private structure CoreContractPart8 (W : World) (fs : Proof.Core.Functions) : Prop where
  spine_type_loop : SpineTypeLoopSpec W (Proof.Core.spine_type_loop fs)
  checked_head_type : CheckedHeadTypeSpec W (Proof.Core.checked_head_type fs)
  checked_type_c : CheckedTypeClosureSpec W (Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs)
  checked_type_cc0 : UnderInferFullClosureSpec W (Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs)
  checked_type_cc1 : CheckedTypeClosure1Spec W (Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once fs)
  checked_type_cc2 : CheckedTypeClosure2Spec W (Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs)
  projection_type_loop0 : ProjTypeLoop0Spec W (Proof.Core.projection_type_loop0 fs)
  projection_type_loop0_0 : ProjTypeLoop0Loop0Spec W (Proof.Core.projection_type_loop0_loop0 fs)
  infer_c : InferClosureSpec W (Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs)
  infer_c1 : InferCompoundClosureFnSpec W (Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs)
  infer_c2 : InferCompoundClosureFnSpec W (Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs)
  infer_compound_loop0 : InferCompoundLoop0Spec W (Proof.Core.infer_compound_loop0 fs)
  infer_compound_loop1 : InferCompoundLoop1Spec W (Proof.Core.infer_compound_loop1 fs)
  infer_compound : InferSpec W (Proof.Core.infer_compound fs)
  infer_compound_c : UnderInferFullClosureSpec W (Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs)
  infer_compound_c2 : UnderInferFullClosureSpec W (Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs)
  infer_compound_c4 : InferCompoundClosure4Spec W (Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once fs)
  check_argument : CheckArgumentSpec W (Proof.Core.check_argument fs)

private structure CoreContractPart9 (W : World) (fs : Proof.Core.Functions) : Prop where
  under_congruent_step : UnderCongruentStepSpec W (Proof.Core.under01Boolcongruent_stepclosure fs)
  congruent : CongruentSpec W (Proof.Core.congruent fs)
  congruent_body : CongruentBodySpec W (Proof.Core.congruent_body fs)
  congruent_step_loop : CongruentStepLoopSpec W (Proof.Core.congruent_step_loop fs)
  congruent_step : CongruentBodySpec W (Proof.Core.congruent_step fs)
  congruent_step_c : CongruentStepClosureSpec W (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once fs)
  telescope_signature_c : TelescopeSignatureClosureSpec W (Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs)
  telescope_signature : TelescopeSignatureSpec W (Proof.Core.telescope_signature fs)
  declared_signature : DeclaredSignatureSpec W (Proof.Core.declared_signature fs)
  signature : SignatureSpec W (Proof.Core.signature fs)
  static_proof : StaticProofSpec W (Proof.Core.static_proof fs)
  proof_irrelevant : ProofIrrelevantSpec W (Proof.Core.proof_irrelevant fs)
  conv_spines_loop : ConvSpinesLoopSpec W (Proof.Core.conv_spines_loop fs)
  conv_spines : ConvSpinesSpec W (Proof.Core.conv_spines fs)
  probe_spines_loop : ProbeSpinesLoopSpec W (Proof.Core.probe_spines_loop fs)
  probe_spines : ConvSpinesSpec W (Proof.Core.probe_spines fs)

private structure CoreContractPart10 (W : World) (fs : Proof.Core.Functions) : Prop where
  conv_pis_loop : ConvPisLoopSpec W (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop fs)
  conv_pis_c : ConvPisClosureSpec W (Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut fs)
  conv_pis : ConvPisSpec W (Proof.Core.conv_pis fs)
  body_type : BodyTypeSpec W (Proof.Core.body_type fs)
  conv_lambdas_loop : ConvLambdasLoopSpec W (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop fs)
  conv_lambdas_c : ConvLambdasClosureSpec W (Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut fs)
  conv_lambdas : ConvLambdasSpec W (Proof.Core.conv_lambdas fs)
  conv_eta_c : ConvEtaClosureSpec W (Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs)
  conv_eta : ConvEtaSpec W (Proof.Core.conv_eta fs)
  conv_structure_eta_loop : ConvStructureEtaLoopSpec W (Proof.Core.conv_structure_eta_loop fs)
  conv_structure_eta : ConvTypesSpec W (Proof.Core.conv_structure_eta fs)
  conv_unit : ConvTypesSpec W (Proof.Core.conv_unit fs)
  conv_cold : ConvStepSpec W (Proof.Core.conv_cold fs)
  conv_delta : ConvStepSpec W (Proof.Core.conv_delta fs)
  conv_step : ConvStepSpec W (Proof.Core.conv_step fs)
  conv_c : ConvClosureSpec W (Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs)
  conv_loop0 : ConvLoop0Spec W (Proof.Core.conv_loop0 fs)
  conv : ConvTypesSpec W (Proof.Core.conv fs)

private theorem CoreContractPart1_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart1 W (Lean.Order.CCPO.csup hch) :=
  { eval := Proof.Core.eval.admissible _ (EvalFnSpec_adm W) c hch (fun _ h => (hmem _ h).eval)
    eval_leaf := Proof.Core.eval_leaf.admissible _ (EvalFnSpec_adm W) c hch (fun _ h => (hmem _ h).eval_leaf)
    eval_memo := Proof.Core.eval_memo.admissible _ (EvalFnSpec_adm W) c hch (fun _ h => (hmem _ h).eval_memo)
    eval_memo_c0 := Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible _ (EvalClosureSpec_adm W) c hch (fun _ h => (hmem _ h).eval_memo_c0)
    eval_memo_c1 := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible _ (EvalClosureSpec_adm W) c hch (fun _ h => (hmem _ h).eval_memo_c1)
    eval_memo_c2 := Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible _ (EvalClosureSpec_adm W) c hch (fun _ h => (hmem _ h).eval_memo_c2)
    eval_compound := Proof.Core.eval_compound.admissible _ (EvalFnSpec_adm W) c hch (fun _ h => (hmem _ h).eval_compound)
    scoped_eval := Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.admissible _ (ScopedEvalSpec_adm W) c hch (fun _ h => (hmem _ h).scoped_eval)
    scoped_eval_c := Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.admissible _ (EvalClosureSpec_adm W) c hch (fun _ h => (hmem _ h).scoped_eval_c)
    eval_let_loop := Proof.Core.eval_let_loop.admissible _ (EvalLetLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_let_loop)
    eval_let := Proof.Core.eval_let.admissible _ (EvalLetSpec_adm W) c hch (fun _ h => (hmem _ h).eval_let)
    eval_lam_args_loop := Proof.Core.eval_lam_args_loop.admissible _ (EvalLamArgsLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_lam_args_loop)
    eval_lam_args := Proof.Core.eval_lam_args.admissible _ (EvalLamArgsSpec_adm W) c hch (fun _ h => (hmem _ h).eval_lam_args)
    eval_app := Proof.Core.eval_app.admissible _ (EvalFnSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app)
    eval_app_loop3 := Proof.Core.eval_app_loop3.admissible _ (EvalAppLoop3Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop3)
    eval_app_loop4 := Proof.Core.eval_app_loop4.admissible _ (EvalAppLoop4Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop4)
    eval_app_loop5 := Proof.Core.eval_app_loop5.admissible _ (EvalAppLoop5Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop5)
    eval_app_loop6 := Proof.Core.eval_app_loop6.admissible _ (EvalAppLoop6Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop6) }

private theorem CoreContractPart2_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart2 W (Lean.Order.CCPO.csup hch) :=
  { eval_app_loop0 := Proof.Core.eval_app_loop0.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop0)
    eval_app_loop0_0 := Proof.Core.eval_app_loop0_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop0_0)
    eval_app_loop0_1 := Proof.Core.eval_app_loop0_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop0_1)
    eval_app_loop0_2 := Proof.Core.eval_app_loop0_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop0_2)
    eval_app_loop1 := Proof.Core.eval_app_loop1.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop1)
    eval_app_loop1_0 := Proof.Core.eval_app_loop1_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop1_0)
    eval_app_loop1_1 := Proof.Core.eval_app_loop1_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop1_1)
    eval_app_loop1_2 := Proof.Core.eval_app_loop1_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop1_2)
    eval_app_loop2 := Proof.Core.eval_app_loop2.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop2)
    eval_app_loop2_0 := Proof.Core.eval_app_loop2_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop2_0)
    eval_app_loop2_1 := Proof.Core.eval_app_loop2_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop2_1)
    eval_app_loop2_2 := Proof.Core.eval_app_loop2_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop2_2)
    eval_app_loop7 := Proof.Core.eval_app_loop7.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop7)
    eval_app_loop7_0 := Proof.Core.eval_app_loop7_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop7_0)
    eval_app_loop7_1 := Proof.Core.eval_app_loop7_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop7_1)
    eval_app_loop7_2 := Proof.Core.eval_app_loop7_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop7_2)
    eval_app_loop8 := Proof.Core.eval_app_loop8.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop8)
    eval_app_loop8_0 := Proof.Core.eval_app_loop8_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop8_0)
    eval_app_loop8_1 := Proof.Core.eval_app_loop8_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop8_1)
    eval_app_loop8_2 := Proof.Core.eval_app_loop8_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop8_2) }

private theorem CoreContractPart3_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart3 W (Lean.Order.CCPO.csup hch) :=
  { eval_app_loop9 := Proof.Core.eval_app_loop9.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop9)
    eval_app_loop9_0 := Proof.Core.eval_app_loop9_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop9_0)
    eval_app_loop9_1 := Proof.Core.eval_app_loop9_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop9_1)
    eval_app_loop9_2 := Proof.Core.eval_app_loop9_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop9_2)
    eval_app_loop10 := Proof.Core.eval_app_loop10.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop10)
    eval_app_loop10_0 := Proof.Core.eval_app_loop10_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop10_0)
    eval_app_loop10_1 := Proof.Core.eval_app_loop10_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop10_1)
    eval_app_loop10_2 := Proof.Core.eval_app_loop10_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop10_2)
    eval_app_loop11 := Proof.Core.eval_app_loop11.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop11)
    eval_app_loop11_0 := Proof.Core.eval_app_loop11_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop11_0)
    eval_app_loop11_1 := Proof.Core.eval_app_loop11_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop11_1)
    eval_app_loop11_2 := Proof.Core.eval_app_loop11_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop11_2)
    eval_app_loop12 := Proof.Core.eval_app_loop12.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop12)
    eval_app_loop12_0 := Proof.Core.eval_app_loop12_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop12_0)
    eval_app_loop12_1 := Proof.Core.eval_app_loop12_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop12_1)
    eval_app_loop12_2 := Proof.Core.eval_app_loop12_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop12_2)
    eval_app_loop13 := Proof.Core.eval_app_loop13.admissible _ (EvalAppLoopSpec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop13)
    eval_app_loop13_0 := Proof.Core.eval_app_loop13_loop0.admissible _ (EvalAppInner0Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop13_0)
    eval_app_loop13_1 := Proof.Core.eval_app_loop13_loop1.admissible _ (EvalAppInner1Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop13_1)
    eval_app_loop13_2 := Proof.Core.eval_app_loop13_loop2.admissible _ (EvalAppInner2Spec_adm W) c hch (fun _ h => (hmem _ h).eval_app_loop13_2) }

private theorem CoreContractPart4_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart4 W (Lean.Order.CCPO.csup hch) :=
  { local_ := Proof.Core.local.admissible _ (LocalSpec_adm W) c hch (fun _ h => (hmem _ h).local_)
    apply := Proof.Core.apply.admissible _ (ApplySpec_adm W) c hch (fun _ h => (hmem _ h).apply)
    apply_many_loop := Proof.Core.apply_many_loop.admissible _ (ApplyManyLoopSpec_adm W) c hch (fun _ h => (hmem _ h).apply_many_loop)
    apply_many := Proof.Core.apply_many.admissible _ (ApplyManySpec_adm W) c hch (fun _ h => (hmem _ h).apply_many)
    apply_spine := Proof.Core.apply_spine.admissible _ (ApplySpineSpec_adm W) c hch (fun _ h => (hmem _ h).apply_spine)
    project := Proof.Core.project.admissible _ (ProjectSpec_adm W) c hch (fun _ h => (hmem _ h).project)
    string_constructor := Proof.Core.string_constructor.admissible _ (StringCtorSpec_adm W) c hch (fun _ h => (hmem _ h).string_constructor)
    checked_type := Proof.Core.checked_type.admissible _ (CheckedTypeSpec_adm W) c hch (fun _ h => (hmem _ h).checked_type)
    projection_type := Proof.Core.projection_type.admissible _ (ProjTypeSpec_adm W) c hch (fun _ h => (hmem _ h).projection_type)
    step := Proof.Core.step.admissible _ (StepSpec_adm W) c hch (fun _ h => (hmem _ h).step)
    step_c := Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once.admissible _ (StepClosureSpec_adm W) c hch (fun _ h => (hmem _ h).step_c)
    unfold := Proof.Core.unfold.admissible _ (UnfoldSpec_adm W) c hch (fun _ h => (hmem _ h).unfold)
    iota := Proof.Core.iota.admissible _ (IotaSpec_adm W) c hch (fun _ h => (hmem _ h).iota)
    quot := Proof.Core.quot.admissible _ (QuotSpec_adm W) c hch (fun _ h => (hmem _ h).quot)
    whnf := Proof.Core.whnf.admissible _ (WhnfSpec_adm W) c hch (fun _ h => (hmem _ h).whnf)
    observe_whnf := Proof.Core.observe_whnf.admissible _ (ObserveWhnfSpec_adm W) c hch (fun _ h => (hmem _ h).observe_whnf)
    whnf_walk := Proof.Core.whnf_walk.admissible _ (NeutralWhnfSpec_adm W) c hch (fun _ h => (hmem _ h).whnf_walk)
    whnf_walk_loop0 := Proof.Core.whnf_walk_loop0.admissible _ (WhnfWalkLoop0Spec_adm W) c hch (fun _ h => (hmem _ h).whnf_walk_loop0)
    scoped_whnf := Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.admissible _ (NeutralWhnfSpec_adm W) c hch (fun _ h => (hmem _ h).scoped_whnf) }

private theorem CoreContractPart5_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart5 W (Lean.Order.CCPO.csup hch) :=
  { lam_domain := Proof.Core.lam_domain.admissible _ (LamDomainSpec_adm W) c hch (fun _ h => (hmem _ h).lam_domain)
    ty_value := Proof.Core.ty_value.admissible _ (TyValueSpec_adm W) c hch (fun _ h => (hmem _ h).ty_value)
    ty_pi := Proof.Core.ty_pi.admissible _ (TyPiSpec_adm W) c hch (fun _ h => (hmem _ h).ty_pi)
    pi_domain := Proof.Core.pi_domain.admissible _ (PiDomainSpec_adm W) c hch (fun _ h => (hmem _ h).pi_domain)
    pi_apply := Proof.Core.pi_apply.admissible _ (PiApplySpec_adm W) c hch (fun _ h => (hmem _ h).pi_apply)
    instantiate := Proof.Core.instantiate.admissible _ (InstantiateSpec_adm W) c hch (fun _ h => (hmem _ h).instantiate)
    const_type := Proof.Core.const_type.admissible _ (ConstTypeSpec_adm W) c hch (fun _ h => (hmem _ h).const_type)
    head_type := Proof.Core.head_type.admissible _ (HeadTypeSpec_adm W) c hch (fun _ h => (hmem _ h).head_type)
    value_type := Proof.Core.value_type.admissible _ (ValueTypeSpec_adm W) c hch (fun _ h => (hmem _ h).value_type)
    value_type_c := Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible _ (ValueTypeClosureSpec_adm W) c hch (fun _ h => (hmem _ h).value_type_c)
    spine_type := Proof.Core.spine_type.admissible _ (SpineTypeSpec_adm W) c hch (fun _ h => (hmem _ h).spine_type)
    string_type := Proof.Core.string_type.admissible _ (StringTypeSpec_adm W) c hch (fun _ h => (hmem _ h).string_type)
    infer := Proof.Core.infer.admissible _ (InferSpec_adm W) c hch (fun _ h => (hmem _ h).infer)
    value_sort_level := Proof.Core.value_sort_level.admissible _ (ValueSortLevelSpec_adm W) c hch (fun _ h => (hmem _ h).value_sort_level)
    source_sort_level := Proof.Core.source_sort_level.admissible _ (SourceSortLevelSpec_adm W) c hch (fun _ h => (hmem _ h).source_sort_level)
    sort_level := Proof.Core.sort_level.admissible _ (SortLevelSpec_adm W) c hch (fun _ h => (hmem _ h).sort_level)
    type_level := Proof.Core.type_level.admissible _ (TypeLevelSpec_adm W) c hch (fun _ h => (hmem _ h).type_level)
    type_level_c := Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.admissible _ (TypeLevelClosureSpec_adm W) c hch (fun _ h => (hmem _ h).type_level_c)
    type_level_cc := Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible _ (TypeLevelInnerClosureSpec_adm W) c hch (fun _ h => (hmem _ h).type_level_cc)
    is_prop_type := Proof.Core.is_prop_type.admissible _ (IsPropTypeSpec_adm W) c hch (fun _ h => (hmem _ h).is_prop_type)
    is_prop_type_c := Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once.admissible _ (IsPropTypeClosureSpec_adm W) c hch (fun _ h => (hmem _ h).is_prop_type_c)
    is_prop_type_cc := Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.admissible _ (IsPropTypeInnerClosureSpec_adm W) c hch (fun _ h => (hmem _ h).is_prop_type_cc) }

private theorem CoreContractPart6_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart6 W (Lean.Order.CCPO.csup hch) :=
  { make_local := Proof.Core.make_local.admissible _ (LocalSpec_adm W) c hch (fun _ h => (hmem _ h).make_local)
    string_list_loop := Proof.Core.string_list_loop.admissible _ (StringListLoopSpec_adm W) c hch (fun _ h => (hmem _ h).string_list_loop)
    string_list := Proof.Core.string_list.admissible _ (StringListSpec_adm W) c hch (fun _ h => (hmem _ h).string_list)
    as_nat := Proof.Core.as_nat.admissible _ (AsNatSpec_adm W) c hch (fun _ h => (hmem _ h).as_nat)
    nat_from_whnf_loop := Proof.Core.nat_from_whnf_loop.admissible _ (NatFromWhnfLoopSpec_adm W) c hch (fun _ h => (hmem _ h).nat_from_whnf_loop)
    nat_from_whnf := Proof.Core.nat_from_whnf.admissible _ (AsNatSpec_adm W) c hch (fun _ h => (hmem _ h).nat_from_whnf)
    delta_step := Proof.Core.delta_step.admissible _ (DeltaStepSpec_adm W) c hch (fun _ h => (hmem _ h).delta_step)
    delta_step_c := Proof.Core.delta_step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once.admissible _ (DeltaStepClosureSpec_adm W) c hch (fun _ h => (hmem _ h).delta_step_c)
    definition := Proof.Core.definition.admissible _ (DefinitionSpec_adm W) c hch (fun _ h => (hmem _ h).definition)
    unfold_body := Proof.Core.unfold_body.admissible _ (UnfoldBodySpec_adm W) c hch (fun _ h => (hmem _ h).unfold_body)
    native_arithmetic := Proof.Core.native_arithmetic.admissible _ (NativeArithmeticSpec_adm W) c hch (fun _ h => (hmem _ h).native_arithmetic)
    increment_operand_loop := Proof.Core.increment_operand_loop.admissible _ (IncrementOperandLoopSpec_adm W) c hch (fun _ h => (hmem _ h).increment_operand_loop)
    increment_operand := Proof.Core.increment_operand.admissible _ (IncrementOperandSpec_adm W) c hch (fun _ h => (hmem _ h).increment_operand)
    conv_types := Proof.Core.conv_types.admissible _ (ConvTypesSpec_adm W) c hch (fun _ h => (hmem _ h).conv_types) }

private theorem CoreContractPart7_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart7 W (Lean.Order.CCPO.csup hch) :=
  { k_constructor := Proof.Core.k_constructor.admissible _ (KConstructorSpec_adm W) c hch (fun _ h => (hmem _ h).k_constructor)
    structure_eta_loop := Proof.Core.structure_eta_loop.admissible _ (StructureEtaLoopSpec_adm W) c hch (fun _ h => (hmem _ h).structure_eta_loop)
    structure_eta := Proof.Core.structure_eta.admissible _ (StructureEtaSpec_adm W) c hch (fun _ h => (hmem _ h).structure_eta)
    proof_only_structure_loop := Proof.Core.proof_only_structure_loop.admissible _ (ProofOnlyLoopSpec_adm W) c hch (fun _ h => (hmem _ h).proof_only_structure_loop)
    proof_only_structure := Proof.Core.proof_only_structure.admissible _ (ProofOnlySpec_adm W) c hch (fun _ h => (hmem _ h).proof_only_structure)
    fields_are_proofs := Proof.Core.fields_are_proofs.admissible _ (FieldsAreProofsSpec_adm W) c hch (fun _ h => (hmem _ h).fields_are_proofs)
    fields_are_proofs_c := Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.admissible _ (FieldsAreProofsClosureSpec_adm W) c hch (fun _ h => (hmem _ h).fields_are_proofs_c)
    major_premise_loop := Proof.Core.major_premise_loop.admissible _ (MajorPremiseLoopSpec_adm W) c hch (fun _ h => (hmem _ h).major_premise_loop)
    major_premise := Proof.Core.major_premise.admissible _ (MajorPremiseSpec_adm W) c hch (fun _ h => (hmem _ h).major_premise)
    constructor_of_family_loop := Proof.Core.constructor_of_family_loop.admissible _ (ConstructorOfFamilyLoopSpec_adm W) c hch (fun _ h => (hmem _ h).constructor_of_family_loop)
    constructor_of_family := Proof.Core.constructor_of_family.admissible _ (ConstructorOfFamilySpec_adm W) c hch (fun _ h => (hmem _ h).constructor_of_family)
    same_family_instance_loop := Proof.Core.same_family_instance_loop.admissible _ (SameFamilyLoopSpec_adm W) c hch (fun _ h => (hmem _ h).same_family_instance_loop)
    same_family_instance := Proof.Core.same_family_instance.admissible _ (SameFamilySpec_adm W) c hch (fun _ h => (hmem _ h).same_family_instance) }

private theorem CoreContractPart8_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart8 W (Lean.Order.CCPO.csup hch) :=
  { spine_type_loop := Proof.Core.spine_type_loop.admissible _ (SpineTypeLoopSpec_adm W) c hch (fun _ h => (hmem _ h).spine_type_loop)
    checked_head_type := Proof.Core.checked_head_type.admissible _ (CheckedHeadTypeSpec_adm W) c hch (fun _ h => (hmem _ h).checked_head_type)
    checked_type_c := Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once.admissible _ (CheckedTypeClosureSpec_adm W) c hch (fun _ h => (hmem _ h).checked_type_c)
    checked_type_cc0 := Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible _ (UnderInferFullClosureSpec_adm W) c hch (fun _ h => (hmem _ h).checked_type_cc0)
    checked_type_cc1 := Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once.admissible _ (CheckedTypeClosure1Spec_adm W) c hch (fun _ h => (hmem _ h).checked_type_cc1)
    checked_type_cc2 := Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible _ (CheckedTypeClosure2Spec_adm W) c hch (fun _ h => (hmem _ h).checked_type_cc2)
    projection_type_loop0 := Proof.Core.projection_type_loop0.admissible _ (ProjTypeLoop0Spec_adm W) c hch (fun _ h => (hmem _ h).projection_type_loop0)
    projection_type_loop0_0 := Proof.Core.projection_type_loop0_loop0.admissible _ (ProjTypeLoop0Loop0Spec_adm W) c hch (fun _ h => (hmem _ h).projection_type_loop0_0)
    infer_c := Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible _ (InferClosureSpec_adm W) c hch (fun _ h => (hmem _ h).infer_c)
    infer_c1 := Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.admissible _ (InferCompoundClosureFnSpec_adm W) c hch (fun _ h => (hmem _ h).infer_c1)
    infer_c2 := Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.admissible _ (InferCompoundClosureFnSpec_adm W) c hch (fun _ h => (hmem _ h).infer_c2)
    infer_compound_loop0 := Proof.Core.infer_compound_loop0.admissible _ (InferCompoundLoop0Spec_adm W) c hch (fun _ h => (hmem _ h).infer_compound_loop0)
    infer_compound_loop1 := Proof.Core.infer_compound_loop1.admissible _ (InferCompoundLoop1Spec_adm W) c hch (fun _ h => (hmem _ h).infer_compound_loop1)
    infer_compound := Proof.Core.infer_compound.admissible _ (InferSpec_adm W) c hch (fun _ h => (hmem _ h).infer_compound)
    infer_compound_c := Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible _ (UnderInferFullClosureSpec_adm W) c hch (fun _ h => (hmem _ h).infer_compound_c)
    infer_compound_c2 := Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible _ (UnderInferFullClosureSpec_adm W) c hch (fun _ h => (hmem _ h).infer_compound_c2)
    infer_compound_c4 := Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once.admissible _ (InferCompoundClosure4Spec_adm W) c hch (fun _ h => (hmem _ h).infer_compound_c4)
    check_argument := Proof.Core.check_argument.admissible _ (CheckArgumentSpec_adm W) c hch (fun _ h => (hmem _ h).check_argument) }

private theorem CoreContractPart9_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart9 W (Lean.Order.CCPO.csup hch) :=
  { under_congruent_step := Proof.Core.under01Boolcongruent_stepclosure.admissible _ (UnderCongruentStepSpec_adm W) c hch (fun _ h => (hmem _ h).under_congruent_step)
    congruent := Proof.Core.congruent.admissible _ (CongruentSpec_adm W) c hch (fun _ h => (hmem _ h).congruent)
    congruent_body := Proof.Core.congruent_body.admissible _ (CongruentBodySpec_adm W) c hch (fun _ h => (hmem _ h).congruent_body)
    congruent_step_loop := Proof.Core.congruent_step_loop.admissible _ (CongruentStepLoopSpec_adm W) c hch (fun _ h => (hmem _ h).congruent_step_loop)
    congruent_step := Proof.Core.congruent_step.admissible _ (CongruentBodySpec_adm W) c hch (fun _ h => (hmem _ h).congruent_step)
    congruent_step_c := Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once.admissible _ (CongruentStepClosureSpec_adm W) c hch (fun _ h => (hmem _ h).congruent_step_c)
    telescope_signature_c := Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once.admissible _ (TelescopeSignatureClosureSpec_adm W) c hch (fun _ h => (hmem _ h).telescope_signature_c)
    telescope_signature := Proof.Core.telescope_signature.admissible _ (TelescopeSignatureSpec_adm W) c hch (fun _ h => (hmem _ h).telescope_signature)
    declared_signature := Proof.Core.declared_signature.admissible _ (DeclaredSignatureSpec_adm W) c hch (fun _ h => (hmem _ h).declared_signature)
    signature := Proof.Core.signature.admissible _ (SignatureSpec_adm W) c hch (fun _ h => (hmem _ h).signature)
    static_proof := Proof.Core.static_proof.admissible _ (StaticProofSpec_adm W) c hch (fun _ h => (hmem _ h).static_proof)
    proof_irrelevant := Proof.Core.proof_irrelevant.admissible _ (ProofIrrelevantSpec_adm W) c hch (fun _ h => (hmem _ h).proof_irrelevant)
    conv_spines_loop := Proof.Core.conv_spines_loop.admissible _ (ConvSpinesLoopSpec_adm W) c hch (fun _ h => (hmem _ h).conv_spines_loop)
    conv_spines := Proof.Core.conv_spines.admissible _ (ConvSpinesSpec_adm W) c hch (fun _ h => (hmem _ h).conv_spines)
    probe_spines_loop := Proof.Core.probe_spines_loop.admissible _ (ProbeSpinesLoopSpec_adm W) c hch (fun _ h => (hmem _ h).probe_spines_loop)
    probe_spines := Proof.Core.probe_spines.admissible _ (ConvSpinesSpec_adm W) c hch (fun _ h => (hmem _ h).probe_spines) }

private theorem CoreContractPart10_adm (W : World) {c : Proof.Core.Functions → Prop}
    (hch : Lean.Order.chain c) (hmem : ∀ fs, c fs → CoreContract W fs) :
    CoreContractPart10 W (Lean.Order.CCPO.csup hch) :=
  { conv_pis_loop := Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop.admissible _ (ConvPisLoopSpec_adm W) c hch (fun _ h => (hmem _ h).conv_pis_loop)
    conv_pis_c := Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut.admissible _ (ConvPisClosureSpec_adm W) c hch (fun _ h => (hmem _ h).conv_pis_c)
    conv_pis := Proof.Core.conv_pis.admissible _ (ConvPisSpec_adm W) c hch (fun _ h => (hmem _ h).conv_pis)
    body_type := Proof.Core.body_type.admissible _ (BodyTypeSpec_adm W) c hch (fun _ h => (hmem _ h).body_type)
    conv_lambdas_loop := Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop.admissible _ (ConvLambdasLoopSpec_adm W) c hch (fun _ h => (hmem _ h).conv_lambdas_loop)
    conv_lambdas_c := Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut.admissible _ (ConvLambdasClosureSpec_adm W) c hch (fun _ h => (hmem _ h).conv_lambdas_c)
    conv_lambdas := Proof.Core.conv_lambdas.admissible _ (ConvLambdasSpec_adm W) c hch (fun _ h => (hmem _ h).conv_lambdas)
    conv_eta_c := Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible _ (ConvEtaClosureSpec_adm W) c hch (fun _ h => (hmem _ h).conv_eta_c)
    conv_eta := Proof.Core.conv_eta.admissible _ (ConvEtaSpec_adm W) c hch (fun _ h => (hmem _ h).conv_eta)
    conv_structure_eta_loop := Proof.Core.conv_structure_eta_loop.admissible _ (ConvStructureEtaLoopSpec_adm W) c hch (fun _ h => (hmem _ h).conv_structure_eta_loop)
    conv_structure_eta := Proof.Core.conv_structure_eta.admissible _ (ConvTypesSpec_adm W) c hch (fun _ h => (hmem _ h).conv_structure_eta)
    conv_unit := Proof.Core.conv_unit.admissible _ (ConvTypesSpec_adm W) c hch (fun _ h => (hmem _ h).conv_unit)
    conv_cold := Proof.Core.conv_cold.admissible _ (ConvStepSpec_adm W) c hch (fun _ h => (hmem _ h).conv_cold)
    conv_delta := Proof.Core.conv_delta.admissible _ (ConvStepSpec_adm W) c hch (fun _ h => (hmem _ h).conv_delta)
    conv_step := Proof.Core.conv_step.admissible _ (ConvStepSpec_adm W) c hch (fun _ h => (hmem _ h).conv_step)
    conv_c := Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once.admissible _ (ConvClosureSpec_adm W) c hch (fun _ h => (hmem _ h).conv_c)
    conv_loop0 := Proof.Core.conv_loop0.admissible _ (ConvLoop0Spec_adm W) c hch (fun _ h => (hmem _ h).conv_loop0)
    conv := Proof.Core.conv.admissible _ (ConvTypesSpec_adm W) c hch (fun _ h => (hmem _ h).conv) }

theorem CoreContract_admissible (W : World) :
    Lean.Order.admissible (CoreContract W) := by
  intro c hch hmem
  have p1 := CoreContractPart1_adm W hch hmem
  have p2 := CoreContractPart2_adm W hch hmem
  have p3 := CoreContractPart3_adm W hch hmem
  have p4 := CoreContractPart4_adm W hch hmem
  have p5 := CoreContractPart5_adm W hch hmem
  have p6 := CoreContractPart6_adm W hch hmem
  have p7 := CoreContractPart7_adm W hch hmem
  have p8 := CoreContractPart8_adm W hch hmem
  have p9 := CoreContractPart9_adm W hch hmem
  have p10 := CoreContractPart10_adm W hch hmem
  exact
    { eval := p1.eval, eval_leaf := p1.eval_leaf, eval_memo := p1.eval_memo,
      eval_memo_c0 := p1.eval_memo_c0, eval_memo_c1 := p1.eval_memo_c1,
      eval_memo_c2 := p1.eval_memo_c2, eval_compound := p1.eval_compound,
      scoped_eval := p1.scoped_eval, scoped_eval_c := p1.scoped_eval_c,
      eval_let_loop := p1.eval_let_loop, eval_let := p1.eval_let,
      eval_lam_args_loop := p1.eval_lam_args_loop, eval_lam_args := p1.eval_lam_args,
      eval_app := p1.eval_app, eval_app_loop3 := p1.eval_app_loop3,
      eval_app_loop4 := p1.eval_app_loop4, eval_app_loop5 := p1.eval_app_loop5,
      eval_app_loop6 := p1.eval_app_loop6,
      eval_app_loop0 := p2.eval_app_loop0, eval_app_loop0_0 := p2.eval_app_loop0_0,
      eval_app_loop0_1 := p2.eval_app_loop0_1, eval_app_loop0_2 := p2.eval_app_loop0_2,
      eval_app_loop1 := p2.eval_app_loop1, eval_app_loop1_0 := p2.eval_app_loop1_0,
      eval_app_loop1_1 := p2.eval_app_loop1_1, eval_app_loop1_2 := p2.eval_app_loop1_2,
      eval_app_loop2 := p2.eval_app_loop2, eval_app_loop2_0 := p2.eval_app_loop2_0,
      eval_app_loop2_1 := p2.eval_app_loop2_1, eval_app_loop2_2 := p2.eval_app_loop2_2,
      eval_app_loop7 := p2.eval_app_loop7, eval_app_loop7_0 := p2.eval_app_loop7_0,
      eval_app_loop7_1 := p2.eval_app_loop7_1, eval_app_loop7_2 := p2.eval_app_loop7_2,
      eval_app_loop8 := p2.eval_app_loop8, eval_app_loop8_0 := p2.eval_app_loop8_0,
      eval_app_loop8_1 := p2.eval_app_loop8_1, eval_app_loop8_2 := p2.eval_app_loop8_2,
      eval_app_loop9 := p3.eval_app_loop9, eval_app_loop9_0 := p3.eval_app_loop9_0,
      eval_app_loop9_1 := p3.eval_app_loop9_1, eval_app_loop9_2 := p3.eval_app_loop9_2,
      eval_app_loop10 := p3.eval_app_loop10, eval_app_loop10_0 := p3.eval_app_loop10_0,
      eval_app_loop10_1 := p3.eval_app_loop10_1, eval_app_loop10_2 := p3.eval_app_loop10_2,
      eval_app_loop11 := p3.eval_app_loop11, eval_app_loop11_0 := p3.eval_app_loop11_0,
      eval_app_loop11_1 := p3.eval_app_loop11_1, eval_app_loop11_2 := p3.eval_app_loop11_2,
      eval_app_loop12 := p3.eval_app_loop12, eval_app_loop12_0 := p3.eval_app_loop12_0,
      eval_app_loop12_1 := p3.eval_app_loop12_1, eval_app_loop12_2 := p3.eval_app_loop12_2,
      eval_app_loop13 := p3.eval_app_loop13, eval_app_loop13_0 := p3.eval_app_loop13_0,
      eval_app_loop13_1 := p3.eval_app_loop13_1, eval_app_loop13_2 := p3.eval_app_loop13_2,
      local_ := p4.local_, apply := p4.apply, apply_many_loop := p4.apply_many_loop,
      apply_many := p4.apply_many, apply_spine := p4.apply_spine, project := p4.project,
      string_constructor := p4.string_constructor, checked_type := p4.checked_type,
      projection_type := p4.projection_type, step := p4.step, step_c := p4.step_c,
      unfold := p4.unfold, iota := p4.iota, quot := p4.quot, whnf := p4.whnf,
      observe_whnf := p4.observe_whnf, whnf_walk := p4.whnf_walk,
      whnf_walk_loop0 := p4.whnf_walk_loop0, scoped_whnf := p4.scoped_whnf,
      lam_domain := p5.lam_domain, ty_value := p5.ty_value, ty_pi := p5.ty_pi,
      pi_domain := p5.pi_domain, pi_apply := p5.pi_apply, instantiate := p5.instantiate,
      const_type := p5.const_type, head_type := p5.head_type, value_type := p5.value_type,
      value_type_c := p5.value_type_c, spine_type := p5.spine_type,
      string_type := p5.string_type, infer := p5.infer,
      value_sort_level := p5.value_sort_level, source_sort_level := p5.source_sort_level,
      sort_level := p5.sort_level, type_level := p5.type_level,
      type_level_c := p5.type_level_c, type_level_cc := p5.type_level_cc,
      is_prop_type := p5.is_prop_type, is_prop_type_c := p5.is_prop_type_c,
      is_prop_type_cc := p5.is_prop_type_cc,
      make_local := p6.make_local, string_list_loop := p6.string_list_loop,
      string_list := p6.string_list, as_nat := p6.as_nat,
      nat_from_whnf_loop := p6.nat_from_whnf_loop, nat_from_whnf := p6.nat_from_whnf,
      delta_step := p6.delta_step, delta_step_c := p6.delta_step_c,
      definition := p6.definition, unfold_body := p6.unfold_body,
      native_arithmetic := p6.native_arithmetic,
      increment_operand_loop := p6.increment_operand_loop,
      increment_operand := p6.increment_operand, conv_types := p6.conv_types,
      k_constructor := p7.k_constructor, structure_eta_loop := p7.structure_eta_loop,
      structure_eta := p7.structure_eta,
      proof_only_structure_loop := p7.proof_only_structure_loop,
      proof_only_structure := p7.proof_only_structure,
      fields_are_proofs := p7.fields_are_proofs,
      fields_are_proofs_c := p7.fields_are_proofs_c,
      major_premise_loop := p7.major_premise_loop, major_premise := p7.major_premise,
      constructor_of_family_loop := p7.constructor_of_family_loop,
      constructor_of_family := p7.constructor_of_family,
      same_family_instance_loop := p7.same_family_instance_loop,
      same_family_instance := p7.same_family_instance,
      spine_type_loop := p8.spine_type_loop, checked_head_type := p8.checked_head_type,
      checked_type_c := p8.checked_type_c, checked_type_cc0 := p8.checked_type_cc0,
      checked_type_cc1 := p8.checked_type_cc1, checked_type_cc2 := p8.checked_type_cc2,
      projection_type_loop0 := p8.projection_type_loop0,
      projection_type_loop0_0 := p8.projection_type_loop0_0,
      infer_c := p8.infer_c, infer_c1 := p8.infer_c1, infer_c2 := p8.infer_c2,
      infer_compound_loop0 := p8.infer_compound_loop0,
      infer_compound_loop1 := p8.infer_compound_loop1,
      infer_compound := p8.infer_compound, infer_compound_c := p8.infer_compound_c,
      infer_compound_c2 := p8.infer_compound_c2, infer_compound_c4 := p8.infer_compound_c4,
      check_argument := p8.check_argument,
      under_congruent_step := p9.under_congruent_step, congruent := p9.congruent,
      congruent_body := p9.congruent_body, congruent_step_loop := p9.congruent_step_loop,
      congruent_step := p9.congruent_step, congruent_step_c := p9.congruent_step_c,
      telescope_signature_c := p9.telescope_signature_c,
      telescope_signature := p9.telescope_signature,
      declared_signature := p9.declared_signature, signature := p9.signature,
      static_proof := p9.static_proof, proof_irrelevant := p9.proof_irrelevant,
      conv_spines_loop := p9.conv_spines_loop, conv_spines := p9.conv_spines,
      probe_spines_loop := p9.probe_spines_loop, probe_spines := p9.probe_spines,
      conv_pis_loop := p10.conv_pis_loop, conv_pis_c := p10.conv_pis_c,
      conv_pis := p10.conv_pis, body_type := p10.body_type,
      conv_lambdas_loop := p10.conv_lambdas_loop, conv_lambdas_c := p10.conv_lambdas_c,
      conv_lambdas := p10.conv_lambdas, conv_eta_c := p10.conv_eta_c,
      conv_eta := p10.conv_eta, conv_structure_eta_loop := p10.conv_structure_eta_loop,
      conv_structure_eta := p10.conv_structure_eta, conv_unit := p10.conv_unit,
      conv_cold := p10.conv_cold, conv_delta := p10.conv_delta,
      conv_step := p10.conv_step, conv_c := p10.conv_c,
      conv_loop0 := p10.conv_loop0, conv := p10.conv }

end Layered.Nbe.Physical
