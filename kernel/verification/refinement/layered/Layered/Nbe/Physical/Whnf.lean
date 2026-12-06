import Layered.Nbe.Physical.Contracts

/-!
# Physical-Gate Proof 6: `whnf` + `observe_whnf` + `whnf_walk` + `whnf_walk_loop0` + `scoped_whnf`

Proves all five `Proof.Core` WHNF components on the 178-component `CoreBlock`:
- `whnf_walk_loop0_step`: loop invariant `TrailOK`, `CacheOK.whnf` hits, `step` transitions,
  and trail accumulation via `SmallVec.push`.
- `whnf_walk_step`: initializes empty trail, runs `whnf_walk_loop0`, and stamps trail nodes
  via `whnf_walk_loop1_spec`.
- `scoped_whnf_step`: exercises `ReductionCheckpoint.new`, `Vec.resize` of `trial_evals`,
  `whnf_walk`, **checkpoint rollback** (`checkpoint_restore_spec`), and **`trial_evals` drain**
  (`scoped_whnf_loop_spec`) on BOTH commit (`Ok`) and error (`Err`) exits.
- `observe_whnf_step`: delegates to `scoped_whnf` or `whnf_walk` and updates `admission.head`.
- `whnf_step`: non-neutral identity (`Derives.whnfRefl`), `CacheOK.whnf` hit, and `in_whnf`
  flag toggle around `observe_whnf` / `whnf_walk`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem whnf_trans {W : World} {Δ : Ctx} {a b c : CVal}
    (h1 : Derives W Δ (.whnf a b)) (h2 : Derives W Δ (.whnf b c)) :
    Derives W Δ (.whnf a c) := by
  generalize hf : Form.whnf a b = f at h1
  induction h1 generalizing a b c with
  | whnfRefl => cases hf; exact h2
  | whnfStep hs _ _ ih => cases hf; exact .whnfStep hs (ih h2 rfl)
  | _ => cases hf

private theorem trailOK_step {W G G' Δ} {en en' : nbe.Engine} {cur next : nbe.V}
    {aCur aNext : CVal} {trail : List nbe.V}
    (htrail : TrailOK W G en cur aCur trail)
    (hp : EnginePost W G Δ en en' G')
    (hsc : ScopedBy aCur.Below aNext)
    (hu : UsableBy (G.handles.val cur) (G'.handles.val next))
    (hev : Evidence W G'.locals (G.handles.val cur) (.whnf aCur aNext)) :
    TrailOK W G' en' next aNext trail := by
  intro node hmem
  obtain ⟨sl, h0, sp0, a0, hget, hneu, ha0, hsc0, hu0, hev0⟩ := htrail node hmem
  have hsv' := hp.ext.vals node (.Neutral h0 sp0) (by simp [Rd.slotVal, hget, hneu])
  unfold Rd.slotVal at hsv'
  cases hg' : en'.s.vals.val[node.val]? with
  | none => simp [hg'] at hsv'
  | some sl' =>
    simp [hg'] at hsv'
    have hnodeOrig : G'.handles.val node = G.handles.val node := hp.ghost.valOrigin ha0
    refine ⟨sl', h0, sp0, a0, rfl, hsv', ha0.mono hp.ext,
      fun k hk => hsc k (hsc0 k hk),
      by rw [hnodeOrig]; exact hu.trans hu0,
      fun Δ' hcur hΔ' => ?_⟩
    rw [hnodeOrig] at hΔ'
    have h1 := Evidence.mono_locals hp.ghost.locals hev0 Δ' hcur hΔ'
    have h2 := hev Δ' hcur (hu0 Δ' hΔ')
    exact whnf_trans h1 h2

private theorem smallvec_push_val {α : Type} {A : Type} {inst : smallvec.Array A α}
    {v v' : smallvec.SmallVec A α} {x : α}
    (h : smallvec.SmallVec.push inst v x = ok v') :
    v'.data.val = v.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨data, hpush, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_eq hpush

private theorem vec_clear_val {T : Type} {A : Type} {v v' : alloc.vec.Vec T}
    (h : alloc.vec.Vec.clear A v = ok v') :
    v'.val = [] := by
  unfold alloc.vec.Vec.clear at h
  cases Result.ok_injective h
  rfl

private theorem vec_drain_full_spec {T : Type} {A : Type} {v v' : alloc.vec.Vec T}
    {iter : alloc.vec.drain.Drain T A}
    (h : alloc.vec.Vec.drain A (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) v () =
      ok (iter, v')) :
    iter.remaining = v.val ∧ v'.val = [] := by
  unfold alloc.vec.Vec.drain
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound at h
  simp only [bind_ok] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [alloc.vec.Vec.len], ?_⟩
    simp [alloc.vec.Vec.len, alloc.vec.Vec.from]
    rfl
  · exact absurd h (by simp)

private theorem vec_resize_eval_mem {v v' : alloc.vec.Vec nbe.reduction.Evaluation}
    {n : Usize} {fill : nbe.reduction.Evaluation}
    (h : alloc.vec.Vec.resize nbe.reduction.Evaluation.Insts.CoreCloneClone v n fill = ok v') :
    ∀ x ∈ v'.val, x ∈ v.val ∨ x = fill := by
  have hsp := alloc.vec.Vec.resize_spec nbe.reduction.Evaluation.Insts.CoreCloneClone v n fill rfl
  rw [h, WP.spec_ok] at hsp
  intro x hx
  rw [hsp] at hx
  unfold List.resize at hx
  simp only [Nat.zero_le, ↓reduceIte] at hx
  rcases List.mem_append.mp hx with ht | hr
  · exact .inl (List.mem_of_mem_take ht)
  · exact .inr (List.eq_of_mem_replicate hr)

private theorem whnf_in_whnf_toggle {W G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en)
    (hbody : WhnfResult W G Δ { en with in_whnf := true } en' v a r) :
    WhnfResult W G Δ en { en' with in_whnf := false } v a r := by
  have hpA : EnginePost W G Δ en { en with in_whnf := true } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
  obtain ⟨G', hpB, hres⟩ := hbody
  have hpC : EnginePost W G' Δ en' { en' with in_whnf := false } G' :=
    hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
  refine ⟨G', (hpA.trans hpB).trans hpC, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok out => exact hres

/-- Physical-gate step theorem for `nbe.Engine.whnf_walk_loop0` on `Proof.Core`. -/
theorem whnf_walk_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    WhnfWalkLoop0Spec W (Proof.Core.whnf_walk_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk_loop0.eq_body]
  intro G Δ en v0 cur trail e1 c1 slot hd sp aCur out hinv hget hneu hread hbel hallow htrail h
  core_opaque dsimp only [Proof.Core.whnf_walk_loop0.body] at h
  simp only [lift, bind_ok] at h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hsEq : s = slot := by
    have hg := vec_index_usize_eq hs
    rw [cast_u32_usize_val, hget] at hg
    exact (Option.some.inj hg).symm
  subst hsEq
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  by_cases hhit : (s.whnf_or_domain != nbe.NONE) = true
  · -- Cache hit on `s.whnf_or_domain`
    simp only [hhit, ↓reduceIte] at hs1
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    have hs2Eq : s2 = s := by
      have hg := vec_index_usize_eq hs2
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst s2
    have hs1Eq : s1 = .inl (en, s.whnf_or_domain, trail, nbe.NONE) := (Result.ok_injective hs1).symm
    subst hs1Eq
    have houtEq : out = .inl (en, s.whnf_or_domain, trail, nbe.NONE) := (Result.ok_injective h2).symm
    subst houtEq
    have hneNone : s.whnf_or_domain ≠ nbe.NONE := by
      simpa [bne_iff_ne] using hhit
    have hmemoEq : s.whnfMemo = s.whnf_or_domain := by
      simp [nbe.Slot.whnfMemo, hneu]
    obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.whnf cur s hget (by rw [hmemoEq]; exact hneNone)
    rw [hmemoEq] at hb0 hu0
    have haEq : a0 = aCur := Reads.functional ha0 hread
    subst haEq
    constructor
    · intro res en' hc'; cases hc'
    · intro en' res trail' u hc'
      cases hc'
      exact ⟨G, b0, EnginePost.refl hinv, hb0, hsc0, hu0, hev0,
        trailOK_step htrail (EnginePost.refl hinv) hsc0 hu0 hev0⟩
  · -- Cache miss: call `Proof.Core.step fs en cur true`
    simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨⟨r0, self1⟩, hstep, hs1⟩ := bind_eq_ok hs1
    obtain ⟨G1, hp1, hstepOut⟩ := hc.step hinv hread hbel hallow hstep
    cases r0 with
    | Err e2 =>
      have hs1Eq : s1 = .inr (.inr (.Err e2, self1)) := (Result.ok_injective hs1).symm
      subst hs1Eq
      have houtEq : out = .inr (.Err e2, self1) := (Result.ok_injective h2).symm
      subst houtEq
      constructor
      · intro res en' hc'; cases hc'; exact ⟨G1, e2, rfl, hp1⟩
      · intro _ _ _ _ hc'; cases hc'
    | Ok val =>
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hcurSlot1 : ∃ sl1, self1.s.vals.val[cur.val]? = some sl1 ∧ sl1.val = .Neutral hd sp := by
        have hsv1 := hp1.ext.vals cur (.Neutral hd sp) (by simp [Rd.slotVal, hget, hneu])
        unfold Rd.slotVal at hsv1
        cases hg1 : self1.s.vals.val[cur.val]? with
        | none => simp [hg1] at hsv1
        | some sl1 => simp [hg1] at hsv1; exact ⟨sl1, rfl, hsv1⟩
      obtain ⟨sl1, hget1, hneu1⟩ := hcurSlot1
      have hcurOrig1 : G1.handles.val cur = G.handles.val cur := hp1.ghost.valOrigin hread
      cases val with
      | none =>
        -- Stuck: push `cur` onto `trail` and return `cur`
        obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
        have hs2Eq : s2 = .inl (self1, cur, trail1) := (Result.ok_injective hs2).symm
        subst hs2Eq
        have hs1Eq : s1 = .inl (self1, cur, trail1, nbe.NONE) := (Result.ok_injective hs1).symm
        subst hs1Eq
        have houtEq : out = .inl (self1, cur, trail1, nbe.NONE) := (Result.ok_injective h2).symm
        subst houtEq
        have htrVal := smallvec_push_val hpush
        have htrail1 : TrailOK W G1 self1 cur aCur trail1.data.val := by
          intro node hmem
          rw [htrVal] at hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact trailOK_step htrail hp1 (fun _ hk => hk)
              (by rw [hcurOrig1]; exact LocalOrigin.Refines.refl _)
              (fun _ _ _ => .whnfRefl) node hmem
          · simp at hmem; subst hmem
            exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, fun _ hk => hk,
              LocalOrigin.Refines.refl _, fun _ _ _ => .whnfRefl⟩
        constructor
        · intro _ _ hc'; cases hc'
        · intro en' res trail' u hc'
          cases hc'
          exact ⟨G1, aCur, hp1, hread.mono hp1.ext, fun _ hk => hk,
            by rw [hcurOrig1]; exact LocalOrigin.Refines.refl _,
            fun _ _ _ => .whnfRefl, htrail1⟩
      | some r1 =>
        obtain ⟨b1, hb1R, hsc1, hu1, hstepEv⟩ := hstepOut
        have hwhnf1 : Evidence W G1.locals (G.handles.val cur) (.whnf aCur b1) :=
          fun Δ' hcur hΔ' => .whnfStep (hstepEv Δ' hcur hΔ') .whnfRefl
        obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v3, hv3, hs2⟩ := bind_eq_ok hs2
        obtain ⟨slR1, hgetR1, hslR1Val, hsvR1⟩ := view_val_spec hv2 hv3
        obtain ⟨b, hb, hs2⟩ := bind_eq_ok hs2
        cases v3 with
        | Neutral hdR1 spR1 =>
          -- `r1` is neutral: push `cur` onto `trail` and recurse via `whnf_walk_loop0`
          cases Result.ok_injective hb
          obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
          have hs2Eq : s2 = .inr (self1, v0, r1, trail1, e1, c1) := (Result.ok_injective hs2).symm
          subst hs2Eq
          have hs1Eq : s1 = .inr (.inl (self1, v0, r1, trail1, e1, c1)) := (Result.ok_injective hs1).symm
          subst hs1Eq
          have htrVal := smallvec_push_val hpush
          have htrail1 : TrailOK W G1 self1 r1 b1 trail1.data.val := by
            intro node hmem
            rw [htrVal] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact trailOK_step htrail hp1 hsc1 hu1 hwhnf1 node hmem
            · simp at hmem; subst hmem
              exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, hsc1,
                hcurOrig1.symm ▸ hu1, hcurOrig1.symm ▸ hwhnf1⟩
          obtain ⟨hrecErr, hrecOk⟩ := hc.whnf_walk_loop0
            hp1.inv hgetR1 hslR1Val hb1R (hp1.sameD.symm ▸ hsc1 _ hbel) (hu1 Δ hallow) htrail1 h2
          constructor
          · intro res en' hout
            obtain ⟨G2, err, rfl, hp2⟩ := hrecErr res en' hout
            exact ⟨G2, err, rfl, hp1.trans hp2⟩
          · intro en' res trail' u hout
            obtain ⟨G2, b2, hp2, hresR, hsc2, hu2, hwhnf2, htrail2⟩ := hrecOk en' res trail' u hout
            refine ⟨G2, b2, hp1.trans hp2, hresR, fun k hk => hsc2 k (hsc1 k hk),
              hu2.trans hu1, fun Δ' hcur hΔ' => ?_, htrail2⟩
            have h1 := Evidence.mono_locals hp2.ghost.locals hwhnf1 Δ' hcur hΔ'
            have h2' := hwhnf2 Δ' hcur (hu1 Δ' hΔ')
            exact whnf_trans h1 h2'
        | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
          -- `r1` is non-neutral: push `cur` onto `trail` and stop!
          cases Result.ok_injective hb
          obtain ⟨trail1, hpush, hs2⟩ := bind_eq_ok hs2
          have hs2Eq : s2 = .inl (self1, r1, trail1) := (Result.ok_injective hs2).symm
          subst hs2Eq
          have hs1Eq : s1 = .inl (self1, r1, trail1, nbe.NONE) := (Result.ok_injective hs1).symm
          subst hs1Eq
          have houtEq : out = .inl (self1, r1, trail1, nbe.NONE) := (Result.ok_injective h2).symm
          subst houtEq
          have htrVal := smallvec_push_val hpush
          have htrail1 : TrailOK W G1 self1 r1 b1 trail1.data.val := by
            intro node hmem
            rw [htrVal] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact trailOK_step htrail hp1 hsc1 hu1 hwhnf1 node hmem
            · simp at hmem; subst hmem
              exact ⟨sl1, hd, sp, aCur, hget1, hneu1, hread.mono hp1.ext, hsc1,
                hcurOrig1.symm ▸ hu1, hcurOrig1.symm ▸ hwhnf1⟩
          constructor
          · intro _ _ hc'; cases hc'
          · intro en' res trail' u hc'
            cases hc'
            exact ⟨G1, b1, hp1, hb1R, hsc1, hu1, hwhnf1, htrail1⟩

/-- Physical-gate step theorem for `nbe.Engine.whnf_walk` on `Proof.Core`. -/
theorem whnf_walk_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NeutralWhnfSpec W (Proof.Core.whnf_walk (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf_walk.eq_body]
  intro G Δ en en' v slot hd sp a r hinv hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.whnf_walk.body] at h
  obtain ⟨trail, hnew, h1⟩ := bind_eq_ok h
  have htrEmpty : trail.data.val = [] := by
    unfold smallvec.SmallVec.new at hnew
    cases Result.ok_injective hnew
    rfl
  obtain ⟨s, hloop0, h2⟩ := bind_eq_ok h1
  obtain ⟨hErr, hOk⟩ := hc.whnf_walk_loop0
    hinv hget hneu hread hbel hallow (fun _ hmem => by rw [htrEmpty] at hmem; cases hmem) hloop0
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
    obtain ⟨G1, err, rfl, hp1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, trivial⟩
  | inl t =>
    obtain ⟨e, cur, trail1, u⟩ := t
    obtain ⟨G1, b, hp1, hcurR, hsc1, hu1, hwhnf1, htrail1⟩ := hOk e cur trail1 u rfl
    obtain ⟨iter, hiter, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨e1, cur1⟩, hloop1, h4⟩ := bind_eq_ok h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
    have hiterEq : iter.remaining = trail1.data.val := by
      unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter at hiter
      cases Result.ok_injective hiter
      rfl
    obtain ⟨hp2, rfl⟩ := whnf_walk_loop1_spec hp1.inv hcurR (hiterEq ▸ htrail1) hloop1
    exact ⟨G1, hp1.trans hp2, b, hcurR.mono hp2.ext, hsc1, hu1,
      Evidence.mono_locals hp2.ghost.locals hwhnf1⟩

/-- Physical-gate step theorem for `nbe.reduction.Engine.scoped_whnf` on `Proof.Core`:
verifies checkpoint capture, `trial_evals` resize, `whnf_walk`, **rollback** via
`checkpoint_restore_spec`, and **`trial_evals` drain** via `scoped_whnf_loop_spec` on both
commit (`Ok`) and error (`Err`) exits. -/
theorem scoped_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NeutralWhnfSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.eq_body]
  intro G Δ en en' v slot hd sp a r hinv hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf.body] at h
  obtain ⟨cp, hcp, h1⟩ := bind_eq_ok h
  obtain ⟨i1, _, h2⟩ := bind_eq_ok h1
  obtain ⟨i2, _, h3⟩ := bind_eq_ok h2
  obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
  have htrial1 : TrialEvalsOK W G { en with first_trial_env := i1, trial_evals := v1 } := by
    intro entry hmem hne
    rcases vec_resize_eval_mem hv1 entry hmem with hold | hfill
    · exact hinv.trialEvals entry hold hne
    · subst hfill; exact absurd rfl hne
  have hpPrep : EnginePost W G Δ en { en with first_trial_env := i1, trial_evals := v1 } G :=
    hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htrial1
  obtain ⟨⟨result, self1⟩, hwalk, h5⟩ := bind_eq_ok h4
  obtain ⟨G1, hpWalk, hwalkOut⟩ := hc.whnf_walk
    hpPrep.inv hget hneu hread hbel hallow hwalk
  have hp01 : EnginePost W G Δ en self1 G1 := hpPrep.trans hpWalk
  obtain ⟨b, _, h6⟩ := bind_eq_ok h5
  obtain ⟨adm, _, h7⟩ := bind_eq_ok h6
  obtain ⟨s, hs, h8⟩ := bind_eq_ok h7
  -- Helper for the `Sum.inl (self1.s, result)` drain path (shared by commit `Ok` and error `Err`).
  have hdrain : ∀ (s1 : nbe.Store) (result1 : core.result.Result nbe.V nbe.Failure),
      s1 = self1.s → result1 = result →
      (do
        let (iter, v2) ← alloc.vec.Vec.drain alloc.alloc.Global
          (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Usize) self1.trial_evals ()
        let s2 ← nbe.reduction.Engine.scoped_whnf_loop iter s1
        ok (result1, { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })) =
        ok (r, en') →
      WhnfResult W G Δ en en' v a r := by
    intro s1 result1 hs1Eq hres1Eq hTail
    subst s1; subst result1
    obtain ⟨⟨iter, v2⟩, hdrv, hTail⟩ := bind_eq_ok hTail
    obtain ⟨s2, hloop, hTail⟩ := bind_eq_ok hTail
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hTail)
    obtain ⟨hrem, hv2Empty⟩ := vec_drain_full_spec hdrv
    have hpLoop : EnginePost W G1 Δ self1 { self1 with s := s2 } G1 :=
      scoped_whnf_loop_spec hpWalk.inv (hrem ▸ hpWalk.inv.trialEvals) hloop
    have hpTail : EnginePost W G1 Δ { self1 with s := s2 }
        { self1 with s := s2, admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 } G1 :=
      hpLoop.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hmem => by rw [hv2Empty] at hmem; cases hmem)
    have hpAll := hp01.trans (hpLoop.trans hpTail)
    refine ⟨G1, hpAll, ?_⟩
    cases result with
    | Err _ => trivial
    | Ok out =>
      obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
      exact ⟨bOut, hbOut.mono (hpLoop.trans hpTail).ext, hsc, hu, hev⟩
  cases result with
  | Err e0 =>
    have hsEq : s = .inl (self1.s, .Err e0) := (Result.ok_injective hs).symm
    subst hsEq
    exact hdrain self1.s (.Err e0) rfl rfl h8
  | Ok out =>
    obtain ⟨bOut, hbOut, hsc, hu, hev⟩ := hwalkOut
    simp only [lift, bind_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inl s2 =>
      have hsEq : s = .inl (s2, .Ok out) := (Result.ok_injective hs).symm
      subst hsEq
      have hs2Eq : s2 = self1.s := by
        split at hs1
        · split at hs1
          · obtain ⟨v2, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨self2, _, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
          · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        · exact (Sum.inl.inj (Result.ok_injective hs1)).symm
      exact hdrain s2 (.Ok out) hs2Eq rfl h8
    | inr p =>
      have hsEq : s = .inr p := (Result.ok_injective hs).symm
      subst hsEq
      have hpEq : p = (r, en') := Result.ok_injective h8
      subst hpEq
      split at hs1
      · rename_i hlt
        split at hs1
        · rename_i hlocEq
          obtain ⟨v2, hv2Clear, hs1⟩ := bind_eq_ok hs1
          obtain ⟨self2, hrest, hs1⟩ := bind_eq_ok hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          have hv2Empty := vec_clear_val hv2Clear
          have houtLt : out.val < cp.vals.val.length := by
            simpa [UScalar.lt_equiv, cast_u32_usize_val, alloc.vec.Vec.len] using hlt
          have hlocLen : self1.s.locals.val.length = cp.locals.val := by
            simpa [alloc.vec.Vec.len] using congrArg UScalar.val hlocEq
          have hvOrig1 : G1.handles.val v = G.handles.val v := hp01.ghost.valOrigin hread
          obtain ⟨hpRest, hbOut2⟩ := checkpoint_restore_spec
            (en1' := { self1 with admission := adm, first_trial_env := nbe.NONE, trial_evals := v2 })
            hinv hcp hp01
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv2Empty⟩
            hget hneu hread houtLt hlocLen hbOut hsc (hvOrig1.symm ▸ hu) (hvOrig1.symm ▸ hev) hrest
          exact ⟨G1, hpRest, bOut, hbOut2, hsc, hu, hev⟩
        · cases Result.ok_injective hs1
      · cases Result.ok_injective hs1

/-- Physical-gate step theorem for `nbe.Engine.observe_whnf` on `Proof.Core`. -/
theorem observe_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ObserveWhnfSpec W (Proof.Core.observe_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.observe_whnf.eq_body]
  intro G Δ en en' v nm start slot hd sp a r hinv hget hneu hread hbel hallow h
  core_opaque dsimp only [Proof.Core.observe_whnf.body] at h
  obtain ⟨b, _, h1⟩ := bind_eq_ok h
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  cases s with
  | inl u =>
    obtain ⟨⟨result, self1⟩, hwalk, h3⟩ := bind_eq_ok h2
    obtain ⟨b1, _, h4⟩ := bind_eq_ok h3
    obtain ⟨G1, hp1, hwalkOut⟩ := hc.whnf_walk
      hinv hget hneu hread hbel hallow hwalk
    cases b1 with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      exact ⟨G1, hp1, hwalkOut⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
      have hpAdm : EnginePost W G1 Δ self1
          { self1 with admission := { self1.admission with head := some nm } } G1 :=
        hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
      refine ⟨G1, hp1.trans hpAdm, ?_⟩
      cases result with
      | Err _ => trivial
      | Ok out => exact hwalkOut
  | inr p =>
    have hpEq : p = (r, en') := Result.ok_injective h2
    subst hpEq
    have hscoped : Proof.Core.Kernel.nbe.reduction.Engine.scoped_whnf fs en v = ok (r, en') := by
      split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        simp only [lift, bind_ok] at hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => cases Result.ok_injective hs
        | inr p1 =>
          have hp1Eq : p1 = (r, en') := Sum.inr.inj (Result.ok_injective hs)
          subst hp1Eq
          split at hs1
          · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
            cases s2 with
            | inl _ => cases Result.ok_injective hs1
            | inr p2 =>
              have hp2Eq : p2 = (r, en') := Sum.inr.inj (Result.ok_injective hs1)
              subst hp2Eq
              split at hs2
              · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                split at hs2
                · obtain ⟨⟨res, self1⟩, hsc, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
                  exact hsc
                · cases Result.ok_injective hs2
              · cases Result.ok_injective hs2
          · cases Result.ok_injective hs1
      · cases Result.ok_injective hs
    exact hc.scoped_whnf hinv hget hneu hread hbel hallow hscoped

/-- Physical-gate step theorem for `nbe.Engine.whnf` on `Proof.Core`. -/
theorem whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    WhnfSpec W (Proof.Core.whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.whnf.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.whnf.body] at h
  obtain ⟨vw, hvw, h1⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
  obtain ⟨slot, hget, hslVal, hsv⟩ := view_val_spec hvw hv2
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
  cases v2 with
  | Neutral hd sp =>
    cases Result.ok_injective hb
    simp only [↓reduceIte, lift, bind_ok] at h3
    obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
    have hsEq : s = slot := by
      have hg := vec_index_usize_eq hs
      rw [cast_u32_usize_val, hget] at hg
      exact (Option.some.inj hg).symm
    subst hsEq
    by_cases hhit : (s.whnf_or_domain != nbe.NONE) = true
    · simp only [hhit, ↓reduceIte] at h4
      obtain ⟨s1, hs1, h5⟩ := bind_eq_ok h4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
      have hs1Eq : s1 = s := by
        have hg := vec_index_usize_eq hs1
        rw [cast_u32_usize_val, hget] at hg
        exact (Option.some.inj hg).symm
      subst s1
      have hneNone : s.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
      have hmemoEq : s.whnfMemo = s.whnf_or_domain := by
        simp [nbe.Slot.whnfMemo, hslVal]
      obtain ⟨a0, b0, ha0, hb0, hsc0, hu0, hev0⟩ := hinv.cache.whnf v s hget (by rw [hmemoEq]; exact hneNone)
      rw [hmemoEq] at hb0 hu0
      have haEq : a0 = a := Reads.functional ha0 hread
      subst haEq
      exact ⟨G, EnginePost.refl hinv, b0, hb0, hsc0, hu0, hev0⟩
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hin : en.in_whnf = true
      · simp only [hin, ↓reduceIte] at h4
        exact hc.whnf_walk hinv hget hslVal hread hbel hallow h4
      · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h4
        have hinvT : Inv W G Δ { en with in_whnf := true } :=
          (hinv.of_control (en' := { en with in_whnf := true })
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals).inv
        have hwalkTail : ∀ (hcall : (do
            let (result, self1) ← Proof.Core.whnf_walk fs { en with in_whnf := true } v
            ok (result, { self1 with in_whnf := false })) = ok (r, en')),
            WhnfResult W G Δ en en' v a r := by
          intro hcall
          obtain ⟨⟨res, self1⟩, hwk, hret⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact whnf_in_whnf_toggle hinv
            (hc.whnf_walk hinvT hget hslVal hread hbel hallow hwk)
        split at h4
        · split at h4
          · obtain ⟨v3, _, h4⟩ := bind_eq_ok h4
            obtain ⟨v4, _, h4⟩ := bind_eq_ok h4
            cases v4 with
            | Neutral h4hd _ =>
              cases h4hd with
              | Const nm _ c =>
                cases c with
                | Definition =>
                  obtain ⟨⟨res, self1⟩, hobs, hret⟩ := bind_eq_ok h4
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
                  exact whnf_in_whnf_toggle hinv
                    (hc.observe_whnf hinvT hget hslVal hread hbel hallow hobs)
                | Opaque | Inductive | Constructor | Recursor | QuotMk | QuotLift | QuotInd =>
                  exact hwalkTail h4
              | Var _ _ | Local _ | Proj _ _ _ => exact hwalkTail h4
            | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
              exact hwalkTail h4
          · exact hwalkTail h4
        · exact hwalkTail h4
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    cases Result.ok_injective hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h3)
    exact ⟨G, EnginePost.refl hinv, a, hread, fun _ hk => hk,
      LocalOrigin.Refines.refl _, fun _ _ _ => .whnfRefl⟩

end Layered.Nbe.Physical
