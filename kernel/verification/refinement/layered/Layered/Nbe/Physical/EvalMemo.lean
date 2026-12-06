import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.KeyEnv

/-!
# Physical-Gate Proof 2: `eval_memo` + Closures (`Proof.Core.eval_memo*`)

Proves `eval_memo_step` (unconditionally discharging `fast_key_env` via
`fast_key_env_spec`) and its three guarded-call closures (`closure`,
`closure_1`, `closure_2`) on `Proof.Core`:
- `has_free = true, short_bound ≠ 0` → `guarded closure`,
- `has_free = true, short_bound = 0` → `View.root_of` + `local_eval` cache hit/miss + `Derives.eval_agree`,
- `has_free = false` → `fast_key_env` + `scoped_eval` or `s.eval` cache hit/miss + `Derives.eval_agree`,
with uniform `EnginePost` on both `Ok` and `Err`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem pack_inj_u32' {a b c d : U32}
    (h : a.val * 2 ^ 32 + b.val = c.val * 2 ^ 32 + d.val) : a = c ∧ b = d := by
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

theorem eval_memo_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosureSpec W
      (Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow h

theorem eval_memo_closure1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosureSpec W
      (Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow h

theorem eval_memo_closure2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosureSpec W
      (Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow h

/-- Physical-gate step theorem for `nbe.Engine.eval_memo` on `Proof.Core`. -/
theorem eval_memo_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval_memo (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_memo.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  by_cases hgt : m.free > 0#u32
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)] at h
    have hb : nbe.View.has_free vw e = ok true := by
      unfold nbe.View.has_free nbe.View.free
      rw [hm, bind_ok, bind_ok]
      exact congrArg ok (decide_eq_true hgt)
    have hhf : HasFree W e := hinv.world.metaHasFreeTrue vw e hvw hb
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    split at h
    · -- `short_bound ≠ 0`: guarded `eval_compound`
      rcases guarded_spec hinv h with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
      · exact ⟨G, hp, trivial⟩
      · have hp1 : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hp2, hres⟩ := hc.eval_memo_c0 hinv1 hrep hbel hallow hcall
        have hp3 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
        refine ⟨G2, (hp1.trans hp2).trans hp3, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok v => exact hres
    · -- `short_bound = 0`: `root_of` + `local_eval` cache
      rename_i hsb0
      have hsbEq : sb = 0#u16 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hsb0)
      have havoid : ∀ i, Avoids W e i := hinv.world.metaShortBound vw e m sb hvw hm hsb hsbEq
      obtain ⟨root, hroot, h⟩ := bind_eq_ok h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw hrep hroot
      have hAgree : Agree W e (.mk σ.substOpt []) σ :=
        ⟨rfl, fun i hna => absurd (havoid i) hna⟩
      have hRestr : (CEnv.mk σ.substOpt []).Restricts σ :=
        ⟨rfl, fun _ _ hv => by cases hv⟩
      cases o with
      | some v1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨root0, e0, σ0, a, hkEq, hr0, hv1, hsc0, hu0, hev0⟩ :=
          hinv.localEval key v1 (table_get_has' ho)
        obtain ⟨hrEq, heEq⟩ := pack_inj_u32' (hkEq.symm.trans (pack_val hkey))
        subst hrEq; subst heEq
        have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
        subst hσEq
        refine ⟨G, EnginePost.refl hinv, a, hv1, fun k _ => hsc0 k CEnv.Below.root,
          by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
        rw [evalOrigin_has_free hhf]
        intro Δ' hcur hΔ'
        exact Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
      | none =>
        obtain ⟨⟨r1, self1⟩, hguard, h⟩ := bind_eq_ok h
        have hrootAllow : (G.handles.env root).Allows Δ := by rw [hrootOrig]; trivial
        have hres1 : EvalResult W G Δ en self1 root e (.mk σ.substOpt []) r1 := by
          rcases guarded_spec hinv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
          · exact ⟨G, hp, trivial⟩
          · have hp1 : EnginePost W G Δ en { en with depth := d1 } G :=
              hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
            obtain ⟨G2, hp2, hres⟩ := hc.eval_memo_c1 hinv1 hrootRep CEnv.Below.root hrootAllow hcall
            have hp3 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
              hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
            refine ⟨G2, (hp1.trans hp2).trans hp3, ?_⟩
            cases r1 with
            | Err _ => trivial
            | Ok v => exact hres
        obtain ⟨G1, hp1, hok1⟩ := hres1
        cases r1 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, trivial⟩
        | Ok val =>
          obtain ⟨t', ht', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨a, hvalR, hsc0, hu0, hev0⟩ := hok1
          rw [evalOrigin_has_free hhf] at hu0 hev0
          have hp2 := hp1.inv.setLocalEval ht' (pack_val hkey) (hrootRep.mono hp1.ext)
            hvalR hsc0 hu0 hev0
          refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, fun k _ => hsc0 k CEnv.Below.root,
            by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
          rw [evalOrigin_has_free hhf]
          intro Δ' hcur hΔ'
          exact Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
    obtain ⟨⟨r0, self1⟩, hfk, h⟩ := bind_eq_ok h
    have hb : nbe.View.has_free vw e = ok false := by
      unfold nbe.View.has_free nbe.View.free
      rw [hm, bind_ok, bind_ok]
      exact congrArg ok (decide_eq_false hgt)
    have hnf : ¬ HasFree W e :=
      hinv.world.metaHasFree vw e false hvw hb rfl (.inl ⟨m, hm⟩)
    obtain ⟨G1, hp1, hfkOut⟩ := fast_key_env_spec W hinv hrep hnf hallow hvw hm hfk
    cases r0 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok keyEnv =>
      obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
      have hKeyAllow : (G1.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
      have hKeyEnvEq : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      change (if keyEnv ≥ self1.first_trial_env then _ else _) = ok (r, en') at h
      split at h
      · -- `keyEnv >= first_trial_env`: delegate to `scoped_eval`
        obtain ⟨G2, hp2, hscOut⟩ := hc.scoped_eval hp1.inv hkeyRep
          (hp1.sameD.symm ▸ hBelow _ hbel) hnf hKeyAllow h
        refine ⟨G2, hp1.trans hp2, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok v =>
          obtain ⟨a, hvr, hsc', hu', hev'⟩ := hscOut
          have hKeyOrigEq : G2.handles.env keyEnv = G1.handles.env keyEnv :=
            hp2.ghost.envOrigin hkeyRep
          have hEnvOrigEq : G2.handles.env env1 = G.handles.env env1 :=
            (hp1.trans hp2).ghost.envOrigin hrep
          rw [evalOrigin_no_free hnf, hKeyOrigEq] at hu' hev'
          refine ⟨a, hvr, fun k hk => hsc' k (hBelow k hk), ?_, ?_⟩
          · rw [evalOrigin_no_free hnf, hEnvOrigEq]
            exact hu'.trans hKeyUsable
          · rw [evalOrigin_no_free hnf, hEnvOrigEq]
            intro Δ' hcur hΔ'
            exact Derives.eval_agree (hev' Δ' hcur (hKeyUsable Δ' hΔ')) rfl hAgree hRestr
      · -- `keyEnv < first_trial_env`: `s.eval` cache hit/miss
        obtain ⟨key, hkey, h⟩ := bind_eq_ok h
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        cases o with
        | some v1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨env0, e0, σ0, a, hkEq, hr0, hv1, hsc0, hu0, hev0⟩ :=
            hp1.inv.cache.eval key v1 (table_get_has' ho)
          obtain ⟨henvEq, heEq⟩ := pack_inj_u32' (hkEq.symm.trans (pack_val hkey))
          subst henvEq; subst heEq
          have hσEq : σ0 = σ' := Reads.functional hr0 hkeyRep
          subst hσEq
          refine ⟨G1, hp1, a, hv1, fun k hk => hsc0 k (hBelow k hk), ?_, ?_⟩
          · rw [evalOrigin_no_free hnf, hKeyEnvEq]
            exact hu0.trans hKeyUsable
          · rw [evalOrigin_no_free hnf, hKeyEnvEq]
            intro Δ' hcur hΔ'
            exact Derives.eval_agree (hev0 Δ' hcur (hKeyUsable Δ' hΔ')) rfl hAgree hRestr
        | none =>
          obtain ⟨⟨r1, self2⟩, hguard, h⟩ := bind_eq_ok h
          have hres2 : EvalResult W G1 Δ self1 self2 keyEnv e σ' r1 := by
            rcases guarded_spec hp1.inv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
            · exact ⟨G1, hp, trivial⟩
            · have hpA : EnginePost W G1 Δ self1 { self1 with depth := d1 } G1 :=
                hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
              obtain ⟨G2, hpB, hres⟩ := hc.eval_memo_c2 hinv1 hkeyRep
                (hp1.sameD.symm ▸ hBelow _ hbel) hKeyAllow hcall
              have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
                hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
              refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
              cases r1 with
              | Err _ => trivial
              | Ok v => exact hres
          obtain ⟨G2, hp2, hok2⟩ := hres2
          cases r1 with
          | Err e0 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp1.trans hp2, trivial⟩
          | Ok val1 =>
            obtain ⟨t', ht', h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨a, hvalR, hsc', hu', hev'⟩ := hok2
            have hKeyOrigEq : G2.handles.env keyEnv = G1.handles.env keyEnv :=
              hp2.ghost.envOrigin hkeyRep
            have hEnvOrigEq : G2.handles.env env1 = G.handles.env env1 :=
              (hp1.trans hp2).ghost.envOrigin hrep
            rw [evalOrigin_no_free hnf] at hu' hev'
            have hp3 := hp2.inv.setEval ht' (pack_val hkey) (hkeyRep.mono hp2.ext)
              hvalR hsc' hu' hev'
            refine ⟨G2, (hp1.trans hp2).trans hp3, a, hvalR.mono hp3.ext,
              fun k hk => hsc' k (hBelow k hk), ?_, ?_⟩
            · rw [evalOrigin_no_free hnf, hEnvOrigEq]
              exact (hKeyOrigEq ▸ hu').trans hKeyUsable
            · rw [evalOrigin_no_free hnf, hEnvOrigEq]
              intro Δ' hcur hΔ'
              exact Derives.eval_agree ((hKeyOrigEq ▸ hev') Δ' hcur (hKeyUsable Δ' hΔ')) rfl hAgree hRestr

end Layered.Nbe.Physical
