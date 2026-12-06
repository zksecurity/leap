import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesA1
import Layered.Nbe.LookupPeelBE

/-!
# Batch A1 Evaluation Core (`scoped_eval`, `eval`, `eval_compound`, `eval_let`)

Proves the 6 core evaluation step theorems on `Proof.Core`:
- `scoped_eval_closure_step` (`scoped_eval.closure`)
- `scoped_eval_step` (`scoped_eval`, using `Inv.trialEvals` and `Inv.envsRead.2`)
- `eval_step` (`eval`, dispatching `Bound` via `view_lookup_spec` + `Inv.envOrigin`,
  compounds via `eval_memo`, leaves via `eval_leaf`)
- `eval_compound_step` (`eval_compound`, dispatching `App`, `Lam`, `Pi`, `Let`, `Proj`)
- `eval_let_loop_step` and `eval_let_step` (`eval_let` chain via `Inv.of_extend`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem vec_index_mut_usize_spec'' {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem mem_vec_set {α : Type} {v : alloc.vec.Vec α} {i : Usize} {y x : α}
    (h : x ∈ (v.set i y).val) : x ∈ v.val ∨ x = y := by
  have hmem : x ∈ v.val.set i.val y := by simpa [alloc.vec.Vec.set] using h
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  by_cases hki : k = i.val
  · subst hki
    rw [List.getElem_set_self hk] at hget
    exact .inr hget.symm
  · have hlt : k < v.val.length := by simpa [List.length_set] using hk
    rw [List.getElem_set_ne (Ne.symm hki)] at hget
    exact .inl (hget ▸ List.getElem_mem hlt)

theorem evalOrigin_refines_of_hasFree {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e1 e2 : U32}
    (hallow : (H.env env1).Allows Δ)
    (himp : HasFree W e1 → HasFree W e2) :
    (evalOrigin W Δ H env1 e1).Refines (evalOrigin W Δ H env1 e2) := by
  unfold evalOrigin
  by_cases h1 : HasFree W e1
  · simp only [h1, himp h1, ↓reduceIte]; exact LocalOrigin.Refines.refl _
  · by_cases h2 : HasFree W e2
    · simp only [h1, h2, ↓reduceIte]
      intro Δ' hΔ'
      cases ho : H.env env1 with
      | independent => trivial
      | dependent c => rw [ho] at hallow; exact hΔ'.trans hallow
    · simp only [h1, h2, ↓reduceIte]; exact LocalOrigin.Refines.refl _

theorem evalOrigin_env_refines {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e : U32} (hallow : (H.env env1).Allows Δ) :
    (H.env env1).Refines (evalOrigin W Δ H env1 e) := by
  unfold evalOrigin
  split
  · intro Δ' hΔ'
    cases ho : H.env env1 with
    | independent => trivial
    | dependent c => rw [ho] at hallow; exact hΔ'.trans hallow
  · exact LocalOrigin.Refines.refl _

private theorem not_hasFree_bound {W : World} {e i : U32}
    (hnd : W.node e = some (.Bound i)) : ¬ HasFree W e := by
  intro hf
  cases hf <;> simp [hnd] at *

theorem scoped_eval_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosureSpec W
      (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow h

theorem scoped_eval_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ScopedEvalSpec W (Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval (Proof.Core.body fs)) := by
  rw [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep hbel hnf hallow h
  core_opaque dsimp only [Proof.Core.Kernel.nbe.reduction.Engine.scoped_eval.body] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  obtain ⟨entry, hentry, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hmem : entry ∈ en.trial_evals.val := List.mem_of_getElem? (vec_index_usize_eq hentry)
  have hneNone : env1 ≠ nbe.NONE := by
    intro hnone
    obtain ⟨nd, hnd, _, _⟩ := hrep.node
    rw [hnone] at hnd
    simp [Rd.envAt, hinv.envsRead.2] at hnd
  cases s with
  | inr p =>
    have hpEq : p = (r, en') := Result.ok_injective h
    subst hpEq
    have hhit : b = true ∧ entry.expr = e ∧ r = .Ok entry.value ∧ en' = en := by
      cases b with
      | false => cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        split at hs
        · rename_i hexpr
          have := Sum.inr.inj (Result.ok_injective hs)
          exact ⟨rfl, hexpr, (congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
        · cases Result.ok_injective hs
    obtain ⟨hbT, hexprEq, rfl, rfl⟩ := hhit
    have henvEq : entry.env = env1 := by
      unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hb
      simpa [hbT] using (Result.ok_injective hb).symm
    obtain ⟨σ0, a0, hrep0, hval0, hsc0, hu0, hev0⟩ :=
      hinv.trialEvals entry hmem (henvEq.symm ▸ hneNone)
    rw [henvEq] at hrep0 hu0 hev0
    rw [hexprEq] at hev0
    have hσEq : σ0 = σ := Reads.functional hrep0 hrep
    subst hσEq
    refine ⟨G, EnginePost.refl hinv, a0, hval0, hsc0,
      by rw [evalOrigin_no_free hnf]; exact hu0,
      by rw [evalOrigin_no_free hnf]; exact hev0⟩
  | inl _ =>
    obtain ⟨⟨r1, self1⟩, hguard, h⟩ := bind_eq_ok h
    have hres1 : EvalResult W G Δ en self1 env1 e σ r1 := by
      rcases guarded_spec hinv hguard with ⟨e0, rfl, hp⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
      · exact ⟨G, hp, trivial⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hres⟩ := hc.scoped_eval_c hinv1 hrep hbel hallow hcall
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r1 with
        | Err _ => trivial
        | Ok v => exact hres
    obtain ⟨G1, hp1, hok1⟩ := hres1
    cases r1 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨⟨_, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hback := vec_index_mut_usize_spec'' hidx
      subst hback
      obtain ⟨a, hvalR, hsc, hu, hev⟩ := hok1
      have henvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
      rw [evalOrigin_no_free hnf] at hu hev
      have htrial' : TrialEvalsOK W G1
          { self1 with trial_evals := (self1.trial_evals.set (UScalar.cast .Usize i2)
              { env := env1, expr := e, value := val }) } := by
        intro ent hmem' hne'
        rcases mem_vec_set hmem' with hold | rfl
        · exact hp1.inv.trialEvals ent hold hne'
        · exact ⟨σ, a, hrep.mono hp1.ext, hvalR, hsc, henvOrig1.symm ▸ hu, henvOrig1.symm ▸ hev⟩
      have hp2 : EnginePost W G1 Δ self1
          { self1 with trial_evals := (self1.trial_evals.set (UScalar.cast .Usize i2)
              { env := env1, expr := e, value := val }) } G1 :=
        hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htrial'
      refine ⟨G1, hp1.trans hp2, a, hvalR, hsc,
        by rw [evalOrigin_no_free hnf]; exact hu,
        by rw [evalOrigin_no_free hnf]; exact hev⟩

theorem eval_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval (Proof.Core.body fs)) := by
  rw [Proof.Core.eval.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hndW : W.node e = some nd := hinv.world.node vw e nd hvw hnd
  cases nd with
  | Bound i =>
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨G, EnginePost.refl hinv, ?_⟩
    cases r0 with
    | Err _ => trivial
    | Ok v =>
      obtain ⟨hcell, a, hcellA, hreadA⟩ := view_lookup_spec hvw hinv.cache.envChain hrep hr0
      have hnf : ¬ HasFree W e := not_hasFree_bound hndW
      refine ⟨a, hreadA, fun k hσB => CEnv.Below.cell hσB hcellA, ?_, ?_⟩
      · rw [evalOrigin_no_free hnf]
        exact hinv.envOrigin env1 σ i.val v hrep hcell
      · exact fun _ _ _ => .bound hndW hcellA
  | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
    exact hc.eval_memo hinv hrep hbel hallow h
  | Free _ | «Sort» _ | Const _ _ | Nat _ | Str _ =>
    exact hc.eval_leaf hinv hrep hbel hallow h

theorem eval_compound_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalFnSpec W (Proof.Core.eval_compound (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_compound.eq_body]
  intro G Δ en en' env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.eval_compound.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hndW : W.node e = some nd := hinv.world.node vw e nd hvw hnd
  cases nd with
  | App _ _ => exact hc.eval_app hinv hrep hbel hallow h
  | Lam d b =>
    obtain ⟨⟨v1, self1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hr1, hGv1⟩ := Inv.of_push_lam hinv hrep hallow hndW hpush
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
    exact ⟨G1, hp1, .lam d σ b, hr1, fun _ hσB => .lam hσB,
      by rw [hGv1, hevOrig1]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ => .lam hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  | Pi d b =>
    obtain ⟨⟨v1, self1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hr1, hGv1⟩ := Inv.of_push_pi hinv hrep hallow hndW hpush
    have hevOrig1 : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e := by
      unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
    exact ⟨G1, hp1, .pi d σ b, hr1, fun _ hσB => .pi hσB,
      by rw [hGv1, hevOrig1]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ => .pi hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  | Let t val body =>
    exact hc.eval_let hinv hrep hbel hallow hndW h
  | Proj n1 i s =>
    obtain ⟨⟨r1, self1⟩, hev, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hrep hbel hallow hev
    cases r1 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨vs, hvalR, hscS, huS, hevS⟩ := hevOut
      have hevOrigS1 : evalOrigin W Δ G1.handles env1 s = evalOrigin W Δ G.handles env1 s := by
        unfold evalOrigin; rw [hp1.ghost.envOrigin hrep]
      rw [hevOrigS1] at huS hevS
      have hrefS : (evalOrigin W Δ G.handles env1 s).Refines (evalOrigin W Δ G.handles env1 e) :=
        evalOrigin_refines_of_hasFree hallow (HasFree.proj hndW)
      have huVal : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val val) :=
        huS.trans hrefS
      have hvalAllow : (G1.handles.val val).Allows Δ :=
        huVal Δ (evalOrigin_allows_of_env hallow)
      obtain ⟨G2, hp2, hprojOut⟩ := hc.project hp1.inv hvalR (hp1.sameD.symm ▸ hscS _ hbel) hvalAllow h
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok out =>
        obtain ⟨vr, hvr, hscP, huP, hprojEv⟩ := hprojOut
        have hevOrigE2 : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e := by
          unfold evalOrigin; rw [hp12.ghost.envOrigin hrep]
        rw [hevOrigE2]
        refine ⟨vr, hvr, fun k hσB => hscP k (hscS k hσB), huP.trans huVal, ?_⟩
        intro Δ' hcur hΔ'
        have hevS2 := Evidence.mono_locals hp2.ghost.locals hevS
        exact .proj hndW (hevS2 Δ' hcur (hrefS Δ' hΔ')) (hprojEv Δ' hcur (huVal Δ' hΔ'))
  | Bound _ | Free _ | «Sort» _ | Const _ _ | Nat _ | Str _ =>
    exact absurd h (by simp)

theorem eval_let_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLetLoopSpec W (Proof.Core.eval_let_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_let_loop.eq_body]
  intro G Δ en en' env1 e t val body σ r hinv hrep hbel hallow hndW h
  core_opaque dsimp only [Proof.Core.eval_let_loop.body] at h
  obtain ⟨⟨r1, self1⟩, hev1, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hev1Out⟩ := hc.eval hinv hrep hbel hallow hev1
  cases r1 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, trivial⟩
  | Ok v =>
    obtain ⟨aVal, hvR, hscV, huV, hevV⟩ := hev1Out
    have henvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin hrep
    have hevOrigV1 : evalOrigin W Δ G1.handles env1 val = evalOrigin W Δ G.handles env1 val := by
      unfold evalOrigin; rw [henvOrig1]
    rw [hevOrigV1] at huV hevV
    have hrefV : (evalOrigin W Δ G.handles env1 val).Refines (evalOrigin W Δ G.handles env1 e) :=
      evalOrigin_refines_of_hasFree hallow (HasFree.letV hndW)
    have huVal : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val v) :=
      huV.trans hrefV
    have hvalAllow : (G1.handles.val v).Allows Δ := huVal Δ (evalOrigin_allows_of_env hallow)
    obtain ⟨⟨env2, self2⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hrep2, huEnv2⟩ :=
      Inv.of_extend hp1.inv (hrep.mono hp1.ext) hvR (henvOrig1.symm ▸ hallow) hvalAllow hext
    have hp12 := hp1.trans hp2
    have hjoinRef : ((G1.handles.env env1).join (G1.handles.val v)).Refines
        (evalOrigin W Δ G.handles env1 e) := by
      intro Δ' hΔ'
      have he1' : (G1.handles.env env1).Allows Δ' := by
        rw [henvOrig1]; exact evalOrigin_env_refines hallow Δ' hΔ'
      exact (LocalOrigin.join_allows_refines he1' (huVal Δ' hΔ')).1
    have huEnv2E : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env2) :=
      huEnv2.trans hjoinRef
    have henv2Allow : (G2.handles.env env2).Allows Δ :=
      huEnv2E Δ (evalOrigin_allows_of_env hallow)
    have hrefB : (evalOrigin W Δ G2.handles env2 body).Refines
        (evalOrigin W Δ G.handles env1 e) := by
      unfold evalOrigin
      by_cases hfb : HasFree W body
      · simp only [hfb, HasFree.letB hndW hfb, ↓reduceIte]
        exact LocalOrigin.Refines.refl _
      · simp only [hfb, ↓reduceIte]
        exact huEnv2E
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨ndB, hndB, h⟩ := bind_eq_ok h
    have hndBW : W.node body = some ndB := hp2.inv.world.node vw body ndB hvw hndB
    have hbel2 : (σ.push aVal).Below self2.d.val :=
      hp12.sameD.symm ▸ CEnv.Below.push hbel (hscV _ hbel)
    have hbodyRes : EvalResult W G2 Δ self2 en' env2 body (σ.push aVal) r := by
      cases ndB with
      | Let t' v1 b1 => exact hc.eval_let_loop hp2.inv hrep2 hbel2 henv2Allow hndBW h
      | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Nat _ | Str _ | Proj _ _ _ =>
        exact hc.eval hp2.inv hrep2 hbel2 henv2Allow h
    obtain ⟨G3, hp3, hbodyOut⟩ := hbodyRes
    have hp13 := hp12.trans hp3
    refine ⟨G3, hp13, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok out =>
      obtain ⟨vr, hvr, hscB, huB, hevB⟩ := hbodyOut
      have hevOrigB3 : evalOrigin W Δ G3.handles env2 body = evalOrigin W Δ G2.handles env2 body := by
        unfold evalOrigin; rw [hp3.ghost.envOrigin hrep2]
      have hevOrigE3 : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e := by
        unfold evalOrigin; rw [hp13.ghost.envOrigin hrep]
      rw [hevOrigB3] at huB hevB
      rw [hevOrigE3]
      refine ⟨vr, hvr, fun k hσB => hscB k (CEnv.Below.push hσB (hscV k hσB)),
        huB.trans hrefB, ?_⟩
      intro Δ' hcur hΔ'
      have hevV3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hevV
      exact .letE hndW (hevV3 Δ' hcur (hrefV Δ' hΔ')) (hevB Δ' hcur (hrefB Δ' hΔ'))

theorem eval_let_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalLetSpec W (Proof.Core.eval_let (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_let.eq_body]
  intro G Δ en en' env1 e t val body σ r hinv hrep hbel hallow hndW h
  core_opaque dsimp only [Proof.Core.eval_let.body] at h
  exact hc.eval_let_loop hinv hrep hbel hallow hndW h

end Layered.Nbe.Physical
