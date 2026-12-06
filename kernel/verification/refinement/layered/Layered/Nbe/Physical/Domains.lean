import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesB

/-!
# Batch B Group 1: Domain, Type-Handle, and Instantiation Step Theorems (`Domains`)

Proves the `Proof.Core` step theorems for the 6 domain/pi/instantiation components:
- `lam_domain_step`
- `ty_value_step`
- `ty_pi_step`
- `pi_domain_step`
- `pi_apply_step`
- `instantiate_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

private theorem pack_inj_u32_d {a b c d : U32}
    (h : a.val * 2 ^ 32 + b.val = c.val * 2 ^ 32 + d.val) : a = c ∧ b = d := by
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem vec_index_mut_usize_slot {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x', hx', h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hget : v.val[i.val]? = some x' := by
    unfold alloc.vec.Vec.index_usize at hx'
    cases hg : v.val[i.val]? with
    | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx'; exact absurd hx' (by simp)
    | some y =>
      rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at hx'
      cases Result.ok_injective hx'
      rfl
  exact ⟨hget, rfl⟩

private theorem evalOrigin_eq_of_envOrigin {W : World} {Δ : Ctx} {H₁ H₂ : Handles}
    {env1 : nbe.EnvId} {e : U32} (h : H₁.env env1 = H₂.env env1) :
    evalOrigin W Δ H₁ env1 e = evalOrigin W Δ H₂ env1 e := by
  unfold evalOrigin; rw [h]

private theorem evalOrigin_allows_d {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e : U32} (h : (H.env env1).Allows Δ) :
    (evalOrigin W Δ H env1 e).Allows Δ := by
  unfold evalOrigin
  split
  · exact rfl
  · exact h

private theorem evalOrigin_refines_origin {W : World} {Δ : Ctx} {H : Handles}
    {o : LocalOrigin} {env1 : nbe.EnvId} {e : U32}
    (hallow : o.Allows Δ)
    (hEnvUs : UsableBy o (H.env env1))
    (hFree : HasFree W e → ∃ c, o = .dependent c) :
    (evalOrigin W Δ H env1 e).Refines o := by
  intro Δ' hΔ'
  unfold evalOrigin
  by_cases hf : HasFree W e
  · simp only [hf, ↓reduceIte]
    obtain ⟨c, ho⟩ := hFree hf
    have hc1 : Δ.context = c := by rw [ho] at hallow; exact hallow
    have hc2 : Δ'.context = c := by rw [ho] at hΔ'; exact hΔ'
    change Δ'.context = Δ.context
    omega
  · simp only [hf, ↓reduceIte]
    exact hEnvUs Δ' hΔ'

private theorem evalOrigin_refines_join_d {W : World} {Δ : Ctx} {H : Handles}
    {o : LocalOrigin} {a : nbe.V} {env1 env2 : nbe.EnvId} {body : U32}
    (hallowO : o.Allows Δ) (hallowA : (H.val a).Allows Δ)
    (hEnvUs : UsableBy o (H.env env1))
    (hFree : HasFree W body → ∃ c, o = .dependent c)
    (henv2 : UsableBy ((H.env env1).join (H.val a)) (H.env env2)) :
    (evalOrigin W Δ H env2 body).Refines (o.join (H.val a)) := by
  intro Δ' hΔ'
  have hoa := LocalOrigin.join_allows_refines hallowO hallowA
  have hO' : o.Allows Δ' := hoa.2.1 Δ' hΔ'
  have hA' : (H.val a).Allows Δ' := hoa.2.2 Δ' hΔ'
  unfold evalOrigin
  by_cases hf : HasFree W body
  · simp only [hf, ↓reduceIte]
    obtain ⟨c, ho⟩ := hFree hf
    have hc1 : Δ.context = c := by rw [ho] at hallowO; exact hallowO
    have hc2 : Δ'.context = c := by rw [ho] at hO'; exact hO'
    change Δ'.context = Δ.context
    omega
  · simp only [hf, ↓reduceIte]
    have he1A' : ((H.env env1).join (H.val a)).Allows Δ' :=
      (LocalOrigin.join_allows_refines (hEnvUs Δ' hO') hA').1
    exact henv2 Δ' he1A'

private theorem lam_domain_closure_branch {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {v : nbe.V} {slot : nbe.Slot} {d : U32} {env1 : nbe.EnvId}
    {a : CVal} {σ : CEnv} {r : core.result.Result nbe.V nbe.Failure}
    (hinv : Inv W G Δ en)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hdomSlot : slot.val.usesDomainMemo = true)
    (hread : ReadsVal (EngineRd en) v a)
    (henvR : EnvRep (EngineRd en) env1 σ)
    (hσBel : σ.Below en.d.val)
    (hBelInv : ∀ k, a.Below k → σ.Below k)
    (hallow : (G.handles.val v).Allows Δ)
    (hEnvUs : UsableBy (G.handles.val v) (G.handles.env env1))
    (hFreeD : HasFree W d → ∃ c, G.handles.val v = .dependent c)
    (hmkDom : ∀ {Δ' D}, Derives W Δ' (.eval σ d D) → Derives W Δ' (.dom a D))
    (h : (if (slot.whnf_or_domain != nbe.NONE) = true
      then ok (core.result.Result.Ok slot.whnf_or_domain, en)
      else do
        let (r0, self1) ← Proof.Core.eval fs en env1 d
        match r0 with
        | core.result.Result.Ok val =>
          let (s1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot)
              self1.s.vals (UScalar.cast .Usize v)
          ok (core.result.Result.Ok val,
            { self1 with s := { self1.s with vals := index_mut_back { s1 with whnf_or_domain := val } } })
        | core.result.Result.Err _ => ok (r0, self1)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err _ => True
      | .Ok dom =>
        ∃ D, ReadsVal (EngineRd en') dom D ∧ ScopedBy a.Below D ∧
          UsableBy (G.handles.val v) (G'.handles.val dom) ∧
          Evidence W G'.locals (G.handles.val v) (.dom a D) := by
  by_cases hhit : (slot.whnf_or_domain != nbe.NONE) = true
  · simp only [hhit, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hhit
    have hdm : slot.domainMemo = slot.whnf_or_domain := by
      simp [nbe.Slot.domainMemo, hdomSlot]
    obtain ⟨a0, D, ha0, hD, hsc, hu, hev⟩ := hinv.cache.domain v slot hget (hdm ▸ hne)
    rw [hdm] at hD hu
    have haEq : a0 = a := Reads.functional ha0 hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, D, hD, hsc, hu, hev⟩
  · simp only [hhit] at h
    obtain ⟨⟨r0, self1⟩, heval, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv henvR hσBel (hEnvUs Δ hallow) heval
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨⟨s1, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hget1, rfl⟩ := vec_index_mut_usize_slot hidx
      rw [cast_u32_usize_val] at hget1
      have hs1Val : s1.val = slot.val := by
        have hsv0 : (EngineRd en).slotVal v = some slot.val := by simp [Rd.slotVal, hget]
        have hsv1 := hp1.ext.vals v slot.val hsv0
        simp only [Rd.slotVal, hget1, Option.map_some, Option.some.injEq] at hsv1
        exact hsv1
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hevOut
      have hevOrigEq : evalOrigin W Δ G1.handles env1 d = evalOrigin W Δ G.handles env1 d :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hevOrigEq] at huD hevD
      have hRef : (evalOrigin W Δ G.handles env1 d).Refines (G.handles.val v) :=
        evalOrigin_refines_origin hallow hEnvUs hFreeD
      have hscA : ScopedBy a.Below D := fun k hk => hscD k (hBelInv k hk)
      have huVal : UsableBy (G.handles.val v) (G1.handles.val val) := huD.trans hRef
      have hevDom : Evidence W G1.locals (G.handles.val v) (.dom a D) :=
        fun Δ' hcur hΔ' => hmkDom (hevD Δ' hcur (hRef Δ' hΔ'))
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := Inv.setDomain hp1.inv hget1 (hs1Val ▸ hdomSlot) (hread.mono hp1.ext) hD hscA
        (hvOrig1.symm ▸ huVal) (hvOrig1.symm ▸ hevDom)
      exact ⟨G1, hp1.trans hp2, D, hD.mono hp2.ext, hscA, huVal, hevDom⟩

/-- Batch B step theorem for `nbe.Engine.lam_domain` on `Proof.Core`. -/
theorem lam_domain_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    LamDomainSpec W (Proof.Core.lam_domain (Proof.Core.body fs)) := by
  rw [Proof.Core.lam_domain.eq_body]
  intro G Δ en en' v a r hinv hread hshape hbel hallow h
  core_opaque dsimp only [Proof.Core.lam_domain.body] at h
  simp only [lift, bind_ok] at h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  have hget : en.s.vals.val[v.val]? = some slot := by
    have hg := vec_index_usize_eq hslot
    rwa [cast_u32_usize_val] at hg
  have hsv : (EngineRd en).slotVal v = some slot.val := by simp [Rd.slotVal, hget]
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hsvEq : slot.val with
  | Lam d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    dsimp only at h
    cases hread with
    | lam hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, hFreeD, _⟩ := hinv.closureOrigin.1 v d env1 body (.inl hsv)
      exact lam_domain_closure_branch hc hinv hget (by rw [hsvEq]; rfl)
        (.lam hsv henvR) henvR (CVal.Below.lam_inv hbel) (fun _ hk => CVal.Below.lam_inv hk)
        hallow hEnvUs hFreeD (fun hd => .domLam hd) h
    | _ => simp_all
  | Pi d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    dsimp only at h
    cases hread with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hEnvUs, hFreeD, _⟩ := hinv.closureOrigin.1 v d env1 body (.inr hsv)
      exact lam_domain_closure_branch hc hinv hget (by rw [hsvEq]; rfl)
        (.pi hsv henvR) henvR (CVal.Below.pi_inv hbel) (fun _ hk => CVal.Below.pi_inv hk)
        hallow hEnvUs hFreeD (fun hd => .domPi hd) h
    | _ => simp_all
  | LamType d env1 body =>
    rw [hsvEq] at hs hsv
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hread with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨hDomUs, _, _⟩ := hinv.closureOrigin.2.1 v d env1 body hsv
      exact ⟨G, EnginePost.refl hinv, _, hD,
        fun _ hk => (CVal.Below.lamType_inv hk).1, hDomUs,
        fun _ _ _ => .domLamType⟩
    | _ => simp_all
  | _ =>
    rw [hsvEq] at hs; exact absurd hs (by simp)

/-- Batch B step theorem for `nbe.Engine.ty_value` on `Proof.Core`. -/
theorem ty_value_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TyValueSpec W (Proof.Core.ty_value (Proof.Core.body fs)) := by
  rw [Proof.Core.ty_value.eq_body]
  intro G Δ en en' t tc r hinv htyR hbel hallow h
  core_opaque dsimp only [Proof.Core.ty_value.body] at h
  cases htyR with
  | val hread =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, _, hread, fun _ hk => hk, LocalOrigin.Refines.refl _, rfl⟩
  | term henvR =>
    rename_i env1 e σ
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv henvR hbel hallow h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok v =>
      obtain ⟨b, hb, hsc, hu, hev⟩ := hevOut
      have hOrigEq : evalOrigin W Δ G1.handles env1 e = evalOrigin W Δ G.handles env1 e :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hOrigEq] at hu hev
      exact ⟨b, hb, hsc, hu, hev⟩

private theorem ty_pi_slow_path {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {t : nbe.Ty} {tc : TyCode} {r : core.result.Result nbe.Pi nbe.Failure}
    (hinv : Inv W G Δ en) (htyR : TyRep (EngineRd en) t tc)
    (hbel : tc.Below en.d.val) (hallow : tyAllows G.handles Δ t)
    (hbody : (do
      let (r0, self1) ← Proof.Core.ty_value fs en t
      match r0 with
      | core.result.Result.Ok val =>
        let (r1, self2) ← Proof.Core.whnf fs self1 val
        match r1 with
        | core.result.Result.Ok val1 =>
          let vw ← nbe.Engine.view self2
          let v1 ← nbe.View.val vw val1
          match v1 with
          | nbe.Val.Pi _ env1 b =>
            ok (core.result.Result.Ok (nbe.Pi.Closure val1 env1 b), self2)
          | nbe.Val.LamType _ _ _ =>
            ok (core.result.Result.Ok (nbe.Pi.Value val1), self2)
          | _ =>
            let f ← core.convert.IntoFrom.into
              nbe.Failure.Insts.CoreConvertFromShared0Str (toStr "function type expected")
            ok (core.result.Result.Err f, self2)
        | core.result.Result.Err e => ok (core.result.Result.Err e, self2)
      | core.result.Result.Err e => ok (core.result.Result.Err e, self1)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err _ => True
      | .Ok pi =>
        ∃ T0 P, PiRep W G' (EngineRd en') pi P (tyOrigin W Δ G.handles t) ∧
          ScopedBy (fun k => tc.Below k) P ∧
          TyEvalEv W G'.locals (tyOrigin W Δ G.handles t) tc T0 ∧
          Evidence W G'.locals (tyOrigin W Δ G.handles t) (.whnf T0 P) := by
  obtain ⟨⟨r0, self1⟩, htv, hbody⟩ := bind_eq_ok hbody
  obtain ⟨G1, hp1, htvOut⟩ := hc.ty_value hinv htyR hbel hallow htv
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
    exact ⟨G1, hp1, trivial⟩
  | Ok val =>
    obtain ⟨T0, hvalR, hscT0, huT0, htyEv⟩ := htvOut
    have hallowTy : (tyOrigin W Δ G.handles t).Allows Δ := by
      cases htyR with
      | val _ => exact hallow
      | term _ => exact evalOrigin_allows_d hallow
    obtain ⟨⟨r1, self2⟩, hwh, hbody⟩ := bind_eq_ok hbody
    obtain ⟨G2, hp2, hwhOut⟩ := hc.whnf hp1.inv hvalR
      (hp1.sameD ▸ hscT0 en.d.val hbel) (huT0 Δ hallowTy) hwh
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
      exact ⟨G2, hp12, trivial⟩
    | Ok val1 =>
      obtain ⟨P, hval1R, hscP, huP, hwhEv⟩ := hwhOut
      obtain ⟨vw, hvw, hbody⟩ := bind_eq_ok hbody
      obtain ⟨v1, hv1, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, _, hsv1⟩ := view_val_spec hvw hv1
      have hscP' : ScopedBy (fun k => tc.Below k) P := fun k hk => hscP k (hscT0 k hk)
      have huP' : UsableBy (tyOrigin W Δ G.handles t) (G2.handles.val val1) := huP.trans huT0
      have htyEv2 : TyEvalEv W G2.locals (tyOrigin W Δ G.handles t) tc T0 := by
        cases tc with
        | val _ => exact htyEv
        | term _ _ => exact Evidence.mono_locals hp2.ghost.locals htyEv
      have hwhEv' : Evidence W G2.locals (tyOrigin W Δ G.handles t) (.whnf T0 P) :=
        fun Δ' hcur hΔ' => hwhEv Δ' hcur (huT0 Δ' hΔ')
      cases v1 with
      | Pi d env1 b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
        cases hval1R with
        | pi hsv' henvR =>
          rw [hsv1] at hsv'; cases hsv'
          exact ⟨G2, hp12, T0, _, ⟨d, _, hsv1, .pi hsv1 henvR, rfl, henvR, huP'⟩,
            hscP', htyEv2, hwhEv'⟩
        | _ => simp_all
      | LamType d env1 b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
        cases hval1R with
        | lamType hsv' hD henvR =>
          rw [hsv1] at hsv'; cases hsv'
          exact ⟨G2, hp12, T0, _, ⟨d, _, env1, _, b, hsv1, .lamType hsv1 hD henvR, rfl, henvR, huP'⟩,
            hscP', htyEv2, hwhEv'⟩
        | _ => simp_all
      | _ =>
        obtain ⟨f, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbody)
        exact ⟨G2, hp12, trivial⟩

/-- Batch B step theorem for `nbe.Engine.ty_pi` on `Proof.Core`. -/
theorem ty_pi_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TyPiSpec W (Proof.Core.ty_pi (Proof.Core.body fs)) := by
  rw [Proof.Core.ty_pi.eq_body]
  intro G Δ en en' t tc r hinv htyR hbel hallow h
  core_opaque dsimp only [Proof.Core.ty_pi.body] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases htyR with
  | val hread =>
    cases Result.ok_injective hs
    exact ty_pi_slow_path hc hinv (.val hread) hbel hallow h
  | term henvR =>
    rename_i env1 e σ
    obtain ⟨vw, hvw, hs⟩ := bind_eq_ok hs
    obtain ⟨nd, hnd, hs⟩ := bind_eq_ok hs
    have hndW : W.node e = some nd := hinv.world.node vw e nd hvw hnd
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases nd with
    | Pi d b =>
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hEnvAllow : (G.handles.env env1).Allows Δ := hallow
      have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) := by
        intro Δ' hΔ'
        unfold evalOrigin at hΔ'
        by_cases hf : HasFree W e
        · simp only [hf, ↓reduceIte] at hΔ'
          cases ho : G.handles.env env1 with
          | independent => trivial
          | dependent c =>
            rw [ho] at hEnvAllow
            change Δ'.context = c
            have hc1 : Δ.context = c := hEnvAllow
            have hc2 : Δ'.context = Δ.context := hΔ'
            omega
        · simp only [hf, ↓reduceIte] at hΔ'
          exact hΔ'
      refine ⟨G, EnginePost.refl hinv, .pi d σ b, .pi d σ b, ?_,
        fun _ hk => .pi hk,
        fun _ _ _ => .pi hndW ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ h => h⟩,
        fun _ _ _ => .whnfRefl⟩
      exact ⟨σ, henvR, rfl, hEnvUs,
        fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.piD hndW hf)⟩,
        fun hf => ⟨Δ.context, evalOrigin_has_free (HasFree.piB hndW hf)⟩⟩
    | _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      exact ty_pi_slow_path hc hinv (.term henvR) hbel hallow h

/-- Batch B step theorem for `nbe.Engine.pi_domain` on `Proof.Core`. -/
theorem pi_domain_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    PiDomainSpec W (Proof.Core.pi_domain (Proof.Core.body fs)) := by
  rw [Proof.Core.pi_domain.eq_body]
  intro G Δ en en' pi P o r hinv hpiR hbel hallow h
  core_opaque dsimp only [Proof.Core.pi_domain.body] at h
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henvR, rfl, hEnvUs, hFreeD, _⟩ := hpiR
    obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv henvR (CVal.Below.pi_inv hbel) (hEnvUs Δ hallow) h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hevOut
      have hevOrigEq : evalOrigin W Δ G1.handles env1 d = evalOrigin W Δ G.handles env1 d :=
        evalOrigin_eq_of_envOrigin (hp1.ghost.envOrigin henvR)
      rw [hevOrigEq] at huD hevD
      have hRef : (evalOrigin W Δ G.handles env1 d).Refines o :=
        evalOrigin_refines_origin hallow hEnvUs hFreeD
      exact ⟨D, hD, fun k hk => hscD k (CVal.Below.pi_inv hk), huD.trans hRef,
        fun Δ' hcur hΔ' => .domPi (hevD Δ' hcur (hRef Δ' hΔ'))⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv hpR (.inr trivial) hbel (huP Δ hallow) h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
      exact ⟨D, hD, hscD, huD.trans huP, fun Δ' hcur hΔ' => hevD Δ' hcur (huP Δ' hΔ')⟩
  | Value p =>
    obtain ⟨d, D0, env1, σ, b, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv hpR (.inr trivial) hbel (huP Δ hallow) h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok dom =>
      obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
      exact ⟨D, hD, hscD, huD.trans huP, fun Δ' hcur hΔ' => hevD Δ' hcur (huP Δ' hΔ')⟩

/-- Batch B step theorem for `nbe.Engine.pi_apply` on `Proof.Core`. -/
theorem pi_apply_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    PiApplySpec W (Proof.Core.pi_apply (Proof.Core.body fs)) := by
  rw [Proof.Core.pi_apply.eq_body]
  intro G Δ en en' pi a P va o r hinv hpiR hreadA hPBel haBel hallowO hallowA h
  core_opaque dsimp only [Proof.Core.pi_apply.body] at h
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henvR, rfl, hEnvUs, _, hFreeB⟩ := hpiR
    obtain ⟨⟨ei, self1⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, heiR, huEi⟩ := hinv.of_extend henvR hreadA (hEnvUs Δ hallowO) hallowA hext
    have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
    have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin hreadA
    have hRef : (evalOrigin W Δ G1.handles ei b).Refines (o.join (G.handles.val a)) := by
      rw [← hAOrig1]
      exact evalOrigin_refines_join_d hallowO (hAOrig1.symm ▸ hallowA)
        (hEnvOrig1.symm ▸ hEnvUs) hFreeB (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEi)
    have hallowEi : (G1.handles.env ei).Allows Δ :=
      huEi Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowO) hallowA).1
    exact ⟨G1, hp1, .term (σ.push va) b, .term heiR,
      fun _ hP hva => CEnv.Below.push (CVal.Below.pi_inv hP) hva,
      hRef, hallowEi, fun _ T _ hevT Δ' hcur hΔ' => .instPi (hevT Δ' hcur hΔ')⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨hEnvUsP, _, hFreeBP⟩ := hinv.closureOrigin.1 p d env1 b (.inr hsv)
    have hEnvUs : UsableBy o (G.handles.env env1) := hEnvUsP.trans huP
    have hFreeB : HasFree W b → ∃ c, o = .dependent c := by
      intro hf
      obtain ⟨c, hpc⟩ := hFreeBP hf
      cases ho : o with
      | independent =>
        have hfalse := huP { Δ with context := c + 1 } (by rw [ho]; trivial)
        rw [hpc] at hfalse
        change c + 1 = c at hfalse
        omega
      | dependent c0 => exact ⟨c0, rfl⟩
    obtain ⟨⟨ei, self1⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, heiR, huEi⟩ := hinv.of_extend henvR hreadA (hEnvUs Δ hallowO) hallowA hext
    have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
    have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin hreadA
    have hRef : (evalOrigin W Δ G1.handles ei b).Refines (o.join (G.handles.val a)) := by
      rw [← hAOrig1]
      exact evalOrigin_refines_join_d hallowO (hAOrig1.symm ▸ hallowA)
        (hEnvOrig1.symm ▸ hEnvUs) hFreeB (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEi)
    have hallowEi : (G1.handles.env ei).Allows Δ :=
      huEi Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowO) hallowA).1
    exact ⟨G1, hp1, .term (σ.push va) b, .term heiR,
      fun _ hP hva => CEnv.Below.push (CVal.Below.pi_inv hP) hva,
      hRef, hallowEi, fun _ T _ hevT Δ' hcur hΔ' => .instPi (hevT Δ' hcur hΔ')⟩
  | Value p =>
    obtain ⟨d, D0, env1, σ, b, hsv, hpR, rfl, henvR, huP⟩ := hpiR
    obtain ⟨⟨r0, self1⟩, hinst, h⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hpR trivial hreadA
      hPBel haBel (huP Δ hallowO) hallowA hinst
    cases r0 with
    | Err e0 =>
      unfold core.result.Result.map at hr1
      cases Result.ok_injective hr1
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      unfold core.result.Result.map nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy
        nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy.call_once nbe.Ty.Value.constructor at hr1
      simp only [bind_ok] at hr1
      cases Result.ok_injective hr1
      obtain ⟨τ, hτR, hscτ, huτ, hevτ⟩ := hinstOut
      have hjoinRef : ((G.handles.val p).join (G.handles.val a)).Refines (o.join (G.handles.val a)) := by
        intro Δ' hΔ'
        have hoa := LocalOrigin.join_allows_refines hallowO hallowA
        exact (LocalOrigin.join_allows_refines (huP Δ' (hoa.2.1 Δ' hΔ')) (hoa.2.2 Δ' hΔ')).1
      have hallowOA : (o.join (G.handles.val a)).Allows Δ :=
        (LocalOrigin.join_allows_refines hallowO hallowA).1
      have huVal : UsableBy (o.join (G.handles.val a)) (G1.handles.val val) := huτ.trans hjoinRef
      exact ⟨G1, hp1, .val τ, .val hτR, fun k hP hva => hscτ k ⟨hP, hva⟩,
        huVal, huVal Δ hallowOA,
        fun _ T hgrow hEq Δ' hcur hΔ' => hEq ▸ Evidence.mono_locals hgrow hevτ Δ' hcur (hjoinRef Δ' hΔ')⟩

/-- Batch B step theorem for `nbe.Engine.instantiate` on `Proof.Core`. -/
theorem instantiate_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InstantiateSpec W (Proof.Core.instantiate (Proof.Core.body fs)) := by
  rw [Proof.Core.instantiate.eq_body]
  intro G Δ en en' p a vp va r hinv hpR hpi haR hpBel haBel hallowP hallowA h
  core_opaque dsimp only [Proof.Core.instantiate.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Pi d env1 body =>
    cases hpR with
    | pi hsv' henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some v2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hhas := lossy_get_has nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault ho
        obtain ⟨p0, a0, vp0, va0, vr, hkEq, hp0, ha0, hv2, hsc, hu, hev⟩ :=
          hinv.cache.insts key v2 hhas
        obtain ⟨hpEq, haEq⟩ := pack_inj_u32_d (hkEq.symm.trans (pack_val hkey))
        subst hpEq; subst haEq
        have hvpEq : vp0 = _ := Reads.functional hp0 (.pi hsv henvR)
        have hvaEq : va0 = va := Reads.functional ha0 haR
        subst hvpEq; subst hvaEq
        exact ⟨G, EnginePost.refl hinv, vr, hv2, hsc, hu, hev⟩
      | none =>
        obtain ⟨hEnvUs, _, hFreeB⟩ := hinv.closureOrigin.1 p d env1 body (.inr hsv)
        obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
        obtain ⟨G1, hp1, henv2R, huEnv2⟩ :=
          hinv.of_extend henvR haR (hEnvUs Δ hallowP) hallowA hext
        have hallowEnv2 : (G1.handles.env env2).Allows Δ :=
          huEnv2 Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowP) hallowA).1
        obtain ⟨⟨r0, self2⟩, heval, h⟩ := bind_eq_ok h
        obtain ⟨G2, hp2, hevOut⟩ := hc.eval hp1.inv henv2R
          (hp1.sameD ▸ CEnv.Below.push (CVal.Below.pi_inv hpBel) haBel) hallowEnv2 heval
        have hp12 := hp1.trans hp2
        cases r0 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | Ok val =>
          obtain ⟨l', hl', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨vr, hvr, hscVr, huVr, hevVr⟩ := hevOut
          have hevOrigEq : evalOrigin W Δ G2.handles env2 body = evalOrigin W Δ G1.handles env2 body :=
            evalOrigin_eq_of_envOrigin (hp2.ghost.envOrigin henv2R)
          rw [hevOrigEq] at huVr hevVr
          have hPOrig1 : G1.handles.val p = G.handles.val p := hp1.ghost.valOrigin (.pi hsv henvR)
          have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
          have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
          have hRef : (evalOrigin W Δ G1.handles env2 body).Refines
              ((G.handles.val p).join (G.handles.val a)) := by
            rw [← hPOrig1, ← hAOrig1]
            exact evalOrigin_refines_join_d (hPOrig1.symm ▸ hallowP) (hAOrig1.symm ▸ hallowA)
              (hPOrig1.symm ▸ hEnvOrig1.symm ▸ hEnvUs) (fun hf => by rw [hPOrig1]; exact hFreeB hf)
              (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEnv2)
          have hscInst : ScopedBy (fun k => (CVal.pi d _ body).Below k ∧ va.Below k) vr :=
            fun k ⟨hP, hva⟩ => hscVr k (CEnv.Below.push (CVal.Below.pi_inv hP) hva)
          have huInst : UsableBy ((G.handles.val p).join (G.handles.val a)) (G2.handles.val val) :=
            huVr.trans hRef
          have hevInst : Evidence W G2.locals ((G.handles.val p).join (G.handles.val a))
              (.inst (.pi d _ body) va vr) :=
            fun Δ' hcur hΔ' => .instPi (hevVr Δ' hcur (hRef Δ' hΔ'))
          have hPOrig2 : G2.handles.val p = G.handles.val p := hp12.ghost.valOrigin (.pi hsv henvR)
          have hAOrig2 : G2.handles.val a = G.handles.val a := hp12.ghost.valOrigin haR
          have hp3 := Inv.setInsts hp2.inv hl' (pack_val hkey)
            ((Reads.pi hsv henvR).mono hp12.ext) (haR.mono hp12.ext) hvr hscInst
            (hPOrig2.symm ▸ hAOrig2.symm ▸ huInst) (hPOrig2.symm ▸ hAOrig2.symm ▸ hevInst)
          exact ⟨G2, hp12.trans hp3, vr, hvr.mono hp3.ext, hscInst, huInst, hevInst⟩
    | _ => simp_all
  | LamType d env1 body =>
    cases hpR with
    | lamType hsv' hD henvR =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨_, hEnvUs, hFreeB⟩ := hinv.closureOrigin.2.1 p d env1 body hsv
      obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, henv2R, huEnv2⟩ :=
        hinv.of_extend henvR haR (hEnvUs Δ hallowP) hallowA hext
      have hallowEnv2 : (G1.handles.env env2).Allows Δ :=
        huEnv2 Δ (LocalOrigin.join_allows_refines (hEnvUs Δ hallowP) hallowA).1
      obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv henv2R
        (hp1.sameD ▸ CEnv.Below.push (CVal.Below.lamType_inv hpBel).2 haBel) hallowEnv2 h
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok val =>
        obtain ⟨vr, hvr, hscVr, huVr, hevVr⟩ := hinfOut
        simp only [Bool.false_eq_true, ↓reduceIte] at hevVr
        have hPOrig1 : G1.handles.val p = G.handles.val p :=
          hp1.ghost.valOrigin (.lamType hsv hD henvR)
        have hAOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
        have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
        have hRef : (evalOrigin W Δ G1.handles env2 body).Refines
            ((G.handles.val p).join (G.handles.val a)) := by
          rw [← hPOrig1, ← hAOrig1]
          exact evalOrigin_refines_join_d (hPOrig1.symm ▸ hallowP) (hAOrig1.symm ▸ hallowA)
            (hPOrig1.symm ▸ hEnvOrig1.symm ▸ hEnvUs) (fun hf => by rw [hPOrig1]; exact hFreeB hf)
            (hEnvOrig1.symm ▸ hAOrig1.symm ▸ huEnv2)
        exact ⟨vr, hvr,
          fun k ⟨hP, hva⟩ => hscVr k (CEnv.Below.push (CVal.Below.lamType_inv hP).2 hva),
          huVr.trans hRef,
          fun Δ' hcur hΔ' => .instLamType (hevVr Δ' hcur (hRef Δ' hΔ'))⟩
    | _ => simp_all
  | _ => exact absurd h (by simp)

end Layered.Nbe.Physical
