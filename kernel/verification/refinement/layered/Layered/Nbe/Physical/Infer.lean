import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD
import Layered.Nbe.Physical.KeyEnv
import Layered.Nbe.LookupPeelBE
import Layered.Nbe.Rescope

/-!
# Batch D: `check_argument`, `infer_compound*`, and `infer*`

Proves step preservation on `Proof.Core` for all 11 inference components:
- `nbe.Engine.check_argument` (`CheckArgumentSpec`),
- `nbe.Engine.infer_compound.closure` / `closure_2` (`UnderInferFullClosureSpec`),
- `nbe.Engine.infer_compound.closure_4` (`InferCompoundClosure4Spec`),
- `nbe.Engine.infer_compound_loop0` (`InferCompoundLoop0Spec`),
- `nbe.Engine.infer_compound_loop1` (`InferCompoundLoop1Spec`),
- `nbe.Engine.infer_compound` (`InferSpec`),
- `nbe.Engine.infer.closure` (`InferClosureSpec`),
- `nbe.Engine.infer.closure_1` / `closure_2` (`InferCompoundClosureFnSpec`),
- `nbe.Engine.infer` (`InferSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem pack_inj_u32_inf {a b c d : U32}
    (h : a.val * 2 ^ 32 + b.val = c.val * 2 ^ 32 + d.val) : a = c ∧ b = d := by
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem forall₂_unique_inf {α β : Type} {P : α → β → Prop}
    (hf : ∀ x y₁ y₂, P x y₁ → P x y₂ → y₁ = y₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β}, List.Forall₂ P xs ys₁ → List.Forall₂ P xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [hf _ _ _ h1 h2, forall₂_unique_inf hf t1 t2]

private theorem substReads_functional_inf {R : Rd} {s : U32} {f₁ f₂ : Assign → Assign}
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
        exact forall₂_unique_inf (P := R.LvlReads) (fun _ _ _ ha hb => LvlEval.functional ha hb) hf1' hf2'
      subst hus
      exact hf1.trans hf2.symm

private theorem map_err_spec {T E F O : Type}
    {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {op : O} {r' : core.result.Result T F}
    (h : core.result.Result.map_err inst r op = ok r') :
    match r with
    | .Ok v => r' = .Ok v
    | .Err _ => ∃ f, r' = .Err f := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok v => exact (Result.ok_injective h).symm
  | Err e =>
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    exact ⟨f, (Result.ok_injective h).symm⟩

private theorem heartbeat_post {W G Δ} {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Failure}
    (hinv : Inv W G Δ en) (h : nbe.Engine.heartbeat en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  unfold nbe.Engine.heartbeat at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals

private theorem piRep_lift_origin_inf {W G} {Δ : Ctx} {R pi P o₁ o₂}
    (hpi : PiRep W G R pi P o₁) (href : o₁.Refines o₂) :
    PiRep W G R pi P o₂ := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    refine ⟨σ, henv, rfl, huE.trans href, ?_, ?_⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfd hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfb hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans href⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans href⟩

private theorem piRep_mono_post_inf {W G1 G2 Δ en1 en2 pi P o}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hpi : PiRep W G1 (EngineRd en1) pi P o) :
    PiRep W G2 (EngineRd en2) pi P o := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    exact ⟨σ, henv.mono hp.ext, rfl, by rw [hp.ghost.envOrigin henv]; exact huE, hfd, hfb⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩

private theorem pi_uses_binder_avoids_inf {W G Δ en en' pi P o uses}
    (hinv : Inv W G Δ en) (hpi : PiRep W G (EngineRd en) pi P o)
    (h : nbe.Engine.pi_uses_binder en pi = ok (uses, en')) :
    en' = en ∧ (uses = false → PiAvoids W P) := by
  obtain ⟨heq, hmatch⟩ := pi_uses_binder_spec hinv h
  refine ⟨heq, fun hf => ?_⟩
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, _, rfl, _, _, _⟩ := hpi
    exact hmatch hf
  | Closure p env1 b =>
    obtain ⟨d, σ, _, _, rfl, _, _⟩ := hpi
    exact hmatch hf
  | Value p =>
    obtain ⟨d, D, env1, σ, b, _, hpR, rfl, _, _⟩ := hpi
    exact hmatch _ hpR hf

private theorem slice_index_range_to_val {α : Type} {s s' : Slice α} {k : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = ok s') :
    s'.val = s.val.take k.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [Slice.from_val]
  · simp at h

private theorem slice_is_empty_iff {α : Type} {s : Slice α} {b : Bool}
    (h : core.slice.Slice.is_empty s = ok b) :
    b = decide (s.val = []) := by
  unfold core.slice.Slice.is_empty at h
  cases Result.ok_injective h
  cases hs : s.val <;> simp [hs]

private theorem slice_index_usize_eq_inf {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hget : s.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    subst h; rfl

private theorem iter_rev_enumerate_init {α : Type} {s : Slice α}
    {it1 : core.slice.iter.Iter α}
    {it2 : core.iter.adapters.rev.Rev (core.slice.iter.Iter α)}
    {it3 : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter α))}
    (h1 : core.slice.Slice.iter s = ok it1)
    (h2 : core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorSliceIter α)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT α) it1 = ok it2)
    (h3 : core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT α)) it2 = ok it3) :
    it3.iter.iter.i = 0 ∧ it3.iter.iter.slice = s := by
  unfold core.slice.Slice.iter at h1
  unfold core.iter.traits.iterator.Iterator.rev.trait_default at h2
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at h3
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  cases Result.ok_injective h3
  exact ⟨rfl, rfl⟩

private theorem list_take_succ_reverse {α : Type} {xs : List α} {k : Nat} {x : α}
    (hget : xs[k]? = some x) :
    (xs.take (k + 1)).reverse = x :: (xs.take k).reverse := by
  have hk : k < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  have hx : xs[k]'hk = x := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
  rw [List.take_succ_eq_append_getElem hk, hx, List.reverse_append]
  rfl

private theorem envRep_noSubst_iff_none {R : Rd} {e : nbe.EnvId} {σ : CEnv} {nd : nbe.EnvNode}
    (hrep : EnvRep R e σ) (hnd : R.envAt e = some (Rd.EnvCore.ofNode nd)) :
    σ.noSubst = true ↔ nd.subst = nbe.NONE := by
  have hsubIff : ∀ {s : U32} {so : Option (Assign → Assign)},
      R.SubstOptReads s so → (so.isNone = true ↔ s = nbe.NONE) := by
    intro s so hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _, _, _, _, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
  cases hrep with
  | root he _ _ hs | cons he _ _ hs _ _ | dense he _ _ _ hs _ _ _ _
  | frame he _ _ _ _ hs _ _ _ _ _ | chain he _ _ _ _ hs _ _ _ _ _ _ _ =>
    rw [he] at hnd
    cases Option.some.inj hnd
    exact hsubIff hs

private theorem evalOrigin_subterm_usable {W Δ H env1 e sub}
    (hallow : (H.env env1).Allows Δ) (hsub : HasFree W sub → HasFree W e) :
    UsableBy (evalOrigin W Δ H env1 e) (evalOrigin W Δ H env1 sub) := by
  by_cases hs : HasFree W sub
  · rw [evalOrigin_has_free hs, evalOrigin_has_free (hsub hs)]
    exact LocalOrigin.Refines.refl _
  · rw [evalOrigin_no_free hs]
    by_cases he : HasFree W e
    · rw [evalOrigin_has_free he]
      intro Δ' hΔ'
      cases ho : H.env env1 with
      | independent => trivial
      | dependent c =>
        rw [ho] at hallow
        exact hΔ'.trans hallow
    · rw [evalOrigin_no_free he]; exact LocalOrigin.Refines.refl _

private theorem evalOrigin_env_usable {W Δ H env1 e}
    (hallow : (H.env env1).Allows Δ) :
    UsableBy (evalOrigin W Δ H env1 e) (H.env env1) := by
  by_cases he : HasFree W e
  · rw [evalOrigin_has_free he]
    intro Δ' hΔ'
    cases ho : H.env env1 with
    | independent => trivial
    | dependent c =>
      rw [ho] at hallow
      exact hΔ'.trans hallow
  · rw [evalOrigin_no_free he]; exact LocalOrigin.Refines.refl _

private theorem evalOrigin_allows {W Δ H env1 e}
    (hallow : (H.env env1).Allows Δ) :
    (evalOrigin W Δ H env1 e).Allows Δ := by
  by_cases he : HasFree W e
  · rw [evalOrigin_has_free he]; rfl
  · rw [evalOrigin_no_free he]; exact hallow

private theorem evalOrigin_hasFree_dep {W Δ H env1 e sub}
    (hsub : HasFree W sub → HasFree W e) :
    HasFree W sub → ∃ c, evalOrigin W Δ H env1 e = .dependent c := fun hf =>
  ⟨Δ.context, evalOrigin_has_free (hsub hf)⟩

private theorem evalOrigin_mono_post {W G1 G2 Δ en1 en2 env1 e σ}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hrep : EnvRep (EngineRd en1) env1 σ) :
    evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G1.handles env1 e := by
  by_cases hf : HasFree W e
  · rw [evalOrigin_has_free hf, evalOrigin_has_free hf]
  · rw [evalOrigin_no_free hf, evalOrigin_no_free hf, hp.ghost.envOrigin hrep]

private theorem scopedEvidence_mono_origin {W G o₁ o₂ sc f}
    (href : o₁.Refines o₂) (h : ScopedEvidence W G o₁ sc f) :
    ScopedEvidence W G o₂ sc f := by
  obtain ⟨info, hsc, hd⟩ := h
  exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' => hd Δ' hcur hp hsc' hu hpa (href Δ' hΔ')⟩

private theorem evidence_mono_origin {W T o₁ o₂ f}
    (href : o₁.Refines o₂) (h : Evidence W T o₁ f) :
    Evidence W T o₂ f :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

private theorem scopedEv_mono_ghost {W G G' R o sc f} (hg : GhostExtends G G' R)
    (h : ScopedEvidence W G o sc f) : ScopedEvidence W G' o sc f :=
  h.mono hg.locals hg.scopes

private theorem convTypes_to_ev {W T o₁ o₂ a b} (href : o₁.Refines o₂)
    (h : ConversionEvidence W T o₁ a b) :
    ConversionEvidence W T o₂ a b :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

private theorem fail_panic_ne_ok {α : Type} {x : α} (h : fail Error.panic = ok x) : False := by
  simp at h

private theorem scopedEvidence_to_anyScope {W G Δ en o σ e τ}
    (hinv : Inv W G Δ en) (hunsafe : Δ.unsafe_ = false) (hmono : TermMonomorphic W e)
    (h : ScopedEvidence W G o Δ.scope (.infer .full σ e τ)) :
    Evidence W G.locals o (.infer .full σ e τ) := by
  obtain ⟨info, hsc, hd⟩ := h
  have hinfo : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
    Option.some.inj (hsc.symm.trans hinv.frame.scopeEntry)
  subst hinfo
  intro Δ' hcur hΔ'
  let Δ0 : Ctx := { Δ' with params := Δ.params, scope := Δ.scope, unsafe_ := Δ.unsafe_, partial_ := Δ.partial_ }
  have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
    hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
  have hres := Layered.Nbe.scopeIndependentInfer_of_mono
    Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ (show Δ0.unsafe_ = false from hunsafe) hmono hd0
  have hEq : Δ0.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
    cases Δ'; rfl
  rwa [hEq] at hres

private theorem inferEvidence_to_io {W G o stamp σ e τ}
    (h : InferEvidence W G o stamp σ e τ) :
    Evidence W G.locals o (.infer .io σ e τ) := by
  by_cases h0 : stamp = 0
  · exact h.1 h0
  · by_cases ha : stamp = anyScope
    · intro Δ' hcur hΔ'
      have hfull := h.2.1 ha Δ' hcur hΔ'
      have hEq : Δ'.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
        cases Δ'; rfl
      exact .ioOfFull (hEq.symm ▸ hfull)
    · obtain ⟨info, _, hd⟩ := h.2.2 h0 ha
      intro Δ' hcur hΔ'
      let Δ0 := Δ'.rescope info.params stamp info.unsafe_ info.partial_
      have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
        hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
      exact .ioOfFull hd0

private theorem scoped_below_of_closed {σ : CEnv} {τ : CVal} (hcl : τ.Below 0) :
    ScopedBy σ.Below τ := fun k _ => CVal.Below.mono (Nat.zero_le k) hcl

/-! ### 1. `check_argument` -/

/-- Batch D step theorem for `nbe.Engine.check_argument` on `Proof.Core`. -/
theorem check_argument_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckArgumentSpec W (Proof.Core.check_argument (Proof.Core.body fs)) := by
  rw [Proof.Core.check_argument.eq_body]
  intro G Δ en en' e env1 a dom fn_type rem σ D o r hinv hrep hDR hσBel hDBel hoA hEnvUs hDomUs hFreeA hcall
  core_opaque dsimp only [Proof.Core.check_argument.body] at hcall
  obtain ⟨vw, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨b, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨r0, self1⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨self2, r1⟩, hs2, hcall⟩ := bind_eq_ok hcall
  have hpE0 : EnginePost W G Δ en { en with eager := en.eager || b } G := hinv.withEager (en.eager || b)
  obtain ⟨G1, hp1, hinfOut⟩ := hc.infer hpE0.inv hrep hσBel (hEnvUs Δ hoA) hinf
  have hp01 := hpE0.trans hp1
  have huArg : UsableBy o (evalOrigin W Δ G.handles env1 a) := by
    by_cases hf : HasFree W a
    · obtain ⟨c, hcEq⟩ := hFreeA hf
      rw [evalOrigin_has_free hf, hcEq]
      intro Δ' hΔ'
      rw [hcEq] at hoA
      exact hΔ'.trans hoA.symm
    · rw [evalOrigin_no_free hf]; exact hEnvUs
  have hmid :
      ∃ G2, EnginePost W G Δ en self2 G2 ∧
        match r1 with
        | .Err _ => True
        | .Ok false => True
        | .Ok true =>
          ∃ ta, ScopedEvidence W G2 o Δ.scope (.infer .full σ a ta) ∧
            ConversionEvidence W G2.locals o D ta := by
    cases r0 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      exact ⟨G1, hp01, trivial⟩
    | Ok atV =>
      obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfOut
      obtain ⟨⟨r2, self3⟩, hconv, hs2⟩ := bind_eq_ok hs2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
      have hDomUs1 : UsableBy o (G1.handles.val dom) := by
        rw [hp01.ghost.valOrigin hDR]; exact hDomUs
      have huTaO : UsableBy o (G1.handles.val atV) := huTa.trans huArg
      obtain ⟨G2, hp2, hconvOut⟩ := hc.conv_types hp1.inv (hDR.mono hp01.ext) htaR
        (hp01.sameD ▸ hDBel) (hp01.sameD ▸ hscTa en.d.val hσBel)
        (hDomUs1 Δ hoA) (huTaO Δ hoA) hconv
      have hp02 := hp01.trans hp2
      refine ⟨G2, hp02, ?_⟩
      cases r2 with
      | Err _ => trivial
      | Ok eqB =>
        cases eqB with
        | false => trivial
        | true =>
          have hjoinRef : ((G1.handles.val dom).join (G1.handles.val atV)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines (hDomUs1 Δ' hΔ') (huTaO Δ' hΔ')).1
          exact ⟨ta, scopedEvidence_mono_origin huArg (scopedEv_mono_ghost hp2.ghost hevTa),
            convTypes_to_ev hjoinRef (hconvOut rfl)⟩
  obtain ⟨G2, hp02, hr1Out⟩ := hmid
  have hpRest : EnginePost W G2 Δ self2 { self2 with eager := en.eager } G2 :=
    hp02.inv.withEager en.eager
  have hp02R := hp02.trans hpRest
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp02R, trivial⟩
  | Ok eqB =>
    cases eqB with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02R, hr1Out⟩
    | false =>
      obtain ⟨⟨r2, self3⟩, hinf2, hcall⟩ := bind_eq_ok hcall
      have hEnvUs2 : UsableBy o (G2.handles.env env1) := by
        rw [hp02R.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G3, hp3, _⟩ := hc.infer hpRest.inv (hrep.mono hp02R.ext)
        (hp02R.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hinf2
      cases r2 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp02R.trans hp3, trivial⟩
      | Ok _ =>
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G3, hp02R.trans hp3, trivial⟩

/-! ### 2. `infer_compound` Closures (`closure`, `closure_2`, `closure_4`) -/

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure` on `Proof.Core`. -/
theorem infer_compound_c_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure_2` on `Proof.Core`. -/
theorem infer_compound_c2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok v =>
    obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    exact ⟨τ, hvR, fun k hk => hscτ k (CEnv.Below.push hk.1 hk.2),
      huτ.trans huOrig, scopedEvidence_mono_origin huOrig hevτ⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound.closure_4` on `Proof.Core`. -/
theorem infer_compound_c4_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosure4Spec W
      (Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once.eq_body]
  intro G Δ en en' env1 check1 body x σ vx o r hinv hrep hxR hσBel hvxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerRep, hGinner⟩ := Inv.of_extend hinv hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hinnerUs : UsableBy o (G1.handles.env inner) :=
    hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1)
  obtain ⟨⟨r0, en2⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerRep
    (hp1.sameD ▸ CEnv.Below.push hσBel hvxBel) (hinnerUs Δ hoA) hinf
  have hp12 := hp1.trans hp2
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp12, trivial⟩
  | Ok btV =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    have huOrig : UsableBy o (evalOrigin W Δ G1.handles inner body) := by
      by_cases hf : HasFree W body
      · obtain ⟨c, hcEq⟩ := hFreeB hf
        rw [evalOrigin_has_free hf, hcEq]
        intro Δ' hΔ'
        rw [hcEq] at hoA
        exact hΔ'.trans hoA.symm
      · rw [evalOrigin_no_free hf]; exact hinnerUs
    have huBtO : UsableBy o (G2.handles.val btV) := huBt.trans huOrig
    obtain ⟨G3, hp3, hsslOut⟩ := hc.source_sort_level hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hvxBel)) (huBtO Δ hoA) hcall
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok l =>
      obtain ⟨u, hlR, hevWh⟩ := hsslOut
      refine ⟨u, bt, hlR, ?_, evidence_mono_origin huBtO hevWh⟩
      cases check1 with
      | true =>
        simp only [↓reduceIte] at hevBt ⊢
        exact scopedEvidence_mono_origin huOrig (scopedEv_mono_ghost hp3.ghost hevBt)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hevBt ⊢
        exact evidence_mono_origin huOrig (Evidence.mono_locals hp3.ghost.locals hevBt)

/-! ### 3. `infer_compound_loop0` and `infer_compound_loop1` -/

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop0` on `Proof.Core`. -/
theorem infer_compound_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop0Spec W (Proof.Core.infer_compound_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop0.eq_body]
  intro G Δ en check1 env1 e head args head_env args_len i0 e1 c1 σ σ_h eHead out
    hinv hrep hrepH hσBel hσHBel hallow hHUs hlenLe hchain hhfH hhfArgs hbridge hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop0.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
  have hndW : W.node head = some nd := hinv.world.node vw head nd hvw hnd
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  have handleStop : s = .inl () →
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
            Derives W Δ' (.infer .io σ_h' head' τ) → Derives W Δ' (.infer .io σ eHead' τ))) := by
    intro hsEq
    subst hsEq
    obtain ⟨args1, hidx, hcall'⟩ := bind_eq_ok hcall
    obtain ⟨b, hb, hcall'⟩ := bind_eq_ok hcall'
    have hargs1Val : args1.val = args.val.take args_len.val := slice_index_range_to_val hidx
    have hbEq : b = decide (args1.val = []) := slice_is_empty_iff hb
    cases b with
    | true =>
      simp only [↓reduceIte] at hcall'
      have hargs1Nil : args1.val = [] := of_decide_eq_true hbEq.symm
      have htakeNil : (args.val.take args_len.val).reverse = [] := by
        rw [← hargs1Val, hargs1Nil]; rfl
      rw [htakeNil] at hchain
      have heEq : eHead = e := hchain.nil_eq
      subst eHead
      obtain ⟨⟨r0, self1⟩, hinf, hcall'⟩ := bind_eq_ok hcall'
      cases Result.ok_injective hcall'
      obtain ⟨G1, hp1, hinfOut⟩ := hc.infer hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) hinf
      refine ⟨fun r en' heq => ?_, fun _ _ _ _ _ heq => (nomatch heq)⟩
      cases heq
      refine ⟨G1, hp1, ?_⟩
      cases r0 with
      | Err _ => trivial
      | Ok v =>
        obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hinfOut
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles head_env head) := by
          by_cases hf : HasFree W head
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfH hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        refine ⟨τ, hvR, fun k hk => hscτ k (hσHBel k hk), huτ.trans huHOrig, ?_⟩
        intro Δ' hcur hΔ'
        have hhd := hevτ Δ' hcur (huHOrig Δ' hΔ')
        have hExt : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl => by
          rw [hcur j]; exact hp1.ghost.locals Δ'.context j l hl
        exact hbridge Δ' τ hExt hΔ' hhd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall'
      cases Result.ok_injective hcall'
      refine ⟨fun _ _ heq => (nomatch heq), fun en' head' args1' head_env' args_len' heq => ?_⟩
      cases heq
      exact ⟨G, σ_h, eHead, EnginePost.refl hinv, hrepH, hσHBel, hHUs,
        hargs1Val.symm ▸ hchain, hhfH, hargs1Val.symm ▸ hhfArgs, hbridge⟩
  cases nd with
  | Lam dom body =>
    by_cases hzero : args_len = 0#usize
    · simp only [hzero, ↓reduceIte] at hs
      exact handleStop (Result.ok_injective hs).symm
    · simp only [hzero, ↓reduceIte] at hs
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      obtain ⟨arg, harg, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r0, self1⟩, hevDom, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hpos : 0 < args_len.val := by
        by_contra h0
        apply hzero
        apply UScalar.eq_of_val_eq
        simp only [UScalar.ofNatCore_val_eq]
        omega
      have hi1Val : i1.val = args_len.val - 1 := by
        have hsp := UScalar.sub_spec (x := args_len) (y := 1#usize)
          (by simp only [UScalar.ofNatCore_val_eq]; omega)
        rw [hi1, WP.spec_ok] at hsp
        simpa using hsp.1
      have hargGet : args.val[i1.val]? = some arg := slice_index_usize_eq_inf harg
      have htakeRev : (args.val.take args_len.val).reverse = arg :: (args.val.take i1.val).reverse := by
        have hEq : args_len.val = i1.val + 1 := by omega
        rw [hEq]
        exact list_take_succ_reverse hargGet
      rw [htakeRev] at hchain
      obtain ⟨eNext, hndNext, hchainNext⟩ := hchain.uncons
      have hargMem : arg ∈ args.val.take args_len.val := by
        have h1 : arg ∈ (args.val.take args_len.val).reverse := by rw [htakeRev]; simp
        exact List.mem_reverse.mp h1
      have hhfArg : HasFree W arg → HasFree W e := hhfArgs arg hargMem
      have hhfDom : HasFree W dom → HasFree W e := fun hf => hhfH (.lamD hndW hf)
      have hhfBody : HasFree W body → HasFree W e := fun hf => hhfH (.lamB hndW hf)
      obtain ⟨G1, hp1, hevDomOut⟩ := hc.eval hinv hrepH (hσHBel en.d.val hσBel) (hHUs Δ hoA) hevDom
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, trivial⟩,
               fun _ _ _ _ _ heq => (nomatch heq)⟩
      | Ok domV =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        obtain ⟨vw1, hvw1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨maskBits, hmask, hs1⟩ := bind_eq_ok hs1
        simp only [lift, bind_ok] at hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env dom) := by
          rw [evalOrigin_mono_post hp1 hrepH]
          by_cases hf : HasFree W dom
          · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfDom hf)]; exact LocalOrigin.Refines.refl _
          · rw [evalOrigin_no_free hf]; exact hHUs
        have hs2Spec :
            (∃ G2 self2 av avVal, s2 = .inl (self2, av) ∧
              EnginePost W G1 Δ self1 self2 G2 ∧
              ReadsVal (EngineRd self2) av avVal ∧
              ScopedBy σ.Below avVal ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val av) ∧
              (Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.eval σ arg avVal) ∨
               (avVal = .unused ∧ Avoids W body 0))) ∨
            (∃ G2 rErr self2, s2 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
              ∃ err, rErr = .Err err) := by
          by_cases h0 : (maskBits &&& 1#u64) = 0#u64
          · have hneF : ((maskBits &&& 1#u64) != 0#u64) = false := by simp [h0]
            simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs2
            cases Result.ok_injective hs2
            have havoid := view_mask_zero_avoids hp1.inv hvw1 hmask h0
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, havoid⟩⟩
          · have hneT : ((maskBits &&& 1#u64) != 0#u64) = true := by simp [h0]
            simp only [hneT, ↓reduceIte] at hs2
            obtain ⟨⟨r1, self2⟩, hevArg, hs2⟩ := bind_eq_ok hs2
            have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
              rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G2, hp2, hevArgOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
              (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevArg
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs2
              exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl⟩
            | Ok av =>
              cases Result.ok_injective hs2
              obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
              have huArgOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 arg) := by
                rw [evalOrigin_mono_post (hp1.trans hp2) hrep]
                exact evalOrigin_subterm_usable hallow hhfArg
              exact .inl ⟨G2, self2, av, A, rfl, hp2, hAR, hscA, huA.trans huArgOrig,
                .inl (evidence_mono_origin huArgOrig hevA)⟩
        rcases hs2Spec with ⟨G2, self2, av, avVal, rfl, hp2, havR, hscAv, huAv, havKind⟩ |
            ⟨G2, rErr, self2, rfl, hp2, err, rfl⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨head_env1, self3⟩, hext, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          cases Result.ok_injective hs
          have hHUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env head_env) := by
            rw [hp12.ghost.envOrigin hrepH]; exact hHUs
          obtain ⟨G3, hp3, hrepH1, hGH1⟩ := Inv.of_extend hp2.inv (hrepH.mono hp12.ext) havR
            (hHUs2 Δ hoA) (huAv Δ hoA) hext
          have hp13 := hp12.trans hp3
          have hH1Us : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env head_env1) :=
            hGH1.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hHUs2 Δ' hΔ') (huAv Δ' hΔ')).1)
          have hEnv3Eq : evalOrigin W Δ G3.handles env1 e = evalOrigin W Δ G.handles env1 e :=
            evalOrigin_mono_post hp13 hrep
          have hEnv3Allow : (G3.handles.env env1).Allows Δ := by
            rw [hp13.ghost.envOrigin hrep]; exact hallow
          have hargsTakeSub : ∀ a ∈ args.val.take i1.val, HasFree W a → HasFree W e := by
            intro a ha
            have hmem : a ∈ args.val.take args_len.val := by
              have : a ∈ (args.val.take i1.val).reverse := List.mem_reverse.mpr ha
              have : a ∈ arg :: (args.val.take i1.val).reverse := List.mem_cons_of_mem _ this
              rw [← htakeRev] at this
              exact List.mem_reverse.mp this
            exact hhfArgs a hmem
          have hbridgeNext : ∀ Δ' τ, LocalsExtends (G3.locals Δ'.context) Δ'.locals →
              (evalOrigin W Δ G3.handles env1 e).Allows Δ' →
              Derives W Δ' (.infer .io (σ_h.push avVal) body τ) →
              Derives W Δ' (.infer .io σ eNext τ) := by
            rw [hEnv3Eq]
            intro Δ' τ hExt3 hΔ' hbody
            have hExt0 : LocalsExtends (G.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hp13.ghost.locals Δ'.context j l hl)
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have hExt1 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl =>
              hExt3 j l (hg13 Δ'.context j l hl)
            have hdomEv : Derives W Δ' (.eval σ_h dom D) :=
              (evidence_mono_origin huHOrig hevD { Δ' with locals := G1.locals Δ'.context }
                (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt1
            have hlam : Derives W Δ' (.infer .io σ_h head (.lamType D σ_h body)) :=
              .lamIO hndW hdomEv ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
            have hhead : Derives W Δ' (.infer .io σ eHead (.lamType D σ_h body)) :=
              hbridge Δ' _ hExt0 hΔ' hlam
            have hinst : Derives W Δ' (.inst (.lamType D σ_h body) avVal τ) := .instLamType hbody
            rcases havKind with hevArg | ⟨rfl, havoid⟩
            · have hExt2 : LocalsExtends (G2.locals Δ'.context) Δ'.locals := fun j l hl =>
                hExt3 j l (hp3.ghost.locals Δ'.context j l hl)
              have hargEv : Derives W Δ' (.eval σ arg avVal) :=
                (hevArg { Δ' with locals := G2.locals Δ'.context }
                  (fun _ => rfl) (by revert hΔ'; cases evalOrigin W Δ G.handles env1 e <;> intro hΔ' <;> exact hΔ')).mono_locals hExt2
              exact .appIOUses hndNext hhead .whnfRefl trivial hargEv hinst
            · exact .appIOAvoids hndNext hhead .whnfRefl trivial havoid hinst
          have hrec := hc.infer_compound_loop0 hp3.inv (hrep.mono hp13.ext) hrepH1
            (hp13.sameD ▸ hσBel) (fun k hk => CEnv.Below.push (hσHBel k hk) (hscAv k hk))
            hEnv3Allow (hEnv3Eq.symm ▸ hH1Us) (by omega) hchainNext hhfBody hargsTakeSub hbridgeNext hcall
          refine ⟨fun r en' heq => ?_, fun en' head' args1' head_env' args_len' heq => ?_⟩
          · obtain ⟨G4, hp4, hOut⟩ := hrec.1 r en' heq
            refine ⟨G4, hp13.trans hp4, ?_⟩
            cases r with
            | Err _ => trivial
            | Ok v =>
              obtain ⟨τ, hvR, hscτ, huτ, hevτ⟩ := hOut
              exact ⟨τ, hvR, hscτ, hEnv3Eq ▸ huτ, hEnv3Eq ▸ hevτ⟩
          · obtain ⟨G4, σ_h', eHead', hp4, hrepH', hσH'Bel, hH'Us, hch', hhfH', hhfA', hbr'⟩ :=
              hrec.2 en' head' args1' head_env' args_len' heq
            exact ⟨G4, σ_h', eHead', hp13.trans hp4, hrepH', hσH'Bel, hEnv3Eq ▸ hH'Us,
              hch', hhfH', hhfA', hEnv3Eq ▸ hbr'⟩
        · cases Result.ok_injective hs1
          cases Result.ok_injective hs
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, trivial⟩,
                 fun _ _ _ _ _ heq => (nomatch heq)⟩
  | _ =>
    exact handleStop (Result.ok_injective hs).symm

/-- Batch D step theorem for `nbe.Engine.infer_compound_loop1` on `Proof.Core`. -/
theorem infer_compound_loop1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundLoop1Spec W (Proof.Core.infer_compound_loop1 (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound_loop1.eq_body]
  intro G Δ iter en check1 env1 e head args head_env args_len t i0 e1 c1 args1 s s1 e2 c2
    σ tc eCur out hinv hrep hσBel hallow hi0 hchain hhfSlice htyR htcBel htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.infer_compound_loop1.body] at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := enumerate_rev_slice_next_spec hnext
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  by_cases hlt : iter.iter.iter.i < iter.iter.iter.slice.val.length
  · obtain ⟨x, hxGet, hoEq, hslice1, hi1, _⟩ := hnextSome hlt
    subst hoEq
    have hlenPos : 0 < iter.iter.iter.slice.val.length := by omega
    have hsliceRev : iter.iter.iter.slice.val.reverse = x :: iter1.iter.iter.slice.val.reverse := by
      have hEqTake : iter.iter.iter.slice.val =
          iter.iter.iter.slice.val.take (iter.iter.iter.slice.val.length - 1 + 1) := by
        rw [Nat.sub_add_cancel hlenPos, List.take_length]
      rw [hEqTake, list_take_succ_reverse hxGet, ← hslice1]
    rw [hsliceRev] at hchain
    obtain ⟨eNext, hndNext, hchainNext⟩ := hchain.uncons
    have hxMem : x ∈ iter.iter.iter.slice.val := List.mem_of_getElem? hxGet
    have hhfX : HasFree W x → HasFree W e := hhfSlice x hxMem
    have hhfNext : ∀ a ∈ iter1.iter.iter.slice.val, HasFree W a → HasFree W e := fun a ha =>
      hhfSlice a (List.mem_of_mem_take (hslice1 ▸ ha))
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val hσBel) htyA htypi
    cases r0 with
    | Err f =>
      obtain ⟨⟨f1, self2⟩, hfSpec, hs2'⟩ := bind_eq_ok hs2
      have hself2 : self2 = self1 := by
        cases f with
        | Diagnostic _ => exact (Prod.mk.inj (Result.ok_injective hfSpec)).2.symm
        | Error err1 =>
          obtain ⟨ke, _, hfSpec⟩ := bind_eq_ok hfSpec
          obtain ⟨b, _, hfSpec⟩ := bind_eq_ok hfSpec
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hfSpec
            exact (Prod.mk.inj (Result.ok_injective hfSpec)).2.symm
          | true =>
            simp only [↓reduceIte] at hfSpec
            obtain ⟨_, _, hfSpec⟩ := bind_eq_ok hfSpec
            obtain ⟨_, _, hfSpec⟩ := bind_eq_ok hfSpec
            obtain ⟨⟨e3, _⟩, hloop0, hfSpec⟩ := bind_eq_ok hfSpec
            have he3 := infer_compound_loop1_loop0_eq hloop0
            obtain ⟨_, _, hfSpec⟩ := bind_eq_ok hfSpec
            obtain ⟨_, _, hfSpec⟩ := bind_eq_ok hfSpec
            exact (Prod.mk.inj (Result.ok_injective hfSpec)).2.symm.trans he3
      rw [hself2] at hs2'
      cases Result.ok_injective hs2'
      cases Result.ok_injective hcall
      exact ⟨G1, hp1, trivial⟩
    | Ok pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P (evalOrigin W Δ G.handles env1 e) :=
        piRep_lift_origin_inf (Δ := Δ) hpiR htyUs
      have htyEv0_o : TyEvalEv W G1.locals (evalOrigin W Δ G.handles env1 e) tc T0 :=
        htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf T0 P) :=
        evidence_mono_origin htyUs hwh0
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      have hs3Spec :
          (∃ G2 self2, s3 = .inl (self2, iter1) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            (check1 = true → ∃ D ta,
              Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.dom P D) ∧
              ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ x ta) ∧
              ConversionEvidence W G2.locals (evalOrigin W Δ G.handles env1 e) D ta)) ∨
          (∃ G2 rErr self2, s3 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            ∃ err, rErr = .Err err) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          cases Result.ok_injective hs3
          exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => (nomatch hc0)⟩
        | true =>
          simp only [↓reduceIte] at hs3
          obtain ⟨⟨r1, self2⟩, hdom, hs3⟩ := bind_eq_ok hs3
          obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
          obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
            (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hσBel)) hoA hdom
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs4
            cases Result.ok_injective hs3
            exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl⟩
          | Ok domV =>
            obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
            obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
            obtain ⟨_, _, hs4⟩ := bind_eq_ok hs4
            obtain ⟨⟨r2, self3⟩, hchk, hs4⟩ := bind_eq_ok hs4
            have hp12 := hp1.trans hp2
            have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
              rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G3, hp3, hchkOut⟩ := hc.check_argument hp2.inv (hrep.mono hp12.ext) hDR
              (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val (hscP en.d.val (htcBel en.d.val hσBel)))
              hoA hEnvUs2 huD (evalOrigin_hasFree_dep hhfX) hchk
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err e3 =>
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              exact .inr ⟨G3, .Err e3, self3, rfl, hp23, e3, rfl⟩
            | Ok u0 =>
              cases u0
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              obtain ⟨ta, htaEv, hconvEv⟩ := hchkOut
              exact .inl ⟨G3, self3, rfl, hp23, fun _ =>
                ⟨D, ta, Evidence.mono_locals hp3.ghost.locals hevDom, htaEv, hconvEv⟩⟩
      rcases hs3Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl⟩
      · have hp12 := hp1.trans hp2
        have hpiR2 := piRep_mono_post_inf hp2 hpiR_o
        obtain ⟨⟨b, self3⟩, hpub, hs2⟩ := bind_eq_ok hs2
        have ⟨hself3, hpubFalse⟩ := pi_uses_binder_avoids_inf hp2.inv hpiR2 hpub
        subst self3
        obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
        have hs4Spec :
            (∃ G3 self4 av avVal, s4 = .inl (self4, av) ∧
              EnginePost W G2 Δ self2 self4 G3 ∧
              ReadsVal (EngineRd self4) av avVal ∧
              ScopedBy σ.Below avVal ∧
              UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val av) ∧
              (Evidence W G3.locals (evalOrigin W Δ G.handles env1 e) (.eval σ x avVal) ∨
               (avVal = .unused ∧ PiAvoids W P))) ∨
            (∃ G3 rErr self4, s4 = .inr (rErr, self4) ∧ EnginePost W G2 Δ self2 self4 G3 ∧
              ∃ err, rErr = .Err err) := by
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs4
            cases Result.ok_injective hs4
            exact .inl ⟨G2, self2, nbe.UNUSED, .unused, rfl, EnginePost.refl hp2.inv,
              .unused hp2.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp2.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, hpubFalse rfl⟩⟩
          | true =>
            simp only [↓reduceIte] at hs4
            obtain ⟨⟨r1, self4⟩, hevArg, hs4⟩ := bind_eq_ok hs4
            have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
              rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G3, hp3, hevArgOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
              (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevArg
            cases r1 with
            | Err e1 =>
              cases Result.ok_injective hs4
              exact .inr ⟨G3, .Err e1, self4, rfl, hp3, e1, rfl⟩
            | Ok av =>
              cases Result.ok_injective hs4
              obtain ⟨A, hAR, hscA, huA, hevA⟩ := hevArgOut
              have huXOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 x) := by
                rw [evalOrigin_mono_post (hp12.trans hp3) hrep]
                exact evalOrigin_subterm_usable hallow hhfX
              exact .inl ⟨G3, self4, av, A, rfl, hp3, hAR, hscA, huA.trans huXOrig,
                .inl (evidence_mono_origin huXOrig hevA)⟩
        rcases hs4Spec with ⟨G3, self4, av, avVal, rfl, hp3, havR, hscAv, huAv, havKind⟩ |
            ⟨G3, rErr, self4, rfl, hp3, err, rfl⟩
        · have hp13 := hp12.trans hp3
          have hpiR3 := piRep_mono_post_inf hp3 hpiR2
          obtain ⟨⟨r1, self5⟩, hpia, hs5⟩ := bind_eq_ok hs5
          obtain ⟨G4, hp4, hpiaOut⟩ := hc.pi_apply hp3.inv hpiR3 havR
            (hp13.sameD ▸ hscP en.d.val (htcBel en.d.val hσBel))
            (hp13.sameD ▸ hscAv en.d.val hσBel) hoA (huAv Δ hoA) hpia
          have hp14 := hp13.trans hp4
          cases r1 with
          | Err e3 =>
            cases Result.ok_injective hs5
            cases Result.ok_injective hs2
            cases Result.ok_injective hcall
            exact ⟨G4, hp14, trivial⟩
          | Ok tyNext =>
            cases Result.ok_injective hs5
            cases Result.ok_injective hs2
            obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
            have hjoinRef : ((evalOrigin W Δ G.handles env1 e).join (G3.handles.val av)).Refines
                (evalOrigin W Δ G.handles env1 e) := by
              intro Δ' hΔ'
              exact (LocalOrigin.join_allows_refines hΔ' (huAv Δ' hΔ')).1
            have hEnv4Eq : evalOrigin W Δ G4.handles env1 e = evalOrigin W Δ G.handles env1 e :=
              evalOrigin_mono_post hp14 hrep
            have hEnv4Allow : (G4.handles.env env1).Allows Δ := by
              rw [hp14.ghost.envOrigin hrep]; exact hallow
            have hrec := hc.infer_compound_loop1 hp4.inv (hrep.mono hp14.ext)
              (hp14.sameD ▸ hσBel) hEnv4Allow (hi1.trans hi0) hchainNext hhfNext htcNextR
              (fun k hk => htcNextBel k (hscP k (htcBel k hk)) (hscAv k hk))
              (hEnv4Eq.symm ▸ (htyNextUs.trans hjoinRef)) htyNextA hcall
            cases out with
            | inl p | inr p =>
              rcases p with ⟨rOut, enOut⟩
              dsimp only at hrec ⊢
              obtain ⟨G5, hp5, hrecOut⟩ := hrec
              have hp15 := hp14.trans hp5
              refine ⟨G5, hp15, ?_⟩
              cases rOut with
              | Err _ => trivial
              | Ok outV =>
                obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', himpNext⟩ := hrecOut
                rw [hEnv4Eq] at huτ htyEv' himpNext
                have htyEv'_join : TyEvalEv W G5.locals
                    ((evalOrigin W Δ G.handles env1 e).join (G3.handles.val av)) tcNext T' :=
                  htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
                have hinstEv : Evidence W G5.locals (evalOrigin W Δ G.handles env1 e) (.inst P avVal T') :=
                  fun Δ' hcur hΔ' =>
                    hinstBridge G5.locals T' hp5.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
                have hg15 : LocalTable.Grows G1.locals G5.locals :=
                  (((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
                    hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)).locals
                have hg35 : LocalTable.Grows G3.locals G5.locals :=
                  (hp4.ghost.trans hp5.ghost hp4.ext).locals
                refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_o.mono_locals hg15, ?_⟩
                cases check1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at himpNext ⊢
                  intro Δ' hcur hΔ' hcurDer
                  have hwh := Evidence.mono_locals hg15 hwh0_o Δ' hcur hΔ'
                  have hinst := hinstEv Δ' hcur hΔ'
                  have hnextDer : Derives W Δ' (.infer .io σ eNext T') := by
                    rcases havKind with hevArg | ⟨rfl, havoids⟩
                    · exact .appIOUses hndNext hcurDer hwh hpiR_o.isPi
                        (Evidence.mono_locals hg35 hevArg Δ' hcur hΔ') hinst
                    · exact .appIOAvoids hndNext hcurDer hwh hpiR_o.isPi havoids hinst
                  exact himpNext Δ' hcur hΔ' hnextDer
                | true =>
                  simp only [↓reduceIte] at himpNext ⊢
                  obtain ⟨D, ta, hdomEv, htaEv, hconvEv⟩ := hchkEv rfl
                  obtain ⟨info1, hsc1, himp1⟩ := himpNext
                  have hg25 : GhostExtends G2 G5 (EngineRd self2) :=
                    (hp3.ghost.trans hp4.ghost hp3.ext).trans hp5.ghost (hp3.ext.trans hp4.ext)
                  obtain ⟨info2, hsc2, htaDer⟩ := scopedEv_mono_ghost hg25 htaEv
                  have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
                  subst hinfoEq
                  refine ⟨info2, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' hcurDer => ?_⟩
                  have hwh := Evidence.mono_locals hg15 hwh0_o Δ' hcur hΔ'
                  have hdom := Evidence.mono_locals hg25.locals hdomEv Δ' hcur hΔ'
                  have hta := htaDer Δ' hcur hp hsc hu hpa hΔ'
                  have hconv := ConversionEvidence.mono_locals hg25.locals hconvEv Δ' hcur hΔ'
                  have hinst := hinstEv Δ' hcur hΔ'
                  have hnextDer : Derives W Δ' (.infer .full σ eNext T') := by
                    rcases hconv with hcT | hcF
                    · rcases havKind with hevArg | ⟨rfl, havoids⟩
                      · exact .appFullUses (dir := true) hndNext hcurDer hwh hpiR_o.isPi hdom hta
                          (fun _ => hcT) (fun h => (nomatch h))
                          (Evidence.mono_locals hg35 hevArg Δ' hcur hΔ') hinst
                      · exact .appFullAvoids (dir := true) hndNext hcurDer hwh hpiR_o.isPi hdom hta
                          (fun _ => hcT) (fun h => (nomatch h)) havoids hinst
                    · rcases havKind with hevArg | ⟨rfl, havoids⟩
                      · exact .appFullUses (dir := false) hndNext hcurDer hwh hpiR_o.isPi hdom hta
                          (fun h => (nomatch h)) (fun _ => hcF)
                          (Evidence.mono_locals hg35 hevArg Δ' hcur hΔ') hinst
                      · exact .appFullAvoids (dir := false) hndNext hcurDer hwh hpiR_o.isPi hdom hta
                          (fun h => (nomatch h)) (fun _ => hcF) havoids hinst
                  exact himp1 Δ' hcur hp hsc hu hpa hΔ' hnextDer
        · cases Result.ok_injective hs5
          cases Result.ok_injective hs2
          cases Result.ok_injective hcall
          exact ⟨G3, hp12.trans hp3, trivial⟩
      · cases Result.ok_injective hs2
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, trivial⟩
  · have hge : iter.iter.iter.slice.val.length ≤ iter.iter.iter.i := Nat.le_of_not_lt hlt
    have hnone := hnextNone hge
    subst hnone
    have hnil : iter.iter.iter.slice.val = [] := by
      cases hs : iter.iter.iter.slice.val with
      | nil => rfl
      | cons _ _ => simp [hs, hi0] at hge
    rw [hnil, List.reverse_nil] at hchain
    have heEq : eCur = e := hchain.nil_eq
    subst heEq
    obtain ⟨⟨r0, self1⟩, htyv, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, hp1, htyvOut⟩ := hc.ty_value hinv htyR (htcBel en.d.val hσBel) htyA htyv
    refine ⟨G1, hp1, ?_⟩
    cases r0 with
    | Err _ => trivial
    | Ok outV =>
      obtain ⟨T0, houtR, hscT0, huT0, htyEv0⟩ := htyvOut
      refine ⟨T0, T0, houtR, fun k hk => hscT0 k (htcBel k hk), huT0.trans htyUs,
        htyEv0.mono_origin htyUs, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun _ _ _ h => h
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry, fun _ _ _ _ _ _ _ h => h⟩

/-- Batch D step theorem for `nbe.Engine.infer_compound` on `Proof.Core`. -/
theorem infer_compound_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferSpec W (Proof.Core.infer_compound (Proof.Core.body fs)) := by
  rw [Proof.Core.infer_compound.eq_body]
  intro G Δ en en' check1 env1 e σ r hinv hrep hσBel hallow hcall
  core_opaque dsimp only [Proof.Core.infer_compound.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
  have hndW : W.node e = some nd := hinv.world.node vw e nd hvw hnd
  have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows hallow
  have hEnvUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G.handles.env env1) :=
    evalOrigin_env_usable hallow
  cases nd with
  | App f0 a0 =>
    obtain ⟨⟨⟨head, args⟩, _⟩, hpeel, hcall⟩ := bind_eq_ok hcall
    have hchain0 : AppChain W head args.val.reverse e :=
      view_peel_apps_appChain hinv hvw (by rfl) hpeel
    obtain ⟨hhfHead0, hhfArgs0⟩ := hchain0.hasFree
    have hhfArgs0' : ∀ a ∈ args.val, HasFree W a → HasFree W e := fun a ha =>
      hhfArgs0 a (List.mem_reverse.mpr ha)
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    simp only [lift, bind_ok] at hcall
    split at hcall
    · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    · obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
      have hsSpec :
          (∃ G1 e1 head1 args1 head_env args_len1 σ_h eHead,
            s = .inl (e1, head1, args1, head_env, args_len1) ∧
            EnginePost W G Δ en e1 G1 ∧
            EnvRep (EngineRd e1) head_env σ_h ∧
            (∀ k, σ.Below k → σ_h.Below k) ∧
            UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env head_env) ∧
            AppChain W eHead args1.val.reverse e ∧
            (HasFree W head1 → HasFree W e) ∧
            (∀ a ∈ args1.val, HasFree W a → HasFree W e) ∧
            (if check1 then head_env = env1 ∧ σ_h = σ ∧ eHead = head1
             else ∀ Δ' τ, LocalsExtends (G1.locals Δ'.context) Δ'.locals →
               (evalOrigin W Δ G.handles env1 e).Allows Δ' →
               Derives W Δ' (.infer .io σ_h head1 τ) → Derives W Δ' (.infer .io σ eHead τ))) ∨
          (∃ G1 rOut enOut, s = .inr (rOut, enOut) ∧
            EnginePost W G Δ en enOut G1 ∧
            match rOut with
            | .Err _ => True
            | .Ok t =>
              ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val t) ∧
                (if check1 then ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
                 else Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
          obtain ⟨s1, hloop0, hs⟩ := bind_eq_ok hs
          have htakeAll : args.val.take (Slice.len args).val = args.val :=
            List.take_of_length_le (by simp [Slice.len])
          have hrec0 := hc.infer_compound_loop0 hinv hrep hrep hσBel (fun _ h => h) hallow hEnvUs
            (by simp [Slice.len]) (htakeAll.symm ▸ hchain0) hhfHead0 (htakeAll.symm ▸ hhfArgs0')
            (fun _ _ _ _ h => h) hloop0
          cases s1 with
          | inl p =>
            rcases p with ⟨rOut, enOut⟩
            cases Result.ok_injective hs
            obtain ⟨G1, hp1, hOut⟩ := hrec0.1 rOut enOut rfl
            exact .inr ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
          | inr t =>
            rcases t with ⟨e1, head1, args1, head_env, args_len1⟩
            cases Result.ok_injective hs
            obtain ⟨G1, σ_h, eHead, hp1, hrepH, hσHBel, hHUs, hch1, hhf1, hhfA1, hbr1⟩ :=
              hrec0.2 e1 head1 args1 head_env args_len1 rfl
            exact .inl ⟨G1, e1, head1, args1, head_env, args_len1, σ_h, eHead, rfl,
              hp1, hrepH, hσHBel, hHUs, hch1, hhf1, hhfA1, hbr1⟩
        | true =>
          simp only [↓reduceIte] at hs ⊢
          by_cases hlen1 : Slice.len args = 1#usize
          · simp only [hlen1, ↓reduceIte] at hs
            obtain ⟨n1, hn1, hs⟩ := bind_eq_ok hs
            have hn1W : W.node head = some n1 := hinv.world.node vw head n1 hvw hn1
            cases n1 with
            | Lam dom body =>
              obtain ⟨⟨r1, self1⟩, hinfDom, hs⟩ := bind_eq_ok hs
              obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
              cases r1 with
              | Err e1 =>
                cases Result.ok_injective hs
                exact .inr ⟨G1, .Err e1, self1, rfl, hp1, trivial⟩
              | Ok domTyV =>
                obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
                have hhfDom : HasFree W dom → HasFree W e := fun hf => hhfHead0 (.lamD hn1W hf)
                have hhfBody : HasFree W body → HasFree W e := fun hf => hhfHead0 (.lamB hn1W hf)
                have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
                  evalOrigin_subterm_usable hallow hhfDom
                have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
                  huDt.trans huDomOrig
                obtain ⟨⟨r2, self2⟩, hssl, hs⟩ := bind_eq_ok hs
                obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
                  (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA) hssl
                have hp12 := hp1.trans hp2
                cases r2 with
                | Err e2 =>
                  cases Result.ok_injective hs
                  exact .inr ⟨G2, .Err e2, self2, rfl, hp12, trivial⟩
                | Ok _ =>
                  obtain ⟨u1, _, hevWhDt⟩ := hsslOut
                  obtain ⟨⟨r3, self3⟩, hevDom, hs⟩ := bind_eq_ok hs
                  have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
                    rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
                  obtain ⟨G3, hp3, hevDomOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
                    (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevDom
                  have hp13 := hp12.trans hp3
                  cases r3 with
                  | Err e3 =>
                    cases Result.ok_injective hs
                    exact .inr ⟨G3, .Err e3, self3, rfl, hp13, trivial⟩
                  | Ok val1 =>
                    obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
                    have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom) := by
                      rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
                    have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val1) :=
                      huD.trans huDOrig
                    obtain ⟨⟨r4, self4⟩, hund, hs⟩ := bind_eq_ok hs
                    obtain ⟨r5, hmap, hs⟩ := bind_eq_ok hs
                    obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
                      under_spec hp3.inv hDR hund
                    have hp1u1 := hp13.trans hpu1
                    have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
                      rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
                    have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
                      rw [hGx]; exact huDO
                    have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
                    have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
                      .neutral (.rigid (by rw [hd1Val]; omega)
                        (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
                        (fun _ hm => nomatch hm)
                    obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c hinvu1 (hrep.mono hp1u1.ext) hxR
                      hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
                    obtain ⟨hp34, hRd4, hr4Eq⟩ := hcloseu Gu2 hpu2
                    have hp14 := hp13.trans hp34
                    cases ru0 with
                    | Err e4 =>
                      obtain ⟨e4', hr4Eq'⟩ := hr4Eq
                      rw [hr4Eq'] at hmap
                      obtain ⟨f5, hr5Eq⟩ := map_err_spec hmap
                      rw [hr5Eq] at hs
                      cases Result.ok_injective hs
                      exact .inr ⟨Gu2, .Err f5, self4, rfl, hp14, trivial⟩
                    | Ok val2 =>
                      rw [hr4Eq] at hmap
                      have hr5Eq := map_err_spec hmap
                      rw [hr5Eq] at hs
                      obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hcuOut
                      have hbtR4 : ReadsVal (EngineRd self4) val2 bt := hRd4.symm ▸ hbtR
                      obtain ⟨a, haIdx, hs⟩ := bind_eq_ok hs
                      have hargsLen1 : args.val.length = 1 := by
                        have := congrArg UScalar.val hlen1
                        simpa [Slice.len] using this
                      have hargsList : args.val = [a] := by
                        have hg := slice_index_usize_eq_inf haIdx
                        cases hal : args.val with
                        | nil => simp [hal] at hargsLen1
                        | cons a1 as1 =>
                          cases as1 with
                          | nil =>
                            simp only [hal, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.some.injEq] at hg
                            subst hg; rfl
                          | cons _ _ => simp [hal] at hargsLen1
                      have hndApp : W.node e = some (.App head a) := by
                        rw [hargsList] at hchain0
                        obtain ⟨e1', hnd1', hnil'⟩ := hchain0.uncons
                        rw [hnil'.nil_eq] at hnd1'
                        exact hnd1'
                      have hhfA : HasFree W a → HasFree W e := fun hf => .appR hndApp hf
                      obtain ⟨vw4, _, hs⟩ := bind_eq_ok hs
                      obtain ⟨be, _, hs⟩ := bind_eq_ok hs
                      obtain ⟨⟨r6, self5⟩, hinfA, hs⟩ := bind_eq_ok hs
                      obtain ⟨⟨self6, r7⟩, hs6, hs⟩ := bind_eq_ok hs
                      have hpE4 := hp34.inv.withEager (self4.eager || be)
                      have hEnvUs4 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.env env1) := by
                        rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
                      obtain ⟨G5, hp5, hinfAOut⟩ := hc.infer hpE4.inv (hrep.mono hp14.ext)
                        (hp14.sameD ▸ hσBel) (hEnvUs4 Δ hoA) hinfA
                      have hp45 := hpE4.trans hp5
                      have hp15 := hp14.trans hp45
                      have huAOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ Gu2.handles env1 a) := by
                        rw [evalOrigin_mono_post hp14 hrep]; exact evalOrigin_subterm_usable hallow hhfA
                      have hmid :
                          ∃ G6, EnginePost W Gu2 Δ self4 self6 G6 ∧
                            match r7 with
                            | .Err _ => True
                            | .Ok false => True
                            | .Ok true =>
                              ∃ ta, ScopedEvidence W G6 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ a ta) ∧
                                ConversionEvidence W G6.locals (evalOrigin W Δ G.handles env1 e) D ta := by
                        cases r6 with
                        | Err e6 =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs6)
                          exact ⟨G5, hp45, trivial⟩
                        | Ok atV =>
                          obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hinfAOut
                          obtain ⟨⟨r8, self7⟩, hconv, hs6⟩ := bind_eq_ok hs6
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs6)
                          have huD5 : UsableBy (evalOrigin W Δ G.handles env1 e) (G5.handles.val val1) := by
                            rw [(hp34.trans hp45).ghost.valOrigin hDR]; exact huDO
                          have huTaO : UsableBy (evalOrigin W Δ G.handles env1 e) (G5.handles.val atV) :=
                            huTa.trans huAOrig
                          obtain ⟨G6, hp6, hconvOut⟩ := hc.conv_types hp5.inv
                            (hDR.mono (hp34.ext.trans hp45.ext)) htaR
                            (hp15.sameD ▸ hscD en.d.val hσBel) (hp15.sameD ▸ hscTa en.d.val hσBel)
                            (huD5 Δ hoA) (huTaO Δ hoA) hconv
                          refine ⟨G6, hp45.trans hp6, ?_⟩
                          cases r8 with
                          | Err _ => trivial
                          | Ok eqB =>
                            cases eqB with
                            | false => trivial
                            | true =>
                              have hjoinRef : ((G5.handles.val val1).join (G5.handles.val atV)).Refines
                                  (evalOrigin W Δ G.handles env1 e) := by
                                intro Δ' hΔ'
                                exact (LocalOrigin.join_allows_refines (huD5 Δ' hΔ') (huTaO Δ' hΔ')).1
                              exact ⟨ta, scopedEvidence_mono_origin huAOrig (scopedEv_mono_ghost hp6.ghost hevTa),
                                convTypes_to_ev hjoinRef (hconvOut rfl)⟩
                      obtain ⟨G6, hp46, hr7Out⟩ := hmid
                      have hp16 := hp14.trans hp46
                      have hpRest := hp46.inv.withEager self4.eager
                      have hp16R := hp16.trans hpRest
                      cases r7 with
                      | Err e7 =>
                        cases Result.ok_injective hs
                        exact .inr ⟨G6, .Err e7, { self6 with eager := self4.eager }, rfl, hp16R, trivial⟩
                      | Ok eqB =>
                        cases eqB with
                        | false =>
                          obtain ⟨⟨r8, self7⟩, hinfA2, hs⟩ := bind_eq_ok hs
                          have hEnvUs6 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
                            rw [hp16R.ghost.envOrigin hrep]; exact hEnvUs
                          obtain ⟨G7, hp7, _⟩ := hc.infer hpRest.inv (hrep.mono hp16R.ext)
                            (hp16R.sameD ▸ hσBel) (hEnvUs6 Δ hoA) hinfA2
                          have hp17 := hp16R.trans hp7
                          cases r8 with
                          | Err e8 =>
                            cases Result.ok_injective hs
                            exact .inr ⟨G7, .Err e8, self7, rfl, hp17, trivial⟩
                          | Ok _ =>
                            obtain ⟨⟨v2, self8⟩, hpush, hs⟩ := bind_eq_ok hs
                            obtain ⟨f8, _, hs⟩ := bind_eq_ok hs
                            cases Result.ok_injective hs
                            have hDR7 := hDR.mono ((hp34.ext.trans hp46.ext).trans hp7.ext)
                            have huD7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.val val1) := by
                              rw [((hp34.trans hp46).trans (hpRest.trans hp7)).ghost.valOrigin hDR]; exact huDO
                            have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G7.handles.env env1) := by
                              rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
                            obtain ⟨G8, hp8, _, _⟩ := Inv.of_push_lamType hp7.inv hDR7 (hrep.mono hp17.ext)
                              hpush huD7 hEnvUs7 (evalOrigin_hasFree_dep hhfBody)
                              (hp7.inv.world.binder_avoids (.inl hn1W)).2
                            exact .inr ⟨G8, .Err f8, self8, rfl, hp17.trans hp8, trivial⟩
                        | true =>
                          obtain ⟨ta, htaEv, hconvEv⟩ := hr7Out
                          obtain ⟨⟨b1, self7⟩, hcl, hs⟩ := bind_eq_ok hs
                          obtain ⟨hp7, _, hclTrue⟩ := Inv.of_closed hpRest.inv hcl
                          have hp17 := hp16R.trans hp7
                          cases b1 with
                          | true =>
                            cases Result.ok_injective hs
                            obtain ⟨bt', hbt'R, hbtCl⟩ := hclTrue rfl
                            have hbtEq : bt' = bt := Reads.functional hbt'R (hbtR4.mono hp46.ext)
                            subst bt'
                            have hbtR7 : ReadsVal (EngineRd self7) val2 bt := hbtR4.mono (hp46.ext.trans hp7.ext)
                            have huBt7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.val val2) := by
                              rw [(hp46.trans (hpRest.trans hp7)).ghost.valOrigin hbtR4]; exact huBt
                            have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
                              (hp2.ghost.trans hp3.ghost hp2.ext).trans (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
                            have hg26 : LocalTable.Grows G2.locals G6.locals :=
                              (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
                            have hg36 : LocalTable.Grows G3.locals G6.locals :=
                              (hp34.ghost.trans hp46.ghost hp34.ext).locals
                            have hdtEv6 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
                            have hbtEv6 := scopedEv_mono_ghost hp46.ghost hevBt
                            obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv6
                            obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv6
                            obtain ⟨info3, hsc3, htaDer⟩ := htaEv
                            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
                            have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
                            subst h12; subst h23
                            refine .inr ⟨G6, .Ok val2, self7, rfl, hp17, bt, hbtR7,
                              fun k _ => hbtCl k, huBt7,
                              info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
                            have hdtD := hdtDer Δ' hcur hp hsc hu hpa hΔ'
                            have hwhDt := Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
                            have hDD := Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
                            have hbtD := hbtDer Δ' hcur hp hsc hu hpa hΔ'
                            have htaD := htaDer Δ' hcur hp hsc hu hpa hΔ'
                            have hcv := hconvEv Δ' hcur hΔ'
                            rcases hcv with hcT | hcF
                            · exact .appFullLamClosed (dir := true) hndApp hn1W hdtD hwhDt hDD
                                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
                                (fun _ => hcT) (fun h => (nomatch h)) (hbtCl 0)
                            · exact .appFullLamClosed (dir := false) hndApp hn1W hdtD hwhDt hDD
                                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel) hbtD htaD
                                (fun h => (nomatch h)) (fun _ => hcF) (hbtCl 0)
                          | false =>
                            obtain ⟨vw7, hvw7, hs⟩ := bind_eq_ok hs
                            obtain ⟨mb, hmb, hs⟩ := bind_eq_ok hs
                            by_cases h0 : (mb &&& 1#u64) = 0#u64
                            · have hneF : ((mb &&& 1#u64) != 0#u64) = false := by simp [h0]
                              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hs
                              have havoid := view_mask_zero_avoids hp7.inv hvw7 hmb h0
                              obtain ⟨⟨inner, self8⟩, hext, hs⟩ := bind_eq_ok hs
                              obtain ⟨⟨r8, self9⟩, hinfB, hs⟩ := bind_eq_ok hs
                              cases Result.ok_injective hs
                              have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
                                rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
                              obtain ⟨G8, hp8, hinnerRep, hGinner⟩ := Inv.of_extend hp7.inv
                                (hrep.mono hp17.ext) (.unused hp7.inv.extra.unused0.1)
                                (hEnvUs7 Δ hoA) (by rw [hp7.inv.extra.unused0.2]; trivial) hext
                              have hp18 := hp17.trans hp8
                              have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env inner) :=
                                hGinner.trans (fun Δ' hΔ' => by
                                  rw [hp7.inv.extra.unused0.2]
                                  exact (LocalOrigin.join_allows_refines (b := .independent) (hEnvUs7 Δ' hΔ') trivial).1)
                              obtain ⟨G9, hp9, hinfBOut⟩ := hc.infer hp8.inv hinnerRep
                                (hp18.sameD ▸ CEnv.Below.push hσBel .unused) (hinnerUs Δ hoA) hinfB
                              have hp19 := hp18.trans hp9
                              refine .inr ⟨G9, r8, self9, rfl, hp19, ?_⟩
                              cases r8 with
                              | Err _ => trivial
                              | Ok outV =>
                                obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
                                have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                                    (evalOrigin W Δ G8.handles inner body) := by
                                  by_cases hf : HasFree W body
                                  · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
                                    exact LocalOrigin.Refines.refl _
                                  · rw [evalOrigin_no_free hf]; exact hinnerUs
                                have hg69 : GhostExtends G6 G9 (EngineRd self6) :=
                                  (hpRest.ghost.trans hp7.ghost hpRest.ext).trans
                                    (hp8.ghost.trans hp9.ghost hp8.ext) (hpRest.ext.trans hp7.ext)
                                have hg19 : GhostExtends G1 G9 (EngineRd self1) :=
                                  ((hp2.ghost.trans hp3.ghost hp2.ext).trans
                                    (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)).trans
                                    hg69 ((hp2.ext.trans hp3.ext).trans (hp34.ext.trans hp46.ext))
                                have hg29 : LocalTable.Grows G2.locals G9.locals :=
                                  ((hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).trans
                                    hg69 (hp3.ext.trans (hp34.ext.trans hp46.ext))).locals
                                have hg39 : LocalTable.Grows G3.locals G9.locals :=
                                  ((hp34.ghost.trans hp46.ghost hp34.ext).trans
                                    hg69 (hp34.ext.trans hp46.ext)).locals
                                have hdtEv9 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg19 hevDt)
                                have hbtEv9 := scopedEv_mono_ghost (hp46.ghost.trans hg69 hp46.ext) hevBt
                                have htaEv9 := scopedEv_mono_ghost hg69 htaEv
                                obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv9
                                obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv9
                                obtain ⟨info3, hsc3, htaDer⟩ := htaEv9
                                have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
                                have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
                                subst h12; subst h23
                                refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk .unused),
                                  huτ.trans huBOrig, info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
                                have hdtD := hdtDer Δ' hcur hp hsc hu hpa hΔ'
                                have hwhDt := Evidence.mono_locals hg29 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
                                have hDD := Evidence.mono_locals hg39 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
                                have hbtD := hbtDer Δ' hcur hp hsc hu hpa hΔ'
                                have hlam : Derives W Δ' (.infer .full σ head (.lamType D σ body)) :=
                                  .lamFull hn1W hdtD hwhDt hDD (hp13.sameD ▸ hσBel)
                                    (hp13.sameD ▸ hscD en.d.val hσBel) hbtD ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
                                have htaD := htaDer Δ' hcur hp hsc hu hpa hΔ'
                                have hcv := ConversionEvidence.mono_locals hg69.locals hconvEv Δ' hcur hΔ'
                                have hinst : Derives W Δ' (.inst (.lamType D σ body) .unused τ) :=
                                  .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
                                rcases hcv with hcT | hcF
                                · exact .appFullAvoids (dir := true) hndApp hlam .whnfRefl trivial
                                    .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) havoid hinst
                                · exact .appFullAvoids (dir := false) hndApp hlam .whnfRefl trivial
                                    .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) havoid hinst
                            · have hneT : ((mb &&& 1#u64) != 0#u64) = true := by simp [h0]
                              simp only [hneT, ↓reduceIte] at hs
                              obtain ⟨⟨r8, self8⟩, hevA, hs⟩ := bind_eq_ok hs
                              have hEnvUs7 : UsableBy (evalOrigin W Δ G.handles env1 e) (G6.handles.env env1) := by
                                rw [hp17.ghost.envOrigin hrep]; exact hEnvUs
                              obtain ⟨G8, hp8, hevAOut⟩ := hc.eval hp7.inv (hrep.mono hp17.ext)
                                (hp17.sameD ▸ hσBel) (hEnvUs7 Δ hoA) hevA
                              have hp18 := hp17.trans hp8
                              cases r8 with
                              | Err e8 =>
                                cases Result.ok_injective hs
                                exact .inr ⟨G8, .Err e8, self8, rfl, hp18, trivial⟩
                              | Ok val4 =>
                                obtain ⟨A, hAR, hscA, huA, hevAEv⟩ := hevAOut
                                obtain ⟨⟨inner, self9⟩, hext, hs⟩ := bind_eq_ok hs
                                obtain ⟨⟨r9, self10⟩, hinfB, hs⟩ := bind_eq_ok hs
                                cases Result.ok_injective hs
                                have huAOrig8 : UsableBy (evalOrigin W Δ G.handles env1 e)
                                    (evalOrigin W Δ G8.handles env1 a) := by
                                  rw [evalOrigin_mono_post hp18 hrep]; exact evalOrigin_subterm_usable hallow hhfA
                                have huAO : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.val val4) :=
                                  huA.trans huAOrig8
                                have hEnvUs8 : UsableBy (evalOrigin W Δ G.handles env1 e) (G8.handles.env env1) := by
                                  rw [hp18.ghost.envOrigin hrep]; exact hEnvUs
                                obtain ⟨G9, hp9, hinnerRep, hGinner⟩ := Inv.of_extend hp8.inv
                                  (hrep.mono hp18.ext) hAR (hEnvUs8 Δ hoA) (huAO Δ hoA) hext
                                have hp19 := hp18.trans hp9
                                have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G9.handles.env inner) :=
                                  hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs8 Δ' hΔ') (huAO Δ' hΔ')).1)
                                obtain ⟨G10, hp10, hinfBOut⟩ := hc.infer hp9.inv hinnerRep
                                  (hp19.sameD ▸ CEnv.Below.push hσBel (hscA en.d.val hσBel))
                                  (hinnerUs Δ hoA) hinfB
                                have hp110 := hp19.trans hp10
                                refine .inr ⟨G10, r9, self10, rfl, hp110, ?_⟩
                                cases r9 with
                                | Err _ => trivial
                                | Ok outV =>
                                  obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
                                  have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e)
                                      (evalOrigin W Δ G9.handles inner body) := by
                                    by_cases hf : HasFree W body
                                    · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]
                                      exact LocalOrigin.Refines.refl _
                                    · rw [evalOrigin_no_free hf]; exact hinnerUs
                                  have hg610 : GhostExtends G6 G10 (EngineRd self6) :=
                                    (hpRest.ghost.trans hp7.ghost hpRest.ext).trans
                                      ((hp8.ghost.trans hp9.ghost hp8.ext).trans hp10.ghost (hp8.ext.trans hp9.ext))
                                      (hpRest.ext.trans hp7.ext)
                                  have hg110 : GhostExtends G1 G10 (EngineRd self1) :=
                                    ((hp2.ghost.trans hp3.ghost hp2.ext).trans
                                      (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)).trans
                                      hg610 ((hp2.ext.trans hp3.ext).trans (hp34.ext.trans hp46.ext))
                                  have hg210 : LocalTable.Grows G2.locals G10.locals :=
                                    ((hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).trans
                                      hg610 (hp3.ext.trans (hp34.ext.trans hp46.ext))).locals
                                  have hg310 : LocalTable.Grows G3.locals G10.locals :=
                                    ((hp34.ghost.trans hp46.ghost hp34.ext).trans
                                      hg610 (hp34.ext.trans hp46.ext)).locals
                                  have hg810 : LocalTable.Grows G8.locals G10.locals :=
                                    (hp9.ghost.trans hp10.ghost hp9.ext).locals
                                  have hdtEv10 := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg110 hevDt)
                                  have hbtEv10 := scopedEv_mono_ghost (hp46.ghost.trans hg610 hp46.ext) hevBt
                                  have htaEv10 := scopedEv_mono_ghost hg610 htaEv
                                  obtain ⟨info1, hsc1, hdtDer⟩ := hdtEv10
                                  obtain ⟨info2, hsc2, hbtDer⟩ := hbtEv10
                                  obtain ⟨info3, hsc3, htaDer⟩ := htaEv10
                                  have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
                                  have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
                                  subst h12; subst h23
                                  refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscA k hk)),
                                    huτ.trans huBOrig, info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
                                  have hdtD := hdtDer Δ' hcur hp hsc hu hpa hΔ'
                                  have hwhDt := Evidence.mono_locals hg210 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ'
                                  have hDD := Evidence.mono_locals hg310 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ'
                                  have hbtD := hbtDer Δ' hcur hp hsc hu hpa hΔ'
                                  have hlam : Derives W Δ' (.infer .full σ head (.lamType D σ body)) :=
                                    .lamFull hn1W hdtD hwhDt hDD (hp13.sameD ▸ hσBel)
                                      (hp13.sameD ▸ hscD en.d.val hσBel) hbtD ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
                                  have htaD := htaDer Δ' hcur hp hsc hu hpa hΔ'
                                  have hcv := ConversionEvidence.mono_locals hg610.locals hconvEv Δ' hcur hΔ'
                                  have hAE := Evidence.mono_locals hg810 (evidence_mono_origin huAOrig8 hevAEv) Δ' hcur hΔ'
                                  have hinst : Derives W Δ' (.inst (.lamType D σ body) A τ) :=
                                    .instLamType (hevτ Δ' hcur (huBOrig Δ' hΔ'))
                                  rcases hcv with hcT | hcF
                                  · exact .appFullUses (dir := true) hndApp hlam .whnfRefl trivial
                                      .domLamType htaD (fun _ => hcT) (fun h => (nomatch h)) hAE hinst
                                  · exact .appFullUses (dir := false) hndApp hlam .whnfRefl trivial
                                      .domLamType htaD (fun h => (nomatch h)) (fun _ => hcF) hAE hinst
            | _ =>
              cases Result.ok_injective hs
              exact .inl ⟨G, en, head, args, env1, 1#usize, σ, head, rfl,
                EnginePost.refl hinv, hrep, fun _ h => h, hEnvUs, hchain0, hhfHead0, hhfArgs0', rfl, rfl, rfl⟩
          · simp only [hlen1, ↓reduceIte] at hs
            cases Result.ok_injective hs
            exact .inl ⟨G, en, head, args, env1, Slice.len args, σ, head, rfl,
              EnginePost.refl hinv, hrep, fun _ h => h, hEnvUs, hchain0, hhfHead0, hhfArgs0', rfl, rfl, rfl⟩
      rcases hsSpec with ⟨G1, e1, head1, args1, head_env, args_len1, σ_h, eHead, rfl,
          hp1, hrepH, hσHBel, hHUs, hch1, hhf1, hhfA1, hbr1⟩ |
          ⟨G1, rOut, enOut, rfl, hp1, hOut⟩
      · obtain ⟨⟨r1, self1⟩, hinfH, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hinfHOut⟩ := hc.infer hp1.inv hrepH (hp1.sameD ▸ hσHBel en.d.val hσBel)
          (hHUs Δ hoA) hinfH
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1' =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G2, hp12, trivial⟩
        | Ok headTyV =>
          obtain ⟨T0, hT0R, hscT0, huT0, hevT0⟩ := hinfHOut
          obtain ⟨it1, hit1, hcall⟩ := bind_eq_ok hcall
          obtain ⟨it2, hit2, hcall⟩ := bind_eq_ok hcall
          obtain ⟨it3, hit3, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hi0, hsliceEq⟩ := iter_rev_enumerate_init hit1 hit2 hit3
          obtain ⟨s1, hloop1, hcall⟩ := bind_eq_ok hcall
          have hEnv2Eq : evalOrigin W Δ G2.handles env1 e = evalOrigin W Δ G.handles env1 e :=
            evalOrigin_mono_post hp12 hrep
          have hEnv2Allow : (G2.handles.env env1).Allows Δ := by
            rw [hp12.ghost.envOrigin hrep]; exact hallow
          have huHOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G1.handles head_env head1) := by
            by_cases hf : HasFree W head1
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhf1 hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hHUs
          have huT0O : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val headTyV) :=
            huT0.trans huHOrig
          have hrec1 := hc.infer_compound_loop1 hp2.inv (hrep.mono hp12.ext)
            (hp12.sameD ▸ hσBel) hEnv2Allow hi0 (hsliceEq.symm ▸ hch1) (hsliceEq.symm ▸ hhfA1)
            (.val hT0R) (fun k hk => hscT0 k (hσHBel k hk))
            (by rw [tyOrigin, hEnv2Eq]; exact huT0O) (by rw [tyAllows]; exact huT0O Δ hoA) hloop1
          cases s1 with
          | inl p | inr p =>
            rcases p with ⟨rOut, enOut⟩
            obtain ⟨hrEq, henEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
            subst rOut; subst enOut
            dsimp only at hrec1
            obtain ⟨G3, hp3, hrec1Out⟩ := hrec1
            have hp13 := hp12.trans hp3
            refine ⟨G3, hp13, ?_⟩
            cases r with
            | Err _ => trivial
            | Ok outV =>
              obtain ⟨τ, T0', houtR, hscτ, huτ, htyEv0, himp⟩ := hrec1Out
              change T0' = T0 at htyEv0
              subst T0'
              rw [hEnv2Eq] at huτ himp
              refine ⟨τ, houtR, hscτ, huτ, ?_⟩
              cases check1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hevT0 hbr1 himp ⊢
                intro Δ' hcur hΔ'
                have hExt13 : LocalsExtends (G1.locals Δ'.context) Δ'.locals := fun j l hl => by
                  rw [hcur j]; exact (hp2.ghost.trans hp3.ghost hp2.ext).locals Δ'.context j l hl
                have hhd := Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huHOrig hevT0) Δ' hcur hΔ'
                exact himp Δ' hcur hΔ' (hbr1 Δ' T0 hExt13 hΔ' hhd)
              | true =>
                simp only [↓reduceIte] at hevT0 hbr1 himp ⊢
                obtain ⟨rfl, rfl, rfl⟩ := hbr1
                obtain ⟨info1, hsc1, himp1⟩ := himp
                obtain ⟨info2, hsc2, hhdDer⟩ := scopedEvidence_mono_origin huHOrig (scopedEv_mono_ghost hp3.ghost hevT0)
                have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
                subst hinfoEq
                exact ⟨info2, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
                  himp1 Δ' hcur hp hsc hu hpa hΔ' (hhdDer Δ' hcur hp hsc hu hpa hΔ')⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, hOut⟩
  | Lam dom body =>
    have hhfDom : HasFree W dom → HasFree W e := fun hf => .lamD hndW hf
    have hhfBody : HasFree W body → HasFree W e := fun hf => .lamB hndW hf
    have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
      evalOrigin_subterm_usable hallow hhfDom
    obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    have hsSpec :
        (∃ G1 self1, s = .inl (self1, dom, body) ∧ EnginePost W G Δ en self1 G1 ∧
          (check1 = true → ∃ dt u,
            ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ dom dt) ∧
            Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf dt (.sort u)))) ∨
        (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
          ∃ err, rErr = .Err err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        cases Result.ok_injective hs
        exact .inl ⟨G, en, rfl, EnginePost.refl hinv, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨r0, self1⟩, hinfDom, hs⟩ := bind_eq_ok hs
        obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
        cases r0 with
        | Err e0 =>
          cases Result.ok_injective hs
          exact .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl⟩
        | Ok domTyV =>
          obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
          have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
            huDt.trans huDomOrig
          obtain ⟨⟨r1, self2⟩, hssl, hs⟩ := bind_eq_ok hs
          obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
            (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA) hssl
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs
            exact .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl⟩
          | Ok _ =>
            cases Result.ok_injective hs
            obtain ⟨u, _, hevWh⟩ := hsslOut
            exact .inl ⟨G2, self2, rfl, hp12, fun _ =>
              ⟨dt, u, scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hp2.ghost hevDt),
                evidence_mono_origin huDtO hevWh⟩⟩
    rcases hsSpec with ⟨G1, self1, rfl, hp1, hdomChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl⟩
    · obtain ⟨⟨r0, self2⟩, hevDom, hcall⟩ := bind_eq_ok hcall
      have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
        rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G2, hp2, hevDomOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
        (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevDom
      have hp12 := hp1.trans hp2
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, trivial⟩
      | Ok valD =>
        obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
        have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 dom) := by
          rw [evalOrigin_mono_post hp12 hrep]; exact huDomOrig
        have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valD) := huD.trans huDOrig
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
          obtain ⟨⟨v1, self3⟩, hpush, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
            rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
          obtain ⟨G3, hp3, hv1R, hGv1⟩ := Inv.of_push_lamType hp2.inv hDR (hrep.mono hp12.ext)
            hpush huDO hEnvUs2 (evalOrigin_hasFree_dep hhfBody) (hp2.inv.world.binder_avoids (.inl hndW)).2
          refine ⟨G3, hp12.trans hp3, .lamType D σ body, hv1R,
            fun k hk => .lamType (hscD k hk) hk, by rw [hGv1]; exact LocalOrigin.Refines.refl _, ?_⟩
          intro Δ' hcur hΔ'
          exact .lamIO hndW (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
            ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
        | true =>
          simp only [↓reduceIte] at hcall ⊢
          obtain ⟨⟨r3, self3⟩, hund, hcall⟩ := bind_eq_ok hcall
          obtain ⟨r4, hmap, hcall⟩ := bind_eq_ok hcall
          obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
            under_spec hp2.inv hDR hund
          have hp1u1 := hp12.trans hpu1
          have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
            rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
          have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
            rw [hGx]; exact huDO
          have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hσBel
          have hxBelu1 : (CVal.rigidVar self2.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega)
              (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) (hscD en.d.val hσBel)))
              (fun _ hm => nomatch hm)
          obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c2 hinvu1 (hrep.mono hp1u1.ext) hxR
            hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
          obtain ⟨hp23, _, hr3Eq⟩ := hcloseu Gu2 hpu2
          have hp13 := hp12.trans hp23
          cases ru0 with
          | Err _ =>
            obtain ⟨_, hr3Eq'⟩ := hr3Eq
            rw [hr3Eq'] at hmap
            obtain ⟨_, hr4Eq⟩ := map_err_spec hmap
            rw [hr4Eq] at hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨Gu2, hp13, trivial⟩
          | Ok _ =>
            rw [hr3Eq] at hmap
            have hr4Eq := map_err_spec hmap
            rw [hr4Eq] at hcall
            obtain ⟨bt, _, _, _, hevBt⟩ := hcuOut
            obtain ⟨⟨v1, self4⟩, hpush, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have huD3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.val valD) := by
              rw [hp23.ghost.valOrigin hDR]; exact huDO
            have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu2.handles.env env1) := by
              rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_push_lamType hp23.inv (hDR.mono hp23.ext)
              (hrep.mono hp13.ext) hpush huD3 hEnvUs3 (evalOrigin_hasFree_dep hhfBody)
              (hp23.inv.world.binder_avoids (.inl hndW)).2
            have hp14 := hp13.trans hp4
            obtain ⟨dt, u, hdtEv, hwhDt⟩ := hdomChk rfl
            have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
              (hp2.ghost.trans hp23.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp23.ext)
            have hg24 : LocalTable.Grows G2.locals G4.locals :=
              (hp23.ghost.trans hp4.ghost hp23.ext).locals
            obtain ⟨info1, hsc1, hdtDer⟩ := scopedEv_mono_ghost hg14 hdtEv
            obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp4.ghost hevBt
            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
            subst h12
            refine ⟨G4, hp14, .lamType D σ body, hv1R, fun k hk => .lamType (hscD k hk) hk,
              by rw [hGv1]; exact LocalOrigin.Refines.refl _,
              info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
            exact .lamFull hndW (hdtDer Δ' hcur hp hsc hu hpa hΔ')
              (Evidence.mono_locals hg14.locals hwhDt Δ' hcur hΔ')
              (Evidence.mono_locals hg24 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
              (hp12.sameD ▸ hσBel) (hp12.sameD ▸ hscD en.d.val hσBel)
              (hbtDer Δ' hcur hp hsc hu hpa hΔ') ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
  | Pi dom body =>
    have hhfDom : HasFree W dom → HasFree W e := fun hf => .piD hndW hf
    have hhfBody : HasFree W body → HasFree W e := fun hf => .piB hndW hf
    have huDomOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 dom) :=
      evalOrigin_subterm_usable hallow hhfDom
    obtain ⟨⟨r0, self1⟩, hinfDom, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hinfDomOut⟩ := hc.infer hinv hrep hσBel hallow hinfDom
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
    | Ok domTyV =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDomOut
      have huDtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val domTyV) :=
        huDt.trans huDomOrig
      obtain ⟨⟨r1, self2⟩, hssl, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtO Δ hoA) hssl
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, trivial⟩
      | Ok l1 =>
        obtain ⟨u1, hl1R, hevWhDt⟩ := hsslOut
        obtain ⟨⟨r2, self3⟩, hevDom, hcall⟩ := bind_eq_ok hcall
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨G3, hp3, hevDomOut⟩ := hc.eval hp2.inv (hrep.mono hp12.ext)
          (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hevDom
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13, trivial⟩
        | Ok val2 =>
          obtain ⟨D, hDR, hscD, huD, hevD⟩ := hevDomOut
          have huDOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles env1 dom) := by
            rw [evalOrigin_mono_post hp13 hrep]; exact huDomOrig
          have huDO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val val2) :=
            huD.trans huDOrig
          obtain ⟨⟨r3, self4⟩, hund, hcall⟩ := bind_eq_ok hcall
          obtain ⟨r4, hmap, hcall⟩ := bind_eq_ok hcall
          obtain ⟨Gu1, enu1, x, d1, ru0, enu2, hpu1, hxR, hGx, hd1Val, hinvu1, hcallu, hcloseu⟩ :=
            under_spec hp3.inv hDR hund
          have hp1u1 := hp13.trans hpu1
          have hEnvUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.env env1) := by
            rw [hp1u1.ghost.envOrigin hrep]; exact hEnvUs
          have hxUsu1 : UsableBy (evalOrigin W Δ G.handles env1 e) (Gu1.handles.val x) := by
            rw [hGx]; exact huDO
          have hσBelu1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
          have hxBelu1 : (CVal.rigidVar self3.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega)
              (CVal.Below.mono (by rw [hd1Val, hp13.sameD]; omega) (hscD en.d.val hσBel)))
              (fun _ hm => nomatch hm)
          obtain ⟨Gu2, hpu2, hcuOut⟩ := hc.infer_compound_c4 hinvu1 (hrep.mono hp1u1.ext) hxR
            hσBelu1 hxBelu1 hoA hEnvUsu1 hxUsu1 (evalOrigin_hasFree_dep hhfBody) hcallu
          obtain ⟨hp34, hRd4, hr3Eq⟩ := hcloseu Gu2 hpu2
          have hp14 := hp13.trans hp34
          cases ru0 with
          | Err _ =>
            obtain ⟨_, hr3Eq'⟩ := hr3Eq
            rw [hr3Eq'] at hmap
            obtain ⟨_, hr4Eq⟩ := map_err_spec hmap
            rw [hr4Eq] at hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨Gu2, hp14, trivial⟩
          | Ok l2 =>
            rw [hr3Eq] at hmap
            have hr4Eq := map_err_spec hmap
            rw [hr4Eq] at hcall
            obtain ⟨u2, bt, hl2R, hevBt, hevWhBt⟩ := hcuOut
            have hl2R4 : (EngineRd self4).LvlReads l2 u2 := hRd4.symm ▸ hl2R
            have hl1R4 : (EngineRd self4).LvlReads l1 u1 := (hp3.ext.trans hp34.ext).lvl hl1R
            obtain ⟨⟨l3, u'⟩, himax, hcall⟩ := bind_eq_ok hcall
            obtain ⟨⟨v1, self5⟩, hsort, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨hp5, hl3R⟩ := Inv.of_univ_imax hp34.inv hl1R4 hl2R4 himax
            obtain ⟨G6, hp6, hv1R, hGv1⟩ := Inv.of_sort hp5.inv hl3R hsort
            have hp46 := hp5.trans hp6
            have hp16 := hp14.trans hp46
            have hg16 : GhostExtends G1 G6 (EngineRd self1) :=
              (hp2.ghost.trans hp3.ghost hp2.ext).trans
                (hp34.ghost.trans hp46.ghost hp34.ext) (hp2.ext.trans hp3.ext)
            have hg26 : LocalTable.Grows G2.locals G6.locals :=
              (hp3.ghost.trans (hp34.ghost.trans hp46.ghost hp34.ext) hp3.ext).locals
            have hg36 : LocalTable.Grows G3.locals G6.locals :=
              (hp34.ghost.trans hp46.ghost hp34.ext).locals
            refine ⟨G6, hp16, .sort (u1.imax u2), hv1R, fun _ _ => .sort,
              by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
            cases check1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hevDt hevBt ⊢
              intro Δ' hcur hΔ'
              exact .inferPi hndW
                (Evidence.mono_locals hg16.locals (evidence_mono_origin huDomOrig hevDt) Δ' hcur hΔ')
                (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
                (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
                (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
                (Evidence.mono_locals hp46.ghost.locals hevBt Δ' hcur hΔ')
                (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')
            | true =>
              simp only [↓reduceIte] at hevDt hevBt ⊢
              obtain ⟨info1, hsc1, hdtDer⟩ := scopedEvidence_mono_origin huDomOrig (scopedEv_mono_ghost hg16 hevDt)
              obtain ⟨info2, hsc2, hbtDer⟩ := scopedEv_mono_ghost hp46.ghost hevBt
              have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
              subst h12
              exact ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' =>
                .inferPi hndW
                  (hdtDer Δ' hcur hp hsc hu hpa hΔ')
                  (Evidence.mono_locals hg26 (evidence_mono_origin huDtO hevWhDt) Δ' hcur hΔ')
                  (Evidence.mono_locals hg36 (evidence_mono_origin huDOrig hevD) Δ' hcur hΔ')
                  (hp13.sameD ▸ hσBel) (hp13.sameD ▸ hscD en.d.val hσBel)
                  (hbtDer Δ' hcur hp hsc hu hpa hΔ')
                  (Evidence.mono_locals hp46.ghost.locals hevWhBt Δ' hcur hΔ')⟩
  | Let ty value body =>
    have hhfTy : HasFree W ty → HasFree W e := fun hf => .letT hndW hf
    have hhfVal : HasFree W value → HasFree W e := fun hf => .letV hndW hf
    have hhfBody : HasFree W body → HasFree W e := fun hf => .letB hndW hf
    have huTyOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 ty) :=
      evalOrigin_subterm_usable hallow hhfTy
    have huValOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 value) :=
      evalOrigin_subterm_usable hallow hhfVal
    obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    have hsSpec :
        (∃ G1 self1, s = .inl (self1, value, body) ∧ EnginePost W G Δ en self1 G1 ∧
          (check1 = true → ∃ tt u vt tv,
            ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ ty tt) ∧
            Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.whnf tt (.sort u)) ∧
            ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ value vt) ∧
            Evidence W G1.locals (evalOrigin W Δ G.handles env1 e) (.eval σ ty tv) ∧
            ConversionEvidence W G1.locals (evalOrigin W Δ G.handles env1 e) tv vt)) ∨
        (∃ G1 rErr self1, s = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
          ∃ err, rErr = .Err err) := by
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        cases Result.ok_injective hs
        exact .inl ⟨G, en, rfl, EnginePost.refl hinv, fun hc0 => (nomatch hc0)⟩
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨⟨r0, self1⟩, hinfTy, hs⟩ := bind_eq_ok hs
        obtain ⟨G1, hp1, hinfTyOut⟩ := hc.infer hinv hrep hσBel hallow hinfTy
        cases r0 with
        | Err e0 =>
          cases Result.ok_injective hs
          exact .inr ⟨G1, .Err e0, self1, rfl, hp1, e0, rfl⟩
        | Ok ttV =>
          obtain ⟨tt, httR, hscTt, huTt, hevTt⟩ := hinfTyOut
          have huTtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val ttV) :=
            huTt.trans huTyOrig
          obtain ⟨⟨r1, self2⟩, hssl, hs⟩ := bind_eq_ok hs
          obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv httR
            (hp1.sameD ▸ hscTt en.d.val hσBel) (huTtO Δ hoA) hssl
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs
            exact .inr ⟨G2, .Err e1, self2, rfl, hp12, e1, rfl⟩
          | Ok _ =>
            obtain ⟨u, _, hevWhTt⟩ := hsslOut
            obtain ⟨⟨r2, self3⟩, hinfVal, hs⟩ := bind_eq_ok hs
            have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
              rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G3, hp3, hinfValOut⟩ := hc.infer hp2.inv (hrep.mono hp12.ext)
              (hp12.sameD ▸ hσBel) (hEnvUs2 Δ hoA) hinfVal
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err e2 =>
              cases Result.ok_injective hs
              exact .inr ⟨G3, .Err e2, self3, rfl, hp13, e2, rfl⟩
            | Ok vtV =>
              obtain ⟨vt, hvtR, hscVt, huVt, hevVt⟩ := hinfValOut
              have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
                rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
              have huVtO : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.val vtV) :=
                huVt.trans huValOrig2
              obtain ⟨⟨r3, self4⟩, hevTy, hs⟩ := bind_eq_ok hs
              have hEnvUs3 : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env env1) := by
                rw [hp13.ghost.envOrigin hrep]; exact hEnvUs
              obtain ⟨G4, hp4, hevTyOut⟩ := hc.eval hp3.inv (hrep.mono hp13.ext)
                (hp13.sameD ▸ hσBel) (hEnvUs3 Δ hoA) hevTy
              have hp14 := hp13.trans hp4
              cases r3 with
              | Err e3 =>
                cases Result.ok_injective hs
                exact .inr ⟨G4, .Err e3, self4, rfl, hp14, e3, rfl⟩
              | Ok tvV =>
                obtain ⟨tv, htvR, hscTv, huTv, hevTv⟩ := hevTyOut
                have huTyOrig4 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G4.handles env1 ty) := by
                  rw [evalOrigin_mono_post hp14 hrep]; exact huTyOrig
                have huTvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val tvV) :=
                  huTv.trans huTyOrig4
                have huVt4 : UsableBy (evalOrigin W Δ G.handles env1 e) (G4.handles.val vtV) := by
                  rw [hp4.ghost.valOrigin hvtR]; exact huVtO
                obtain ⟨⟨r4, self5⟩, hconv, hs⟩ := bind_eq_ok hs
                obtain ⟨G5, hp5, hconvOut⟩ := hc.conv_types hp4.inv htvR (hvtR.mono hp4.ext)
                  (hp14.sameD ▸ hscTv en.d.val hσBel) (hp14.sameD ▸ hscVt en.d.val hσBel)
                  (huTvO Δ hoA) (huVt4 Δ hoA) hconv
                have hp15 := hp14.trans hp5
                cases r4 with
                | Err e4 =>
                  cases Result.ok_injective hs
                  exact .inr ⟨G5, .Err e4, self5, rfl, hp15, e4, rfl⟩
                | Ok eqB =>
                  cases eqB with
                  | false =>
                    obtain ⟨f5, _, hs⟩ := bind_eq_ok hs
                    cases Result.ok_injective hs
                    exact .inr ⟨G5, .Err f5, self5, rfl, hp15, f5, rfl⟩
                  | true =>
                    cases Result.ok_injective hs
                    have hg15 : GhostExtends G1 G5 (EngineRd self1) :=
                      ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).trans
                        hp5.ghost ((hp2.ext.trans hp3.ext).trans hp4.ext)
                    have hg25 : LocalTable.Grows G2.locals G5.locals :=
                      ((hp3.ghost.trans hp4.ghost hp3.ext).trans hp5.ghost (hp3.ext.trans hp4.ext)).locals
                    have hg35 : GhostExtends G3 G5 (EngineRd self3) :=
                      hp4.ghost.trans hp5.ghost hp4.ext
                    have hjoinRef : ((G4.handles.val tvV).join (G4.handles.val vtV)).Refines
                        (evalOrigin W Δ G.handles env1 e) := by
                      intro Δ' hΔ'
                      exact (LocalOrigin.join_allows_refines (huTvO Δ' hΔ') (huVt4 Δ' hΔ')).1
                    exact .inl ⟨G5, self5, rfl, hp15, fun _ =>
                      ⟨tt, u, vt, tv,
                        scopedEvidence_mono_origin huTyOrig (scopedEv_mono_ghost hg15 hevTt),
                        Evidence.mono_locals hg25 (evidence_mono_origin huTtO hevWhTt),
                        scopedEvidence_mono_origin huValOrig2 (scopedEv_mono_ghost hg35 hevVt),
                        Evidence.mono_locals hp5.ghost.locals (evidence_mono_origin huTyOrig4 hevTv),
                        convTypes_to_ev hjoinRef (hconvOut rfl)⟩⟩
    rcases hsSpec with ⟨G1, self1, rfl, hp1, hletChk⟩ | ⟨G1, rErr, self1, rfl, hp1, err, rfl⟩
    · obtain ⟨⟨r0, self2⟩, hevVal, hcall⟩ := bind_eq_ok hcall
      have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
        rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G2, hp2, hevValOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
        (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevVal
      have hp12 := hp1.trans hp2
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, trivial⟩
      | Ok valV =>
        obtain ⟨xv, hxvR, hscXv, huXv, hevXv⟩ := hevValOut
        have huValOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 value) := by
          rw [evalOrigin_mono_post hp12 hrep]; exact huValOrig
        have huXvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val valV) :=
          huXv.trans huValOrig2
        have hEnvUs2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.env env1) := by
          rw [hp12.ghost.envOrigin hrep]; exact hEnvUs
        obtain ⟨⟨inner, self3⟩, hext, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hinnerRep, hGinner⟩ := Inv.of_extend hp2.inv (hrep.mono hp12.ext) hxvR
          (hEnvUs2 Δ hoA) (huXvO Δ hoA) hext
        have hp13 := hp12.trans hp3
        have hinnerUs : UsableBy (evalOrigin W Δ G.handles env1 e) (G3.handles.env inner) :=
          hGinner.trans (fun Δ' hΔ' => (LocalOrigin.join_allows_refines (hEnvUs2 Δ' hΔ') (huXvO Δ' hΔ')).1)
        obtain ⟨G4, hp4, hinfBOut⟩ := hc.infer hp3.inv hinnerRep
          (hp13.sameD ▸ CEnv.Below.push hσBel (hscXv en.d.val hσBel)) (hinnerUs Δ hoA) hcall
        have hp14 := hp13.trans hp4
        refine ⟨G4, hp14, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok outV =>
          obtain ⟨τ, houtR, hscτ, huτ, hevτ⟩ := hinfBOut
          have huBOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G3.handles inner body) := by
            by_cases hf : HasFree W body
            · rw [evalOrigin_has_free hf, evalOrigin_has_free (hhfBody hf)]; exact LocalOrigin.Refines.refl _
            · rw [evalOrigin_no_free hf]; exact hinnerUs
          have hg24 : LocalTable.Grows G2.locals G4.locals :=
            (hp3.ghost.trans hp4.ghost hp3.ext).locals
          refine ⟨τ, houtR, fun k hk => hscτ k (CEnv.Below.push hk (hscXv k hk)), huτ.trans huBOrig, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
            intro Δ' hcur hΔ'
            exact .letIO hndW
              (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
              (hevτ Δ' hcur (huBOrig Δ' hΔ'))
          | true =>
            simp only [↓reduceIte] at hevτ ⊢
            obtain ⟨tt, u, vt, tv, httEv, hwhTt, hvtEv, hevTv, hconvEv⟩ := hletChk rfl
            have hg14 : GhostExtends G1 G4 (EngineRd self1) :=
              (hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)
            obtain ⟨info1, hsc1, httDer⟩ := scopedEv_mono_ghost hg14 httEv
            obtain ⟨info2, hsc2, hvtDer⟩ := scopedEv_mono_ghost hg14 hvtEv
            obtain ⟨info3, hsc3, hbdDer⟩ := scopedEvidence_mono_origin huBOrig hevτ
            have h12 : info1 = info2 := Option.some.inj (hsc1.symm.trans hsc2)
            have h23 : info2 = info3 := Option.some.inj (hsc2.symm.trans hsc3)
            subst h12; subst h23
            refine ⟨info1, hsc1, fun Δ' hcur hp hsc hu hpa hΔ' => ?_⟩
            have hcv := ConversionEvidence.mono_locals hg14.locals hconvEv Δ' hcur hΔ'
            rcases hcv with hcT | hcF
            · exact .letFull (dir := true) hndW
                (httDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
                (hvtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
                (fun _ => hcT) (fun h => (nomatch h))
                (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
                (hbdDer Δ' hcur hp hsc hu hpa hΔ')
            · exact .letFull (dir := false) hndW
                (httDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hwhTt Δ' hcur hΔ')
                (hvtDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hg14.locals hevTv Δ' hcur hΔ')
                (fun h => (nomatch h)) (fun _ => hcF)
                (Evidence.mono_locals hg24 (evidence_mono_origin huValOrig2 hevXv) Δ' hcur hΔ')
                (hbdDer Δ' hcur hp hsc hu hpa hΔ')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
  | Proj n1 idx sTerm =>
    have hhfS : HasFree W sTerm → HasFree W e := fun hf => .proj hndW hf
    have huSOrig : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G.handles env1 sTerm) :=
      evalOrigin_subterm_usable hallow hhfS
    obtain ⟨⟨r0, self1⟩, hinfS, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hinfSOut⟩ := hc.infer hinv hrep hσBel hallow hinfS
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
    | Ok stV =>
      obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hinfSOut
      have huStO : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.val stV) :=
        huSt.trans huSOrig
      obtain ⟨⟨r1, self2⟩, hevS, hcall⟩ := bind_eq_ok hcall
      have hEnvUs1 : UsableBy (evalOrigin W Δ G.handles env1 e) (G1.handles.env env1) := by
        rw [hp1.ghost.envOrigin hrep]; exact hEnvUs
      obtain ⟨G2, hp2, hevSOut⟩ := hc.eval hp1.inv (hrep.mono hp1.ext)
        (hp1.sameD ▸ hσBel) (hEnvUs1 Δ hoA) hevS
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, trivial⟩
      | Ok svV =>
        obtain ⟨sv, hsvR, hscSv, huSv, hevSv⟩ := hevSOut
        have huSOrig2 : UsableBy (evalOrigin W Δ G.handles env1 e) (evalOrigin W Δ G2.handles env1 sTerm) := by
          rw [evalOrigin_mono_post hp12 hrep]; exact huSOrig
        have huSvO : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val svV) :=
          huSv.trans huSOrig2
        have huSt2 : UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val stV) := by
          rw [hp2.ghost.valOrigin hstR]; exact huStO
        obtain ⟨⟨r2, self3⟩, hproj, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hprojOut⟩ := hc.projection_type hp2.inv hsvR (hstR.mono hp2.ext)
          (hp12.sameD ▸ hscSv en.d.val hσBel) (hp12.sameD ▸ hscSt en.d.val hσBel)
          (huSvO Δ hoA) (huSt2 Δ hoA) hproj
        have hp13 := hp12.trans hp3
        cases r2 with
        | Ok outV =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨τ, houtR, hscτ, huτ, hevProj⟩ := hprojOut
          have hjoinRef : ((G2.handles.val svV).join (G2.handles.val stV)).Refines
              (evalOrigin W Δ G.handles env1 e) := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines (huSvO Δ' hΔ') (huSt2 Δ' hΔ')).1
          have hg13 : GhostExtends G1 G3 (EngineRd self1) := hp2.ghost.trans hp3.ghost hp2.ext
          refine ⟨G3, hp13, τ, houtR, fun k hk => hscτ k ⟨hscSv k hk, hscSt k hk⟩,
            huτ.trans hjoinRef, ?_⟩
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hevSt hevProj ⊢
            intro Δ' hcur hΔ'
            exact .inferProj hndW
              (Evidence.mono_locals hg13.locals (evidence_mono_origin huSOrig hevSt) Δ' hcur hΔ')
              (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
              (hevProj Δ' hcur (hjoinRef Δ' hΔ'))
          | true =>
            simp only [↓reduceIte] at hevSt hevProj ⊢
            obtain ⟨info1, hsc1, hstDer⟩ := scopedEvidence_mono_origin huSOrig (scopedEv_mono_ghost hg13 hevSt)
            obtain ⟨info2, hsc2, hptDer⟩ := hevProj
            have hinfoEq : info2 = info1 := Option.some.inj (hsc2.symm.trans hsc1)
            subst hinfoEq
            exact ⟨info2, hsc2, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferProj hndW
                (hstDer Δ' hcur hp hsc hu hpa hΔ')
                (Evidence.mono_locals hp3.ghost.locals (evidence_mono_origin huSOrig2 hevSv) Δ' hcur hΔ')
                (hptDer Δ' hcur hp hsc hu hpa (hjoinRef Δ' hΔ'))⟩
        | Err f =>
          cases f with
          | Error _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G3, hp13, trivial⟩
          | Diagnostic diag =>
            obtain ⟨⟨dk, b⟩, _, hcall⟩ := bind_eq_ok hcall
            cases b with
            | false =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G3, hp13, trivial⟩
            | true =>
              cases dk with
              | InvalidProj _ _ =>
                obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G3, hp13, trivial⟩
              | _ => exact (fail_panic_ne_ok hcall).elim
  | Bound _ | Free _ | «Sort» _ | Const _ _ | Nat _ | Str _ => exact (fail_panic_ne_ok hcall).elim

/-! ### 4. `infer` Closures and `infer` -/

/-- Batch D step theorem for `nbe.Engine.infer.closure` on `Proof.Core`. -/
theorem infer_c_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferClosureSpec W
      (Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' c σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.body] at h
  exact hc.infer_compound hinv hrep hbel hallow h

/-- Batch D step theorem for `nbe.Engine.infer.closure_1` on `Proof.Core`. -/
theorem infer_c1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' check1 env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.body] at h
  exact hc.infer_compound hinv hrep hbel hallow h

/-- Batch D step theorem for `nbe.Engine.infer.closure_2` on `Proof.Core`. -/
theorem infer_c2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferCompoundClosureFnSpec W
      (Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.eq_body]
  intro G Δ en en' check1 env1 e σ r hinv hrep hbel hallow h
  core_opaque dsimp only [Proof.Core.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.body] at h
  exact hc.infer_compound hinv hrep hbel hallow h

private theorem universe_args_toList_empty {us : expr_ast.universe_args.UniverseArgs}
    {s : Slice U32}
    (hderef : expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us = ok s)
    (hemp : core.slice.Slice.is_empty s = ok true) :
    Leap.EndStatement.UniverseArgs.toList us = [] := by
  have hs : s.val = [] := of_decide_eq_true (slice_is_empty_iff hemp).symm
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

private theorem not_hasFree_of_leaf {W : World} {e : U32} {nd : expr_ast.Node}
    (hnd : W.node e = some nd)
    (hleaf : match nd with
      | .Bound _ | .«Sort» _ | .Const _ _ | .Nat _ | .Str _ => True
      | _ => False) :
    ¬ HasFree W e := by
  intro hf
  cases hf with
  | free h => rw [hnd] at h; cases h; cases hleaf
  | appL h _ | appR h _ | lamD h _ | lamB h _ | piD h _ | piB h _
  | letT h _ | letV h _ | letB h _ | proj h _ =>
    rw [hnd] at h; cases h; cases hleaf

/-- Batch D step theorem for `nbe.Engine.infer` on `Proof.Core`. -/
theorem infer_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    InferSpec W (Proof.Core.infer (Proof.Core.body fs)) := by
  rw [Proof.Core.infer.eq_body]
  intro G Δ en en' check1 env1 e σ r hinv hrep hσBel hallow hcall
  core_opaque dsimp only [Proof.Core.infer.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
  have hndW : W.node e = some nd := hinv.world.node vw e nd hvw hnd
  cases nd with
  | Bound i =>
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨r0, hr0, hcall⟩ := bind_eq_ok hcall
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | Ok val =>
      obtain ⟨hcell, a, hcellA, hreadA⟩ := view_lookup_spec hvw hinv.cache.envChain hrep hr0
      have huVal : UsableBy (G.handles.env env1) (G.handles.val val) :=
        hinv.envOrigin env1 σ i.val val hrep hcell
      have haBel : ScopedBy σ.Below a := fun k hσB => CEnv.Below.cell hσB hcellA
      have handleCheckedType : ∀ {r' en''}, Proof.Core.checked_type fs en val = ok (r', en'') →
          ∃ G', EnginePost W G Δ en en'' G' ∧
            match r' with
            | .Err _ => True
            | .Ok t =>
              ∃ τ, ReadsVal (EngineRd en'') t τ ∧ ScopedBy σ.Below τ ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val t) ∧
                ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ) := by
        intro r' en'' hct
        obtain ⟨G1, hp1, hctOut⟩ := hc.checked_type hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow) hct
        refine ⟨G1, hp1, ?_⟩
        cases r' with
        | Err _ => trivial
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, info, hscInfo, hder⟩ := hctOut
          rw [evalOrigin_no_free hnf]
          refine ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
            info, hscInfo, fun Δ' hcur hp hsc hu hpa hΔ' =>
              .inferBound hndW hcellA (.vtypeIOOfFull (hder Δ' hcur hp hsc hu hpa (huVal Δ' hΔ')))⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
        obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hreadA (haBel en.d.val hσBel) (huVal Δ hallow) hcall
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => trivial
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
          rw [evalOrigin_no_free hnf]
          exact ⟨τ, htR, fun k hk => hscτ k (haBel k hk), huτ.trans huVal,
            fun Δ' hcur hΔ' => .inferBound hndW hcellA (hevτ Δ' hcur (huVal Δ' hΔ'))⟩
      | true =>
        simp only [↓reduceIte] at hcall ⊢
        obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
        cases v1 with
        | Neutral hd sp =>
          cases hd with
          | Var lvl ty =>
            by_cases hsp0 : sp = 0#u32
            · subst hsp0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              cases hreadA with
              | neutral hsv' hh hsp =>
                rw [hsv] at hsv'; cases hsv'
                cases hh with
                | rigid htyR =>
                  rename_i spArgs τ
                  have hspArgsNil : spArgs = [] := by
                    cases hsp with
                    | spine hndS hvsS hlenS _ _ =>
                      simp only [UScalar.ofNatCore_val_eq] at hndS
                      rw [hinv.cache.spines0] at hndS; cases hndS
                      exact List.eq_nil_of_length_eq_zero (by simpa [UScalar.ofNatCore_val_eq] using hlenS.symm.trans hvsS)
                  subst hspArgsNil
                  have hspH : SpineHandles (EngineRd en) 0#u32 [] :=
                    ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩
                  have hvalOrig := (hinv.neuOrigin val (.Var lvl ty) 0#u32 [] hsv hspH).1
                  have htyOrig : G.handles.val val = G.handles.val ty := by
                    cases hty : G.handles.val ty <;>
                      simpa [headOrigin, LocalOrigin.joinList, LocalOrigin.join, hty] using hvalOrig
                  have hτBel : ScopedBy σ.Below τ := fun k hσB => by
                    cases haBel k hσB with
                    | neutral hhb _ => cases hhb with | rigid _ htb => exact htb
                  rw [evalOrigin_no_free hnf]
                  refine ⟨G, EnginePost.refl hinv, τ, htyR, hτBel, htyOrig ▸ huVal,
                    ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry, fun _ _ _ _ _ _ _ =>
                      .inferBound hndW hcellA (.vNeutral .headRigid .spineNil)⟩
              | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
                rw [hsv] at hsv'; cases hsv'
            · dsimp only at hcall
              split at hcall
              · exact absurd rfl hsp0
              · exact handleCheckedType hcall
          | _ => exact handleCheckedType hcall
        | _ => exact handleCheckedType hcall
  | Free i =>
    have hhf : HasFree W e := .free hndW
    obtain ⟨⟨r0, self1⟩, hloc, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hlocOut⟩ := hc.local_ hinv hloc
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, trivial⟩
    | Ok val =>
      obtain ⟨lid, l, hGl, hidx, hvalR, hclL, hGval⟩ := hlocOut
      obtain ⟨G2, hp2, hvtOut⟩ := hc.value_type hp1.inv hvalR (hclL self1.d.val)
        (by rw [hGval]; rfl) hcall
      have hp12 := hp1.trans hp2
      refine ⟨G2, hp12, ?_⟩
      cases r with
      | Err _ => trivial
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        have hτEq : τ = l.ty :=
          Derives.vtype_loc_inv (hevτ { Δ with locals := G2.locals Δ.context } (fun _ => rfl) (by rw [hGval]; rfl))
        subst hτEq
        rw [evalOrigin_has_free hhf]
        refine ⟨l.ty, htR, fun k _ => hscτ k (hclL k), by rw [← hGval]; exact huτ, ?_⟩
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro Δ' hcur hΔ'
          exact .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx
        | true =>
          simp only [↓reduceIte]
          exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp12.inv.frame.scopeEntry,
            fun Δ' hcur _ _ _ _ hΔ' =>
              .inferFree hndW (by rw [hcur, hΔ']; exact hp2.ghost.locals Δ.context lid l hGl) hidx⟩
  | «Sort» l =>
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨⟨l1, self1⟩, himp, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨l2, self2⟩, hsubL, hcall⟩ := bind_eq_ok hcall
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hinv.world.levelDefined e l hndW)
    obtain ⟨hp1, hl1, hsrc1⟩ := hinv.of_import_level_src hu himp
    obtain ⟨hp2, hl2⟩ := hp1.inv.of_subst_level (hrep.mono hp1.ext) hl1 hsubL
    have hp12 := hp1.trans hp2
    have hsrc2 : σ.noSubst = true → LvlMatchesSrc W self2.s.u.levels l2 l := by
      intro hns
      obtain ⟨hl2Eq, hself2Eq⟩ := subst_level_noSubst (hrep.mono hp1.ext) hns hsubL
      subst hl2Eq; subst hself2Eq; exact hsrc1
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      obtain ⟨⟨l3, u'⟩, hsucc, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨v1, self3⟩, hsort, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
      obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
      refine ⟨G4, (hp12.trans hp3).trans hp4, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
        by rw [hGv1]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .inferSort hndW hu (fun hc0 => nomatch hc0)⟩
    | true =>
      simp only [↓reduceIte] at hcall ⊢
      obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hp12, trivial⟩
      | true =>
        simp only [↓reduceIte] at hcall
        obtain ⟨hAllowU, hSrcU⟩ := Inv.of_level_allowed hp2.inv hl2 hb
        obtain ⟨⟨l3, u'⟩, hsucc, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨v1, self3⟩, hsort, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨hp3, hl3⟩ := Inv.of_univ_succ hp2.inv hl2 hsucc
        obtain ⟨G4, hp4, hv1R, hGv1⟩ := Inv.of_sort hp3.inv hl3 hsort
        have hp14 := (hp12.trans hp3).trans hp4
        refine ⟨G4, hp14, .sort (u.under σ).succ, hv1R, fun _ _ => .sort,
          by rw [hGv1]; exact LocalOrigin.Refines.independent _,
          ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp14.inv.frame.scopeEntry,
          fun Δ' _ hps _ _ _ _ => .inferSort hndW hu (fun _ =>
            ⟨by simpa [Ctx.Allows, hps] using hAllowU,
             fun hns => by rw [hps]; exact hSrcU l (hsrc2 hns)⟩)⟩
  | Const n1 us =>
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨sl, hsl, hcall⟩ := bind_eq_ok hcall
    obtain ⟨mono, hmonoB, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨s1, env2, subKey⟩, hkeySetup, hcall⟩ := bind_eq_ok hcall
    obtain ⟨key, hkey, hcall⟩ := bind_eq_ok hcall
    obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
    have hsetup :
        s1 = en.s ∧ env2 = env1 ∧
        ∃ (fKey : Assign → Assign) (ls : List Lvl),
          W.args us = some ls ∧
          (EngineRd en).SubstReads subKey fKey ∧
          ls.map (fun u φ => u (fKey φ)) = ls.map (·.under σ) ∧
          (mono = true → subKey = nbe.NONE ∧ ls = [] ∧ Leap.EndStatement.UniverseArgs.toList us = []) ∧
          (mono = false → fKey = σ.subst ∧ (σ.noSubst = true ↔ subKey = nbe.NONE)) := by
      cases mono with
      | true =>
        simp only [↓reduceIte] at hkeySetup
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
        have hargs := world_args_empty (W := W) hsl hmonoB
        have htl := universe_args_toList_empty hsl hmonoB
        exact ⟨rfl, rfl, id, [], hargs, .inl ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, htl⟩, fun h => (nomatch h)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hkeySetup
        obtain ⟨envNd, henvNd, hkeySetup⟩ := bind_eq_ok hkeySetup
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hkeySetup)
        have hgetE : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode envNd) := by
          have hg := vec_index_usize_eq henvNd
          rw [cast_u32_usize_val] at hg; simp [Rd.envAt, hg]
        obtain ⟨ls, hargs⟩ := Option.isSome_iff_exists.mp (hinv.world.argsDefined e n1 us hndW)
        exact ⟨rfl, rfl, σ.subst, ls, hargs, envRep_subst_reads hrep hgetE, rfl,
          fun h => (nomatch h), fun _ => ⟨rfl, envRep_noSubst_iff_none hrep hgetE⟩⟩
    obtain ⟨hs1Eq, henv2Eq, fKey, ls, hargs, hsubKey, hmapEq, hmonoTrue, hmonoFalse⟩ := hsetup
    subst s1; subst env2
    cases o with
    | none =>
      obtain ⟨⟨self1, levels⟩, hlvlsStep, hcall⟩ := bind_eq_ok hcall
      have hlvlsRes :
          EnginePost W G Δ en self1 G ∧
          (EngineRd self1).LvlsReads levels (ls.map (·.under σ)) ∧
          (subKey = nbe.NONE → LvlsMatchesSrc W (EngineRd self1) levels (Leap.EndStatement.UniverseArgs.toList us)) := by
        cases mono with
        | true =>
          simp only [↓reduceIte] at hlvlsStep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep)
          obtain ⟨_, rfl, htl⟩ := hmonoTrue rfl
          have hl0 : (EngineRd en).LvlsReads 0#u32 [] :=
            ⟨emptyU32Slice, hinv.cache.lists0, by
              have hem : emptyU32Slice.val = [] := by decide
              rw [hem]; exact .nil⟩
          have hsrc0 : LvlsMatchesSrc W (EngineRd en) 0#u32 [] :=
            ⟨emptyU32Slice, hinv.cache.lists0, by
              have hem : emptyU32Slice.val = [] := by decide
              rw [hem]; exact .nil⟩
          exact ⟨EnginePost.refl hinv, hl0, fun _ => htl ▸ hsrc0⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hlvlsStep
          obtain ⟨⟨levels1, self2⟩, hclv, hlvlsStep⟩ := bind_eq_ok hlvlsStep
          obtain ⟨⟨levels2, self3⟩, hslv, hlvlsStep⟩ := bind_eq_ok hlvlsStep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlvlsStep)
          obtain ⟨hp1, hlv1, hsrc1⟩ := hinv.of_const_levels_src hndW hargs hclv
          obtain ⟨hp2, hlv2⟩ := hp1.inv.of_subst_list (hrep.mono hp1.ext) hlv1 hslv
          refine ⟨hp1.trans hp2, hlv2, fun hsubNone => ?_⟩
          have hns : σ.noSubst = true := (hmonoFalse rfl).2.mpr hsubNone
          obtain ⟨hl2Eq, hself3Eq⟩ := subst_list_noSubst (hrep.mono hp1.ext) hns hslv
          subst hl2Eq; subst hself3Eq
          exact hsrc1
      obtain ⟨hp1, hlvls1, hsrc1⟩ := hlvlsRes
      obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
      have hs2Spec :
          (s2 = .inl self1 ∧
            (check1 = true → ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length ∧
              (Δ.unsafe_ = false → d.Safe) ∧
              (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
              (subKey = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))) ∨
          (∃ err, s2 = .inr (.Err err, self1)) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          cases Result.ok_injective hs2
          exact .inl ⟨rfl, fun hc0 => (nomatch hc0)⟩
        | true =>
          simp only [↓reduceIte] at hs2
          obtain ⟨⟨r0, self2⟩, hchk, hs2⟩ := bind_eq_ok hs2
          obtain ⟨hself2, hchkOk⟩ := Inv.of_check_constant hp1.inv hlvls1 hchk
          subst hself2
          cases r0 with
          | Err e1 =>
            cases Result.ok_injective hs2
            exact .inr ⟨e1, rfl⟩
          | Ok u0 =>
            cases u0
            cases Result.ok_injective hs2
            obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkOk rfl
            rw [List.length_map] at hlen
            exact .inl ⟨rfl, fun _ => ⟨d, hd, hlen, hsafe, hall,
              fun hsubNone => hsrcU _ (hsrc1 hsubNone)⟩⟩
      rcases hs2Spec with ⟨rfl, hchkInfo⟩ | ⟨err, rfl⟩
      · obtain ⟨⟨r0, self3⟩, hct, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, hp3, hctOut⟩ := hc.const_type hp1.inv hlvls1 hct
        have hp13 := hp1.trans hp3
        cases r0 with
        | Err e0 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13, trivial⟩
        | Ok val =>
          obtain ⟨τ, hvalR, hclτ, hGval, hevCT⟩ := hctOut
          have hdeclEx : ∃ d, W.decl n1 = some d ∧ d.params.length = ls.length := by
            obtain ⟨d, hd, hlen⟩ := Derives.constType_decl (hevCT { Δ with locals := G3.locals Δ.context } (fun _ => rfl) trivial)
            rw [List.length_map] at hlen
            exact ⟨d, hd, hlen⟩
          have hfinResult : ∀ (enOut : nbe.Engine) (hpTail : EnginePost W G3 Δ self3 enOut G3),
              ∃ G', EnginePost W G Δ en enOut G' ∧
                ∃ τ', ReadsVal (EngineRd enOut) val τ' ∧ ScopedBy σ.Below τ' ∧
                  UsableBy (evalOrigin W Δ G.handles env1 e) (G'.handles.val val) ∧
                  (if check1 then ScopedEvidence W G' (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ')
                   else Evidence W G'.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ')) := by
            intro enOut hpTail
            have hpAll := hp13.trans hpTail
            refine ⟨G3, hpAll, τ, hvalR.mono hpTail.ext, fun k _ => hclτ k,
              by rw [hGval]; exact LocalOrigin.Refines.independent _, ?_⟩
            cases check1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨d, hd, hlen⟩ := hdeclEx
              exact fun Δ' hcur _ => .inferConst hndW hargs hd hlen (fun hc0 => nomatch hc0)
                (hevCT Δ' hcur trivial)
            | true =>
              simp only [↓reduceIte]
              obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
              refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hpAll.inv.frame.scopeEntry,
                fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd hlen (fun _ =>
                  ⟨fun hu0 => hsafe (hu.symm.trans hu0),
                   fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
                   fun hns => by
                     rw [hps]
                     cases mono with
                     | true =>
                       obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                       rw [htl]; intro j hj; cases hj
                     | false =>
                       exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
                  (hevCT Δ' hcur trivial)⟩
          simp only [lift, bind_ok] at hcall
          obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
          split at hcall
          · cases check1 with
            | true =>
              simp only [↓reduceIte] at hcall
              obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨d, hd, hlen, hsafe, hall, hsrcU⟩ := hchkInfo rfl
              have hp4 := Inv.setConstInfer hp3.inv ht' (pack_val hkey) hndW hargs
                (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
                (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
                (hmapEq.symm ▸ hevCT) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
                  hp3.inv.frame.scope ▸ hp3.inv.frame.scopeEntry, hsafe,
                  fun u' hu' => by rw [hmapEq] at hu'; exact hall u' hu', hsrcU⟩)
              exact hfinResult _ hp4
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨d, hd, hlen⟩ := hdeclEx
              have hp4 := Inv.setConstInfer hp3.inv ht' (pack_val hkey) hndW hargs
                (hp13.ext.subst hsubKey) (hmapEq.symm ▸ hp3.ext.lvls hlvls1)
                (fun hsubNone => (hsrc1 hsubNone).mono hp3.ext) hd hlen hvalR hclτ hGval
                (hmapEq.symm ▸ hevCT) (fun hne => absurd rfl hne)
              exact hfinResult _ hp4
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact hfinResult _ (EnginePost.refl hp3.inv)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hp1, trivial⟩
    | some entry =>
      rcases entry with ⟨t1, levels, checked⟩
      obtain ⟨sub0, e0, n0, us0, ls0, f0, d0, τ0, hkEq, hnd0, ha0, hsub0, hlvls0, hsrc0,
        hd0, hlen0, hτ0, hcl0, ho0, hev0, hchk0⟩ :=
        hinv.extra.constInfer key (t1, levels, checked) (table_get_has' ho)
      obtain ⟨hsubEq, heEq⟩ := pack_inj_u32_inf (hkEq.symm.trans (pack_val hkey))
      subst sub0; subst e0
      rw [hndW] at hnd0; cases hnd0
      rw [hargs] at ha0; cases ha0
      have hfEq : f0 = fKey := substReads_functional_inf hsub0 hsubKey
      subst f0
      rw [hmapEq] at hlvls0 hev0 hchk0
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
          by rw [ho0]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur _ => .inferConst hndW hargs hd0 hlen0 (fun hc0 => nomatch hc0)
            (hev0 Δ' hcur trivial)⟩
      | true =>
        simp only [↓reduceIte] at hcall ⊢
        change (if (checked != en.scope) = true then _ else _) = ok (r, en') at hcall
        by_cases hne : (checked != en.scope) = true
        · simp only [hne, ↓reduceIte] at hcall
          obtain ⟨⟨r0, self1⟩, hchk, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hself1, hchkOk⟩ := Inv.of_check_constant hinv hlvls0 hchk
          subst self1
          cases r0 with
          | Err e1 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G, EnginePost.refl hinv, trivial⟩
          | Ok u0 =>
            cases u0
            obtain ⟨t2, ht2, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨d1, hd1, hlen1, hsafe1, hall1, hsrcU1⟩ := hchkOk rfl
            rw [hd0] at hd1; cases hd1
            rw [List.length_map] at hlen1
            have hp1 := Inv.setConstInfer hinv ht2 (pack_val hkey) hndW hargs
              hsubKey (hmapEq.symm ▸ hlvls0) hsrc0 hd0 hlen0 hτ0 hcl0 ho0
              (hmapEq.symm ▸ hev0) (fun _ => ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩,
                hinv.frame.scope ▸ hinv.frame.scopeEntry, hsafe1,
                fun u' hu' => by rw [hmapEq] at hu'; exact hall1 u' hu',
                fun hsubNone => hsrcU1 _ (hsrc0 hsubNone)⟩)
            refine ⟨G, hp1, τ0, hτ0.mono hp1.ext, fun k _ => hcl0 k,
              by rw [ho0]; exact LocalOrigin.Refines.independent _,
              ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
              fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
                ⟨fun hu0 => hsafe1 (hu.symm.trans hu0),
                 fun u' hu' => by simpa [Ctx.Allows, hps] using hall1 u' hu',
                 fun hns => by
                   rw [hps]
                   cases mono with
                   | true =>
                     obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                     rw [htl]; intro j hj; cases hj
                   | false =>
                     exact hsrcU1 _ (hsrc0 ((hmonoFalse rfl).2.mp hns))⟩)
                (hev0 Δ' hcur trivial)⟩
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hchkEq : checked = en.scope := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
          subst checked
          have hchkNe0 : en.scope ≠ 0#u32 := hinv.frame.scopeNeZero
          obtain ⟨info, hscInfo, hsafe, hall, hsrcU⟩ := hchk0 hchkNe0
          rw [hinv.frame.scope] at hscInfo
          have hinfoEq : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
            Option.some.inj (hscInfo.symm.trans hinv.frame.scopeEntry)
          subst hinfoEq
          refine ⟨G, EnginePost.refl hinv, τ0, hτ0, fun k _ => hcl0 k,
            by rw [ho0]; exact LocalOrigin.Refines.independent _,
            ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hinv.frame.scopeEntry,
            fun Δ' hcur hps _ hu _ _ => .inferConst hndW hargs hd0 hlen0 (fun _ =>
              ⟨fun hu0 => hsafe (hu.symm.trans hu0),
               fun u' hu' => by simpa [Ctx.Allows, hps] using hall u' hu',
               fun hns => by
                 rw [hps]
                 cases mono with
                 | true =>
                   obtain ⟨_, _, htl⟩ := hmonoTrue rfl
                   rw [htl]; intro j hj; cases hj
                 | false =>
                   exact hsrcU ((hmonoFalse rfl).2.mp hns)⟩)
              (hev0 Δ' hcur trivial)⟩
  | Nat k =>
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨r0, hkn, hcall⟩ := bind_eq_ok hcall
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, EnginePost.refl hinv, trivial⟩
    | Ok natName =>
      simp only [lift, bind_ok] at hcall
      obtain ⟨⟨v1, self1⟩, hnam, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hres : W.ReservedSafe W.known.nat natName :=
        hinv.world.known ▸ hinv.world.knownReserved vw en.known.nat (toStr "Nat") natName hvw (.inl ⟨rfl, rfl⟩) hkn
      obtain ⟨G1, c, hp1, hfit, hv1R, hGv1⟩ := Inv.of_named_empty hinv (by rfl) hnam
      refine ⟨G1, hp1, .neutral (.const natName [] c) [], hv1R,
        fun _ _ => .neutral .const (fun _ hm => nomatch hm),
        by rw [hGv1]; exact LocalOrigin.Refines.independent _, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun _ _ _ _ _ _ _ => .inferNat hndW hres ⟨c, hfit, rfl⟩⟩
  | Str _ =>
    have hnf : ¬ HasFree W e := not_hasFree_of_leaf hndW trivial
    obtain ⟨⟨sv, self1⟩, hlit, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, svVal, hp1, hsvR, hsvEq, hGsv⟩ := hinv.of_literal (.inr ⟨_, hndW⟩) hlit
    have hsvStr : svVal = .str e := by
      rcases hsvEq with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
      · rw [hndW] at h1; cases h1
      · exact h2
    subst hsvStr
    obtain ⟨G2, hp2, hstOut⟩ := hc.string_type hp1.inv hsvR hcall
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => trivial
    | Ok t =>
      obtain ⟨τ, htR, hclτ, hGt, hevST⟩ := hstOut
      refine ⟨τ, htR, fun k _ => hclτ k,
        by rw [hGt]; exact LocalOrigin.Refines.independent _, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hevST ⊢
        exact fun Δ' hcur _ => .inferStr hndW (hevST Δ' hcur trivial)
      | true =>
        simp only [↓reduceIte] at hevST ⊢
        obtain ⟨info, hscInfo, hder⟩ := hevST
        exact ⟨info, hscInfo, fun Δ' hcur hp hsc hu hpa _ =>
          .inferStr hndW (hder Δ' hcur hp hsc hu hpa trivial)⟩
  | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
    obtain ⟨⟨r0, self1⟩, hhb, hcall⟩ := bind_eq_ok hcall
    have hp1 : EnginePost W G Δ en self1 G := heartbeat_post hinv hhb
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G, hp1, trivial⟩
    | Ok u0 =>
      cases u0
      obtain ⟨vw1, hvw1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨metaVal, hmeta, hcall⟩ := bind_eq_ok hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
      have hsSpec :
          s = .inl () ∨
          (∃ G2 rOut enOut, s = .inr (rOut, enOut) ∧
            EnginePost W G Δ self1 enOut G2 ∧
            match rOut with
            | .Err _ => True
            | .Ok t =>
              ∃ τ, ReadsVal (EngineRd enOut) t τ ∧ ScopedBy σ.Below τ ∧
                UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
                (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
                 else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
        by_cases hf0 : metaVal.free = 0#u32
        · simp only [hf0, ↓reduceIte] at hs
          exact .inl (Result.ok_injective hs).symm
        · simp only [hf0, ↓reduceIte] at hs
          have hhasF : nbe.View.has_free vw1 e = ok true := by
            unfold nbe.View.has_free nbe.View.free
            rw [hmeta, bind_ok, bind_ok]
            have hgt : metaVal.free > 0#u32 := by
              change metaVal.free.val > 0
              have hne : metaVal.free.val ≠ 0 := fun h0 => hf0 (UScalar.eq_of_val_eq h0)
              omega
            exact congrArg ok (decide_eq_true hgt)
          have hhf : HasFree W e := hp1.inv.world.metaHasFreeTrue vw1 e hvw1 hhasF
          obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            cases Result.ok_injective hs1
            exact .inl (Result.ok_injective hs).symm
          | true =>
            simp only [↓reduceIte] at hs1 ⊢
            obtain ⟨sb, hsb, hs1⟩ := bind_eq_ok hs1
            by_cases hsb0 : sb = 0#u16
            · simp only [hsb0, ↓reduceIte] at hs1
              have havoid : ∀ i, Avoids W e i := hp1.inv.world.metaShortBound vw1 e metaVal sb hvw1 hmeta hsb hsb0
              obtain ⟨root, hroot, hs1⟩ := bind_eq_ok hs1
              obtain ⟨key, hkey, hs1⟩ := bind_eq_ok hs1
              obtain ⟨o, ho, hs1⟩ := bind_eq_ok hs1
              obtain ⟨hrootRep, hrootOrig, hRestr⟩ := view_root_of_spec_restrict hp1.inv hvw1 (hrep.mono hp1.ext) hroot
              have hAgree : Agree W e (.mk σ.substOpt []) σ :=
                ⟨rfl, fun i hna => absurd (havoid i) hna⟩
              cases o with
              | some t0 =>
                cases Result.ok_injective hs1
                cases Result.ok_injective hs
                obtain ⟨root0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, info0, hscInfo0, hder0⟩ :=
                  hp1.inv.extra.localInfer key t0 (table_get_has' ho)
                obtain ⟨hrEq, heEq⟩ := pack_inj_u32_inf (hkEq.symm.trans (pack_val hkey))
                subst hrEq; subst heEq
                have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
                subst hσEq
                rw [evalOrigin_has_free hhf]
                exact .inr ⟨G, .Ok t0, self1, rfl, EnginePost.refl hp1.inv,
                  τ0, ht0R, fun k _ => hsc0 k CEnv.Below.root, hu0,
                  info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                    .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
              | none =>
                obtain ⟨⟨r1, self2⟩, hguard, hs1⟩ := bind_eq_ok hs1
                have hrootAllow : (G.handles.env root).Allows Δ := by rw [hrootOrig]; trivial
                have hguardRes :
                    ∃ G2, EnginePost W G Δ self1 self2 G2 ∧
                      match r1 with
                      | .Err _ => True
                      | .Ok val =>
                        ∃ τ, ReadsVal (EngineRd self2) val τ ∧ ScopedBy (CEnv.mk σ.substOpt []).Below τ ∧
                          UsableBy (.dependent Δ.context) (G2.handles.val val) ∧
                          ScopedEvidence W G2 (.dependent Δ.context) Δ.scope (.infer .full (.mk σ.substOpt []) e τ) := by
                  rcases guarded_spec hp1.inv hguard with ⟨e0, rfl, hpG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
                  · exact ⟨G, hpG, trivial⟩
                  · have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
                      hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
                    obtain ⟨G2, hp2, hres⟩ := hc.infer_c hinv1 hrootRep CEnv.Below.root hrootAllow hcallG
                    have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
                      hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
                    refine ⟨G2, (hpD1.trans hp2).trans hpD2, ?_⟩
                    cases r1 with
                    | Err _ => trivial
                    | Ok val =>
                      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
                      rw [evalOrigin_has_free hhf] at huτ hevτ
                      exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩
                obtain ⟨G2, hp2, hres1⟩ := hguardRes
                cases r1 with
                | Err e1 =>
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs
                  exact .inr ⟨G2, .Err e1, self2, rfl, hp2, trivial⟩
                | Ok val =>
                  obtain ⟨t', ht', hs1⟩ := bind_eq_ok hs1
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs
                  obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres1
                  have hp3 := hp2.inv.setLocalInfer ht' (pack_val hkey) (hrootRep.mono hp2.ext)
                    hvalR hscτ huτ hevτ
                  obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
                  rw [evalOrigin_has_free hhf]
                  exact .inr ⟨G2, .Ok val, { self2 with local_infer := t' }, rfl, hp2.trans hp3,
                    τ, hvalR.mono hp3.ext, fun k _ => hscτ k CEnv.Below.root, huτ,
                    info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                      .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa hΔ')⟩
            · simp only [hsb0, ↓reduceIte] at hs1
              cases Result.ok_injective hs1
              exact .inl (Result.ok_injective hs).symm
      rcases hsSpec with rfl | ⟨G2, rOut, enOut, rfl, hp2, hOut⟩
      · obtain ⟨sb, hsb, hcall⟩ := bind_eq_ok hcall
        obtain ⟨scopeV, hscope, hcall⟩ := bind_eq_ok hcall
        have hscopeSpec :
            (check1 = false → scopeV = 0#u32) ∧
            (check1 = true →
              (scopeV = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ (¬ HasFree W e → TermMonomorphic W e)) ∨
              (scopeV = self1.scope ∧ scopeV.val = Δ.scope ∧ scopeV.val ≠ 0 ∧ scopeV.val ≠ anyScope)) := by
          cases check1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hscope
            exact ⟨fun _ => (Result.ok_injective hscope).symm, fun h => (nomatch h)⟩
          | true =>
            simp only [↓reduceIte] at hscope
            refine ⟨fun h => (nomatch h), fun _ => ?_⟩
            have hselfScope : self1.scope = self1.scope ∧ self1.scope.val = Δ.scope ∧
                self1.scope.val ≠ 0 ∧ self1.scope.val ≠ anyScope :=
              ⟨rfl, hp1.inv.frame.scope,
               fun h0 => hp1.inv.frame.scopeNeZero (UScalar.eq_of_val_eq h0),
               fun ha => hp1.inv.frame.scopeNeAny (UScalar.eq_of_val_eq ha)⟩
            cases hu1 : self1.unsafe_ with
            | true =>
              simp only [hu1, ↓reduceIte] at hscope
              cases Result.ok_injective hscope; exact .inr hselfScope
            | false =>
              simp only [hu1, Bool.false_eq_true, ↓reduceIte] at hscope
              by_cases hsb0 : sb = 0#u16
              · simp only [hsb0, ↓reduceIte] at hscope
                cases hp0 : metaVal.polymorphic with
                | true =>
                  simp only [hp0, ↓reduceIte] at hscope
                  cases Result.ok_injective hscope; exact .inr hselfScope
                | false =>
                  simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hscope
                  cases Result.ok_injective hscope
                  exact .inl ⟨rfl, hp1.inv.frame.unsafe_.symm.trans hu1,
                    hp1.inv.world.metaPolymorphic vw1 e metaVal hvw1 hmeta hp0⟩
              · simp only [hsb0, ↓reduceIte] at hscope
                cases Result.ok_injective hscope; exact .inr hselfScope
        by_cases hf0 : metaVal.free = 0#u32
        swap
        · simp only [hf0, ↓reduceIte] at hcall
          rcases guarded_spec hp1.inv hcall with ⟨e0, rfl, hpG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
          · exact ⟨G, hp1.trans hpG, trivial⟩
          · have hpD1 : EnginePost W G Δ self1 { self1 with depth := d1 } G :=
              hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
            obtain ⟨G2, hp2, hres⟩ := hc.infer_c1 hinv1 (hrep.mono hp1.ext) (hp1.sameD ▸ hσBel) hallow hcallG
            have hpD2 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
              hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
            refine ⟨G2, (hp1.trans hpD1).trans (hp2.trans hpD2), ?_⟩
            cases r with
            | Err _ => trivial
            | Ok v => exact hres
        · simp only [hf0, ↓reduceIte] at hcall
          obtain ⟨⟨r1, self2⟩, hfk, hcall⟩ := bind_eq_ok hcall
          have hhasF : nbe.View.has_free vw1 e = ok false := by
            unfold nbe.View.has_free nbe.View.free
            rw [hmeta, bind_ok, bind_ok, hf0]
            rfl
          have hnf : ¬ HasFree W e :=
            hp1.inv.world.metaHasFree vw1 e false hvw1 hhasF rfl (.inl ⟨metaVal, hmeta⟩)
          obtain ⟨G2, hp2, hfkOut⟩ := fast_key_env_spec W hp1.inv (hrep.mono hp1.ext) hnf hallow hvw1 hmeta hfk
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e1 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G2, hp12, trivial⟩
          | Ok keyEnv =>
            obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
            have hKeyAllow : (G2.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
            obtain ⟨k1, hk1, hcall⟩ := bind_eq_ok hcall
            obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
            obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
            have hs1Spec :
                s1 = .inl () ∨
                (∃ t, s1 = .inr (.Ok t, self2) ∧
                  ∃ τ, ReadsVal (EngineRd self2) t τ ∧ ScopedBy σ.Below τ ∧
                    UsableBy (evalOrigin W Δ G.handles env1 e) (G2.handles.val t) ∧
                    (if check1 then ScopedEvidence W G2 (evalOrigin W Δ G.handles env1 e) Δ.scope (.infer .full σ e τ)
                     else Evidence W G2.locals (evalOrigin W Δ G.handles env1 e) (.infer .io σ e τ))) := by
              cases o with
              | none => exact .inl (Result.ok_injective hs1).symm
              | some p =>
                rcases p with ⟨t0, sc0⟩
                obtain ⟨r0, e0, σ0, τ0, hkEq, hr0, ht0R, hsc0, hu0, hinfEv0⟩ :=
                  hp2.inv.cache.infer k1 (t0, sc0) (table_get_has' ho)
                obtain ⟨hrEq, heEq⟩ := pack_inj_u32_inf (hkEq.symm.trans (pack_val hk1))
                subst hrEq; subst heEq
                have hσEq : σ0 = σ' := Reads.functional hr0 hkeyRep
                subst hσEq
                cases check1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
                  cases Result.ok_injective hs1
                  rw [evalOrigin_no_free hnf]
                  refine .inr ⟨t0, rfl, τ0, ht0R, fun k hk => hsc0 k (hBelow k hk),
                    hu0.trans hKeyUsable, fun Δ' hcur hΔ' =>
                      .inferAgree hAgree hRestr (inferEvidence_to_io hinfEv0 Δ' hcur (hKeyUsable Δ' hΔ'))⟩
                | true =>
                  simp only [↓reduceIte] at hs1 ⊢
                  change (if sc0 = scopeV then ok (Sum.inr (.Ok t0, self2)) else ok (Sum.inl ())) = ok s1 at hs1
                  by_cases hscEq : sc0 = scopeV
                  · simp only [hscEq, ↓reduceIte] at hs1
                    cases Result.ok_injective hs1
                    subst hscEq
                    rw [evalOrigin_no_free hnf]
                    refine .inr ⟨t0, rfl, τ0, ht0R, fun k hk => hsc0 k (hBelow k hk),
                      hu0.trans hKeyUsable, ?_⟩
                    rcases hscopeSpec.2 rfl with ⟨rfl, _, _⟩ | ⟨_, hscVal, hne0, hneAny⟩
                    · have hevAny := hinfEv0.2.1 rfl
                      exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp2.inv.frame.scopeEntry,
                        fun Δ' hcur _ _ _ _ hΔ' =>
                          .inferAgree hAgree hRestr (hevAny Δ' hcur (hKeyUsable Δ' hΔ'))⟩
                    · obtain ⟨info0, hscInfo0, hder0⟩ := hinfEv0.2.2 hne0 hneAny
                      rw [hscVal] at hscInfo0 hder0
                      exact ⟨info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                        .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa (hKeyUsable Δ' hΔ'))⟩
                  · simp only [hscEq, ↓reduceIte] at hs1
                    exact .inl (Result.ok_injective hs1).symm
            rcases hs1Spec with rfl | ⟨t0, rfl, τ0, ht0R, hsc0, hu0, hev0⟩
            · obtain ⟨⟨r2, self3⟩, hguard, hcall⟩ := bind_eq_ok hcall
              have hguardRes :
                  ∃ G3, EnginePost W G2 Δ self2 self3 G3 ∧
                    match r2 with
                    | .Err _ => True
                    | .Ok val1 =>
                      ∃ τ, ReadsVal (EngineRd self3) val1 τ ∧ ScopedBy σ'.Below τ ∧
                        UsableBy (G2.handles.env keyEnv) (G3.handles.val val1) ∧
                        (if check1 then ScopedEvidence W G3 (G2.handles.env keyEnv) Δ.scope (.infer .full σ' e τ)
                         else Evidence W G3.locals (G2.handles.env keyEnv) (.infer .io σ' e τ)) := by
                rcases guarded_spec hp2.inv hguard with ⟨e0, rfl, hpG⟩ | ⟨d1, d2, en2, hcallG, rfl, hinv1⟩
                · exact ⟨G2, hpG, trivial⟩
                · have hpD1 : EnginePost W G2 Δ self2 { self2 with depth := d1 } G2 :=
                    hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
                  obtain ⟨G3, hp3, hres⟩ := hc.infer_c2 hinv1 hkeyRep (hp12.sameD ▸ hBelow _ hσBel) hKeyAllow hcallG
                  have hpD2 : EnginePost W G3 Δ en2 { en2 with depth := d2 } G3 :=
                    hp3.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp3.inv.trialEvals
                  refine ⟨G3, (hpD1.trans hp3).trans hpD2, ?_⟩
                  cases r2 with
                  | Err _ => trivial
                  | Ok val1 =>
                    obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres
                    rw [evalOrigin_no_free hnf] at huτ hevτ
                    exact ⟨τ, hvalR, hscτ, huτ, hevτ⟩
              obtain ⟨G3, hp3, hres2⟩ := hguardRes
              have hp13 := hp12.trans hp3
              cases r2 with
              | Err e2 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G3, hp13, trivial⟩
              | Ok val1 =>
                obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hres2
                have hKeyOrig3 : G3.handles.env keyEnv = G2.handles.env keyEnv := hp3.ghost.envOrigin hkeyRep
                have hinfEv : InferEvidence W G3 (G3.handles.env keyEnv) scopeV.val σ' e τ := by
                  rw [hKeyOrig3]
                  cases check1 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hevτ
                    have hsc0 : scopeV = 0#u32 := hscopeSpec.1 rfl
                    subst hsc0
                    exact ⟨fun _ => hevτ, fun ha => absurd ha (by unfold anyScope nbe.ANY_SCOPE; decide),
                      fun h0 _ => absurd rfl h0⟩
                  | true =>
                    simp only [↓reduceIte] at hevτ
                    rcases hscopeSpec.2 rfl with ⟨rfl, hunsafe, hmono⟩ | ⟨_, hscVal, hne0, hneAny⟩
                    · exact ⟨fun h0 => absurd h0 (by unfold nbe.ANY_SCOPE; decide),
                        fun _ => scopedEvidence_to_anyScope hp3.inv hunsafe (hmono hnf) hevτ,
                        fun _ ha => absurd rfl ha⟩
                    · exact ⟨fun h0 => absurd h0 hne0, fun ha => absurd ha hneAny,
                        fun _ _ => hscVal.symm ▸ hevτ⟩
                have hp4 := hp3.inv.setInfer ht' (pack_val hk1) (hkeyRep.mono hp3.ext) hvalR hscτ
                  (hKeyOrig3.symm ▸ huτ) hinfEv
                rw [evalOrigin_no_free hnf]
                refine ⟨G3, hp13.trans hp4, τ, hvalR.mono hp4.ext, fun k hk => hscτ k (hBelow k hk),
                  huτ.trans hKeyUsable, ?_⟩
                cases check1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hevτ ⊢
                  exact fun Δ' hcur hΔ' => .inferAgree hAgree hRestr (hevτ Δ' hcur (hKeyUsable Δ' hΔ'))
                | true =>
                  simp only [↓reduceIte] at hevτ ⊢
                  obtain ⟨info0, hscInfo0, hder0⟩ := hevτ
                  exact ⟨info0, hscInfo0, fun Δ' hcur hp hsc hu hpa hΔ' =>
                    .inferAgree hAgree hRestr (hder0 Δ' hcur hp hsc hu hpa (hKeyUsable Δ' hΔ'))⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G2, hp12, τ0, ht0R, hsc0, hu0, hev0⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp1.trans hp2, hOut⟩

end Layered.Nbe.Physical
