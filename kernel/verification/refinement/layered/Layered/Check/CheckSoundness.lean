import Layered.Check.CheckTyped
import Layered.Check.WorldMatches
import Layered.Check.QuotientDeclareSound
import Layered.Nbe.NbeSoundness

/-!
# End-to-End Metalean Soundness for Declaration & Quotient Checking

Composes the outer physical refinement (`Layered.Check.CheckTyped`, `Layered.Check.WorldMatches`,
`Layered.Check.QuotientDeclareSound`) with the 177-rule Route L logical soundness theorem
(`Layered.Nbe.Sound.derives_sound`) and `Layered.Nbe.NbeSoundness`:

- `declCertificate_metalean_sound` & `declCertificate_envWF` — turns any `DeclCertificate` in a
  `NoLocals` frame into closed `Metalean` typing derivations (`L.E[.nil] ⊢ ty' : .sort lv`,
  `thm = true → lv = .zero`, `value = some v → L.E[.nil] ⊢ v' : ty'`) plus single-step
  `Metalean.EnvWF` extensions (`EnvWF (L.E.snoc (.axiom ty'))`, `EnvWF (L.E.snoc (.def ty' v'))`,
  `EnvWF (L.E.snoc (.opaque ty'))`).
- `check_typed_metalean_sound` — end-to-end Metalean soundness for `check.check_typed`.
- `check_declaration_metalean_sound` — end-to-end Metalean soundness for `check.check_declaration`
  for any matching `World`.
- `check_declaration_engineWorld_metalean_sound` & `check_declaration_default_metalean_sound` —
  discharges `WorldMatches` directly via `engineWorld_matches` + `term.Terms.frozen` overlays
  (and `StoreInv` via `store_default_inv` on a fresh store), eliminating `WorldMatches`, `Ghost`,
  and `Derives` from the statement.
- `quotient_declare_metalean_sound` — unconditional end-to-end Metalean soundness for
  `quotient.declare` (with `engineWorld_matches` discharged automatically because
  `ck6.en.locals.val ≠ []`, zero `DiagnosticFallback`, and zero `store'.locals = []` premise).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement (LocalTele ExprDenotes arenaCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-! ### 1. Universe-Zero, Empty-Store Scope Frame, and Frozen-Overlay Helpers -/

/-- Under a duplicate-free universe parameter list `ps`, any Metalean level denoted by `Lvl.zero`
is syntactically `Level.zero`. -/
theorem lvlDenotes_zero_eq {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (h : LvlDenotes ps Lvl.zero lv) : lv = .zero := by
  classical
  apply Level.ext
  intro ν
  let φ : Assign := fun p =>
    if hex : ∃ i : Fin ps.length, ps[i] = p then ν hex.choose else 0
  have hmatch : AssignMatches ps φ ν := by
    intro i
    have hex : ∃ j : Fin ps.length, ps[j] = ps[i] := ⟨i, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      have hspec : ps[hex.choose.val] = ps[i.val] := hex.choose_spec
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hspec)
    rw [heq]
  have hev := h ν φ hmatch
  change lv.eval ν = Level.zero.eval ν
  simpa [Lvl.zero, Level.eval_zero] using hev

/-- When the returned engine has no ambient checker locals (`en'.locals.val = []`), `OpenLocalsOK`
ensures `G'.locals Δ.context` is empty (even if the pooled store arena `en'.s.locals.val` still
retains slots from earlier contexts), giving a `NoLocals` frame matching `ScopeFrame`. -/
theorem noLocals_scopeFrame_of_empty_locals {W : World} {G' : Ghost} {Δ : Ctx} {en' : nbe.Engine}
    (hinv' : Inv W G' Δ en') (hloc : en'.locals.val = []) :
    ∃ Δ' : Ctx, NoLocals Δ' ∧ ScopeFrame G'.locals Δ Δ' := by
  let Δ' : Ctx := { Δ with locals := fun _ => none }
  have hcur : FrameCurrent Δ' G'.locals := by
    intro lid
    cases hgl : G'.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hinv'.extra.openLocals lid l hgl
      rw [hloc] at hget
      cases hget
  exact ⟨Δ', fun _ => rfl, hcur, rfl, rfl, rfl, rfl, rfl⟩

/-- When the returned store has no materialized locals (`en'.s.locals.val = []`), `LocalsBackedOK`
ensures `G'.locals` is empty at every context, giving a `NoLocals` frame matching `ScopeFrame`. -/
theorem noLocals_scopeFrame_of_empty_store {W : World} {G' : Ghost} {Δ : Ctx} {en' : nbe.Engine}
    (hinv' : Inv W G' Δ en') (hloc : en'.s.locals.val = []) :
    ∃ Δ' : Ctx, NoLocals Δ' ∧ ScopeFrame G'.locals Δ Δ' := by
  let Δ' : Ctx := { Δ with locals := fun _ => none }
  have hcur : FrameCurrent Δ' G'.locals := by
    intro lid
    cases hgl : G'.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, _, _, hget, _, _, _, _, _⟩ := hinv'.extra.localsBacked Δ.context lid l hgl
      rw [hloc] at hget
      cases hget
  exact ⟨Δ', fun _ => rfl, hcur, rfl, rfl, rfl, rfl, rfl⟩

/-- `Engine::new` built from `Terms::frozen` overlays keeps the term store, environment, context,
empty locals vector, and exposes the frozen base slices as `en.nodes` and `en.meta`. -/
theorem engine_new_frozen_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {frozen : term.Frozen} {b1 : storage.Base expr_ast.Node}
    {b2 : storage.Base scope_backend.Meta} {en : nbe.Engine}
    (hfrozen : term.Terms.frozen t = Result.ok frozen)
    (hb1 : term.Frozen.impl.nodes frozen = Result.ok b1)
    (hb2 : term.Frozen.impl.meta frozen = Result.ok b2)
    (hnew : nbe.Engine.new t (some b1) (some b2) ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok en.known ∧
      en.nodes.val = t.scope.nodes.base.values.val ∧
      en.«meta».val = t.scope.«meta».base.values.val ∧
      en.locals.val = [] := by
  unfold term.Terms.frozen at hfrozen
  obtain ⟨a, ha, hfrozen⟩ := bind_eq_ok hfrozen
  obtain ⟨a1, ha1, hfrozen⟩ := bind_eq_ok hfrozen
  cases Result.ok_injective hfrozen
  unfold verified_arena.Arena.shared_base at ha ha1
  obtain ⟨_, _, ha⟩ := bind_eq_ok ha
  cases Result.ok_injective ha
  obtain ⟨_, _, ha1⟩ := bind_eq_ok ha1
  cases Result.ok_injective ha1
  unfold term.Frozen.impl.nodes at hb1
  cases Result.ok_injective hb1
  unfold term.Frozen.impl.meta at hb2
  cases Result.ok_injective hb2
  unfold nbe.Engine.new at hnew
  rcases hls : s.last_scope with ⟨v, b, b', scope⟩
  rw [hls] at hnew
  dsimp only at hnew
  obtain ⟨s1, hs1, hA⟩ := bind_eq_ok hnew
  obtain ⟨p, hs2, hB⟩ := bind_eq_ok hA
  rcases p with ⟨nodes1, meta1, env2, context1, s2, scope1⟩
  have hfix : nodes1 = some (alloc.sync.Arc.deref (alloc.sync.Arc.clone t.scope.nodes.base)) ∧
      meta1 = some (alloc.sync.Arc.deref (alloc.sync.Arc.clone t.scope.«meta».base)) ∧
      env2 = ev ∧ context1 = ctx := by
    cases s1 with
    | inl _ =>
      iterate 8 obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
      have e := Result.ok_injective hs2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
      exact ⟨rfl, rfl, rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hs2
      split at hs1
      · obtain ⟨y, hy, hs1⟩ := bind_eq_ok hs1
        rcases y with _ | y
        · cases Result.ok_injective hs1
        · cases Result.ok_injective hs1
          split at hy
          · obtain ⟨z, hz, hy⟩ := bind_eq_ok hy
            rcases z with _ | z
            · cases Result.ok_injective hy
            · cases Result.ok_injective hy
              split at hz
              · obtain ⟨b3, _, hz⟩ := bind_eq_ok hz
                split at hz
                · have e := Result.ok_injective hz
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
                  exact ⟨rfl, rfl, rfl, rfl⟩
                · cases Result.ok_injective hz
              · cases Result.ok_injective hz
          · cases Result.ok_injective hy
      · cases Result.ok_injective hs1
  obtain ⟨hn1, hm1, he2, hc1⟩ := hfix
  subst hn1 hm1 he2 hc1
  obtain ⟨kn, hkn, hrest⟩ := bind_eq_ok hB
  simp only [lift, bind_ok, core.option.Option.map_or,
    nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BaseNodeShared2SliceNode.call_once,
    nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1BaseMetaShared2SliceMeta.call_once,
    storage.Base.contiguous, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hrest
  iterate 3 obtain ⟨_, _, hrest⟩ := bind_eq_ok hrest
  cases Result.ok_injective hrest
  exact ⟨rfl, rfl, rfl, hkn, by simp [alloc.vec.Vec.deref], by simp [alloc.vec.Vec.deref], rfl⟩

/-- A node overlay equal to the arena's frozen base satisfies `NodeOverlayOK`. -/
theorem nodeOverlayOK_of_base {en : nbe.Engine}
    (hwf : InMemoryArenaWF en.t.scope.nodes)
    (hval : en.nodes.val = en.t.scope.nodes.base.values.val) : NodeOverlayOK en := by
  intro k x hx
  rw [hval] at hx
  rw [arenaCell_eq_append hwf]
  have hlt : k < en.t.scope.nodes.base.values.val.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hx
    cases hx
  rw [List.getElem?_append_left hlt]
  exact hx

/-- A metadata overlay equal to the arena's frozen base satisfies `MetaOverlayOK`. -/
theorem metaOverlayOK_of_base {en : nbe.Engine}
    (hwf : InMemoryArenaWF en.t.scope.«meta»)
    (hval : en.«meta».val = en.t.scope.«meta».base.values.val) : MetaOverlayOK en := by
  intro k x hx
  rw [hval] at hx
  rw [arenaCell_eq_append hwf]
  have hlt : k < en.t.scope.«meta».base.values.val.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hx
    cases hx
  rw [List.getElem?_append_left hlt]
  exact hx

/-- `Known.new ev ctx` satisfies `KnownOK ev ctx` for any context (unconditionally when
`ctx.live = true`, and assuming `KnownOK ev ctx ctx.known` when `ctx.live = false`). -/
theorem knownOK_of_context {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hdead : ctx.live = false → KnownOK ev ctx ctx.known)
    (hkn : nbe.Known.new ev ctx = Result.ok kn) : KnownOK ev ctx kn := by
  cases hlive : ctx.live with
  | false =>
    unfold nbe.Known.new synthetic.known at hkn
    simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hkn
    cases Result.ok_injective hkn
    exact hdead hlive
  | true =>
    have hres : ∀ text, synthetic.resolve ev ctx text =
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := by
      intro text
      obtain ⟨r, hr⟩ := position_ok text
      unfold synthetic.resolve
      rw [hr, bind_ok]
      simp only [hlive, ↓reduceIte]
      rfl
    unfold nbe.Known.new synthetic.known at hkn
    simp only [hlive, ↓reduceIte] at hkn
    unfold nbe.Known.resolved at hkn
    obtain ⟨o0, h0, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o1, h1, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o2, h2, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o3, h3, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o4, h4, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o5, h5, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o6, h6, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o7, h7, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o8, h8, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o9, h9, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o10, h10, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o11, h11, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o12, _, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o13, _, hkn⟩ := bind_eq_ok hkn
    cases Result.ok_injective hkn
    intro slot text hmem
    simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [hres] <;> assumption

/-- Static world determined solely by `(t, ev, ctx, kn)`, equal to `engineWorld en` for every
engine constructed over those four static components. -/
noncomputable def staticWorld (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (kn : nbe.Known) : World := by
  classical exact
  { node := fun e => arenaCell t.scope.nodes e.val
    srcLevel := fun l => arenaCell t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell t.u.levels) l u then some h.choose else none
    decl := fun n =>
      if h : ∃ d : env.Decl, (do
        let r ← env.Environment.get ev n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) =
        Result.ok (core.result.Result.Ok d)
      then some (declInfo h.choose) else none
    known := kn
    natOp := fun n =>
      if h : ∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)
      then some h.choose else none
    authorized := fun n =>
      (∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ nbe.nat_op s = Result.ok (some op)) ∧
      NativeMatch t ev ctx n }

theorem engineWorld_eq_staticWorld {en : nbe.Engine} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (ht : en.t = t) (henv : en.env = ev) (hctx : en.context = ctx) (hkn : en.known = kn) :
    engineWorld en = staticWorld t ev ctx kn := by
  subst ht henv hctx hkn
  unfold engineWorld staticWorld nbe.View.decl nbe.View.name engineView
  rfl

/-! ### 2. `DeclCertificate` → Closed `Metalean` Typing & `EnvWF` Extensions -/

/-- Declaration input names: every constant/projection owner occurring in `d.ty` or (when present)
in `value`. -/
def DeclInputNames (W : World) (d : env.Decl) (value : Option U32) (c : U32) : Prop :=
  CTermNames W.node d.ty c ∨ ∃ v, value = some v ∧ CTermNames W.node v c

private theorem noLocals_cctxNames_false' {W : World} {Δ : Ctx} (hnl : NoLocals Δ) {c : U32}
    (h : CCtxNames W.node Δ c) : False := by
  obtain ⟨_, _, hloc, _⟩ := h
  rw [hnl] at hloc
  cases hloc

private theorem cenvNames_empty_false' {W : World} {c : U32}
    (h : CEnvNames W.node CEnv.empty c) : False :=
  CEnvNames.empty_cells h

private theorem cenvRepOn_empty' {W : World} {L : LogicalWorld}
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (P : Nat → Prop) :
    CEnvRepOn W L Γ ρ CEnv.empty L.ps L.hnodup 0 Level.param Fin.elim0 P := by
  refine ⟨fun _ _ hm => ?_, fun v => v.elim0, fun _ _ h => ?_, fun _ hi _ => (Nat.not_lt_zero _ hi).elim⟩
  · intro i; dsimp only [CEnv.empty, CEnv.subst]; rw [Level.eval_param]; exact hm i
  · simp [CEnv.empty, CEnv.cell, CEnv.cells] at h

private theorem subst_elim0_zero' {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst Fin.elim0 = e := by
  have heq : (Fin.elim0 : Subst ζ ℓ 0 0) = Subst.id := by
    funext v; exact v.elim0
  rw [heq, Expr.subst_id]

/-- **Certificate soundness:** any `DeclCertificate` in a `NoLocals` frame of a safe declaration
yields real closed `Metalean` typing derivations in every agreeing `LogicalWorld`:
- `L.E[.nil] ⊢ ty' : .sort lv` (with `thm = true → lv = .zero`),
- `ExprDenotes` + `ExprProjTeleOK` + alternate-reading agreement for `d.ty`, and
- when `value = some v`, `L.E[.nil] ⊢ v' : ty'` + `ExprDenotes` + `ExprProjTeleOK` + agreement. -/
theorem declCertificate_metalean_sound {W : World} {g : GenContextC} {T : LocalTable}
    {Δ Δ' : Ctx} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hkm : GenKnownMatch W g)
    (hcert : DeclCertificate W T Δ d value thm)
    (hf : ScopeFrame T Δ Δ')
    (hnl : NoLocals Δ')
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (DeclInputNames W d value) L)
    (hLps : L.ps = Δ.params)
    (hLu : L.unsafe_ = false) :
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      (∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          (∀ v₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  obtain ⟨τ, u, htyDer, hthm, hvalDer⟩ := hcert
  obtain ⟨hdInf, hdWhnf⟩ := htyDer Δ' hf
  have hps' : Δ'.params = Δ.params := hf.2.2.1
  have huns' : Δ'.unsafe_ = false := hf.2.2.2.2.1.trans huns
  have hMInf : MotiveInferFull W g Δ' CEnv.empty d.ty τ := derives_sound hkm hdInf
  have hMWh : MotiveWhnf W g Δ' τ (.sort u) := derives_sound hkm hdWhnf
  have hL_inf : WorldAgreesC W g (Form.inputNames W Δ' (.infer .full CEnv.empty d.ty τ)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct
      · exact (noLocals_cctxNames_false' hnl hctx).elim
      · exact (cenvNames_empty_false' hce).elim
      · exact .inl hct)
  let ρ₀ : VarMap L.ζ L.ps.length 0 := VarMap.empty
  have hβ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => (h rfl).elim
  have hσB : CEnv.empty.Below 0 := CEnv.Below.root
  obtain ⟨hτB, ty', T', hdenTy, hptTy, hTRep, htyT, huniqTy⟩ :=
    hMInf.2 huns' L hL_inf (hLps.trans hps'.symm) hLu
      0 .nil ρ₀ .nil (fun _ => none) Fin.elim0 .nil CtxEquiv.nil (fun v => v.elim0)
      hβ₀ (LocalsOK.of_noLocals hnl) hσB rfl FreeMapAgrees.empty (cenvRepOn_empty' _)
  have hL_wh : WorldAgreesC W g (Form.inputNames W Δ' (.whnf τ (.sort u))) L :=
    hL_inf.mono (fun c hc => by
      rcases hc with hctx | hcv
      · exact (noLocals_cctxNames_false' hnl hctx).elim
      · exact hMInf.1.1 c hcv)
  obtain ⟨uT, hTsort⟩ := htyT.regular
  obtain ⟨_, s', hsRep, hsEq⟩ :=
    hMWh.2 L hL_wh 0 .nil ρ₀ T' .nil hβ₀ (LocalsPartialOK.of_noLocals hnl) hτB hTRep ⟨.sort uT, hTsort⟩
  cases hsRep with
  | @sort _ lv hlv =>
    have hTsEq := hsEq (.sort uT) hTsort
    have htySort : L.E[.nil] ⊢ ty' : .sort lv := by
      rw [← subst_elim0_zero' ty']
      exact Defeq.defeqDF hTsEq htyT
    have hthmLv : thm = true → lv = .zero := fun ht => by
      rw [hthm ht] at hlv
      exact lvlDenotes_zero_eq L.hnodup hlv
    have huniqTy' : ∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv := fun ty₂ hden₂ => by
      have h := Defeq.defeqDF hTsEq (huniqTy ty₂ hden₂)
      rwa [subst_elim0_zero', subst_elim0_zero'] at h
    refine ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv, huniqTy', fun v hv => ?_⟩
    have hdCV := hvalDer v hv Δ' hf
    have hMCV : MotiveCheckValue W g Δ' true CEnv.empty v d.ty := derives_sound hkm hdCV
    have hL_cv : WorldAgreesC W g (Form.inputNames W Δ' (.checkValue true CEnv.empty v d.ty)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hce | hcv | hct
        · exact (noLocals_cctxNames_false' hnl hctx).elim
        · exact (cenvNames_empty_false' hce).elim
        · exact .inr ⟨v, hv, hcv⟩
        · exact .inl hct)
    obtain ⟨v', hdenV, hptV, hvTy, huniqV⟩ :=
      hMCV huns' L hL_cv (hLps.trans hps'.symm) hLu
        0 .nil ρ₀ .nil .nil (fun _ => none) Fin.elim0 ty' lv .nil CtxEquiv.nil (fun w => w.elim0)
        hβ₀ (LocalsOK.of_noLocals hnl) hσB rfl FreeMapAgrees.empty (cenvRepOn_empty' _) hdenTy hptTy (by rwa [subst_elim0_zero'])
    rw [subst_elim0_zero', subst_elim0_zero'] at hvTy
    refine ⟨v', hdenV, hptV, hvTy, fun v₂ hden₂ => ?_⟩
    have h := huniqV v₂ hden₂
    rwa [subst_elim0_zero', subst_elim0_zero', subst_elim0_zero'] at h

/-- **M1 single-step `Metalean.EnvWF` extension from a `DeclCertificate`:**
extends `L.E` with `.axiom ty'` unconditionally (and with `.def ty' v'` and `.opaque ty'`
whenever `value = some v`), preserving `EnvWF`. -/
theorem declCertificate_envWF {W : World} {g : GenContextC} {T : LocalTable}
    {Δ Δ' : Ctx} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hkm : GenKnownMatch W g)
    (hcert : DeclCertificate W T Δ d value thm)
    (hf : ScopeFrame T Δ Δ')
    (hnl : NoLocals Δ')
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (DeclInputNames W d value) L)
    (hLps : L.ps = Δ.params)
    (hLu : L.unsafe_ = false) :
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      EnvWF (L.E.snoc (.axiom ty')) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          EnvWF (L.E.snoc (.def ty' v')) ∧
          EnvWF (L.E.snoc (.opaque ty'))) := by
  obtain ⟨lv, ty', hdenTy, _, htySort, hthmLv, _, hval⟩ :=
    declCertificate_metalean_sound hkm hcert hf hnl huns L hL hLps hLu
  refine ⟨lv, ty', hdenTy, htySort, hthmLv,
    EnvWF.snoc L.hE (.«axiom» ⟨lv, htySort⟩), fun v hv => ?_⟩
  obtain ⟨v', hdenV, _, hvTy, _⟩ := hval v hv
  exact ⟨v', hdenV, hvTy,
    EnvWF.snoc L.hE (.«def» ⟨lv, htySort⟩ hvTy),
    EnvWF.snoc L.hE (.«opaque» hvTy ⟨lv, htySort⟩)⟩

/-! ### 3. End-to-End Metalean Soundness for `check_typed` and `check_declaration` -/

/-- **End-to-end Metalean soundness for `check.check_typed`:**
when a safe declaration is accepted on an engine with no ambient checker locals
(`en.locals.val = []`, even if the pooled store `en.s.locals` retains slots from earlier contexts),
every agreeing `LogicalWorld` obtains full closed `Metalean` typing + `EnvWF` extensions
for `d.ty` (at `.sort .zero` for theorems) and `value`. -/
theorem check_typed_metalean_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (huns : Δ.unsafe_ = false)
    (h : check.check_typed en d value thm = Result.ok (.Ok (), en'))
    (hlocEmpty : en.locals.val = []) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ (L : LogicalWorld),
        WorldAgreesC W g (DeclInputNames W d value) L →
        L.ps = Δ.params → L.unsafe_ = false →
        ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
          ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
          (L.E[.nil] ⊢ ty' : .sort lv) ∧
          (thm = true → lv = .zero) ∧
          EnvWF (L.E.snoc (.axiom ty')) ∧
          (∀ ty₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
            L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
          (∀ v, value = some v →
            ∃ v' : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
              ExprProjTeleOK L.E L.B L.nodes v v' ∧
              (L.E[.nil] ⊢ v' : ty') ∧
              EnvWF (L.E.snoc (.def ty' v')) ∧
              EnvWF (L.E.snoc (.opaque ty')) ∧
              (∀ v₂ : Expr L.ζ L.ps.length 0,
                ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
                L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  obtain ⟨G', hp, hcert⟩ := check_typed_sound W hinv h
  have hloc' : en'.locals.val = [] := by rw [hp.sameLocalsVec]; exact hlocEmpty
  obtain ⟨Δ', hnl, hf⟩ := noLocals_scopeFrame_of_empty_locals hp.inv hloc'
  refine ⟨G', hp, fun L hL hLps hLu => ?_⟩
  obtain ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv, huniqTy, hval⟩ :=
    declCertificate_metalean_sound hkm hcert hf hnl huns L hL hLps hLu
  refine ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv,
    EnvWF.snoc L.hE (.«axiom» ⟨lv, htySort⟩), huniqTy, fun v hv => ?_⟩
  obtain ⟨v', hdenV, hptV, hvTy, huniqV⟩ := hval v hv
  exact ⟨v', hdenV, hptV, hvTy,
    EnvWF.snoc L.hE (.«def» ⟨lv, htySort⟩ hvTy),
    EnvWF.snoc L.hE (.«opaque» hvTy ⟨lv, htySort⟩), huniqV⟩

private theorem invWithDepthAndBudget {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (dl : U32) (b : limits.Budget) :
    Inv W G Δ { { en with depth_limit := dl } with budget := b } := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { { en with depth_limit := dl } with budget := b }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hinv.clearable
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache
      valsRead := hinv.valsRead
      envsRead := hinv.envsRead
      envOrigin := hinv.envOrigin
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := hinv.localHead
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := hinv.localEval
      trialEvals := hinv.trialEvals
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

private theorem vec_clone_u32_val' {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-- **End-to-end Metalean soundness for `check.check_declaration` (general `World`):**
composes `check_typed_sound` with `declCertificate_metalean_sound`, discharging `NoLocals Δ'`
unconditionally from `Engine::new`'s empty `en.locals.val = []` via `OpenLocalsOK` (so the pooled
`store` may be reused across `quotient.declare` / `inductive` calls without `store'.locals = []`). -/
theorem check_declaration_metalean_sound {W : World} {g : GenContextC} {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hkm : GenKnownMatch W g)
    (hstore : StoreInv W G store env1) (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (hw : ∀ frozen b1 b2 v en, term.Terms.frozen t = Result.ok frozen →
      term.Frozen.impl.nodes frozen = Result.ok b1 → term.Frozen.impl.meta frozen = Result.ok b2 →
      alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = Result.ok v →
      nbe.Engine.new t (some b1) (some b2) env1 context store v d.unsafe_ d.partial = Result.ok en →
      WorldMatches W en)
    (huns : d.unsafe_ = false)
    (h : check.check_declaration t env1 context store d value thm lim = Result.ok (t', store', .Ok ())) :
    ∀ (L : LogicalWorld),
      WorldAgreesC W g (DeclInputNames W d value) L →
      L.ps = d.params.val → L.unsafe_ = false →
      ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
        ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
        (L.E[.nil] ⊢ ty' : .sort lv) ∧
        (thm = true → lv = .zero) ∧
        EnvWF (L.E.snoc (.axiom ty')) ∧
        (∀ ty₂ : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
          L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
        (∀ v, value = some v →
          ∃ v' : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
            ExprProjTeleOK L.E L.B L.nodes v v' ∧
            (L.E[.nil] ⊢ v' : ty') ∧
            EnvWF (L.E.snoc (.def ty' v')) ∧
            EnvWF (L.E.snoc (.opaque ty')) ∧
            (∀ v₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
              L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  unfold check.check_declaration at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨frozen, hfrozen, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨en1, hlim, h⟩ := bind_eq_ok h
  unfold nbe.Engine.limit_recursion at hlim
  obtain ⟨dl, hdl, hlim⟩ := bind_eq_ok hlim
  cases Result.ok_injective hlim
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, en2⟩, hct, h⟩ := bind_eq_ok h
  obtain ⟨r1, hfin, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s1⟩, hparts, h⟩ := bind_eq_ok h
  unfold nbe.Engine.into_parts at hparts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hparts)
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl, rfl⟩ : en2.t = t' ∧ en2.s = store' ∧ r2 = .Ok () := by
    cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  have hr1 : r1 = .Ok () := by
    cases r1 with
    | Ok _ => rfl
    | Err _ =>
      obtain ⟨_, _, hr2⟩ := bind_eq_ok hr2
      obtain ⟨_, _, hr2⟩ := bind_eq_ok hr2
      cases Result.ok_injective hr2
  subst hr1
  have hr : r = .Ok () := by
    unfold limits.Budget.finish at hfin
    split at hfin
    · exact Result.ok_injective hfin
    · obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
  subst hr
  obtain ⟨G1, hinv, _, _, _, _⟩ :=
    engine_new_of_store_inv hstore hfresh hnew (hw _ _ _ _ _ hfrozen hb1 hb2 hv hnew)
  have hinv1 := invWithDepthAndBudget hinv dl b3
  have henLoc : en.locals.val = [] :=
    (engine_new_frozen_fields hfrozen hb1 hb2 hnew).2.2.2.2.2.2
  have hvEq : v.val = d.params.val := vec_clone_u32_val' hv
  obtain ⟨_, _, hM⟩ := check_typed_metalean_sound hkm hinv1 huns hct henLoc
  exact fun L hL hLps hLu => hM L hL (hLps.trans hvEq.symm) hLu

/-- **End-to-end Metalean soundness for `check.check_declaration` instantiated at `staticWorld`:**
discharges `WorldMatches` automatically via `engineWorld_matches` + `Terms::frozen` base overlays. -/
theorem check_declaration_engineWorld_metalean_sound {g : GenContextC} {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hkn : nbe.Known.new env1 context = Result.ok kn)
    (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t env1 context rows)
    (hdead : context.live = false → KnownOK env1 context context.known)
    (hNat : ∀ (n : U32), (staticWorld t env1 context kn).authorized n →
      (∀ z, (staticWorld t env1 context kn).known.nat_zero = some z →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t env1 context kn).known.nat_succ = some s →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_succ s))
    (hkm : GenKnownMatch (staticWorld t env1 context kn) g)
    (hstore : StoreInv (staticWorld t env1 context kn) G store env1)
    (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (huns : d.unsafe_ = false)
    (h : check.check_declaration t env1 context store d value thm lim = Result.ok (t', store', .Ok ())) :
    let W := staticWorld t env1 context kn
    ∀ (L : LogicalWorld),
      WorldAgreesC W g (DeclInputNames W d value) L →
      L.ps = d.params.val → L.unsafe_ = false →
      ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
        ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
        (L.E[.nil] ⊢ ty' : .sort lv) ∧
        (thm = true → lv = .zero) ∧
        EnvWF (L.E.snoc (.axiom ty')) ∧
        (∀ ty₂ : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
          L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
        (∀ v, value = some v →
          ∃ v' : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
            ExprProjTeleOK L.E L.B L.nodes v v' ∧
            (L.E[.nil] ⊢ v' : ty') ∧
            EnvWF (L.E.snoc (.def ty' v')) ∧
            EnvWF (L.E.snoc (.opaque ty')) ∧
            (∀ v₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
              L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  have hw : ∀ frozen b1 b2 v en, term.Terms.frozen t = Result.ok frozen →
      term.Frozen.impl.nodes frozen = Result.ok b1 → term.Frozen.impl.meta frozen = Result.ok b2 →
      alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = Result.ok v →
      nbe.Engine.new t (some b1) (some b2) env1 context store v d.unsafe_ d.partial = Result.ok en →
      WorldMatches (staticWorld t env1 context kn) en := by
    intro frozen b1 b2 v en hfr hb1 hb2 _ hnew
    obtain ⟨ht, henv, hctx, hkn', hnodes, hmeta, _⟩ := engine_new_frozen_fields hfr hb1 hb2 hnew
    have hknEq : en.known = kn := Result.ok_injective (hkn'.symm.trans hkn)
    have hWeq : engineWorld en = staticWorld t env1 context kn :=
      engineWorld_eq_staticWorld ht henv hctx hknEq
    have hnb : NodeOverlayOK en := nodeOverlayOK_of_base (ht ▸ hok.terms.nodesWF) (ht ▸ hnodes)
    have hmb : MetaOverlayOK en := metaOverlayOK_of_base (ht ▸ hok.terms.metasWF) (ht ▸ hmeta)
    have hK : KnownOK en.env en.context en.known := by
      rw [henv, hctx]
      exact knownOK_of_context hdead hkn'
    rw [← hWeq]
    exact engineWorld_matches (ht ▸ hok) (ht ▸ hlw) hnb hmb
      (ht ▸ henv ▸ hctx ▸ hE) hK (hWeq ▸ hNat)
  exact check_declaration_metalean_sound hkm hstore hfresh hw huns h

/-- **Fresh-store corollary (`Store::default` + `check.check_declaration`):**
eliminates `Ghost`, `StoreInv`, `WorldMatches`, and `Derives` completely from the statement. -/
theorem check_declaration_default_metalean_sound {g : GenContextC}
    {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hdef : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok store)
    (hkn : nbe.Known.new env1 context = Result.ok kn)
    (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t env1 context rows)
    (hdead : context.live = false → KnownOK env1 context context.known)
    (hNat : ∀ (n : U32), (staticWorld t env1 context kn).authorized n →
      (∀ z, (staticWorld t env1 context kn).known.nat_zero = some z →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t env1 context kn).known.nat_succ = some s →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_succ s))
    (hkm : GenKnownMatch (staticWorld t env1 context kn) g)
    (huns : d.unsafe_ = false)
    (h : check.check_declaration t env1 context store d value thm lim = Result.ok (t', store', .Ok ())) :
    let W := staticWorld t env1 context kn
    ∀ (L : LogicalWorld),
      WorldAgreesC W g (DeclInputNames W d value) L →
      L.ps = d.params.val → L.unsafe_ = false →
      ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
        ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
        (L.E[.nil] ⊢ ty' : .sort lv) ∧
        (thm = true → lv = .zero) ∧
        EnvWF (L.E.snoc (.axiom ty')) ∧
        (∀ ty₂ : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
          L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
        (∀ v, value = some v →
          ∃ v' : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
            ExprProjTeleOK L.E L.B L.nodes v v' ∧
            (L.E[.nil] ⊢ v' : ty') ∧
            EnvWF (L.E.snoc (.def ty' v')) ∧
            EnvWF (L.E.snoc (.opaque ty')) ∧
            (∀ v₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
              L.E[.nil] ⊢ v' ≡ v₂ : ty')) :=
  check_declaration_engineWorld_metalean_sound hkn hok hlw hE hdead hNat hkm
    (store_default_inv hdef).1 (fun _ => rfl) huns h

/-! ### 4. End-to-End Metalean Soundness for `quotient.declare` -/

/-- **Unconditional end-to-end Metalean soundness for `quotient.declare`:**
composes `QuotientDeclareSound.quotient_declare_sound` with `engineWorld_matches` and
`derives_sound`. Every accepted quotient primitive (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) has
its canonical `quotSigRaw` signature, verified dependencies (`Quot`, `Quot.mk`, `Eq`, `Eq.refl`),
preserved `EnvOK`/`StoreOK`/`InstOK`, and a closed `Metalean` typing derivation
`L.E[.nil] ⊢ ty' : .sort lv` with zero `DiagnosticFallback` and zero `store'.locals = []` side
condition. -/
theorem quotient_declare_metalean_sound {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    {k : String} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hk : d.kind = .Quot k) (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (hroot : inp.root = false)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
      DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
      EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
      nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
      ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
      NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
      ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
      ∀ (g : GenContextC) (G : Ghost),
        let W := engineWorld ck6.en
        StoreInv W G inp.checks e3 →
        GenKnownMatch W g →
        (∀ (n : U32), W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
          ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node d.ty) L →
          L.ps = d.params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
            ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
            (L.E[.nil] ⊢ ty' : .sort lv) ∧
            (∀ ty₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
              L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) := by
  obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
    hQ, hM, hEq, hKindName, hLen, hU, hV, hRaw, hDepQ, hDepM, hDepEq,
    hUns, hPar, hEnvOut, hFresh, hNamesEq, hNameMapEq, hDeclsKept, hNamesGrow, hNamesKeep,
    hE6, hK6, hKn6, hEnv6, hCtx6, hok6, hlw6, hnb6, hmb6, hLocNe, hExtNodes, hExtLevels, hCont⟩ :=
    quotient_declare_sound hok hlw hinst hE hk hks hroot h
  refine ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
    hQ, hM, hEq, hKindName, hLen, hU, hV, hRaw, hDepQ, hDepM, hDepEq,
    hUns, hPar, hEnvOut, hFresh, hNamesEq, hNameMapEq, hDeclsKept, hNamesGrow, hNamesKeep,
    hE6, hK6, hKn6, hEnv6, hCtx6, hok6, hlw6, hnb6, hmb6, hLocNe, hExtNodes, hExtLevels,
    fun g G hSInv hkm hNat => ?_⟩
  have hWM : WorldMatches (engineWorld ck6.en) ck6.en :=
    engineWorld_matches hok6 hlw6 hnb6 hmb6
      (hEnv6 ▸ hCtx6 ▸ hE6) (hEnv6 ▸ hCtx6 ▸ hK6) hNat
  obtain ⟨hPost, τ, u', Δ0, hnl, _, hΔps, hΔuns, _, hdInf, hdWhnf⟩ :=
    hCont (engineWorld ck6.en) G hSInv hWM
  refine ⟨hPost, fun L hL hLps hLu => ?_⟩
  have hMInf : MotiveInferFull (engineWorld ck6.en) g Δ0 CEnv.empty d.ty τ :=
    derives_sound hkm hdInf
  have hMWh : MotiveWhnf (engineWorld ck6.en) g Δ0 τ (.sort u') :=
    derives_sound hkm hdWhnf
  have hL_inf : WorldAgreesC (engineWorld ck6.en) g
      (Form.inputNames (engineWorld ck6.en) Δ0 (.infer .full CEnv.empty d.ty τ)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct
      · exact (noLocals_cctxNames_false' hnl hctx).elim
      · exact (cenvNames_empty_false' hce).elim
      · exact hct)
  let ρ₀ : VarMap L.ζ L.ps.length 0 := VarMap.empty
  have hβ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => (h rfl).elim
  obtain ⟨hτB, ty', T', hdenTy, hptTy, hTRep, htyT, huniqTy⟩ :=
    hMInf.2 hΔuns L hL_inf (hLps.trans hΔps.symm) hLu
      0 .nil ρ₀ .nil (fun _ => none) Fin.elim0 .nil CtxEquiv.nil (fun w => w.elim0)
      hβ₀ (LocalsOK.of_noLocals hnl) CEnv.Below.root rfl FreeMapAgrees.empty (cenvRepOn_empty' _)
  have hL_wh : WorldAgreesC (engineWorld ck6.en) g
      (Form.inputNames (engineWorld ck6.en) Δ0 (.whnf τ (.sort u'))) L :=
    hL_inf.mono (fun c hc => by
      rcases hc with hctx | hcv
      · exact (noLocals_cctxNames_false' hnl hctx).elim
      · exact hMInf.1.1 c hcv)
  obtain ⟨uT, hTsort⟩ := htyT.regular
  obtain ⟨_, s', hsRep, hsEq⟩ :=
    hMWh.2 L hL_wh 0 .nil ρ₀ T' .nil hβ₀ (LocalsPartialOK.of_noLocals hnl) hτB hTRep ⟨.sort uT, hTsort⟩
  cases hsRep with
  | @sort _ lv hlv =>
    have hTsEq := hsEq (.sort uT) hTsort
    have htySort : L.E[.nil] ⊢ ty' : .sort lv := by
      rw [← subst_elim0_zero' ty']
      exact Defeq.defeqDF hTsEq htyT
    refine ⟨lv, ty', hdenTy, hptTy, htySort, fun ty₂ hden₂ => ?_⟩
    have h := Defeq.defeqDF hTsEq (huniqTy ty₂ hden₂)
    rwa [subst_elim0_zero', subst_elim0_zero'] at h

#print axioms declCertificate_metalean_sound
#print axioms declCertificate_envWF
#print axioms check_typed_metalean_sound
#print axioms check_declaration_metalean_sound
#print axioms check_declaration_engineWorld_metalean_sound
#print axioms check_declaration_default_metalean_sound
#print axioms quotient_declare_metalean_sound

end Layered.Check
