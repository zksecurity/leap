import Probe.Decode
import Probe.Mutual
import Probe.Tactics

/-!
# Evaluator Contracts, Split `StoreInv`, `StoreInvTransport`, and Checker Specifications

Contains:
1. `CachesInv` and `StoreInv` (combining `StoreCore` and `CachesInv`), plus `StoreInv.transport`
   (`StoreInvTransport` across any monotone world step `WorldCompat W₁ W₂`).
2. `EngineWF`, `EngineExtends`, `EngineExtendsAnyD`, and `TermsPrefixStable`.
3. Purely syntactic step-one slice guards (`SliceStore`, `StepOneEvalExpr`, `StepOneInferExpr`,
   `StepOneEnvDecls`, `StepOneEnvEntries`) kept outside `StoreInv` and all shared `*Post`
   definitions.
4. Per-component contracts for the closed 53-component mutual slice (evaluation, WHNF, binder/Pi
   operations, value typing, sort/prop levels, full/conditional inference including Lam/Pi retry
   arms, and conversion including `conv`, `conv_step`, `conv_pis`, `conv_cold`, `proof_irrelevant`,
   and signature computation), with `admissible_StepOneContract` proved by `admissible_struct`.
5. Outside-mutual checker specifications (`Engine.new`, `limit_recursion`, `check_constant`,
   `subst_root`, `level_eq`, `is_level_zero`, `eval_term`, `infer_term`, `types_agree`, `quote`,
   `quote_body`, `read_back`, `check_telescope`, `check_decl_type`, `check_value`,
   `check_decl_value`, `check_typed`, `check_declaration`) and the `CheckDeclPost` bridge to
   `StepDecl`.
-/

open Aeneas Aeneas.Std Metalean Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms
open Probe.Mutual Probe.Tactics

namespace Probe

/-! ### 1. Semantic Cache Invariants (`CachesInv`), `StoreInv`, and `StoreInvTransport` -/

/-- Semantic invariants for evaluator caches in `Kernel.nbe.Store`. -/
structure CachesInv (W : EvalWorld) (s : Kernel.nbe.Store) : Prop where
  evalInv : TableInv s.eval fun env e v => EvalPost W s env e v
  constsInv : TableInv s.consts fun sub e v =>
    ∀ env : U32,
      (∃ (he : env.val < s.envs.val.length),
        (s.envs.val[env.val]'he).subst = sub) →
      EvalPost W s env e v
  inferInv : TableInv s.infer fun env e p =>
    InferOnlyPost W s env e p.1 ∧
    (p.2 ≠ 0#u32 → p.2 ≠ ANY_SCOPE → ∃ k, (k, p.2) ∈ s.scopes.contents.entries) ∧
    ∀ W', WorldCompat W W' →
      ((p.2 = ANY_SCOPE ∧ W'.unsafe_ = false) ∨
        (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches s p.2 W'.ps W'.unsafe_ W'.partial_)) →
      InferFullPost W' s env e p.1
  constInferInv : TableInv s.const_infer fun subKey e entry =>
    ∃ cname us, W.nodes e.val = some (.Const cname us) ∧
      ConstLevelListMatches W s subKey entry.2.1 us ∧
      ConstTypePost W s cname entry.2.1 entry.1 ∧
      (entry.2.2 ≠ 0#u32 → ∃ k, (k, entry.2.2) ∈ s.scopes.contents.entries) ∧
      ∀ W', WorldCompat W W' →
        (entry.2.2 ≠ 0#u32 ∧ ScopeMatches s entry.2.2 W'.ps W'.unsafe_ W'.partial_ →
          ConstCheckPost W' s cname entry.2.1)
  constTypesInv : HashMapInv s.const_types fun k vt => ConstTypePost W s k.1 k.2 vt
  instsInv : LossyInv s.insts fun p a res => InstPost W s p a res
  whnfOrDomainInv : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    let sl := s.vals.val[v.val]'hv
    sl.whnf_or_domain ≠ NONE_U32 →
    match sl.val with
    | .Neutral _ _ => WhnfPost W s v sl.whnf_or_domain
    | .Lam _ _ _ | .Pi _ _ _ | .LamType _ _ _ => DomainPost W s v sl.whnf_or_domain
    | _ => True
  redInv : ∀ v : U32, (hv : v.val < s.vals.val.length) →
    let sl := s.vals.val[v.val]'hv
    sl.red ≠ NONE_U32 → sl.red ≠ STUCK_U32 → WhnfPost W s v sl.red
  typesInv : HashMapInv s.types fun v vt => InferValPost W s v vt
  propsInv : HashMapInv s.props fun ty b =>
    b = true → PropTypePost W s ty
  equalInv : ∀ idx : Fin 2,
    TableInv (s.equal.val[idx.val]'(by rw [s.equal.property]; exact idx.isLt)) fun x y _ =>
      StrongConvPost W s x y
  levelEqsInv : HashMapInv s.level_eqs fun p b =>
    p.1.val < arenaLen s.u.levels ∧ p.2.val < arenaLen s.u.levels ∧
    (b = true →
      ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
        UnivDenotes (arenaCell s.u.levels) ps' hnd' p.1 u₁ →
        UnivDenotes (arenaCell s.u.levels) ps' hnd' p.2 u₂ →
        u₁ = u₂)

/-- Complete store invariant: structural `StoreCore` and semantic `CachesInv`. -/
structure StoreInv (W : EvalWorld) (s : Kernel.nbe.Store) : Prop extends
    StoreCore W s, CachesInv W s

/-- `StoreInvTransport`: transport of `StoreInv` across any monotone world step `WorldCompat W₁ W₂`
within one synthetic context generation (extended arenas, extended logical environment and binding
table, equal spelling resolution on both sides, arbitrary new ambient `(ps, unsafe_, partial_)`).
Per the signed table split (`ideas/kernel-refinement.md`), arenas and structural interning tables
(`u`, `vals` payload, `spines`, `spine_args`, `envs`, `frame_values`, `lists`, `nats`, `substs`,
`sorts`, `prop_val`, `vars`, `nat_ids`, `neus`, `extended`, `frame_ids`, `pruned` hints,
`exact_vars`, `sparse_envs`, `sparse_keys`, `complete_envs`, `list1`, `list2`, `list_ids`,
`imported`, `const_lists`, `const_subst_lists`, `subst_levels`, `subst_lists`, `scopes`,
`last_scope`) persist under arena extension (`locals` and `local_ids` are empty in declaration
jobs, which open no local); `level_eqs` quantifies over every valuation; positive semantic caches
weaken along `E ⟶ E'` and `K ⊆ K'`; stamped full-inference caches are guarded by scope equality
or `ANY_SCOPE`; negative caches carry no positive conclusion; equal spelling resolution removes
absence premises. A context-generation change replaces the store with `Store::default` (dropping
`signatures` and `native`, which `clear`/`release` keep). -/
theorem StoreInv.transport {W₁ W₂ : EvalWorld} {s : Kernel.nbe.Store}
    (hs : StoreInv W₁ s) (hW : WorldCompat W₁ W₂) : StoreInv W₂ s where
  toStoreCore := hs.toStoreCore.monoWorld hW
  evalInv := fun i hi hne =>
    let ⟨hv, hrig, hsem⟩ := hs.evalInv i hi hne
    ⟨hv, hrig, fun W' s' hW' => hsem W' s' (hW.trans hW')⟩
  constsInv := fun i hi hne env henv =>
    let ⟨hv, hrig, hsem⟩ := hs.constsInv i hi hne env henv
    ⟨hv, hrig, fun W' s' hW' => hsem W' s' (hW.trans hW')⟩
  inferInv := fun i hi hne =>
    let ⟨⟨hv, hrig, hio⟩, hreg, hif⟩ := hs.inferInv i hi hne
    ⟨⟨hv, hrig, fun W' s' hW' => hio W' s' (hW.trans hW')⟩,
     hreg,
     fun W' hW' hsc => hif W' (hW.trans hW') hsc⟩
  constInferInv := fun i hi hne =>
    let ⟨cname, us, hnd, ⟨hmono, hls⟩, ⟨hv, hrig, hct⟩, hreg, hcc⟩ := hs.constInferInv i hi hne
    ⟨cname, us, hW.nodesExt _ _ hnd,
     ⟨hmono, fun W' s' hW' => hls W' s' (hW.trans hW')⟩,
     ⟨hv, hrig, fun W' s' hW' => hct W' s' (hW.trans hW')⟩,
     hreg,
     fun W' hW' => hcc W' (hW.trans hW')⟩
  constTypesInv := fun k vt hmem =>
    let ⟨hv, hrig, hsem⟩ := hs.constTypesInv k vt hmem
    ⟨hv, hrig, fun W' s' hW' => hsem W' s' (hW.trans hW')⟩
  instsInv := fun i hi heq k₀ k₁ hkey =>
    let ⟨hv, hrig, hsem⟩ := hs.instsInv i hi heq k₀ k₁ hkey
    ⟨hv, hrig, fun W' s' hW' => hsem W' s' (hW.trans hW')⟩
  whnfOrDomainInv := fun v hv hne => by
    have h0 := hs.whnfOrDomainInv v hv hne
    cases hval : (s.vals.val[v.val]'hv).val <;> simp only [hval] at h0 ⊢
    · exact ⟨h0.1, h0.2.1, fun W' s' hW' => h0.2.2 W' s' (hW.trans hW')⟩
    · exact ⟨h0.1, h0.2.1, fun W' s' hW' => h0.2.2 W' s' (hW.trans hW')⟩
    · exact ⟨h0.1, h0.2.1, fun W' s' hW' => h0.2.2 W' s' (hW.trans hW')⟩
    · exact ⟨h0.1, h0.2.1, fun W' s' hW' => h0.2.2 W' s' (hW.trans hW')⟩
  redInv := fun v hv h1 h2 =>
    let ⟨hv', hrig, hsem⟩ := hs.redInv v hv h1 h2
    ⟨hv', hrig, fun W' s' hW' => hsem W' s' (hW.trans hW')⟩
  typesInv := fun v vt hmem =>
    let ⟨hv, hrig, hsem⟩ := hs.typesInv v vt hmem
    ⟨hv, hrig, fun W' s' hW' => hsem W' s' (hW.trans hW')⟩
  propsInv := fun ty b hmem hb W' s' hW' =>
    hs.propsInv ty b hmem hb W' s' (hW.trans hW')
  equalInv := fun idx i hi hne W' s' hW' =>
    hs.equalInv idx i hi hne W' s' (hW.trans hW')
  levelEqsInv := hs.levelEqsInv

/-- All job indices that used a store since its last reset lie strictly below `i` (or none have
used it yet). Note: "last used at a lower index" is NOT sufficient (a store used at 250, then 5,
then 10 still holds entries written at 250; cold re-check threads a store returned by a failed
batch across `0..before` without clearing it while within budget and generation). For Step One
(`3 < REORDER_MIN_JOBS = 256`, single `Cursor`, fresh store, no cold re-check), the histories are
`[]`, `[0]`, `[0, 1]`, each strictly below `0`, `1`, `2`. -/
def StoreUsesBelow (i : Nat) (uses : List Nat) : Prop :=
  ∀ j ∈ uses, j < i

/-- Job-indexed transport: if every job that used `s` since its last reset lies strictly below `i`
within one context generation, and `s` carries `StoreInv` from its reset/prior use, then `s`
satisfies `StoreInv (worlds i) s`. -/
theorem StoreInv.transport_from_uses {worlds : Nat → EvalWorld}
    (hMono : ∀ a b, a < b → WorldCompat (worlds a) (worlds b))
    {i : Nat} {uses : List Nat} {s : Kernel.nbe.Store}
    (hHist : StoreUsesBelow i uses)
    (hInv : (uses = [] ∧ StoreInv (worlds 0) s) ∨ (∃ j ∈ uses, StoreInv (worlds j) s)) :
    StoreInv (worlds i) s := by
  rcases hInv with ⟨_, h0⟩ | ⟨j, hj, hjInv⟩
  · cases i with
    | zero => exact h0
    | succ k => exact h0.transport (hMono 0 (k + 1) (Nat.succ_pos k))
  · exact hjInv.transport (hMono j i (hHist j hj))

/-! ### 2. Engine Invariant (`EngineWF`), Transitions, and `Terms` Prefix Stability -/

/-- Monotone extension of a `Kernel.term.Terms` storage (nodes, metadata, and source levels). -/
def TermsPrefixStable (t t' : Kernel.term.Terms) : Prop :=
  ArenaExtends t.scope.nodes t'.scope.nodes ∧
  ArenaExtends t.scope.meta t'.scope.meta ∧
  ArenaExtends t.u.levels t'.u.levels

/-- Physical well-formedness of source term arenas: every level handle stored in a `Sort` or
`Const` node of `t.scope.nodes` is allocated in `t.u.levels`. -/
def NodesLevelsWF (t : Kernel.term.Terms) : Prop :=
  (∀ i l, arenaCell t.scope.nodes i = some (.«Sort» l) → ∃ u, arenaCell t.u.levels l.val = some u) ∧
  (∀ i c us l, arenaCell t.scope.nodes i = some (.Const c us) →
    l ∈ UniverseArgs.toList us → ∃ u, arenaCell t.u.levels l.val = some u)

/-- Well-formedness of an `nbe.Engine` relative to `EvalWorld W`. -/
structure EngineWF (W : EvalWorld) (en : Kernel.nbe.Engine) : Prop where
  store : StoreInv W en.s
  declSound : EnvDeclSound W en.env
  nodesArenaWF : InMemoryArenaWF en.t.scope.nodes
  nodesAgree : ∀ i, i < en.nodes.val.length → en.nodes.val[i]? = W.nodes i
  arenaNodesAgree : ∀ i, arenaCell en.t.scope.nodes i = W.nodes i
  metaArenaWF : InMemoryArenaWF en.t.scope.meta
  nodesMetaLenEq : arenaLen en.t.scope.nodes = arenaLen en.t.scope.meta
  metaAgree : ∀ i, i < en.meta.val.length → en.meta.val[i]? = W.meta i
  arenaMetaAgree : ∀ i, arenaCell en.t.scope.meta i = W.meta i
  srcLevelsWF : LevelArenaWF en.t.u.levels
  srcLevelsAgree : ∀ i, arenaCell en.t.u.levels i = W.srcLevels i
  nodesLevelsWF : NodesLevelsWF en.t
  metaWF : MetaWF W
  paramsEq : en.params.val = W.ps
  unsafeEq : en.unsafe_ = W.unsafe_
  scopeValid : en.scope ≠ 0#u32 ∧ en.scope ≠ ANY_SCOPE ∧
    ScopeMatches en.s en.scope W.ps W.unsafe_ W.partial_
  noTrial : en.first_trial_env = NONE_U32
  noLocals : en.locals.val = []

/-- Monotone engine transition preserving ambient configuration and binder depth `d`. -/
structure EngineExtends (en en' : Kernel.nbe.Engine) : Prop where
  tEq : en'.t = en.t
  nodesEq : en'.nodes = en.nodes
  metaEq : en'.meta = en.meta
  envEq : en'.env = en.env
  paramsEq : en'.params = en.params
  unsafeEq : en'.unsafe_ = en.unsafe_
  scopeEq : en'.scope = en.scope
  dEq : en'.d = en.d
  depthEq : en'.depth = en.depth
  depthLimitEq : en'.depth_limit = en.depth_limit
  firstTrialEq : en'.first_trial_env = en.first_trial_env
  localsEq : en'.locals = en.locals
  storeExt : StoreExtends en.s en'.s

/-- Monotone engine transition allowing binder depth `d` to advance (used by loops that restore `d`
on exit, such as `conv_pis`). -/
structure EngineExtendsAnyD (en en' : Kernel.nbe.Engine) : Prop where
  tEq : en'.t = en.t
  nodesEq : en'.nodes = en.nodes
  metaEq : en'.meta = en.meta
  envEq : en'.env = en.env
  paramsEq : en'.params = en.params
  unsafeEq : en'.unsafe_ = en.unsafe_
  scopeEq : en'.scope = en.scope
  depthEq : en'.depth = en.depth
  depthLimitEq : en'.depth_limit = en.depth_limit
  firstTrialEq : en'.first_trial_env = en.first_trial_env
  localsEq : en'.locals = en.locals
  storeExt : StoreExtends en.s en'.s

theorem EngineExtends.refl (en : Kernel.nbe.Engine) : EngineExtends en en where
  tEq := rfl
  nodesEq := rfl
  metaEq := rfl
  envEq := rfl
  paramsEq := rfl
  unsafeEq := rfl
  scopeEq := rfl
  dEq := rfl
  depthEq := rfl
  depthLimitEq := rfl
  firstTrialEq := rfl
  localsEq := rfl
  storeExt := StoreExtends.refl en.s

theorem EngineExtends.trans {en₁ en₂ en₃ : Kernel.nbe.Engine}
    (h₁₂ : EngineExtends en₁ en₂) (h₂₃ : EngineExtends en₂ en₃) : EngineExtends en₁ en₃ where
  tEq := h₂₃.tEq.trans h₁₂.tEq
  nodesEq := h₂₃.nodesEq.trans h₁₂.nodesEq
  metaEq := h₂₃.metaEq.trans h₁₂.metaEq
  envEq := h₂₃.envEq.trans h₁₂.envEq
  paramsEq := h₂₃.paramsEq.trans h₁₂.paramsEq
  unsafeEq := h₂₃.unsafeEq.trans h₁₂.unsafeEq
  scopeEq := h₂₃.scopeEq.trans h₁₂.scopeEq
  dEq := h₂₃.dEq.trans h₁₂.dEq
  depthEq := h₂₃.depthEq.trans h₁₂.depthEq
  depthLimitEq := h₂₃.depthLimitEq.trans h₁₂.depthLimitEq
  firstTrialEq := h₂₃.firstTrialEq.trans h₁₂.firstTrialEq
  localsEq := h₂₃.localsEq.trans h₁₂.localsEq
  storeExt := h₁₂.storeExt.trans h₂₃.storeExt

/-! ### 3. Step-One Slice Guards (Purely Syntactic, Outside `StoreInv` and `*Post`) -/

/-- Purely syntactic expressions evaluated by `eval` on the step-one slice (`Bound`, `Sort`,
non-definition monomorphic `Const`, and `HasFree`-free `Pi`). -/
inductive StepOneEvalExpr (W : EvalWorld) (env : Kernel.env.Environment) : U32 → Prop where
  | bound {e idx} :
      W.nodes e.val = some (.Bound idx) →
      StepOneEvalExpr W env e
  | sort {e l} :
      W.nodes e.val = some (.«Sort» l) →
      StepOneEvalExpr W env e
  | constOpaque {e cname} :
      W.nodes e.val = some (.Const cname none) →
      (∀ d, Kernel.env.Environment.get env cname = Result.ok (core.result.Result.Ok d) →
        d.kind = .Axiom ∨ d.kind = .Opaque) →
      StepOneEvalExpr W env e
  | pi {e d b} :
      W.nodes e.val = some (.Pi d b) →
      ¬ HasFree W.nodes e →
      StepOneEvalExpr W env d →
      StepOneEvalExpr W env b →
      StepOneEvalExpr W env e

/-- Purely syntactic expressions inferred by `infer` on the step-one slice (`Bound`, `Sort`,
monomorphic `Const`, `HasFree`-free `Lam`/`Pi`, and `HasFree`-free `App` with non-`Lam` head
and `StepOneEvalExpr` argument). -/
inductive StepOneInferExpr (W : EvalWorld) (env : Kernel.env.Environment) : U32 → Prop where
  | bound {e idx} :
      W.nodes e.val = some (.Bound idx) →
      StepOneInferExpr W env e
  | sort {e l} :
      W.nodes e.val = some (.«Sort» l) →
      StepOneInferExpr W env e
  | constMono {e cname} :
      W.nodes e.val = some (.Const cname none) →
      StepOneInferExpr W env e
  | lam {e d b} :
      W.nodes e.val = some (.Lam d b) →
      ¬ HasFree W.nodes e →
      StepOneEvalExpr W env d →
      StepOneInferExpr W env d →
      StepOneInferExpr W env b →
      StepOneInferExpr W env e
  | pi {e d b} :
      W.nodes e.val = some (.Pi d b) →
      ¬ HasFree W.nodes e →
      StepOneEvalExpr W env d →
      StepOneInferExpr W env d →
      StepOneInferExpr W env b →
      StepOneInferExpr W env e
  | app {e f a} :
      W.nodes e.val = some (.App f a) →
      ¬ HasFree W.nodes e →
      (∀ d b, W.nodes f.val ≠ some (.Lam d b)) →
      StepOneInferExpr W env f →
      StepOneInferExpr W env a →
      StepOneEvalExpr W env a →
      StepOneInferExpr W env e

/-- Environment declaration shape for the step-one slice: every coordinate in `W.B` is a `.const`
and every row resolved in the declaring predecessor `W.B` is monomorphic with a `StepOneEvalExpr`
type and is an axiom, opaque, or definition (no inductive/constructor/recursor/quotient). -/
def StepOneEnvDecls (W : EvalWorld) (env : Kernel.env.Environment) : Prop :=
  (∀ o rc, W.B.coord o = some rc → ∃ k nl η, rc = .const k nl η) ∧
  ∀ n d occ,
    Kernel.env.Environment.get env n = Result.ok (core.result.Result.Ok d) →
    W.B.resolve n = some occ →
    d.params.val = [] ∧
    StepOneEvalExpr W env d.ty ∧
    (d.kind = .Axiom ∨ d.kind = .Opaque ∨ ∃ v h, d.kind = .Definition v h)

/-- Environment-entry guard for `infer` on `e`: every de Bruijn position loose in `e` maps to a
bare rigid `Neutral (Var _ _) 0` (excluding `UNUSED_V` at loose positions). -/
def StepOneEnvEntries (W : EvalWorld) (s : Kernel.nbe.Store) (env e : U32) : Prop :=
  ∀ k sub get, EnvDenotes s env k sub get →
    ∀ i u, LooseIn W.nodes e i → get i = some u →
      ∃ lvl ty, slotVal s u = some (.Neutral (.Var lvl ty) 0#u32)

/-- Bundled syntactic guard for `eval`: `StepOneEvalExpr`, `¬ HasFree`, `NoFutureRefs`. -/
structure EvalGuard (W : EvalWorld) (env : Kernel.env.Environment) (e : U32) : Prop where
  eval : StepOneEvalExpr W env e
  noFree : ¬ HasFree W.nodes e
  noFuture : NoFutureRefs W env e

/-- Bundled syntactic guard for `infer`: `StepOneInferExpr`, `¬ HasFree`, `NoFutureRefs`. -/
structure InferGuard (W : EvalWorld) (env : Kernel.env.Environment) (e : U32) : Prop where
  infer : StepOneInferExpr W env e
  noFree : ¬ HasFree W.nodes e
  noFuture : NoFutureRefs W env e

theorem EvalGuard.piDom {W env e d b} (h : EvalGuard W env e) (hn : W.nodes e.val = some (.Pi d b)) :
    EvalGuard W env d := by
  cases h.eval with
  | pi hn' _ hd _ =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hd, fun hf => h.noFree (.piDom hn hf), fun c hc hg => h.noFuture c (.piDom hn hc) hg⟩
  | bound hn' | sort hn' | constOpaque hn' _ => simp [hn] at hn'

theorem EvalGuard.piBody {W env e d b} (h : EvalGuard W env e) (hn : W.nodes e.val = some (.Pi d b)) :
    EvalGuard W env b := by
  cases h.eval with
  | pi hn' _ _ hb =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hb, fun hf => h.noFree (.piBody hn hf), fun c hc hg => h.noFuture c (.piBody hn hc) hg⟩
  | bound hn' | sort hn' | constOpaque hn' _ => simp [hn] at hn'

theorem InferGuard.piDom {W env e d b} (h : InferGuard W env e) (hn : W.nodes e.val = some (.Pi d b)) :
    InferGuard W env d := by
  cases h.infer with
  | pi hn' _ _ hd _ =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hd, fun hf => h.noFree (.piDom hn hf), fun c hc hg => h.noFuture c (.piDom hn hc) hg⟩
  | bound hn' | sort hn' | constMono hn' | lam hn' _ _ _ _ | app hn' _ _ _ _ => simp [hn] at hn'

theorem InferGuard.piBody {W env e d b} (h : InferGuard W env e) (hn : W.nodes e.val = some (.Pi d b)) :
    InferGuard W env b := by
  cases h.infer with
  | pi hn' _ _ _ hb =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hb, fun hf => h.noFree (.piBody hn hf), fun c hc hg => h.noFuture c (.piBody hn hc) hg⟩
  | bound hn' | sort hn' | constMono hn' | lam hn' _ _ _ _ | app hn' _ _ _ _ => simp [hn] at hn'

theorem InferGuard.lamDomEval {W env e a b} (h : InferGuard W env e) (hn : W.nodes e.val = some (.Lam a b)) :
    EvalGuard W env a := by
  cases h.infer with
  | lam hn' _ hev _ _ =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hev, fun hf => h.noFree (.lamDom hn hf), fun c hc hg => h.noFuture c (.lamDom hn hc) hg⟩
  | bound hn' | sort hn' | constMono hn' | pi hn' _ _ _ _ | app hn' _ _ _ _ => simp [hn] at hn'

theorem InferGuard.lamDom {W env e a b} (h : InferGuard W env e) (hn : W.nodes e.val = some (.Lam a b)) :
    InferGuard W env a := by
  cases h.infer with
  | lam hn' _ _ hinf _ =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hinf, fun hf => h.noFree (.lamDom hn hf), fun c hc hg => h.noFuture c (.lamDom hn hc) hg⟩
  | bound hn' | sort hn' | constMono hn' | pi hn' _ _ _ _ | app hn' _ _ _ _ => simp [hn] at hn'

theorem InferGuard.lamBody {W env e a b} (h : InferGuard W env e) (hn : W.nodes e.val = some (.Lam a b)) :
    InferGuard W env b := by
  cases h.infer with
  | lam hn' _ _ _ hb =>
    cases Option.some.inj (hn.symm.trans hn')
    exact ⟨hb, fun hf => h.noFree (.lamBody hn hf), fun c hc hg => h.noFuture c (.lamBody hn hc) hg⟩
  | bound hn' | sort hn' | constMono hn' | pi hn' _ _ _ _ | app hn' _ _ _ _ => simp [hn] at hn'

theorem EvalGuard.monoEnv {W env env' e} (h : EvalGuard W env e) (heq : env' = env) :
    EvalGuard W env' e := heq ▸ h

theorem InferGuard.monoEnv {W env env' e} (h : InferGuard W env e) (heq : env' = env) :
    InferGuard W env' e := heq ▸ h

/-- Slice-only value-shape invariant on `s.vals` (plus monomorphic `subst = NONE_U32` on `s.envs`),
kept outside `StoreInv` and all `*Post` definitions: every allocated slot is `Unused`, `Sort`, `Pi`
over `StepOneEvalExpr`, `LamType` over `StepOneInferExpr` with bare-rigid captures on loose
positions, a bare rigid `Var`, or a bare non-reducible constant neutral (`Class.Opaque`). -/
def SliceStore (W : EvalWorld) (env : Kernel.env.Environment) (s : Kernel.nbe.Store) : Prop :=
  (∀ i (hi : i < s.vals.val.length),
    match (s.vals.val[i]'hi).val with
    | .Unused | .«Sort» _ => True
    | .Pi dom _ body =>
      StepOneEvalExpr W env dom ∧ StepOneEvalExpr W env body ∧
      ¬ HasFree W.nodes dom ∧ ¬ HasFree W.nodes body ∧
      NoFutureRefs W env dom ∧ NoFutureRefs W env body
    | .LamType _ envId body =>
      StepOneInferExpr W env body ∧ ¬ HasFree W.nodes body ∧ NoFutureRefs W env body ∧
      ∀ k sub get, EnvDenotes s envId k sub get →
        ∀ j u, j ≠ 0 → LooseIn W.nodes body j → get (j - 1) = some u →
          ∃ lvl ty, slotVal s u = some (.Neutral (.Var lvl ty) 0#u32)
    | .Neutral (.Var _ _) sp => sp = 0#u32
    | .Neutral (.Const cname lsIdx .Opaque) sp =>
      sp = 0#u32 ∧ lsIdx = 0#u32 ∧
      ((∃ d, Kernel.env.Environment.get env cname = Result.ok (core.result.Result.Ok d)) →
        ∃ occ, W.B.resolve cname = some occ)
    | _ => False) ∧
  (∀ i (hi : i < s.envs.val.length), (s.envs.val[i]'hi).subst = NONE_U32)

/-- Combined engine invariant for the step-one mutual slice. -/
def SliceEngineWF (W : EvalWorld) (en : Kernel.nbe.Engine) : Prop :=
  EngineWF W en ∧ SliceStore W en.env en.s ∧ StepOneEnvDecls W en.env

/-- Syntactic well-formedness of a `nbe.Ty` payload for `ty_value` / diagnostic construction. -/
def TyWF (W : EvalWorld) (env : Kernel.env.Environment) (s : Kernel.nbe.Store)
    (t : Kernel.nbe.Ty) : Prop :=
  match t with
  | .Value v => v.val < s.vals.val.length
  | .Term envId e =>
    envId.val < s.envs.val.length ∧ StepOneEvalExpr W env e ∧
    ¬ HasFree W.nodes e ∧ NoFutureRefs W env e

/-- Syntactic well-formedness of a `DiagnosticExpr` payload (all embedded handles in-bounds). -/
def DiagnosticExprWF (s : Kernel.nbe.Store) (expr : Kernel.nbe.diagnostic.DiagnosticExpr) : Prop :=
  match expr with
  | .Value v => v.val < s.vals.val.length
  | .Source envId _ => envId.val < s.envs.val.length
  | .Application f a => f.val < s.vals.val.length ∧ a.val < s.vals.val.length
  | .Projection v _ _ => v.val < s.vals.val.length

/-- Syntactic well-formedness of a `DiagnosticKind` payload: all embedded values/envs in-bounds and
all embedded `Ty` terms satisfy `TyWF` (so `build_diagnostic`'s `ty_value`/`quote` stay on slice). -/
def DiagnosticKindWF (W : EvalWorld) (env : Kernel.env.Environment) (s : Kernel.nbe.Store)
    (k : Kernel.nbe.diagnostic.DiagnosticKind) : Prop :=
  match k with
  | .Mismatch m =>
    m.dom.val < s.vals.val.length ∧ m.at.val < s.vals.val.length ∧
    TyWF W env s m.fn_type ∧ m.env.val < s.envs.val.length
  | .FunExpected expr _ => DiagnosticExprWF s expr
  | .TypeExpected expr => DiagnosticExprWF s expr
  | .InvalidProj expr _ => DiagnosticExprWF s expr
  | .ExprTypeMismatch e ty => e.val < s.vals.val.length ∧ ty.val < s.vals.val.length
  | .LetTypeMismatch _ g e => g.val < s.vals.val.length ∧ e.val < s.vals.val.length
  | .AppTypeMismatch app fn_type arg_type =>
    DiagnosticExprWF s app ∧ TyWF W env s fn_type ∧ arg_type.val < s.vals.val.length

/-- Syntactic well-formedness of a `nbe.Failure` returned by evaluator operations on the slice. -/
def FailureWF (W : EvalWorld) (env : Kernel.env.Environment) (s : Kernel.nbe.Store)
    (f : Kernel.nbe.Failure) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic p =>
    DiagnosticKindWF W env s p.kind ∧
    ∀ entry ∈ p.binders.val, entry.2.1.val < s.vals.val.length

theorem DiagnosticExprWF.mono {s s' : Kernel.nbe.Store} (hse : StoreExtends s s')
    {expr} (h : DiagnosticExprWF s expr) : DiagnosticExprWF s' expr := by
  cases expr with
  | Value v => exact Nat.lt_of_lt_of_le h hse.valsLen
  | Source envId _ => exact Nat.lt_of_lt_of_le h hse.envsLen
  | Application f a => exact ⟨Nat.lt_of_lt_of_le h.1 hse.valsLen, Nat.lt_of_lt_of_le h.2 hse.valsLen⟩
  | Projection v _ _ => exact Nat.lt_of_lt_of_le h hse.valsLen

theorem TyWF.monoStore {W env s s'} (hse : StoreExtends s s') {t} (h : TyWF W env s t) :
    TyWF W env s' t := by
  cases t with
  | Value v => exact Nat.lt_of_lt_of_le h hse.valsLen
  | Term envId e => exact ⟨Nat.lt_of_lt_of_le h.1 hse.envsLen, h.2⟩

theorem FailureWF.monoStore {W env s s'} (hse : StoreExtends s s') {f} (h : FailureWF W env s f) :
    FailureWF W env s' f := by
  cases f with
  | Error _ => trivial
  | Diagnostic p =>
    refine ⟨?_, fun e he => Nat.lt_of_lt_of_le (h.2 e he) hse.valsLen⟩
    cases hk : p.kind with
    | Mismatch m =>
      have h0 := h.1; rw [hk] at h0
      exact ⟨Nat.lt_of_lt_of_le h0.1 hse.valsLen, Nat.lt_of_lt_of_le h0.2.1 hse.valsLen,
        h0.2.2.1.monoStore hse, Nat.lt_of_lt_of_le h0.2.2.2 hse.envsLen⟩
    | FunExpected expr _ => have h0 := h.1; rw [hk] at h0; exact h0.mono hse
    | TypeExpected expr => have h0 := h.1; rw [hk] at h0; exact h0.mono hse
    | InvalidProj expr _ => have h0 := h.1; rw [hk] at h0; exact h0.mono hse
    | ExprTypeMismatch e ty =>
      have h0 := h.1; rw [hk] at h0
      exact ⟨Nat.lt_of_lt_of_le h0.1 hse.valsLen, Nat.lt_of_lt_of_le h0.2 hse.valsLen⟩
    | LetTypeMismatch _ g e =>
      have h0 := h.1; rw [hk] at h0
      exact ⟨Nat.lt_of_lt_of_le h0.1 hse.valsLen, Nat.lt_of_lt_of_le h0.2 hse.valsLen⟩
    | AppTypeMismatch app fn_type arg_type =>
      have h0 := h.1; rw [hk] at h0
      exact ⟨h0.1.mono hse, h0.2.1.monoStore hse, Nat.lt_of_lt_of_le h0.2.2 hse.valsLen⟩

/-- Preservation predicate for mutual components that do not modify `en.t` or `en.d`. -/
def PreservesEngine (W : EvalWorld) (en en' : Kernel.nbe.Engine) : Prop :=
  SliceEngineWF W en' ∧ EngineExtends en en'

/-- Preservation predicate for loops that may advance `en.d` before the outer caller restores it. -/
def PreservesEngineAnyD (W : EvalWorld) (en en' : Kernel.nbe.Engine) : Prop :=
  SliceEngineWF W en' ∧ EngineExtendsAnyD en en'

/-- Decoded pair `(x, y)` packed into a `U64` key `x.val * 2^32 + y.val` in `conv`'s visited list. -/
def VisitedPairsEquiv (W : EvalWorld) (s : Kernel.nbe.Store)
    (visited : smallvec.SmallVec (Array U64 4#usize) U64) (x y : U32) : Prop :=
  ∀ key ∈ visited.data.val,
    ∀ a b : U32, key.val = a.val * 2 ^ 32 + b.val →
      StrongConvPost W s x y → StrongConvPost W s a b

/-! ### 4. Per-Component Specifications for the 53-Component Mutual Slice -/

/-! #### 4.1 Evaluation (5 components) -/

def EvalSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    StepOneEvalExpr W en.env e →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok v => EvalPost W en'.s env e v
      | .Err f => FailureWF W en'.env en'.s f

def EvalLeafSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    ((∃ l, W.nodes e.val = some (.«Sort» l)) ∨
     (∃ cname, W.nodes e.val = some (.Const cname none) ∧
       ∀ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d) →
         d.kind = .Axiom ∨ d.kind = .Opaque)) →
    NoFutureRefs W en.env e →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok v => EvalPost W en'.s env e v
      | .Err f => FailureWF W en'.env en'.s f

def EvalMemoSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    (∃ d b, W.nodes e.val = some (.Pi d b) ∧ StepOneEvalExpr W en.env e) →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok v => EvalPost W en'.s env e v
      | .Err f => FailureWF W en'.env en'.s f

def EvalMemoC2Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.eval_memo.closure_2 → Kernel.nbe.Engine →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.eval_memo.closure_2) en,
    let (env, e) := c
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    (∃ d b, W.nodes e.val = some (.Pi d b) ∧ StepOneEvalExpr W en.env e) →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok v => EvalPost W en'.s env e v
      | .Err f => FailureWF W en'.env en'.s f

def EvalCompoundSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en env e,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    (∃ d b, W.nodes e.val = some (.Pi d b) ∧ StepOneEvalExpr W en.env e) →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    ∀ r en', fn en env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok v => EvalPost W en'.s env e v
      | .Err f => FailureWF W en'.env en'.s f

/-! #### 4.2 WHNF and head reduction (5 components) -/

def WhnfSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok w => WhnfPost W en'.s v w
      | .Err f => FailureWF W en'.env en'.s f

def WhnfWalkSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok w => WhnfPost W en'.s v w
      | .Err f => FailureWF W en'.env en'.s f

def WhnfWalkLoop0Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      smallvec.SmallVec (Array Kernel.nbe.V 8#usize) Kernel.nbe.V →
      Kernel.env.Environment → Kernel.synthetic.Context →
      Result ((Kernel.nbe.Engine × Kernel.nbe.V ×
        smallvec.SmallVec (Array Kernel.nbe.V 8#usize) Kernel.nbe.V × U32) ⊕
        (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine))) : Prop :=
  ∀ en v cur trail envRef ctxRef,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    cur.val < en.s.vals.val.length →
    (∀ u ∈ trail.data.val, u.val < en.s.vals.val.length ∧ WhnfPost W en.s u cur) →
    ∀ res, fn en v cur trail envRef ctxRef = Result.ok res →
      match res with
      | Sum.inl (en', cur', trail', _) =>
        PreservesEngine W en en' ∧
        cur'.val < en'.s.vals.val.length ∧
        WhnfPost W en'.s cur cur' ∧
        (∀ u ∈ trail'.data.val, u.val < en'.s.vals.val.length ∧ WhnfPost W en'.s u cur')
      | Sum.inr (r, en') =>
        PreservesEngine W en en' ∧
        match r with
        | .Ok w => WhnfPost W en'.s cur w
        | .Err f => FailureWF W en'.env en'.s f

def StepSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Bool →
      Result (core.result.Result (Option Kernel.nbe.V) Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v whnfFlag,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', fn en v whnfFlag = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok (some w) => WhnfPost W en'.s v w
      | .Ok none => True
      | .Err f => FailureWF W en'.env en'.s f

def StepCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.step.closure → Kernel.nbe.Engine →
      Result (core.result.Result (Option Kernel.nbe.V) Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.step.closure) en,
    let (head, sp, v, _whnfFlag) := (c : Kernel.nbe.Head × U32 × Kernel.nbe.V × Bool)
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    slotVal en.s v = some (.Neutral head sp) →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok (some w) => WhnfPost W en'.s v w
      | .Ok none => True
      | .Err f => FailureWF W en'.env en'.s f

/-! #### 4.3 Binder, Pi, and constant-type operations (7 components) -/

def LamDomainSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    (∃ d env b, slotVal en.s v = some (.Pi d env b)) ∨
    (∃ dv env b, slotVal en.s v = some (.LamType dv env b)) →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok dv => DomainPost W en'.s v dv
      | .Err f => FailureWF W en'.env en'.s f

def TyValueSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Ty →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en t,
    SliceEngineWF W en →
    TyWF W en.env en.s t →
    ∀ r en', fn en t = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok v =>
        v.val < en'.s.vals.val.length ∧
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (T : Expr W'.ζ W'.ps.length n),
            CtxWFR W'.E W'.K Γ →
            TyRep W' s' Γ ρ t T →
            ∃ R, RepR W' s' Γ ρ v R ∧
              ∀ u, (W'.E[Γ] ⊢[W'.K] T : .sort u) → (W'.E[Γ] ⊢[W'.K] T ≡ R : .sort u)
      | .Err f => FailureWF W en'.env en'.s f

def TyPiSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Ty →
      Result (core.result.Result Kernel.nbe.Pi Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en t,
    SliceEngineWF W en →
    (match t with
     | .Value v => v.val < en.s.vals.val.length
     | .Term env e =>
       env.val < en.s.envs.val.length ∧ StepOneEvalExpr W en.env e ∧
       ¬ HasFree W.nodes e ∧ NoFutureRefs W en.env e) →
    ∀ r en', fn en t = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok pi =>
        (match pi with
         | .Term env d b =>
           env.val < en'.s.envs.val.length ∧
           StepOneEvalExpr W en'.env d ∧ StepOneEvalExpr W en'.env b ∧
           ¬ HasFree W.nodes d ∧ ¬ HasFree W.nodes b ∧
           NoFutureRefs W en'.env d ∧ NoFutureRefs W en'.env b
         | .Closure p env body =>
           p.val < en'.s.vals.val.length ∧ env.val < en'.s.envs.val.length ∧
           (∃ dom, slotVal en'.s p = some (.Pi dom env body))
         | .Value p =>
           p.val < en'.s.vals.val.length ∧
           ∃ dv env body, slotVal en'.s p = some (.LamType dv env body)) ∧
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (T : Expr W'.ζ W'.ps.length n) (u : Level W'.ps.length),
            CtxWFR W'.E W'.K Γ →
            TyRep W' s' Γ ρ t T →
            (W'.E[Γ] ⊢[W'.K] T : .sort u) →
            ∃ D B, PiRep W' s' Γ ρ pi D B ∧
              (W'.E[Γ] ⊢[W'.K] T ≡ .forallE D B : .sort u)
      | .Err f => FailureWF W en'.env en'.s f

def PiDomainSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Pi →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en pi,
    SliceEngineWF W en →
    (match pi with
     | .Term env d _ =>
       env.val < en.s.envs.val.length ∧ StepOneEvalExpr W en.env d ∧
       ¬ HasFree W.nodes d ∧ NoFutureRefs W en.env d
     | .Closure p _ _ =>
       p.val < en.s.vals.val.length ∧ ∃ dom env b, slotVal en.s p = some (.Pi dom env b)
     | .Value p =>
       p.val < en.s.vals.val.length ∧ ∃ dv env b, slotVal en.s p = some (.LamType dv env b)) →
    ∀ r en', fn en pi = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok dv =>
        dv.val < en'.s.vals.val.length ∧
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (D : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1)),
            CtxWFR W'.E W'.K Γ →
            PiRep W' s' Γ ρ pi D B →
            ∃ D', RepR W' s' Γ ρ dv D' ∧
              ∀ u, (W'.E[Γ] ⊢[W'.K] D : .sort u) → (W'.E[Γ] ⊢[W'.K] D ≡ D' : .sort u)
      | .Err f => FailureWF W en'.env en'.s f

def PiApplySpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Pi → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.Ty Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en pi a,
    SliceEngineWF W en →
    a.val < en.s.vals.val.length →
    (match pi with
     | .Term env _ b =>
       env.val < en.s.envs.val.length ∧ StepOneEvalExpr W en.env b ∧
       ¬ HasFree W.nodes b ∧ NoFutureRefs W en.env b
     | .Closure p env b =>
       p.val < en.s.vals.val.length ∧ env.val < en.s.envs.val.length ∧
       (∃ dom, slotVal en.s p = some (.Pi dom env b))
     | .Value p =>
       p.val < en.s.vals.val.length ∧
       (∃ dv env b, slotVal en.s p = some (.LamType dv env b) ∧
         (a = UNUSED_V → ¬ LooseIn W.nodes b 0) ∧
         (a ≠ UNUSED_V → ∃ lvl ty, slotVal en.s a = some (.Neutral (.Var lvl ty) 0#u32)))) →
    ∀ r en', fn en pi a = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok tyRes =>
        (match tyRes with
         | .Value v => v.val < en'.s.vals.val.length
         | .Term env' te =>
           env'.val < en'.s.envs.val.length ∧ StepOneEvalExpr W en'.env te ∧
           ¬ HasFree W.nodes te ∧ NoFutureRefs W en'.env te) ∧
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (D a' : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1))
            (u : Level W'.ps.length),
            CtxWFR W'.E W'.K Γ →
            PiRep W' s' Γ ρ pi D B →
            (W'.E[Γ] ⊢[W'.K] .forallE D B : .sort u) →
            (W'.E[Γ] ⊢[W'.K] a' : D) →
            (RepR W' s' Γ ρ a a' ∨
              (a = UNUSED_V ∧
                ((∀ b₁ b₂ : Expr W'.ζ W'.ps.length n,
                  B.subst (Subst.id.extend b₁) = B.subst (Subst.id.extend b₂)) ∨
                 ∃ p dv env body, pi = .Value p ∧
                   slotVal s' p = some (.LamType dv env body) ∧
                   ¬ LooseIn W'.nodes body 0))) →
            ∃ R, TyRep W' s' Γ ρ tyRes R ∧
              ∀ u', (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort u') →
                (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') ≡ R : .sort u')
      | .Err f => FailureWF W en'.env en'.s f

def InstantiateSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en p a,
    SliceEngineWF W en →
    p.val < en.s.vals.val.length →
    a.val < en.s.vals.val.length →
    ((∃ dom env body, slotVal en.s p = some (.Pi dom env body)) ∨
     (∃ dv env body, slotVal en.s p = some (.LamType dv env body) ∧
       (a = UNUSED_V → ¬ LooseIn W.nodes body 0) ∧
       (a ≠ UNUSED_V → ∃ lvl ty, slotVal en.s a = some (.Neutral (.Var lvl ty) 0#u32)))) →
    ∀ r en', fn en p a = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok res => InstPost W en'.s p a res
      | .Err f => FailureWF W en'.env en'.s f

def ConstTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → U32 → Kernel.nbe.List →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en cname lsIdx,
    SliceEngineWF W en →
    lsIdx = 0#u32 →
    ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cname = some occ) →
    ∀ r en', fn en cname lsIdx = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok vt => ConstTypePost W en'.s cname lsIdx vt
      | .Err f => FailureWF W en'.env en'.s f

/-! #### 4.4 Value typing and sort / proposition levels (11 components) -/

def ValueTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    (∀ cname lsIdx cls sp, slotVal en.s v = some (.Neutral (.Const cname lsIdx cls) sp) →
      lsIdx = 0#u32 ∧
      ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
        ∃ occ, W.B.resolve cname = some occ)) →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok vt => InferValPost W en'.s v vt
      | .Err f => FailureWF W en'.env en'.s f

def HeadTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.Head →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en h,
    SliceEngineWF W en →
    (match h with
     | .Var _ ty => ty.val < en.s.vals.val.length
     | .Const cname lsIdx .Opaque =>
       lsIdx = 0#u32 ∧
       ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
         ∃ occ, W.B.resolve cname = some occ)
     | _ => False) →
    ∀ r en', fn en h = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok vt =>
        vt.val < en'.s.vals.val.length ∧
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (e T : Expr W'.ζ W'.ps.length n),
            CtxWFR W'.E W'.K Γ →
            HeadRep W' s' Γ ρ h e →
            (W'.E[Γ] ⊢[W'.K] e : T) →
            ∃ T', RepR W' s' Γ ρ vt T' ∧ (W'.E[Γ] ⊢[W'.K] e : T')
      | .Err f => FailureWF W en'.env en'.s f

def SortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l => SortLevelPost W en'.s v l
      | .Err f => FailureWF W en'.env en'.s f

def SourceSortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v env source,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    env.val < en.s.envs.val.length →
    ∀ r en', fn en v env source = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l => SortLevelPost W en'.s v l
      | .Err f => FailureWF W en'.env en'.s f

def ValueSortLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v source,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    source.val < en.s.vals.val.length →
    ∀ r en', fn en v source = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l => SortLevelPost W en'.s v l
      | .Err f => FailureWF W en'.env en'.s f

def TypeLevelSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en ty,
    SliceEngineWF W en →
    ty.val < en.s.vals.val.length →
    ∀ r en', fn en ty = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l => TypeLevelPost W en'.s ty l
      | .Err f => FailureWF W en'.env en'.s f

def TypeLevelCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.type_level.closure → Kernel.nbe.Engine →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (ty : Kernel.nbe.V) en,
    SliceEngineWF W en →
    ty.val < en.s.vals.val.length →
    ∀ r en', fn ty en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l => TypeLevelPost W en'.s ty l
      | .Err f => FailureWF W en'.env en'.s f

def TypeLevelCCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.type_level.closure.closure → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (ty : Kernel.nbe.V) (en : Kernel.nbe.Engine) (x : Kernel.nbe.V),
    SliceEngineWF W en →
    ty.val < en.s.vals.val.length →
    x.val < en.s.vals.val.length →
    ((∃ d env b, slotVal en.s ty = some (.Pi d env b)) ∨
     (∃ dv env b, slotVal en.s ty = some (.LamType dv env b))) →
    (∃ lvl dty, slotVal en.s x = some (.Neutral (.Var lvl dty) 0#u32)) →
    ∀ r en', fn ty (en, x) = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l =>
        l.val < arenaLen en'.s.u.levels ∧
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (D a' : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1))
            (u uB : Level W'.ps.length),
            CtxWFR W'.E W'.K Γ →
            RepR W' s' Γ ρ ty (.forallE D B) →
            (W'.E[Γ] ⊢[W'.K] .forallE D B : .sort u) →
            (W'.E[Γ] ⊢[W'.K] a' : D) →
            RepR W' s' Γ ρ x a' →
            (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort uB) →
            ∃ u', UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l u' ∧
              (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort u')
      | .Err f => FailureWF W en'.env en'.s f

def IsPropTypeSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en ty,
    SliceEngineWF W en →
    ty.val < en.s.vals.val.length →
    ∀ r en', fn en ty = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → PropTypePost W en'.s ty
      | .Err f => FailureWF W en'.env en'.s f

def IsPropTypeCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.is_prop_type.closure → Kernel.nbe.Engine →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (ty : Kernel.nbe.V) en,
    SliceEngineWF W en →
    ty.val < en.s.vals.val.length →
    ∀ r en', fn ty en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → PropTypePost W en'.s ty
      | .Err f => FailureWF W en'.env en'.s f

def IsPropTypeCCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.is_prop_type.closure.closure → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (ty : Kernel.nbe.V) (en : Kernel.nbe.Engine) (x : Kernel.nbe.V),
    SliceEngineWF W en →
    ty.val < en.s.vals.val.length →
    x.val < en.s.vals.val.length →
    ((∃ d env b, slotVal en.s ty = some (.Pi d env b)) ∨
     (∃ dv env b, slotVal en.s ty = some (.LamType dv env b))) →
    (∃ lvl dty, slotVal en.s x = some (.Neutral (.Var lvl dty) 0#u32)) →
    ∀ r en', fn ty (en, x) = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b =>
        b = true →
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (D a' : Expr W'.ζ W'.ps.length n) (B : Expr W'.ζ W'.ps.length (n + 1))
            (u uB : Level W'.ps.length),
            CtxWFR W'.E W'.K Γ →
            RepR W' s' Γ ρ ty (.forallE D B) →
            (W'.E[Γ] ⊢[W'.K] .forallE D B : .sort u) →
            (W'.E[Γ] ⊢[W'.K] a' : D) →
            RepR W' s' Γ ρ x a' →
            (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort uB) →
            (W'.E[Γ] ⊢[W'.K] B.subst (Subst.id.extend a') : .sort .zero)
      | .Err f => FailureWF W en'.env en'.s f

/-! #### 4.5 Source inference and argument checking (7 components) -/

def InferSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en check env e,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    StepOneInferExpr W en.env e →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    StepOneEnvEntries W en.s env e →
    ∀ r en', fn en check env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok vt =>
        InferOnlyPost W en'.s env e vt ∧
        (check = true → InferFullPost W en'.s env e vt)
      | .Err f => FailureWF W en'.env en'.s f

def InferC2Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.infer.closure_2 → Kernel.nbe.Engine →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.infer.closure_2) en,
    let (check, key, e) := c
    SliceEngineWF W en →
    key.val < en.s.envs.val.length →
    StepOneInferExpr W en.env e →
    ((∃ f a, W.nodes e.val = some (.App f a)) ∨
     (∃ d b, W.nodes e.val = some (.Lam d b)) ∨
     (∃ d b, W.nodes e.val = some (.Pi d b))) →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    StepOneEnvEntries W en.s key e →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok vt =>
        InferOnlyPost W en'.s key e vt ∧
        (check = true → InferFullPost W en'.s key e vt)
      | .Err f => FailureWF W en'.env en'.s f

def InferCompoundSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en check env e,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    StepOneInferExpr W en.env e →
    ((∃ f a, W.nodes e.val = some (.App f a)) ∨
     (∃ d b, W.nodes e.val = some (.Lam d b)) ∨
     (∃ d b, W.nodes e.val = some (.Pi d b))) →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    StepOneEnvEntries W en.s env e →
    ∀ r en', fn en check env e = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok vt =>
        InferOnlyPost W en'.s env e vt ∧
        (check = true → InferFullPost W en'.s env e vt)
      | .Err f => FailureWF W en'.env en'.s f

def InferCompoundC2Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.infer_compound.closure_2 → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.infer_compound.closure_2) (en : Kernel.nbe.Engine) (x : Kernel.nbe.V),
    let (env, body) := c
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    x.val < en.s.vals.val.length →
    (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
    StepOneInferExpr W en.env body →
    ¬ HasFree W.nodes body →
    NoFutureRefs W en.env body →
    (∀ k sub get, EnvDenotes en.s env k sub get →
      ∀ j u, j ≠ 0 → LooseIn W.nodes body j → get (j - 1) = some u →
        ∃ lvl ty, slotVal en.s u = some (.Neutral (.Var lvl ty) 0#u32)) →
    ∀ r en', fn c (en, x) = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok bt =>
        ∃ inner, inner.val < en'.s.envs.val.length ∧
          (∀ k sub get, EnvDenotes en'.s env k sub get →
            ∃ getI, EnvDenotes en'.s inner (k + 1) sub getI ∧
              ∀ j, j < k + 1 → getI j = extendGet get x j) ∧
          InferOnlyPost W en'.s inner body bt ∧
          InferFullPost W en'.s inner body bt
      | .Err f => FailureWF W en'.env en'.s f

def InferCompoundC4Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.infer_compound.closure_4 → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result (core.result.Result U32 Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.infer_compound.closure_4) (en : Kernel.nbe.Engine) (x : Kernel.nbe.V),
    let (env, check, body) := c
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    x.val < en.s.vals.val.length →
    (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
    StepOneInferExpr W en.env body →
    ¬ HasFree W.nodes body →
    NoFutureRefs W en.env body →
    (∀ k sub get, EnvDenotes en.s env k sub get →
      ∀ j u, j ≠ 0 → LooseIn W.nodes body j → get (j - 1) = some u →
        ∃ lvl ty, slotVal en.s u = some (.Neutral (.Var lvl ty) 0#u32)) →
    ∀ r en', fn c (en, x) = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l2 =>
        l2.val < arenaLen en'.s.u.levels ∧
        ∃ inner, inner.val < en'.s.envs.val.length ∧
          (∀ k sub get, EnvDenotes en'.s env k sub get →
            ∃ getI, EnvDenotes en'.s inner (k + 1) sub getI ∧
              ∀ j, j < k + 1 → getI j = extendGet get x j) ∧
          (∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
            ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
              (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
              (b' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n),
              CtxWFR W'.E W'.K Γ →
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀
                (varTele k) (fun _ => none) body b' →
              EnvRepOn W' s' Γ ρ inner ps₀ hnd₀ k ls σ (LooseIn W'.nodes body) →
              (W'.E[Γ] ⊢[W'.K] (b'{ls}).subst σ : T) →
              ∃ u₂ : Level W'.ps.length,
                UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l2 u₂ ∧
                (W'.E[Γ] ⊢[W'.K] (b'{ls}).subst σ : .sort u₂)) ∧
          (check = true →
            ∀ W' s', WorldCompat W W' →
              W'.ps = W.ps → W'.unsafe_ = W.unsafe_ → W'.partial_ = W.partial_ →
              StoreExtends en'.s s' → StoreCore W' s' →
              ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
                (σ : Subst W'.ζ W'.ps.length k n),
                CtxWFR W'.E W'.K Γ →
                EnvRepOn W' s' Γ ρ inner W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes body) →
                EnvTypedOn W' Γ σ (LooseIn W'.nodes body) →
                ∃ (b' : Expr W'.ζ W'.ps.length k) (u₂ : Level W'.ps.length),
                  ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                    (varTele k) (fun _ => none) body b' ∧
                  UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l2 u₂ ∧
                  (W'.E[Γ] ⊢[W'.K] b'.subst σ : .sort u₂) ∧
                  (∀ b₂, ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                      (varTele k) (fun _ => none) body b₂ →
                    (W'.E[Γ] ⊢[W'.K] b'.subst σ ≡ b₂.subst σ : .sort u₂)))
      | .Err f => FailureWF W en'.env en'.s f

def CheckArgumentSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → U32 → Kernel.nbe.EnvId → U32 → Kernel.nbe.V →
      Kernel.nbe.Ty → Usize →
      Result (core.result.Result Unit Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en e env a dom fnType rem,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    dom.val < en.s.vals.val.length →
    TyWF W en.env en.s fnType →
    StepOneInferExpr W en.env a →
    ¬ HasFree W.nodes a →
    NoFutureRefs W en.env a →
    StepOneEnvEntries W en.s env a →
    ∀ r en', fn en e env a dom fnType rem = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok () =>
        ∀ W' s', WorldCompat W W' →
          W'.ps = W.ps → W'.unsafe_ = W.unsafe_ → W'.partial_ = W.partial_ →
          StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (σ : Subst W'.ζ W'.ps.length k n)
            (D : Expr W'.ζ W'.ps.length n) (u : Level W'.ps.length),
            CtxWFR W'.E W'.K Γ →
            EnvRepOn W' s' Γ ρ env W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes a) →
            EnvTypedOn W' Γ σ (LooseIn W'.nodes a) →
            RepR W' s' Γ ρ dom D →
            (W'.E[Γ] ⊢[W'.K] D : .sort u) →
            ∃ a' : Expr W'.ζ W'.ps.length k,
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                (varTele k) (fun _ => none) a a' ∧
              (W'.E[Γ] ⊢[W'.K] a'.subst σ : D) ∧
              (∀ a₂ : Expr W'.ζ W'.ps.length k,
                ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                  (varTele k) (fun _ => none) a a₂ →
                (W'.E[Γ] ⊢[W'.K] a'.subst σ ≡ a₂.subst σ : D))
      | .Err f => FailureWF W en'.env en'.s f

/-- Remaining slice elements in reverse-iteration order for `infer_compound_loop1`. -/
def remainingRevArgs
    (iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))) :
    List U32 :=
  (iter.iter.iter.slice.val.drop iter.iter.iter.i).reverse

/-- Build the left-associated `App` expression from a head `f` and an argument list `args`
in application order (`args = [a₁, ..., aₖ]` gives `App (... (App f a₁) ...) aₖ`). -/
def mkAppsFromArgs (W : EvalWorld) (f : U32) (args : List U32) (e : U32) : Prop :=
  match args with
  | [] => e = f
  | a :: rest => ∃ sub, W.nodes sub.val = some (.App f a) ∧ mkAppsFromArgs W sub rest e

def InferCompoundLoop1Spec (W : EvalWorld)
    (fn : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) →
      Kernel.nbe.Engine → Bool → Kernel.nbe.EnvId → U32 → U32 → Slice U32 →
      Kernel.nbe.EnvId → Usize → Kernel.nbe.Ty → U32 → Kernel.env.Environment →
      Kernel.synthetic.Context → Slice U32 → Slice Kernel.expr_ast.Node → Slice Kernel.scope_backend.Meta →
      Kernel.env.Environment → Kernel.synthetic.Context →
      Result (Sum (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine)
        (core.result.Result Kernel.nbe.V Kernel.nbe.Failure × Kernel.nbe.Engine))) : Prop :=
  ∀ iter en check env e head args head_env args_len t i env1 ctx1 args1 nodes1 meta1 env2 ctx2,
    SliceEngineWF W en →
    env.val < en.s.envs.val.length →
    (match t with
     | .Value v => v.val < en.s.vals.val.length
     | .Term envT te =>
       envT.val < en.s.envs.val.length ∧ StepOneEvalExpr W en.env te ∧
       ¬ HasFree W.nodes te ∧ NoFutureRefs W en.env te) →
    (∀ s' d, StoreExtends en.s s' → EnvRigidsBelow s' d env →
      match t with
      | .Value v => ValRigidsBelow s' d v
      | .Term envT _ => EnvRigidsBelow s' d envT) →
    (∀ a ∈ remainingRevArgs iter,
      StepOneInferExpr W en.env a ∧ StepOneEvalExpr W en.env a ∧
      ¬ HasFree W.nodes a ∧ NoFutureRefs W en.env a ∧
      StepOneEnvEntries W en.s env a) →
    ∀ (fCur : U32),
      mkAppsFromArgs W fCur (remainingRevArgs iter) e →
      (∀ W' s', WorldCompat W W' → StoreExtends en.s s' → StoreCore W' s' →
        ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
          (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat)
          (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
          (f' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n),
          CtxWFR W'.E W'.K Γ →
          ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀
            (varTele k) (fun _ => none) fCur f' →
          EnvRepOn W' s' Γ ρ env ps₀ hnd₀ k ls σ (LooseIn W'.nodes fCur) →
          (W'.E[Γ] ⊢[W'.K] (f'{ls}).subst σ : T) →
          ∃ T' : Expr W'.ζ W'.ps.length n,
            TyRep W' s' Γ ρ t T' ∧ (W'.E[Γ] ⊢[W'.K] (f'{ls}).subst σ : T')) →
      (check = true →
        ∀ W' s', WorldCompat W W' →
          W'.ps = W.ps → W'.unsafe_ = W.unsafe_ → W'.partial_ = W.partial_ →
          StoreExtends en.s s' → StoreCore W' s' →
          ∀ {n k : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (σ : Subst W'.ζ W'.ps.length k n),
            CtxWFR W'.E W'.K Γ →
            EnvRepOn W' s' Γ ρ env W'.ps W'.hnodup k Level.param σ (LooseIn W'.nodes fCur) →
            EnvTypedOn W' Γ σ (LooseIn W'.nodes fCur) →
            ∃ (f' : Expr W'.ζ W'.ps.length k) (T' : Expr W'.ζ W'.ps.length n),
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                (varTele k) (fun _ => none) fCur f' ∧
              TyRep W' s' Γ ρ t T' ∧
              (W'.E[Γ] ⊢[W'.K] f'.subst σ : T') ∧
              (∀ f₂ : Expr W'.ζ W'.ps.length k,
                ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels W'.ps W'.hnodup
                  (varTele k) (fun _ => none) fCur f₂ →
                (W'.E[Γ] ⊢[W'.K] f'.subst σ ≡ f₂.subst σ : T'))) →
      ∀ res, fn iter en check env e head args head_env args_len t i env1 ctx1 args1 nodes1 meta1 env2 ctx2 = Result.ok res →
        match res with
        | Sum.inl (r, en') | Sum.inr (r, en') =>
          PreservesEngine W en en' ∧
          match r with
          | .Ok vt =>
            InferOnlyPost W en'.s env e vt ∧
            (check = true → InferFullPost W en'.s env e vt)
          | .Err f => FailureWF W en'.env en'.s f

/-! #### 4.6 Conversion (18 components — no `x = y`, covers `conv`, `conv_step`, `conv_pis`, `conv_cold`) -/

def ConvTypesSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def ConvSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def ConvLoop0Spec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V → Kernel.nbe.V → Kernel.nbe.V →
      smallvec.SmallVec (Array U64 4#usize) U64 → Usize → Kernel.env.Environment →
      Kernel.synthetic.Context →
      Result ((Kernel.nbe.Engine × Kernel.nbe.V × Kernel.nbe.V ×
        smallvec.SmallVec (Array U64 4#usize) U64 × Bool) ⊕
        (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine))) : Prop :=
  ∀ en x0 y0 x y visited eager env0 ctx0,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    VisitedPairsEquiv W en.s visited x y →
    ∀ res, fn en x0 y0 x y visited eager env0 ctx0 = Result.ok res →
      match res with
      | Sum.inl (en', _x', _y', visited', verdict) =>
        PreservesEngine W en en' ∧
        (verdict = true →
          StrongConvPost W en'.s x y ∧
          ∀ key ∈ visited'.data.val, ∀ a b : U32,
            key.val = a.val * 2 ^ 32 + b.val → StrongConvPost W en'.s a b)
      | Sum.inr (r, en') =>
        PreservesEngine W en en' ∧
        match r with
        | .Ok b => b = true → StrongConvPost W en'.s x y
        | .Err f => FailureWF W en'.env en'.s f

def ConvCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.conv.closure → Kernel.nbe.Engine →
      Result (core.result.Result Kernel.nbe.Step Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.conv.closure) en,
    let (x, y) := c
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn c en = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok (.Done true) => StrongConvPost W en'.s x y
      | .Ok (.Done false) => True
      | .Ok (.Next a b) =>
        a.val < en'.s.vals.val.length ∧ b.val < en'.s.vals.val.length ∧
        (StrongConvPost W en'.s a b → StrongConvPost W en'.s x y)
      | .Err f => FailureWF W en'.env en'.s f

def ConvStepSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.Step Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok (.Done true) => StrongConvPost W en'.s x y
      | .Ok (.Done false) => True
      | .Ok (.Next a b) =>
        a.val < en'.s.vals.val.length ∧ b.val < en'.s.vals.val.length ∧
        (StrongConvPost W en'.s a b → StrongConvPost W en'.s x y)
      | .Err f => FailureWF W en'.env en'.s f

def ConvPisSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ((∃ d e b, slotVal en.s x = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s x = some (.LamType d e b))) →
    ((∃ d e b, slotVal en.s y = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s y = some (.LamType d e b))) →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def ConvPisCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.conv_pis.closure → Unit →
      Result (core.result.Result Bool Kernel.nbe.Failure ×
        Kernel.nbe.Engine.conv_pis.closure ×
        (Kernel.nbe.Engine.conv_pis.closure → Kernel.nbe.Engine.conv_pis.closure) ×
        (Kernel.nbe.Engine.conv_pis.closure → Kernel.nbe.Engine.conv_pis.closure) ×
        (Kernel.nbe.Engine.conv_pis.closure → Kernel.nbe.Engine.conv_pis.closure))) : Prop :=
  ∀ (c : Kernel.nbe.Engine.conv_pis.closure),
    let (x, y, en, _savedD) := c
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ((∃ d e b, slotVal en.s x = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s x = some (.LamType d e b))) →
    ((∃ d e b, slotVal en.s y = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s y = some (.LamType d e b))) →
    ∀ r c' b1 b2 b3, fn c () = Result.ok (r, c', b1, b2, b3) →
      let (_, _, en', _) := c'
      PreservesEngineAnyD W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def ConvPisCLoopSpec (W : EvalWorld)
    (fn : Kernel.nbe.V → Kernel.nbe.V → Kernel.nbe.Engine → U32 →
      Result (core.result.Result Bool Kernel.nbe.Failure ×
        Kernel.nbe.V × Kernel.nbe.V × Kernel.nbe.Engine)) : Prop :=
  ∀ x y en savedD,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ((∃ d e b, slotVal en.s x = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s x = some (.LamType d e b))) →
    ((∃ d e b, slotVal en.s y = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s y = some (.LamType d e b))) →
    ∀ r x' y' en', fn x y en savedD = Result.ok (r, x', y', en') →
      PreservesEngineAnyD W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def ConvSpinesSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    (∃ hx spx, slotVal en.s x = some (.Neutral hx spx)) →
    (∃ hy spy, slotVal en.s y = some (.Neutral hy spy)) →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b =>
        b = true →
        ∀ W' s', WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ : Ctx W'.ζ W'.ps.length 0 n) (ρ : Nat → Option (Var n))
            (hx hy : Kernel.nbe.Head) (spx spy : U32) (h' : Expr W'.ζ W'.ps.length n),
            slotVal s' x = some (.Neutral hx spx) →
            slotVal s' y = some (.Neutral hy spy) →
            HeadRep W' s' Γ ρ hx h' → HeadRep W' s' Γ ρ hy h' →
            ∀ (e₁ e₂ T₁ T₂ : Expr W'.ζ W'.ps.length n),
              CtxWFR W'.E W'.K Γ →
              RepR W' s' Γ ρ x e₁ → RepR W' s' Γ ρ y e₂ →
              (W'.E[Γ] ⊢[W'.K] e₁ : T₁) → (W'.E[Γ] ⊢[W'.K] e₂ : T₂) →
              (W'.E[Γ] ⊢[W'.K] e₁ ≡ e₂ : T₁)
      | .Err f => FailureWF W en'.env en'.s f

def ConvColdSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Kernel.nbe.Step Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok (.Done true) => StrongConvPost W en'.s x y
      | .Ok (.Done false) => True
      | .Ok (.Next a b) =>
        a.val < en'.s.vals.val.length ∧ b.val < en'.s.vals.val.length ∧
        (StrongConvPost W en'.s a b → StrongConvPost W en'.s x y)
      | .Err f => FailureWF W en'.env en'.s f

def ProofIrrelevantSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result (Option Bool) Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok o => o = some true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def StaticProofSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V →
      Result (core.result.Result (Option Bool) Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', fn en v = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok _ => True
      | .Err f => FailureWF W en'.env en'.s f

def SignatureSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → U32 →
      Result (core.result.Result Kernel.nbe.Signature Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en cname,
    SliceEngineWF W en →
    ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cname = some occ) →
    ∀ r en', fn en cname = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok _ => True
      | .Err f => FailureWF W en'.env en'.s f

def DeclaredSignatureSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → U32 →
      Result (core.result.Result Kernel.nbe.Signature Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en cname,
    SliceEngineWF W en →
    ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cname = some occ) →
    ∀ r en', fn en cname = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok _ => True
      | .Err f => FailureWF W en'.env en'.s f

def TelescopeSignatureSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → U32 →
      Result (core.result.Result Kernel.nbe.Signature Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en t k,
    SliceEngineWF W en →
    t.val < en.s.vals.val.length →
    ∀ r en', fn en t k = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok _ => True
      | .Err f => FailureWF W en'.env en'.s f

def TelescopeSignatureCSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine.telescope_signature.closure → (Kernel.nbe.Engine × Kernel.nbe.V) →
      Result (core.result.Result Kernel.nbe.Signature Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ (c : Kernel.nbe.Engine.telescope_signature.closure) (en : Kernel.nbe.Engine) (x : Kernel.nbe.V),
    let (w, _k) := c
    SliceEngineWF W en →
    w.val < en.s.vals.val.length →
    x.val < en.s.vals.val.length →
    ((∃ d e b, slotVal en.s w = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s w = some (.LamType d e b))) →
    (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
    ∀ r en', fn c (en, x) = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok _ => True
      | .Err f => FailureWF W en'.env en'.s f

def ConvStructureEtaSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

def ConvUnitSpec (W : EvalWorld)
    (fn : Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result (core.result.Result Bool Kernel.nbe.Failure × Kernel.nbe.Engine)) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', fn en x y = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → StrongConvPost W en'.s x y
      | .Err f => FailureWF W en'.env en'.s f

/-! ### 5. Joint 53-Component Mutual Contract and Automatic Admissibility -/

structure StepOneContract (W : EvalWorld) (x : MutualTuple) : Prop where
  -- Evaluation (5)
  eval : EvalSpec W (proj_eval x)
  eval_leaf : EvalLeafSpec W (proj_eval_leaf x)
  eval_memo : EvalMemoSpec W (proj_eval_memo x)
  eval_memo_c2 : EvalMemoC2Spec W (proj_eval_memo_c2 x)
  eval_compound : EvalCompoundSpec W (proj_eval_compound x)
  -- WHNF (5)
  whnf : WhnfSpec W (proj_whnf x)
  whnf_walk : WhnfWalkSpec W (proj_whnf_walk x)
  whnf_walk_loop0 : WhnfWalkLoop0Spec W (proj_whnf_walk_loop0 x)
  step : StepSpec W (proj_step x)
  step_c : StepCSpec W (proj_step_c x)
  -- Binder / Pi / constant type (7)
  lam_domain : LamDomainSpec W (proj_lam_domain x)
  pi_domain : PiDomainSpec W (proj_pi_domain x)
  ty_pi : TyPiSpec W (proj_ty_pi x)
  ty_value : TyValueSpec W (proj_ty_value x)
  pi_apply : PiApplySpec W (proj_pi_apply x)
  instantiate : InstantiateSpec W (proj_instantiate x)
  const_type : ConstTypeSpec W (proj_const_type x)
  -- Value typing & sort/prop levels (11)
  value_type : ValueTypeSpec W (proj_value_type x)
  head_type : HeadTypeSpec W (proj_head_type x)
  source_sort_level : SourceSortLevelSpec W (proj_source_sort_level x)
  sort_level : SortLevelSpec W (proj_sort_level x)
  value_sort_level : ValueSortLevelSpec W (proj_value_sort_level x)
  type_level : TypeLevelSpec W (proj_type_level x)
  type_level_c : TypeLevelCSpec W (proj_type_level_c x)
  type_level_cc : TypeLevelCCSpec W (proj_type_level_cc x)
  is_prop_type : IsPropTypeSpec W (proj_is_prop_type x)
  is_prop_type_c : IsPropTypeCSpec W (proj_is_prop_type_c x)
  is_prop_type_cc : IsPropTypeCCSpec W (proj_is_prop_type_cc x)
  -- Inference (7)
  infer : InferSpec W (proj_infer x)
  infer_c2 : InferC2Spec W (proj_infer_c2 x)
  infer_compound : InferCompoundSpec W (proj_infer_compound x)
  infer_compound_loop1 : InferCompoundLoop1Spec W (proj_infer_compound_loop1 x)
  infer_compound_c2 : InferCompoundC2Spec W (proj_infer_compound_c2 x)
  infer_compound_c4 : InferCompoundC4Spec W (proj_infer_compound_c4 x)
  check_argument : CheckArgumentSpec W (proj_check_argument x)
  -- Conversion (18)
  conv_types : ConvTypesSpec W (proj_conv_types x)
  conv : ConvSpec W (proj_conv x)
  conv_loop0 : ConvLoop0Spec W (proj_conv_loop0 x)
  conv_c : ConvCSpec W (proj_conv_c x)
  conv_step : ConvStepSpec W (proj_conv_step x)
  conv_pis : ConvPisSpec W (proj_conv_pis x)
  conv_pis_c : ConvPisCSpec W (proj_conv_pis_c x)
  conv_pis_c_loop : ConvPisCLoopSpec W (proj_conv_pis_c_loop x)
  conv_spines : ConvSpinesSpec W (proj_conv_spines x)
  conv_cold : ConvColdSpec W (proj_conv_cold x)
  proof_irrelevant : ProofIrrelevantSpec W (proj_proof_irrelevant x)
  static_proof : StaticProofSpec W (proj_static_proof x)
  signature : SignatureSpec W (proj_signature x)
  declared_signature : DeclaredSignatureSpec W (proj_declared_signature x)
  telescope_signature : TelescopeSignatureSpec W (proj_telescope_signature x)
  telescope_signature_c : TelescopeSignatureCSpec W (proj_telescope_signature_c x)
  conv_structure_eta : ConvStructureEtaSpec W (proj_conv_structure_eta x)
  conv_unit : ConvUnitSpec W (proj_conv_unit x)

/-- Automatic CCPO admissibility of all 53 fields of `StepOneContract W`. -/
theorem admissible_StepOneContract (W : EvalWorld) :
    @Lean.Order.admissible MutualTuple instCCPO_mutual (StepOneContract W) := by
  admissible_struct

/-! ### 6. Outside-Mutual Checker Specifications and `CheckDecl` → `StepDecl` Bridge -/

/-- Lemma 6 postcondition for `check_telescope` / `check_decl_type`. -/
def CheckTelescopePost (W : EvalWorld) (s : Kernel.nbe.Store) (ty l : U32) : Prop :=
  l.val < arenaLen s.u.levels ∧
  ∃ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
    UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u ∧
    TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) ty ty' (.sort u)

/-- Lemma 6 postcondition for `check_value` / `check_decl_value` returning `Ok true`. -/
def CheckValuePost (W : EvalWorld) (value ty : U32) : Prop :=
  ∀ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
    TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) ty ty' (.sort u) →
    ∃ v' : Expr W.ζ W.ps.length 0,
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) value v' ty'

/-- Top-level postcondition for `check.check_declaration` returning `Ok ()` in world `W`
(declaring predecessor). -/
def CheckDeclPost (W : EvalWorld) (d : Kernel.env.Decl) (value : Option U32)
    (thm : Bool) : Prop :=
  ∃ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
    TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) d.ty ty' (.sort u) ∧
    (thm = true → u = .zero) ∧
    (∀ val, value = some val →
      ∃ v' : Expr W.ζ W.ps.length 0,
        TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) val v' ty')

/-- Specification of `nbe.Engine.new`: initializes a well-formed `Engine` from a valid `Store`
and `Terms` under world `W`. -/
def EngineNewSpec (W : EvalWorld) : Prop :=
  ∀ t nodes «meta» env context store params unsafe_ partial_,
    StoreInv W store →
    SliceStore W env store →
    EnvDeclSound W env →
    StepOneEnvDecls W env →
    InMemoryArenaWF t.scope.nodes →
    InMemoryArenaWF t.scope.meta →
    arenaLen t.scope.nodes = arenaLen t.scope.meta →
    (∀ b, nodes = some b → b.flat = none ∧ ∀ i, i < b.values.val.length → b.values.val[i]? = W.nodes i) →
    (∀ b, «meta» = some b → b.flat = none ∧ ∀ i, i < b.values.val.length → b.values.val[i]? = W.meta i) →
    (∀ i, arenaCell t.scope.nodes i = W.nodes i) →
    (∀ i, arenaCell t.scope.meta i = W.meta i) →
    LevelArenaWF t.u.levels →
    (∀ i, arenaCell t.u.levels i = W.srcLevels i) →
    NodesLevelsWF t →
    MetaWF W →
    params.val = W.ps →
    unsafe_ = W.unsafe_ →
    partial_ = W.partial_ →
    ∀ en, Kernel.nbe.Engine.new t nodes «meta» env context store params unsafe_ partial_ = Result.ok en →
      SliceEngineWF W en ∧ StoreExtends store en.s ∧ en.t = t ∧ en.env = env ∧ en.d = 0#u32

/-- Specification of `nbe.Engine.limit_recursion`: preserves `SliceEngineWF` and extends store. -/
def LimitRecursionSpec (W : EvalWorld) : Prop :=
  ∀ en maxRec en',
    SliceEngineWF W en →
    Kernel.nbe.Engine.limit_recursion en maxRec = Result.ok en' →
      SliceEngineWF W en' ∧ StoreExtends en.s en'.s ∧ en'.t = en.t ∧ en'.env = en.env ∧ en'.d = en.d

/-- Specification of `nbe.Engine.check_constant`. -/
def CheckConstantSpec (W : EvalWorld) : Prop :=
  ∀ en cname lsIdx,
    SliceEngineWF W en →
    lsIdx.val < en.s.lists.val.length →
    ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cname = some occ) →
    ∀ r en', Kernel.nbe.Engine.check_constant en cname lsIdx = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      (r = .Ok () → ConstCheckPost W en'.s cname lsIdx)

/-- Specification of `nbe.Engine.subst_root`. -/
def SubstRootSpec (W : EvalWorld) : Prop :=
  ∀ en cname lsIdx,
    SliceEngineWF W en →
    lsIdx = 0#u32 →
    ((∃ d, Kernel.env.Environment.get en.env cname = Result.ok (core.result.Result.Ok d)) →
      ∃ occ, W.B.resolve cname = some occ) →
    ∀ r en', Kernel.nbe.Engine.subst_root en cname lsIdx = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok rootId => rootId = ROOT_ENV
      | .Err _ => True

/-- Specification of `nbe.Engine.level_eq`. -/
def LevelEqSpec (W : EvalWorld) : Prop :=
  ∀ en a b,
    SliceEngineWF W en →
    a.val < arenaLen en.s.u.levels →
    b.val < arenaLen en.s.u.levels →
    ∀ res en', Kernel.nbe.Engine.level_eq en a b = Result.ok (res, en') →
      PreservesEngine W en en' ∧
      (res = true →
        ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
          UnivDenotes (arenaCell en'.s.u.levels) ps' hnd' a u₁ →
          UnivDenotes (arenaCell en'.s.u.levels) ps' hnd' b u₂ →
          u₁ = u₂)

/-- Specification of `nbe.Engine.is_level_zero`. -/
def IsLevelZeroSpec (W : EvalWorld) : Prop :=
  ∀ en l,
    SliceEngineWF W en →
    l.val < arenaLen en.s.u.levels →
    ∀ res en', Kernel.nbe.Engine.is_level_zero en l = Result.ok (res, en') →
      PreservesEngine W en en' ∧
      (res = true →
        ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u : Level ps'.length),
          UnivDenotes (arenaCell en'.s.u.levels) ps' hnd' l u →
          u = .zero)

/-- Specification of `nbe.Engine.eval_term`. -/
def EvalTermSpec (W : EvalWorld) : Prop :=
  ∀ en e,
    SliceEngineWF W en →
    StepOneEvalExpr W en.env e →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    ∀ r en', Kernel.nbe.Engine.eval_term en e = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      match r with
      | .Ok v => en'.t = en.t ∧ EvalPost W en'.s ROOT_ENV e v
      | .Err _ => True

/-- Specification of `nbe.Engine.infer_term`. -/
def InferTermSpec (W : EvalWorld) : Prop :=
  ∀ en check e,
    SliceEngineWF W en →
    StepOneInferExpr W en.env e →
    ¬ HasFree W.nodes e →
    NoFutureRefs W en.env e →
    (∀ i, ¬ LooseIn W.nodes e i) →
    ∀ r en', Kernel.nbe.Engine.infer_term en check e = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      match r with
      | .Ok vt =>
        en'.t = en.t ∧
        InferOnlyPost W en'.s ROOT_ENV e vt ∧
        (check = true → InferFullPost W en'.s ROOT_ENV e vt)
      | .Err _ => True

/-- Specification of `nbe.Engine.types_agree`. -/
def TypesAgreeSpec (W : EvalWorld) : Prop :=
  ∀ en x y,
    SliceEngineWF W en →
    x.val < en.s.vals.val.length →
    y.val < en.s.vals.val.length →
    ∀ r en', Kernel.nbe.Engine.types_agree en x y = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      match r with
      | .Ok b => en'.t = en.t ∧ (b = true → StrongConvPost W en'.s x y)
      | .Err _ => True

/-- Preservation specification of `nbe.Engine.quote` (extends `en.t` monotonically and preserves
`SliceEngineWF` / `StoreExtends` on both `Ok` and `Err`). -/
def QuoteSpec (W : EvalWorld) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', Kernel.nbe.Engine.quote en v = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
      SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      (∀ f, r = .Err f → FailureWF W' en'.env en'.s f)

/-- Preservation specification of `nbe.Engine.quote_body`. -/
def QuoteBodySpec (W : EvalWorld) : Prop :=
  ∀ en v x,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    x.val < en.s.vals.val.length →
    ((∃ d e b, slotVal en.s v = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s v = some (.LamType d e b))) →
    (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
    ∀ r en', Kernel.nbe.Engine.quote_body en v x = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
      SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      (∀ f, r = .Err f → FailureWF W' en'.env en'.s f)

/-- Preservation specification of `nbe.Engine.read_back` (used on the `check.rs:94` mismatch path). -/
def ReadBackSpec (W : EvalWorld) : Prop :=
  ∀ en v,
    SliceEngineWF W en →
    v.val < en.s.vals.val.length →
    ∀ r en', Kernel.nbe.Engine.read_back en v = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s

/-- Specification of `nbe.Engine.check_telescope` (including the `nbe.rs:5514` retry arm). -/
def CheckTelescopeSpec (W : EvalWorld) : Prop :=
  ∀ en ty,
    SliceEngineWF W en →
    StepOneEvalExpr W en.env ty →
    StepOneInferExpr W en.env ty →
    ¬ HasFree W.nodes ty →
    NoFutureRefs W en.env ty →
    (∀ i, ¬ LooseIn W.nodes ty i) →
    ∀ r en', Kernel.nbe.Engine.check_telescope en ty = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok l => CheckTelescopePost W en'.s ty l
      | .Err f => FailureWF W en'.env en'.s f

/-- Specification of `nbe.Engine.check_decl_type`. -/
def CheckDeclTypeSpec (W : EvalWorld) : Prop :=
  ∀ en ty,
    SliceEngineWF W en →
    StepOneEvalExpr W en.env ty →
    StepOneInferExpr W en.env ty →
    ¬ HasFree W.nodes ty →
    NoFutureRefs W en.env ty →
    (∀ i, ¬ LooseIn W.nodes ty i) →
    ∀ r en', Kernel.nbe.Engine.check_decl_type en ty = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      match r with
      | .Ok l => en'.t = en.t ∧ CheckTelescopePost W en'.s ty l
      | .Err _ => True

/-- Specification of `nbe.Engine.check_value`. -/
def CheckValueSpec (W : EvalWorld) : Prop :=
  ∀ en value ty,
    SliceEngineWF W en →
    StepOneInferExpr W en.env value →
    StepOneEvalExpr W en.env ty →
    ¬ HasFree W.nodes value →
    ¬ HasFree W.nodes ty →
    NoFutureRefs W en.env value →
    NoFutureRefs W en.env ty →
    (∀ i, ¬ LooseIn W.nodes value i) →
    (∀ i, ¬ LooseIn W.nodes ty i) →
    ∀ r en', Kernel.nbe.Engine.check_value en value ty = Result.ok (r, en') →
      PreservesEngine W en en' ∧
      match r with
      | .Ok b => b = true → CheckValuePost W value ty
      | .Err f => FailureWF W en'.env en'.s f

/-- Specification of `nbe.Engine.check_decl_value`. -/
def CheckDeclValueSpec (W : EvalWorld) : Prop :=
  ∀ en value ty,
    SliceEngineWF W en →
    StepOneInferExpr W en.env value →
    StepOneEvalExpr W en.env ty →
    ¬ HasFree W.nodes value →
    ¬ HasFree W.nodes ty →
    NoFutureRefs W en.env value →
    NoFutureRefs W en.env ty →
    (∀ i, ¬ LooseIn W.nodes value i) →
    (∀ i, ¬ LooseIn W.nodes ty i) →
    ∀ r en', Kernel.nbe.Engine.check_decl_value en value ty = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      match r with
      | .Ok b => en'.t = en.t ∧ (b = true → CheckValuePost W value ty)
      | .Err _ => True

/-- Specification of `check.check_typed` (including the `check.rs:85–90` retry arm and the
`check.rs:92–94` `read_back` mismatch-diagnostic path). -/
def CheckTypedSpec (W : EvalWorld) : Prop :=
  ∀ en d value thm,
    SliceEngineWF W en →
    StepOneEvalExpr W en.env d.ty →
    StepOneInferExpr W en.env d.ty →
    ¬ HasFree W.nodes d.ty →
    NoFutureRefs W en.env d.ty →
    (∀ i, ¬ LooseIn W.nodes d.ty i) →
    (∀ val, value = some val →
      StepOneInferExpr W en.env val ∧ ¬ HasFree W.nodes val ∧
      NoFutureRefs W en.env val ∧ ∀ i, ¬ LooseIn W.nodes val i) →
    ∀ r en', Kernel.check.check_typed en d value thm = Result.ok (r, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      (r = .Ok () → CheckDeclPost W d value thm)

/-- Top-level specification of `check.check_declaration`: preserves `StoreExtends`,
`TermsPrefixStable` (including across `error.attach` at `check.rs:43`), `InMemoryArenaWF`,
`LevelArenaWF`, `MetaWF`, `StoreInv`, and `SliceStore` in `W.withArenas t'` on every returning
outcome (`Ok` and `Err`), and produces `CheckDeclPost` on `Ok ()`. -/
def CheckDeclSpec (W : EvalWorld) : Prop :=
  ∀ t env context store d value thm limits,
    StoreInv W store →
    SliceStore W env store →
    EnvDeclSound W env →
    StepOneEnvDecls W env →
    InMemoryArenaWF t.scope.nodes →
    InMemoryArenaWF t.scope.meta →
    arenaLen t.scope.nodes = arenaLen t.scope.meta →
    (∀ i, arenaCell t.scope.nodes i = W.nodes i) →
    (∀ i, arenaCell t.scope.meta i = W.meta i) →
    LevelArenaWF t.u.levels →
    (∀ i, arenaCell t.u.levels i = W.srcLevels i) →
    NodesLevelsWF t →
    MetaWF W →
    d.params.val = W.ps →
    d.unsafe_ = W.unsafe_ →
    d.partial = W.partial_ →
    StepOneEvalExpr W env d.ty →
    StepOneInferExpr W env d.ty →
    ¬ HasFree W.nodes d.ty →
    NoFutureRefs W env d.ty →
    (∀ i, ¬ LooseIn W.nodes d.ty i) →
    (∀ val, value = some val →
      StepOneInferExpr W env val ∧ ¬ HasFree W.nodes val ∧
      NoFutureRefs W env val ∧ ∀ i, ¬ LooseIn W.nodes val i) →
    ∀ t' store' r,
      Kernel.check.check_declaration t env context store d value thm limits = Result.ok (t', store', r) →
        let W' := W.withArenas t'
        TermsPrefixStable t t' ∧
        InMemoryArenaWF t'.scope.nodes ∧
        InMemoryArenaWF t'.scope.meta ∧
        arenaLen t'.scope.nodes = arenaLen t'.scope.meta ∧
        LevelArenaWF t'.u.levels ∧
        NodesLevelsWF t' ∧
        MetaWF W' ∧
        StoreExtends store store' ∧
        StoreInv W' store' ∧
        SliceStore W' env store' ∧
        (r = .Ok () → CheckDeclPost W d value thm)

/-- Bridge from `CheckDeclPost` to the `TypedRead` and typing premises of `StepDeclCore`
(`LeapRefinement/EndStatement/Realizes.lean:1476–1525`). Caller supplies the declaring
predecessor world (`W.K = .all`, `W.unsafe_ = false`, `W.partial_ = false`, `d.params.val.Nodup`,
`BindingTableAt h scope₀ W.B`, agreement of `W.nodes`/`W.srcLevels` with `captured.preArenas`,
and `InstalledSigMatches`/`ExprTreeEq`). -/
theorem CheckDeclPost.toStepDeclReads
    {W : EvalWorld} {d : Kernel.env.Decl} {value : Option U32} {thm : Bool}
    (hpost : CheckDeclPost W d value thm) :
    ∃ (A : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
      TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) d.ty A (.sort u) ∧
      (W.E[.nil] ⊢[W.K] A : .sort u) ∧
      (thm = true → u = .zero) ∧
      (∀ val, value = some val →
        ∃ v : Expr W.ζ W.ps.length 0,
          TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) val v A ∧
          (W.E[.nil] ⊢[W.K] v : A)) := by
  have hsub : (Fin.elim0 : Subst W.ζ W.ps.length 0 0) = Subst.id := funext fun x => x.elim0
  rcases hpost with ⟨A, u, hty, hthm, hval⟩
  have hA : W.E[.nil] ⊢[W.K] A : .sort u := by
    have h := hty.2.1
    simp only [LocalTele.toCtx, LocalTele.letSubst, hsub, Expr.subst_id] at h
    exact h
  refine ⟨A, u, hty, hA, hthm, fun val hv => ?_⟩
  rcases hval val hv with ⟨v, htr⟩
  have hv' : W.E[.nil] ⊢[W.K] v : A := by
    have h := htr.2.1
    simp only [LocalTele.toCtx, LocalTele.letSubst, hsub, Expr.subst_id] at h
    exact h
  exact ⟨v, htr, hv'⟩

end Probe
