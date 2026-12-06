import Layered.Check.Scoping
import Layered.MutualFixpoint

/-!
# Quoting under the Engine Invariant (`nbe.rs`: `quote`, `quote_body`)

`Engine::quote` reads a value back into the term store. It interleaves engine calls (`lam_domain`,
`fresh`, `apply`, `instantiate`) with term store writes (`Terms::node`, `Terms::app`,
`Terms::constant`, `export_level`). Every engine call runs in the world of the engine at that point,
and every write moves `Inv` forward to the world of the written engine (`Inv.node_step`,
`Inv.level_step`). Quoting a value that reads in the current frame keeps `Inv` in the engine's own
world and `OuterOK`, only grows the store, the ghost state and the term arenas, and returns a term
of the written store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

fixpoint_block Proof.Quote for Kernel.nbe.Engine.quote relative_to Kernel.nbe.Engine

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- What quoting and the checker's steps keep: `Inv` in the engine's own world, `OuterOK`, a store,
ghost state, term arenas, world and checker locals that only grow, and the engine's environment,
context, known constants and binder depth. -/
structure QuotePost (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (G' : Ghost) : Prop where
  inv : Inv (engineWorld en') G' Δ en'
  outer : OuterOK rows en'
  ext : StoreExtends (EngineRd en) (EngineRd en')
  ghost : GhostExtends G G' (EngineRd en)
  xN : ArenaExtends en.t.scope.nodes en'.t.scope.nodes
  xL : ArenaExtends en.t.u.levels en'.t.u.levels
  env : en'.env = en.env
  context : en'.context = en.context
  known : en'.known = en.known
  locals : ∃ added, en'.locals.val = en.locals.val ++ added
  d : en'.d = en.d
  wx : WorldExtends (engineWorld en) (engineWorld en')
  «meta» : en'.«meta» = en.«meta»

theorem QuotePost.refl {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv (engineWorld en) G Δ en)
    (ho : OuterOK rows en) : QuotePost rows G Δ en en G :=
  ⟨hinv, ho, .refl _, .refl _ _, ArenaExtends.refl _, ArenaExtends.refl _,
    rfl, rfl, rfl, ⟨[], by simp⟩, rfl, WorldExtends.refl _, rfl⟩

theorem QuotePost.trans {G G1 G2 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine}
    (h1 : QuotePost rows G Δ en en1 G1) (h2 : QuotePost rows G1 Δ en1 en2 G2) :
    QuotePost rows G Δ en en2 G2 := by
  refine ⟨h2.inv, h2.outer, h1.ext.trans h2.ext, h1.ghost.trans h2.ghost h1.ext, h1.xN.trans h2.xN,
    h1.xL.trans h2.xL, h2.env.trans h1.env, h2.context.trans h1.context,
    h2.known.trans h1.known, ?_, h2.d.trans h1.d, h1.wx.trans h2.wx, h2.meta.trans h1.meta⟩
  obtain ⟨a1, h1l⟩ := h1.locals
  obtain ⟨a2, h2l⟩ := h2.locals
  exact ⟨a1 ++ a2, by rw [h2l, h1l, List.append_assoc]⟩

/-- An engine call in the engine's world. -/
theorem QuotePost.of_engine {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (ho : OuterOK rows en)
    (hp : EnginePost (engineWorld en) G Δ en en' G') : QuotePost rows G Δ en en' G' := by
  obtain ⟨ho', hW⟩ := ho.of_post hp
  refine ⟨hW ▸ hp.inv, ho', hp.ext, hp.ghost, ?_, ?_, hp.sameEnv, hp.sameSynContext, hp.sameKnown,
    ⟨[], by rw [hp.sameLocalsVec]; simp⟩, hp.sameD, by rw [hW]; exact WorldExtends.refl _, hp.sameMeta⟩ <;>
    rw [hp.sameT] <;>
    exact ArenaExtends.refl _

/-- A term store write. -/
theorem QuotePost.of_terms {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (engineWorld { en with t := t' }) G Δ { en with t := t' })
    (ho : OuterOK rows { en with t := t' })
    (hxN : ArenaExtends en.t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends en.t.u.levels t'.u.levels)
    (hX : WorldExtends (engineWorld en) (engineWorld { en with t := t' })) :
    QuotePost rows G Δ en { en with t := t' } G :=
  ⟨hinv, ho, .refl _, .refl _ _, hxN, hxL, rfl, rfl, rfl, ⟨[], by simp⟩, rfl, hX, rfl⟩

/-- A run on an engine whose binder and recursion depths were set, followed by setting them again. -/
theorem QuotePost.redepth {G G' : Ghost} {Δ : Ctx} {en e0 en' : nbe.Engine} {x y z w : U32}
    (h : QuotePost rows G Δ e0 en' G') (h0 : e0 = { en with d := x, depth := y }) (hw : w = en.d) :
    QuotePost rows G Δ en { en' with d := w, depth := z } G' := by
  subst h0 hw
  exact ⟨h.inv.with_depths en.d z, h.outer.with_depths en.d z, h.ext, h.ghost, h.xN, h.xL, h.env,
    h.context, h.known, h.locals, rfl, h.wx, h.meta⟩

/-- A quoted term lies in the written store. -/
def QuoteOut (r : core.result.Result U32 nbe.Failure) (en' : nbe.Engine) : Prop :=
  ∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes

/-- A quoted term is clean in every clean world and local table extending the written engine's world
and ghost locals in which the quoted inputs `P` are clean. -/
def QuoteClean (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (U32 → Bool) → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Failure) : Prop :=
  ∀ W T S_new F_ok, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    CleanWorld W T Δ.context S_new F_ok → P W S_new F_ok → ∀ e, r = .Ok e → CleanTerm W S_new F_ok e

/-- `quote` on a value that reads in the current frame. -/
def QuoteSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteClean en' G' Δ (fun W S F => CleanVal W S F a) r

/-- The body of `quote`. -/
def QuoteCallSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteClean en' G' Δ (fun W S F => CleanVal W S F a) r

/-- `quote_body` on a binder value and the fresh variable standing for its bound variable. -/
def QuoteBodySpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en →
    ReadsVal (EngineRd en) v a → ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteClean en' G' Δ (fun W S F => CleanVal W S F a ∧ CleanVal W S F b) r

/-- The spine arguments of `en` from `start + iter.start` to `start + iter.end` are clean. -/
def ArgsClean (en : nbe.Engine) (iter : core.ops.range.Range Usize) (start : U32) (W : World)
    (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  ∀ j w a, iter.start.val ≤ j → j < iter.«end».val → en.s.spine_args.val[start.val + j]? = some w →
    ReadsVal (EngineRd en) w a → CleanVal W S_new F_ok a

/-- The spine loop of `quote`: the arguments still to quote read in the current frame. -/
def QuoteLoopSpec (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {e start : U32}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Failure) × nbe.Engine)},
    Inv (engineWorld en) G Δ en → OuterOK rows en → e.val < arenaLen en.t.scope.nodes →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧
        (G.handles.val w).Allows Δ) →
    fn iter en e start = ok out →
    match out with
    | .inl (en', e') => ∃ G', QuotePost rows G Δ en en' G' ∧ e'.val < arenaLen en'.t.scope.nodes ∧
        QuoteClean en' G' Δ (fun W S F => CleanTerm W S F e ∧ ArgsClean en iter start W S F) (.Ok e')
    | .inr (r, en') => ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
        QuoteClean en' G' Δ (fun W S F => CleanTerm W S F e ∧ ArgsClean en iter start W S F) r

/-- The contract of the `quote` block. -/
structure QuoteContract (rows : U32 → Option env.Decl) (fs : Proof.Quote.Functions) : Prop where
  quote : QuoteSpec rows (Proof.Quote.quote fs)
  call : QuoteCallSpec rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs)
  body : QuoteBodySpec rows (Proof.Quote.quote_body fs)
  loop : QuoteLoopSpec rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1 fs)

private theorem QuoteSpec_adm : Lean.Order.admissible (QuoteSpec rows) := by
  unfold QuoteSpec; admissible_call_eq_ok
private theorem QuoteCallSpec_adm : Lean.Order.admissible (QuoteCallSpec rows) := by
  unfold QuoteCallSpec; admissible_call_eq_ok
private theorem QuoteBodySpec_adm : Lean.Order.admissible (QuoteBodySpec rows) := by
  unfold QuoteBodySpec; admissible_call_eq_ok
private theorem QuoteLoopSpec_adm : Lean.Order.admissible (QuoteLoopSpec rows) := by
  unfold QuoteLoopSpec; admissible_call_eq_ok

theorem QuoteContract_admissible : Lean.Order.admissible (QuoteContract rows) := fun c hch hmem =>
  { quote := Proof.Quote.quote.admissible _ QuoteSpec_adm c hch (fun _ h => (hmem _ h).quote)
    call := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.admissible
      _ QuoteCallSpec_adm c hch (fun _ h => (hmem _ h).call)
    body := Proof.Quote.quote_body.admissible _ QuoteBodySpec_adm c hch (fun _ h => (hmem _ h).body)
    loop := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1.admissible
      _ QuoteLoopSpec_adm c hch (fun _ h => (hmem _ h).loop) }

/-! ### Helpers -/

theorem QuotePost.lt {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    (ho : OuterOK rows en) {e : U32} (he : e.val < arenaLen en.t.scope.nodes) :
    e.val < arenaLen en'.t.scope.nodes := by
  obtain ⟨x, hx⟩ := arenaCell_of_lt ho.store.terms.nodesWF he
  exact arenaCell_some_lt h.outer.store.terms.nodesWF (h.xN _ _ hx)

theorem OuterOK.decodes {en : nbe.Engine} (ho : OuterOK rows en) {e : U32}
    (he : e.val < arenaLen en.t.scope.nodes) : ∃ raw, RawTermDenotes (arenaCell en.t.scope.nodes) e raw :=
  ho.store.terms.decodes e he

/-- `Terms::node` as a quoting step. -/
theorem QuotePost.node (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hr : RawOfNode (arenaCell en.t.scope.nodes) n r) (_hfree : ∀ v, n = .Free v → en.locals.val ≠ [])
    (h : term.Terms.node en.t n = ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧ i.val < arenaLen t'.scope.nodes ∧
      Found t'.scope.nodes n i := by
  obtain ⟨hinv', ho', hX, hxN, hxL, hxM, hraw⟩ := hinv.node_step hF ho hr h
  obtain ⟨-, -, -, hfd, -, -⟩ := terms_node_spec ho.store.terms.wf h
  refine ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, ?_, hfd⟩
  obtain ⟨n0, hc⟩ : ∃ n0, arenaCell t'.scope.nodes i.val = some n0 := by cases hraw <;> exact ⟨_, ‹_›⟩
  exact arenaCell_some_lt ho'.store.terms.nodesWF hc

theorem QuotePost.later {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    {W : World} {T : LocalTable} (hX : WorldExtends (engineWorld en') W) (hT : LocalTable.Grows G'.locals T) :
    WorldExtends (engineWorld en) W ∧ LocalTable.Grows G.locals T :=
  ⟨h.wx.trans hX, fun c i l hl => hT c i l (h.ghost.locals c i l hl)⟩

theorem QuotePost.locals_le {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G') :
    en.locals.val.length ≤ en'.locals.val.length := by
  obtain ⟨ad, had⟩ := h.locals
  rw [had, List.length_append]
  omega

theorem QuoteClean.err {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (U32 → Bool) → (Nat → Prop) → Prop}
    {f : nbe.Failure} : QuoteClean en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

theorem QuoteClean.mono {G1 G2 : Ghost} {Δ : Ctx} {en1 en2 : nbe.Engine}
    {P Q : World → (U32 → Bool) → (Nat → Prop) → Prop} {r : core.result.Result U32 nbe.Failure}
    (h : QuoteClean en1 G1 Δ P r) (hp : QuotePost rows G1 Δ en1 en2 G2) (hPQ : ∀ W S F, Q W S F → P W S F) :
    QuoteClean en2 G2 Δ Q r := fun W T S F hX hT hW hQ =>
  h W T S F (hp.later hX hT).1 (hp.later hX hT).2 hW (hPQ W S F hQ)

/-- A node written to an engine's store is clean in a later world when its node is. -/
theorem clean_found {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope.nodes n i)
    {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} (hX : WorldExtends (engineWorld en) W)
    (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok i := by
  obtain ⟨old, hc, hs⟩ := hf
  exact CleanTerm.of_same (hX.node i old hc) hs h

theorem usize_add_val {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have hadd : UScalar.add a b = ok c := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
  split at hadd
  · cases Result.ok_injective hadd; rfl
  · simp at hadd

theorem range_next_cases {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter')) :
    (iter.«end».val ≤ iter.start.val ∧ o = none ∧ iter = iter') ∨
    (iter.start.val < iter.«end».val ∧ o = some iter.start ∧
      iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end») := by
  have hs := range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨hlt, ho, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, hi'⟩ := hs.2 hge
    exact .inl ⟨hge, ho, hi'.symm⟩

theorem quote_loop0_frame (v : nbe.V) (h : nbe.Head) (sp n : U32) (l : nbe.List) (c : nbe.Class)
    (sp1 n1 : U32) (l1 : nbe.List) (e : env.Environment) (c1 : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
        iter v en h sp n l c sp1 n1 l1 levels e c1 = ok out →
      ∃ t', out.1 = { en with t := t' } ∧ LevelSteps en.t t' := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
  intro loop ih iter en levels out hl
  obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
  cases o with
  | none => cases Result.ok_injective hl; exact ⟨en.t, rfl, .refl⟩
  | some i =>
    obtain ⟨i1, _, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i2, en1⟩, hex, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨_, back⟩, _, hl⟩ := bind_eq_ok hl
    obtain ⟨t1, ht1, hs1⟩ := export_level_frame _ _ _ hex
    obtain ⟨t2, ht2, hs2⟩ := ih _ _ _ _ hl
    simp only at ht1
    subst ht1
    exact ⟨t2, ht2, hs1.trans hs2⟩

/-- A value whose `Local` head is usable in the current frame belongs to the current context, whose
locals all come from the checker's locals. -/
theorem _root_.Layered.Nbe.Physical.Inv.locals_ne_of_local {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv W G Δ en)
    {v : nbe.V} {id sp : U32} {vs : List nbe.V} {li : nbe.LocalInfo}
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Local id) sp)) (hsp : SpineHandles (EngineRd en) sp vs)
    (hli : en.s.locals.val[id.val]? = some li) (ha : (G.handles.val v).Allows Δ) : en.locals.val ≠ [] := by
  obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Local id) sp vs hsv hsp
  rw [hGv] at ha
  have hh := LocalOrigin.join_allows_left ha
  have hhd : headOrigin G (EngineRd en) (.Local id) = G.handles.val li.head := by
    simp only [headOrigin]
    change (match en.s.locals.val[id.val]? with
      | some info => G.handles.val info.head
      | none => .independent) = _
    rw [hli]
  rw [hhd] at hh
  obtain ⟨c, ty, _, _, _, _, hhead, hloc⟩ := hinv.localHead id li hli
  rw [hhead] at hh
  have hc : Δ.context = c := hh
  subst hc
  obtain ⟨tyExpr, hget, _⟩ := hinv.extra.openLocals id.val _ hloc
  intro hnil
  rw [hnil] at hget
  simp at hget

/-- The spine arguments of a quoted neutral read in the current frame after quoting its head. -/
theorem spine_args_pre {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {v : nbe.V} {hd : nbe.Head}
    {sp : U32} {es : List CVal} (hinv : Inv (engineWorld en) G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hspr : Reads (EngineRd en) .spine sp es)
    (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hp : QuotePost rows G Δ en e G1) {s1 : nbe.Spine} (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j, j < s1.len.val → ∃ w a, e.s.spine_args.val[s1.start.val + j]? = some w ∧
      ReadsVal (EngineRd e) w a ∧ a.Below e.d.val ∧ (G1.handles.val w).Allows Δ := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    obtain ⟨_, husable⟩ := hinv.neuOrigin v hd sp vs hsv ⟨s1, hnd, hvlen, hargs⟩
    intro j hj
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    refine ⟨vs[j], es[j]'(hlen ▸ hjv), hp.ext.spine_args _ _ (hargs j hjv), (hreads j hjv).mono hp.ext,
      ?_, ?_⟩
    · rw [hp.d]; exact hbel _ (List.getElem_mem _)
    · rw [hp.ghost.valOrigin (hreads j hjv)]
      exact husable _ (List.getElem_mem _) Δ ha

/-- The spine arguments of a quoted neutral read as its spine's values. -/
theorem spine_args_mem {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {sp : U32} {es : List CVal}
    (hspr : Reads (EngineRd en) .spine sp es) (hp : QuotePost rows G Δ en e G1) {s1 : nbe.Spine}
    (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j w a, j < s1.len.val → e.s.spine_args.val[s1.start.val + j]? = some w → ReadsVal (EngineRd e) w a →
      a ∈ es := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    intro j w a hj hw hra
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    have hww := hp.ext.spine_args _ _ (hargs j hjv)
    rw [hw] at hww
    cases hww
    cases Reads.functional ((hreads j hjv).mono hp.ext) hra
    exact List.getElem_mem _

theorem engine_lam_domain_sound (W : World) :
    LamDomainSpec W nbe.Engine.lam_domain :=
  Proof.Core.lam_domain.eq_functions ▸ (core_fixpoint_contract W).lam_domain

theorem engine_instantiate_sound (W : World) :
    InstantiateSpec W nbe.Engine.instantiate :=
  Proof.Core.instantiate.eq_functions ▸ (core_fixpoint_contract W).instantiate

theorem LocalOrigin.join_allows {a b : LocalOrigin} {Δ : Ctx} (ha : a.Allows Δ) (hb : b.Allows Δ) :
    (a.join b).Allows Δ := by
  cases a <;> cases b <;> simp_all [LocalOrigin.join, LocalOrigin.Allows]

/-! ### Steps -/

variable (hF : NativeAuthorizedFrame)

theorem quote_fn_step (fs : Proof.Quote.Functions) (hc : QuoteContract rows fs) :
    QuoteSpec rows (Proof.Quote.quote (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  change nbe.Engine.guarded
    ⟨Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs⟩
    en v = ok (r, en') at h
  unfold nbe.Engine.guarded at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨d, _, h⟩ := bind_eq_ok h
    obtain ⟨f1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, (QuotePost.refl hinv ho).redepth (en := en) (z := i1) rfl rfl, (fun _ he => by cases he),
      QuoteClean.err⟩
  · obtain ⟨⟨r1, self1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G', hp, hout, hcl⟩ := hc.call (hinv.with_depths en.d i) (ho.with_depths en.d i) hr hb ha hcall
    exact ⟨G', hp.redepth (en := en) (z := i1) rfl hp.d, hout, hcl⟩

include hF in
theorem quote_loop_step (fs : Proof.Quote.Functions) (hc : QuoteContract rows fs) :
    QuoteLoopSpec rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1
        (Proof.Quote.body fs)) := by
  intro G Δ iter en e start out hinv ho he hargs h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨_, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective h
    exact ⟨G, QuotePost.refl hinv ho, he, fun _ _ _ _ _ _ _ hP _ he' => by cases he'; exact hP.1⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, en1⟩, hq, h⟩ := bind_eq_ok h
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val start
    have hi2v : i2.val = start.val + iter.start.val := by rw [usize_add_val hi2, hi1v]
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hcl1⟩ := hc.quote hinv ho hr0 hb0 ha0 hq
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨G1, hp1, hout1, QuoteClean.err⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, happ, h⟩ := bind_eq_ok h
      unfold term.Terms.app at happ
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2, he2, hfd2⟩ := QuotePost.node hF hp1.inv hp1.outer (n := .App e val) ⟨rf, ra, rfl, hrf, hra⟩
        (fun _ hv => by cases hv) happ
      have hp12 := hp1.trans hp2
      have hrec := hc.loop hp12.inv hp12.outer he2 (G := G1) (iter := iter1) (start := start) ?_ h
      · -- the clean inputs of the rest of the loop follow from those of this step
        have hpre : ∀ (G2 : Ghost) (en3 : nbe.Engine), QuotePost rows G1 Δ { en1 with t := t } en3 G2 →
            ∀ W T S F, WorldExtends (engineWorld en3) W → LocalTable.Grows G2.locals T →
            CleanWorld W T Δ.context S F → CleanTerm W S F e ∧ ArgsClean en iter start W S F →
            CleanTerm W S F e2 ∧ ArgsClean { en1 with t := t } iter1 start W S F := by
          intro G2 en3 hp3 W T S F hX hT hW ⟨hce, hargs'⟩
          obtain ⟨hX2, hT2⟩ := hp3.later hX hT
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          have hcv : CleanTerm W S F val :=
            hcl1 W T S F hX1 hT1 hW (hargs' _ _ _ (Nat.le_refl _) hlt hw0 hr0) val rfl
          refine ⟨clean_found hfd2 hX2 (by exact ⟨hce, hcv⟩), ?_⟩
          intro j w' a' hj1 hj2 hw' hr'
          rw [hs1] at hj1
          rw [he1] at hj2
          obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
          have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
          subst hwe
          have hae := Reads.functional (hr''.mono hp12.ext) hr'
          subst hae
          exact hargs' j w'' a'' (by omega) hj2 hw'' hr''
        cases out with
        | inl p =>
          obtain ⟨G2, hp3, h3, hcl3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, fun W T S F hX hT hW hP =>
            hcl3 W T S F hX hT hW (hpre G2 _ hp3 W T S F hX hT hW hP)⟩
        | inr p =>
          obtain ⟨G2, hp3, h3, hcl3⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, fun W T S F hX hT hW hP =>
            hcl3 W T S F hX hT hW (hpre G2 _ hp3 W T S F hX hT hW hP)⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

theorem reads_shape_of_slot {R : Rd} {v : nbe.V} {a : CVal} {x : nbe.Val} (hr : ReadsVal R v a)
    (hsv : R.slotVal v = some x) (hn : ∀ h sp, x ≠ .Neutral h sp) (hs : ∀ l, x ≠ .«Sort» l)
    (hnat : ∀ i, x ≠ .Nat i) (hst : ∀ e, x ≠ .Str e) (hu : x ≠ .Unused) :
    (∃ d σ b, a = .lam d σ b) ∨ IsPi a := by
  cases hr with
  | neutral hv _ _ => rw [hsv] at hv; cases hv; exact absurd rfl (hn _ _)
  | lam _ _ => exact .inl ⟨_, _, _, rfl⟩
  | pi _ _ => exact .inr trivial
  | lamType _ _ _ => exact .inr trivial
  | sort hv _ => rw [hsv] at hv; cases hv; exact absurd rfl (hs _)
  | nat hv _ => rw [hsv] at hv; cases hv; exact absurd rfl (hnat _)
  | str hv => rw [hsv] at hv; cases hv; exact absurd rfl (hst _)
  | unused hv => rw [hsv] at hv; cases hv; exact absurd rfl hu

theorem reads_neutral_inv {R : Rd} {v : nbe.V} {a : CVal} {hd : nbe.Head} {sp : U32} (hr : ReadsVal R v a)
    (hsv : R.slotVal v = some (.Neutral hd sp)) :
    ∃ ch es, a = .neutral ch es ∧ Reads R .head hd ch ∧ Reads R .spine sp es := by
  cases hr with
  | neutral hv hh hs => rw [hsv] at hv; cases hv; exact ⟨_, _, rfl, hh, hs⟩
  | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
    rw [hsv] at hv; cases hv

theorem u32_add_one_val {x y : U32} (h : x + 1#u32 = ok y) : y.val = x.val + 1 := by
  have hadd : UScalar.add x 1#u32 = ok y := h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
  split at hadd
  · cases Result.ok_injective hadd; rfl
  · simp at hadd

theorem u32_sub_one_val {x y : U32} (h : x - 1#u32 = ok y) (hx : 1 ≤ x.val) : y.val = x.val - 1 := by
  have hsp := UScalar.sub_spec (x := x) (y := 1#u32) hx
  rw [h, WP.spec_ok] at hsp
  exact hsp.1

include hF in
theorem quote_call_step (fs : Proof.Quote.Functions) (hc : QuoteContract rows fs) :
    QuoteCallSpec rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
        (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv hvw
  cases xv
  case Neutral hd sp =>
    obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
    obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
      cases hb with
      | neutral hh hargs => exact ⟨hh, hargs⟩
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hS : (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ QuotePost rows G Δ en E G1 ∧
          e1.val < arenaLen E.t.scope.nodes ∧ QuoteClean E G1 Δ (fun W S F => CleanHead W S F ch) (.Ok e1)) ∨
        (∃ G1 p, s = .inr p ∧ QuotePost rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
          QuoteClean p.2 G1 Δ (fun W S F => CleanHead W S F ch) p.1) := by
      cases hd with
      | Var level ty =>
        dsimp only at hs
        split at hs
        · obtain ⟨f, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact .inr ⟨G, _, rfl, QuotePost.refl hinv ho, (fun _ he => by cases he), QuoteClean.err⟩
        · obtain ⟨i, _, hs⟩ := bind_eq_ok hs
          obtain ⟨i1, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨hp, hlt, hfd⟩ := QuotePost.node hF hinv ho (n := .Bound i1) (r := .bound i1.val) rfl
            (fun _ hv => by cases hv) hn
          exact .inl ⟨G, _, _, _, rfl, hp, hlt, fun W T S F hX _ _ _ e he => by
            cases he; exact clean_found hfd hX (by exact trivial)⟩
      | Local id =>
        dsimp only at hs
        obtain ⟨i, hi, hs⟩ := bind_eq_ok hs
        obtain ⟨li, hli, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hiv : i.val = id.val := by
          simp only [lift] at hi; cases Result.ok_injective hi; exact cast_usize_val id
        have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
        obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
        have hne := hinv.locals_ne_of_local hsv hsph hli' ha
        obtain ⟨hp, hlt, hfd⟩ := QuotePost.node hF hinv ho (n := .Free li.index) (r := .free li.index) rfl
          (fun _ _ => hne) hn
        refine .inl ⟨G, _, _, _, rfl, hp, hlt, fun W T S F hX _ _ hP e he => ?_⟩
        cases he
        refine clean_found hfd hX ?_
        cases hhr with
        | loc hi _ =>
          have hli2 : li = _ := Option.some.inj (hli'.symm.trans hi)
          subst hli2
          exact hP.1
      | Proj n i s1 =>
        dsimp only at hs
        obtain ⟨⟨r1, en1⟩, hq, hs⟩ := bind_eq_ok hs
        obtain ⟨r0, rfl, hrs⟩ : ∃ r0, ch = .proj n i.val r0 ∧ ReadsVal (EngineRd en) s1 r0 := by
          cases hhr with
          | proj hrs => exact ⟨_, rfl, hrs⟩
        have hbs : r0.Below en.d.val := by
          cases hbh with
          | proj h0 => exact h0
        have has : (G.handles.val s1).Allows Δ := by
          obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
          obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Proj n i s1) sp vs hsv hsph
          rw [hGv] at ha
          exact LocalOrigin.join_allows_left ha
        obtain ⟨G1, hp1, hout1, hcl1⟩ := hc.quote hinv ho hrs hbs has hq
        cases r1 with
        | Err _ =>
          cases Result.ok_injective hs
          exact .inr ⟨G1, _, rfl, hp1, hout1, QuoteClean.err⟩
        | Ok val =>
          obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          obtain ⟨rs, hrs'⟩ := hp1.outer.decodes (hout1 val rfl)
          obtain ⟨hp2, hlt, hfd⟩ := QuotePost.node hF hp1.inv hp1.outer (n := .Proj n i val) ⟨rs, rfl, hrs'⟩
            (fun _ hv => by cases hv) hn
          refine .inl ⟨G1, _, _, _, rfl, hp1.trans hp2, hlt, fun W T S F hX hT hW hP e he => ?_⟩
          cases he
          obtain ⟨hX1, hT1⟩ := hp2.later hX hT
          exact clean_found hfd hX (by exact ⟨hP.1, hcl1 W T S F hX1 hT1 hW hP.2 val rfl⟩)
      | Const n l c1 =>
        dsimp only at hs
        obtain ⟨s1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨levels, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨e, levels1⟩, hl0, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨e1, t⟩, hcst, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨t1, ht1, hls⟩ := quote_loop0_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl0
        simp only at ht1
        subst ht1
        obtain ⟨hinv1, ho1, hX1, hsc, hxL⟩ := hinv.level_step hF ho hls
        have hp1 : QuotePost rows G Δ en { en with t := t1 } G :=
          QuotePost.of_terms hinv1 ho1 (by rw [hsc]; exact ArenaExtends.refl _) hxL hX1
        unfold term.Terms.constant at hcst
        obtain ⟨ua, _, hcst⟩ := bind_eq_ok hcst
        obtain ⟨hp2, hlt, hfd⟩ := QuotePost.node hF hinv1 ho1 (n := .Const n ua) rfl (fun _ hv => by cases hv) hcst
        refine .inl ⟨G, _, _, _, rfl, hp1.trans hp2, hlt, fun W T S F hX _ _ hP e he => ?_⟩
        cases he
        refine clean_found hfd hX ?_
        cases hhr with
        | const _ => exact hP
    rcases hS with ⟨G1, E, hd', e1, rfl, hp1, he1, hcl1⟩ | ⟨G1, p, rfl, hp1, hout1, hcl1⟩
    · simp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨s2, hloop, h⟩ := bind_eq_ok h
      have hiv : i.val = sp.val := by
        simp only [lift] at hi; cases Result.ok_injective hi; exact cast_usize_val sp
      have hs1' : E.s.spines.val[sp.val]? = some s1 := by rw [← hiv]; exact vec_index hs1
      have hi1v : i1.val = s1.len.val := by
        simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val s1.len
      have hpre := spine_args_pre hinv hsv hspr hbel ha hp1 hs1'
      have hrec := hc.loop hp1.inv hp1.outer he1 (G := G1) (iter := { start := 0#usize, «end» := i1 })
        (start := s1.start) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) hloop
      have hmem := spine_args_mem hspr hp1 hs1'
      -- the head and the arguments of a clean neutral are clean
      have hpre' : ∀ (G2 : Ghost) (en3 : nbe.Engine), QuotePost rows G1 Δ E en3 G2 →
          ∀ W T S F, WorldExtends (engineWorld en3) W → LocalTable.Grows G2.locals T →
          CleanWorld W T Δ.context S F → CleanVal W S F (.neutral ch es) →
          CleanTerm W S F e1 ∧ ArgsClean E { start := 0#usize, «end» := i1 } s1.start W S F := by
        intro G2 en3 hp3 W T S F hX hT hW hP
        obtain ⟨hX1, hT1⟩ := hp3.later hX hT
        refine ⟨hcl1 W T S F hX1 hT1 hW hP.1 e1 rfl, fun j w a _ hj hw hra => ?_⟩
        exact cleanSpine_iff.mp hP.2 a (hmem j w a (by rw [← hi1v]; exact hj) hw hra)
      cases s2 with
      | inl q =>
        obtain ⟨E2, e3⟩ := q
        simp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G2, hp2, hlt, hcl2⟩ := hrec
        exact ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP =>
          hcl2 W T S F hX hT hW (hpre' G2 _ hp2 W T S F hX hT hW hP)⟩
      | inr q =>
        simp only at h
        cases Result.ok_injective h
        obtain ⟨G2, hp2, hout, hcl2⟩ := hrec
        exact ⟨G2, hp1.trans hp2, hout, fun W T S F hX hT hW hP =>
          hcl2 W T S F hX hT hW (hpre' G2 _ hp2 W T S F hX hT hW hP)⟩
    · simp only at h
      cases Result.ok_injective h
      exact ⟨G1, hp1, hout1, fun W T S F hX hT hW hP => hcl1 W T S F hX hT hW hP.1⟩
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, hex, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, t⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨t1, ht1, hls⟩ := export_level_frame _ _ _ hex
    simp only at ht1
    subst ht1
    obtain ⟨hinv1, ho1, hX1, hsc, hxL⟩ := hinv.level_step hF ho hls
    have hp1 : QuotePost rows G Δ en { en with t := t1 } G :=
      QuotePost.of_terms hinv1 ho1 (by rw [hsc]; exact ArenaExtends.refl _) hxL hX1
    obtain ⟨hp2, hlt, hfd⟩ := QuotePost.node hF hinv1 ho1 (n := .«Sort» l1) rfl (fun _ hv => by cases hv) hn
    exact ⟨G, hp1.trans hp2, (fun e he => by cases he; exact hlt), fun W T S F hX _ _ _ e he => by
      cases he; exact clean_found hfd hX (by exact trivial)⟩
  case Nat i =>
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨a0, _, h⟩ := bind_eq_ok h
    obtain ⟨a1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp, hlt, hfd⟩ := QuotePost.node hF hinv ho (n := .Nat a1) rfl (fun _ hv => by cases hv) hn
    exact ⟨G, hp, (fun e he => by cases he; exact hlt), fun W T S F hX _ _ _ e he => by
      cases he; exact clean_found hfd hX (by exact trivial)⟩
  case Str e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
    refine ⟨G, QuotePost.refl hinv ho, fun e' he => ?_, fun W T S F hX _ _ hP e' he => ?_⟩
    · cases he
      exact arenaCell_some_lt ho.store.terms.nodesWF hs
    · cases he
      refine CleanTerm.of_node (hX.node _ _ hs) ?_
      cases hr with
      | str _ => exact hP
      | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
        rw [hsv] at hv; cases hv
  case Unused =>
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, QuotePost.refl hinv ho, (fun _ he => by cases he), QuoteClean.err⟩
  all_goals
    have hshape := reads_shape_of_slot hr hsv (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    obtain ⟨⟨r0, en1⟩, hld, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hdom⟩ := engine_lam_domain_sound (engineWorld en) hinv hr hshape hb ha hld
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteClean.err⟩
    | Ok val =>
      obtain ⟨D, hDr, hDsc, hDus, hDev⟩ := hdom
      obtain ⟨⟨r1, en2⟩, hq, h⟩ := bind_eq_ok h
      have hDb : D.Below en1.d.val := by rw [hp1.d]; exact hDsc _ hb
      have hDa : (G1.handles.val val).Allows Δ := hDus Δ ha
      obtain ⟨G2, hp2, hout2, hcl2⟩ := hc.quote hp1.inv hp1.outer hDr hDb hDa hq
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, hout2, QuoteClean.err⟩
      | Ok val1 =>
        obtain ⟨⟨x, en3⟩, hfr, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3e, hxr, hGx⟩ := Inv.of_fresh hp2.inv (hDr.mono hp2.ext) hfr
        have hp3 := QuotePost.of_engine hp2.outer hp3e
        have hp123 := hp12.trans hp3
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨⟨res, en4⟩, hqb, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have hd2 : en2.d = en.d := hp12.d
        have hiv : i.val = en.d.val + 1 := by rw [u32_add_one_val hi, hp3.d, hd2]
        have hxb : (CVal.rigidVar en2.d.val D).Below i.val :=
          .neutral (.rigid (by rw [hd2]; omega) (hDsc _ (CVal.Below.mono (by omega) hb))) (fun _ hm => nomatch hm)
        have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
        have hxa : (G3.handles.val x).Allows Δ := by rw [hGx, hp2.ghost.valOrigin hDr]; exact hDa
        obtain ⟨G4, hp4, hout4, hcl4⟩ := hc.body (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
          (hr.mono hp123.ext) hshape hxr (CVal.Below.mono (show en.d.val ≤ i.val by omega) hb) hxb hva hxa hqb
        have hi1v : i1 = en3.d := by
          apply UScalar.eq_of_val_eq
          have h4 : en4.d = i := hp4.d
          rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hp3.d, hd2]
          omega
        have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
        have hp1234 := hp123.trans hseg
        -- the domain and the body of a clean binder are clean
        have hDcl : ∀ W T S F, WorldExtends (engineWorld en4) W → LocalTable.Grows G4.locals T →
            CleanWorld W T Δ.context S F → CleanVal W S F a →
            CleanTerm W S F val1 ∧ ∀ e, res = .Ok e → CleanTerm W S F e := by
          intro W T S F hX hT hW hP
          obtain ⟨hX3, hT3⟩ := hseg.later hX hT
          obtain ⟨hX2, hT2⟩ := hp3.later hX3 hT3
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          have hD : CleanVal W S F D := clean_out_ev hDev ha (hp1.later hX1 hT1).1 hT1 hW hP
          exact ⟨hcl2 W T S F hX2 hT2 hW hD val1 rfl, hcl4 W T S F hX hT hW
            ⟨hP, by simpa [CVal.rigidVar, CleanVal, CleanHead, CleanSpine] using hD⟩⟩
        cases res with
        | Ok body =>
          obtain ⟨vw2, _, h⟩ := bind_eq_ok h
          obtain ⟨xv2, _, h⟩ := bind_eq_ok h
          obtain ⟨bb, _, h⟩ := bind_eq_ok h
          have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
          have hlt2 : body.val < arenaLen en4.t.scope.nodes := hout4 body rfl
          obtain ⟨rd, hrd⟩ := hseg.outer.decodes hlt1
          obtain ⟨rbd, hrbd⟩ := hseg.outer.decodes hlt2
          split at h
          · obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨hp5, hlt, hfd⟩ := QuotePost.node hF hseg.inv hseg.outer (n := .Lam val1 body)
              ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
            refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP e he => ?_⟩
            cases he
            obtain ⟨hX4, hT4⟩ := hp5.later hX hT
            obtain ⟨hd1, hd2⟩ := hDcl W T S F hX4 hT4 hW hP
            exact clean_found hfd hX (by exact ⟨hd1, hd2 body rfl⟩)
          · obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨hp5, hlt, hfd⟩ := QuotePost.node hF hseg.inv hseg.outer (n := .Pi val1 body)
              ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
            refine ⟨G4, hp1234.trans hp5, (fun e he => by cases he; exact hlt), fun W T S F hX hT hW hP e he => ?_⟩
            cases he
            obtain ⟨hX4, hT4⟩ := hp5.later hX hT
            obtain ⟨hd1, hd2⟩ := hDcl W T S F hX4 hT4 hW hP
            exact clean_found hfd hX (by exact ⟨hd1, hd2 body rfl⟩)
        | Err _ =>
          obtain ⟨f, _, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G4, hp1234, (fun _ he => by cases he), QuoteClean.err⟩

theorem quote_body_step (fs : Proof.Quote.Functions) (hc : QuoteContract rows fs) :
    QuoteBodySpec rows (Proof.Quote.quote_body (Proof.Quote.body fs)) := by
  intro G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax h
  dsimp only [Proof.Quote.body, Proof.Quote.quote_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  split at h
  · obtain ⟨⟨r0, en1⟩, hap, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ := engine_apply_sound (engineWorld en) hinv hrv hrx hbv hbx hav hax hap
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteClean.err⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hcl2⟩ := hc.quote hp1.inv hp1.outer hvr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_⟩
      obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hP)
  · rename_i hnb
    have hpi : IsPi a := by
      rcases hshape with ⟨d, σ, bd, rfl⟩ | hpi
      · exfalso
        cases hrv with
        | lam hv _ =>
          rw [hsv] at hv
          cases hv
          simp only at hbb
          cases Result.ok_injective hbb
          exact hnb rfl
      · exact hpi
    obtain ⟨⟨r0, en1⟩, hin, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ :=
      engine_instantiate_sound (engineWorld en) hinv hrv hpi hrx hbv hbx hav hax hin
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteClean.err⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hcl2⟩ := hc.quote hp1.inv hp1.outer hτr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_⟩
      obtain ⟨hX1, hT1⟩ := hp2.later hX hT
      exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hP)

include hF in
/-- The `quote` block satisfies its contract. -/
theorem quote_contract : QuoteContract rows Proof.Quote.functions :=
  Proof.Quote.induct _ QuoteContract_admissible fun fs hc =>
    ⟨quote_fn_step fs hc, quote_call_step hF fs hc, quote_body_step fs hc, quote_loop_step hF fs hc⟩

include hF in
/-- `Engine::quote` on a value that reads in the current frame keeps `Inv` in the engine's own world
and `OuterOK`, and returns a term of the written store. -/
theorem quote_inv : QuoteSpec rows nbe.Engine.quote :=
  Proof.Quote.quote.eq_functions ▸ (quote_contract hF).quote

#print axioms quote_inv

theorem eval_term_ok (W : World) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {e : U32} {v : nbe.V} (hinv : Inv W G Δ en)
    (h : nbe.Engine.eval_term en e = ok (.Ok v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧ ReadsVal (EngineRd en') v a ∧ (∀ k, a.Below k) ∧
      (G'.handles.val v).Allows Δ ∧ Replays W G'.locals Δ (.eval CEnv.empty e a) := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r0, en1⟩, hev, h⟩ := bind_eq_ok h
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, hp1, hout⟩ := engine_eval_sound W hinv hroot CEnv.Below.root hrootA hev
  cases r0 with
  | Err _ =>
    obtain ⟨_, he⟩ := verdict_err h
    cases he
  | Ok val =>
    obtain ⟨hr, rfl⟩ := verdict_ok h
    cases hr
    obtain ⟨a, har, hsc, hus, hevd⟩ := hout
    have heA : (evalOrigin W Δ G1.handles nbe.ROOT e).Allows Δ :=
      evalOrigin_allows_of_env (by rw [hp1.ghost.envOrigin hroot]; exact hrootA)
    exact ⟨G1, a, hp1, har, fun k => hsc k CEnv.Below.root, hus Δ heA, Evidence.replays hevd heA⟩

theorem types_agree_true (W : World) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay) (hbx : ax.Below en.d.val)
    (hby : ay.Below en.d.val) (hax : (G.handles.val x).Allows Δ) (hay : (G.handles.val y).Allows Δ)
    (h : nbe.Engine.types_agree en x y = ok (.Ok true, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvReplays W G'.locals Δ ax ay := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨⟨r0, en1⟩, hcv, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hout⟩ := engine_conv_types_sound W hinv hx hy hbx hby hax hay hcv
  cases r0 with
  | Err _ =>
    obtain ⟨_, he⟩ := verdict_err h
    cases he
  | Ok b =>
    obtain ⟨hr, rfl⟩ := verdict_ok h
    cases hr
    exact ⟨G1, hp1, ConversionEvidence.replays (hout rfl) (LocalOrigin.join_allows hax hay)⟩

/-- `Checker::defeq` accepting: both terms evaluate, and their values convert. -/
theorem checker_defeq_true (W : World) {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {a b : U32} (hinv : Inv W G Δ ck.en)
    (h : check.Checker.defeq ck a b = ok (.Ok true, ck')) :
    ∃ G' va vb, EnginePost W G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      Replays W G'.locals Δ (.eval CEnv.empty a va) ∧ Replays W G'.locals Δ (.eval CEnv.empty b vb) ∧
      ConvReplays W G'.locals Δ va vb := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨r0, en1⟩, h0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok va =>
    obtain ⟨G1, a1, hp1, hr1, hb1, ha1, hev1⟩ := eval_term_ok W hinv h0
    obtain ⟨⟨r1, en2⟩, h1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok vb =>
      obtain ⟨G2, b2, hp2, hr2, hb2, ha2, hev2⟩ := eval_term_ok W hp1.inv h1
      obtain ⟨⟨r2, en3⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G3, hp3, hconv⟩ := types_agree_true W hp2.inv (hr1.mono hp2.ext) hr2 (hb1 _) (hb2 _)
        (by rw [hp2.ghost.valOrigin hr1]; exact ha1) ha2 h2
      have hp23 := hp2.trans hp3
      exact ⟨G3, a1, b2, (hp1.trans hp2).trans hp3, rfl,
        hev1.mono (WorldExtends.refl _) hp23.ghost.locals, hev2.mono (WorldExtends.refl _) hp3.ghost.locals,
        hconv⟩

include hF in
/-- `Checker::infer_sort` as a quoting step: an engine call, then interning the sort's level. -/
theorem infer_sort_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.infer_sort ck e true = ok (.Ok l, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧ ∃ τ u,
      LvlEval (arenaCell ck'.en.t.u.levels) l u ∧
      Replays (engineWorld ck'.en) G'.locals Δ (.infer .full CEnv.empty e τ) ∧
      Replays (engineWorld ck'.en) G'.locals Δ (.whnf τ (.sort u)) := by
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, en1, t1, hp1, hls1, rfl, τ, u, hlv, hce⟩ := infer_sort_sound (engineWorld ck.en) hinv h
  have hq1 := QuotePost.of_engine ho hp1
  obtain ⟨hinv1, ho1, hX1, hsc1, hxL1⟩ := hq1.inv.level_step hF hq1.outer hls1
  have hq := hq1.trans (QuotePost.of_terms hinv1 ho1 (by rw [hsc1]; exact ArenaExtends.refl _) hxL1 hX1)
  have heA : (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT e).Allows Δ :=
    evalOrigin_allows_of_env hrootA
  refine ⟨G1, hq, rfl, τ, u, hlv, ?_, ?_⟩
  · exact (Replays.of_frames (fun Δ' hf => (hce Δ' hf).1) heA).mono hq.wx (fun _ _ _ h => h)
  · exact (Replays.of_frames (fun Δ' hf => (hce Δ' hf).2) heA).mono hq.wx (fun _ _ _ h => h)

include hF in
/-- `Checker::certify` (`check.rs:398-412`): accepting a reduct `w` of `e` other than `e` certifies
that both are types whose values convert. -/
theorem certify_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.certify ck e w = ok (.Ok (), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) := by
  unfold check.Checker.certify at h
  split at h
  · rename_i hwe
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, QuotePost.refl hinv ho, rfl, .inl hwe⟩
  · obtain ⟨⟨r0, ck1⟩, hs1, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok l1 =>
      obtain ⟨G1, hq1, hck1, τe, ue, -, hre1, hre2⟩ := infer_sort_post hF hinv ho hs1
      obtain ⟨⟨r1, ck2⟩, hs2, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this
      | Ok l2 =>
        obtain ⟨G2, hq2, hck2, τw, uw, -, hrw1, hrw2⟩ := infer_sort_post hF hq1.inv hq1.outer hs2
        obtain ⟨⟨r2, ck3⟩, hd, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ =>
          have := (Prod.mk.inj (Result.ok_injective h)).1
          cases this
        | Ok bv =>
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          split at h
          · rename_i hbv
            subst hbv
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨G3, va, vb, hp3, hck3, hrva, hrvb, hconv⟩ :=
              checker_defeq_true (engineWorld ck2.en) hq2.inv hd
            have hq3 := QuotePost.of_engine hq2.outer hp3
            have hq23 := hq2.trans hq3
            refine ⟨G3, (hq1.trans hq2).trans hq3, ?_, .inr ⟨τe, ue, τw, uw, va, vb,
              hre1.mono hq23.wx hq23.ghost.locals, hre2.mono hq23.wx hq23.ghost.locals,
              hrw1.mono hq3.wx hq3.ghost.locals, hrw2.mono hq3.wx hq3.ghost.locals,
              hrva.mono hq3.wx (fun _ _ _ h => h), hrvb.mono hq3.wx (fun _ _ _ h => h),
              hconv.mono hq3.wx (fun _ _ _ h => h)⟩⟩
            rw [hck3, hck2, hck1]
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            have := (Prod.mk.inj (Result.ok_injective h)).1
            cases this

include hF in
/-- `Checker::reduce` (`check.rs:383-395`): the reduct is a term of the written store, clean in every
clean later world in which the term is. -/
theorem reduce_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.reduce ck e = ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < arenaLen ck'.en.t.scope.nodes ∧
      ∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w := by
  unfold check.Checker.reduce at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hr
    exact ⟨G, QuotePost.refl hinv ho, rfl, he, fun _ _ _ _ _ _ _ h => h⟩
  · obtain ⟨⟨r0, en1⟩, hev, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok val =>
      obtain ⟨G1, a, hp1, hr1, hb1, ha1, hre⟩ := eval_term_ok (engineWorld ck.en) hinv hev
      have hq1 := QuotePost.of_engine ho hp1
      obtain ⟨⟨r1, en2⟩, hwh, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this
      | Ok val1 =>
        unfold nbe.Engine.weak_head at hwh
        obtain ⟨⟨r2, en2'⟩, hw2, hwh⟩ := bind_eq_ok hwh
        cases r2 with
        | Err _ =>
          obtain ⟨_, hx⟩ := verdict_err hwh
          cases hx
        | Ok val2 =>
          obtain ⟨hr, rfl⟩ := verdict_ok hwh
          cases hr
          obtain ⟨G2, hp2, hout2⟩ := engine_whnf_sound (engineWorld en1) hq1.inv hr1 (hb1 _) ha1 hw2
          have hq2 := QuotePost.of_engine hq1.outer hp2
          obtain ⟨⟨r3, en3⟩, hrb, h⟩ := bind_eq_ok h
          obtain ⟨hr3, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          unfold nbe.Engine.read_back at hrb
          obtain ⟨⟨r4, en4⟩, hq, hrb⟩ := bind_eq_ok hrb
          cases r4 with
          | Err _ =>
            obtain ⟨_, hx⟩ := verdict_err hrb
            rw [hx] at hr3
            cases hr3
          | Ok val4 =>
            obtain ⟨hr4, rfl⟩ := verdict_ok hrb
            rw [hr4] at hr3
            cases hr3
            obtain ⟨bv, hbr, hbsc, hbus, hwev⟩ := hout2
            obtain ⟨G3, hq3, hout3, hcl3⟩ := quote_inv hF hq2.inv hq2.outer hbr (by rw [hp2.sameD]; exact hbsc _ (hb1 _))
              (hbus Δ ha1) hq
            refine ⟨G3, (hq1.trans hq2).trans hq3, rfl, hout3 _ rfl, fun W T S F hX hT hW hce => ?_⟩
            obtain ⟨hX2, hT2⟩ := hq3.later hX hT
            obtain ⟨hX1, hT1⟩ := hq2.later hX2 hT2
            have ha : CleanVal W S F a :=
              clean_out hW (hre.mono (hq1.later hX1 hT1).1 hT1) ⟨cleanEnvFor_empty W S F e, hce⟩
            exact hcl3 W T S F hX hT hW (clean_out_ev hwev ha1 hX1 hT2 hW ha) _ rfl

include hF in
/-- `Checker::whnf` (`check.rs:377-381`): the weak head normal form is a term of the written store,
and either the term itself or a certified reduct. -/
theorem checker_whnf_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.whnf ck e = ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < arenaLen ck'.en.t.scope.nodes ∧ (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      ∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w := by
  unfold check.Checker.whnf at h
  obtain ⟨⟨r0, ck1⟩, hred, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok val =>
    obtain ⟨G1, hq1, hck1, hlt1, hcl1⟩ := reduce_ok hF hinv ho he hred
    obtain ⟨⟨r1, ck2⟩, hcert, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok u =>
      obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hr
      obtain ⟨G2, hq2, hck2, hc⟩ := certify_ok hF hq1.inv hq1.outer hcert
      exact ⟨G2, hq1.trans hq2, by rw [hck2, hck1], hq2.lt hq1.outer hlt1, hc, fun W T S F hX hT hW hce =>
        hcl1 W T S F (hq2.later hX hT).1 (hq2.later hX hT).2 hW hce⟩

#print axioms checker_whnf_ok

/-- A checker step whose result is clean wherever its input is keeps the scoping of raw terms. -/
theorem QuotePost.scoped {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (hq : QuotePost rows G Δ en en' G')
    {e w : U32} (hcl : ∀ W T S F, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w)
    (hw : w.val < arenaLen en'.t.scope.nodes) {F : Nat → Prop} (hFlt : ∀ i, F i → i < en.locals.val.length)
    (hLS : LocalsScoped en.t.scope.nodes en.locals.val F) (hRS : RawScoped en.t.scope.nodes e F) :
    RawScoped en'.t.scope.nodes w F := by
  obtain ⟨raw, hr⟩ := hq.outer.decodes hw
  exact RawScoped.of_clean hr (hcl _ _ _ F (WorldExtends.refl _) (fun _ _ _ h => h)
    (cleanWorld_of_scoped hq.inv hq.outer (hLS.grow hq.xN hq.locals hFlt))
    (RawScoped.clean (en := en') (hRS.mono hq.xN fun _ h => h)))

end Layered.Check
